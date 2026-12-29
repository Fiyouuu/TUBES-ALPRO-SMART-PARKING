/*
 * SMART PARKING (GUI GTK 3) - UAS Pemrograman Bahasa C
 * S1 Teknik Elektro, Telkom University Surabaya
 *
 * Kompilasi (MSYS2 UCRT64 / Linux):
 *   gcc smart_parking_gui.c -o smart_parking_gui $(pkg-config --cflags --libs gtk+-3.0) -lm
 *
 * Konsep C: struct, array, string, function, searching (linear & binary),
 * sorting (selection sort), file handling (parkir.txt), validasi input.
 *
 * Fitur tampilan:
 *   - Halaman "Parkir" : pemandangan isometrik (loket, palang, sensor slot kosong)
 *   - Halaman "Data"   : tabel dengan merek & durasi (menit simulasi)
 *   - Halaman "Peta"   : denah per lantai (Lantai 1 = Mobil, Lantai 2 = Motor)
 *       * kendaraan masuk / keluar berjalan (animasi)
 *       * kendaraan secara acak ingin keluar -> gelembung kuning, tinggal diklik
 *       * klik kendaraan -> merek, slot, plat, durasi
 *   - Waktu simulasi dipercepat (pilihan: 1 jam / 5 detik ... 1 jam / 20 menit).
 *     1 hari = 5 jam simulasi (08:00 - 13:00), lalu pindah ke hari berikutnya.
 *   - Halaman "Laporan": pendapatan hari ini, total pendapatan, pendapatan
 *     per hari, dan riwayat keluar-masuk kendaraan (plat, merek, biaya, dst).
 *   - Tombol Stop (semua berhenti) / Lanjut dan tombol Reset (hapus semua).
 */

#include <gtk/gtk.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <math.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define MAX_DATA      500
#define SLOT_MOBIL    10
#define SLOT_MOTOR    15
#define MAX_SLOT      (SLOT_MOBIL + SLOT_MOTOR)
#define TARIF_AWAL    5000
#define TARIF_PER_JAM 2000
#define FILE_DATA     "parkir.txt"

#define VW 800.0              /* lebar kanvas virtual peta  */
#define VH 460.0              /* tinggi kanvas virtual peta */
#define ANIM_US 550000        /* durasi animasi pindah lantai (mikrodetik) */
#define LANE_Y 230.0          /* garis tengah jalur kendaraan */
#define MAX_GERAK 24
#define DURASI_MIN_KELUAR 15  /* menit simulasi sebelum boleh minta keluar */
#define IC 0.8660254
#define MENIT_PER_HARI    300     /* 1 hari = 5 jam simulasi */
#define JAM_MULAI         8       /* hari dimulai pukul 08:00 */
#define MAX_RIWAYAT       5000
#define RATA_PARKIR_MNT   60.0    /* rata-rata lama parkir sebelum minta keluar (menit simulasi) */

/* ---------- STRUCT ---------- */
typedef struct {
    char kode[8];
    int  jenis;       /* 1 = Mobil, 2 = Motor */
    int  terisi;
} Slot;

typedef struct {
    int  id;
    char plat[16];
    char merk[28];
    int  jenis;
    int  slot;
    int  masukMnt;    /* waktu masuk  (menit simulasi) */
    int  keluarMnt;   /* waktu keluar (menit simulasi) */
    int  biaya;
    int  status;      /* 0 = parkir, 1 = selesai */
    int  menunggu;    /* runtime: kendaraan ingin keluar (tidak disimpan) */
} Karcis;

/* kendaraan yang sedang berjalan (animasi masuk / keluar) */
typedef struct {
    int    aktif;
    int    mode;      /* 1 = masuk, 2 = keluar */
    int    jenis;
    int    slot;
    int    lantai;    /* 0 = Lantai 1, 1 = Lantai 2 */
    char   plat[16];
    double r, g, b;
    double px[4], py[4];
    int    rev[4];    /* 1 = segmen ditempuh mundur */
    int    n, seg;
    double t;
    double x, y;
    double arah, target;   /* radian, 0 = menghadap kanan (+x) */
} Gerak;

/* satu kejadian pada riwayat keluar-masuk */
typedef struct {
    int  tipe;        /* 1 = masuk, 2 = keluar */
    int  waktu;       /* menit simulasi */
    int  id;
    char plat[16];
    char merk[28];
    int  jenis;
    int  slot;
    int  durasi;      /* hanya untuk keluar */
    int  biaya;       /* hanya untuk keluar */
} Riwayat;

/* ---------- DATA MEREK ---------- */
static const char *merkMobil[] = {
    "Toyota Avanza", "Toyota Innova", "Honda Brio", "Honda HR-V", "Daihatsu Xenia",
    "Suzuki Ertiga", "Mitsubishi Xpander", "Hyundai Creta", "Wuling Air EV", "Nissan Livina"
};
static const char *merkMotor[] = {
    "Honda Beat", "Honda Vario", "Yamaha NMAX", "Yamaha Aerox",
    "Suzuki Satria", "Kawasaki Ninja", "Honda CBR150R", "Vespa Primavera"
};
#define N_MERK(a) ((int)(sizeof(a) / sizeof((a)[0])))

/* ---------- DATA GLOBAL ---------- */
static Slot   slotParkir[MAX_SLOT];
static Karcis data[MAX_DATA];
static int    jumlah = 0;
static int    idBerikut = 1;

static Gerak  gerak[MAX_GERAK];
static int    sembunyi[MAX_SLOT];    /* 1 = mobil sedang menuju slot (belum tampil parkir) */

/* ---------- WAKTU SIMULASI ---------- */
static double waktuSim   = 0.0;      /* menit simulasi sejak Hari 1 08:00 */
static double kecepatan  = 0.2;      /* menit simulasi per detik nyata (1 jam / 5 menit) */
static int    jeda       = 0;        /* 1 = simulasi dihentikan (Stop) */
static int    hariTerakhir = 1;
static Riwayat riwayat[MAX_RIWAYAT];
static int    nRiwayat   = 0;
static long long pendapatanLama = 0; /* pendapatan dari riwayat lama yang sudah dibuang */
static int    keluarAcak = 1;
static double animJam    = 0.0;      /* detik, untuk animasi berdenyut */
static double barrierT   = 0.0;      /* 0 = palang tertutup, 1 = terbuka */
static gint64 lastTick   = 0;

/* ---------- WIDGET GLOBAL ---------- */
static GtkWidget *window, *stack;
static GtkWidget *lblHasil, *lblStatus;
static GtkWidget *rbMobil, *rbMotor, *cmbMerk, *entPlat, *btnAmbil, *btnLihatPeta;
static GtkWidget *scene = NULL;
static GtkWidget *cmbModeCari, *entCari, *cmbKriteria, *cmbArah;
static GtkWidget *tree = NULL;
static GtkListStore *store = NULL;
static GtkWidget *peta = NULL, *btnLantai[2];
static GtkWidget *lblLantaiJudul = NULL, *lblLantaiInfo = NULL, *lblToast = NULL;
static GtkWidget *lblJam = NULL, *cmbKecepatan, *chkAcak;
static GtkWidget *pop = NULL, *popJudul, *popVal[5], *popStatus, *btnPopKeluar;
static int        popId = 0;
static guint      toastId = 0;
static GtkWidget *lblPendHari = NULL, *lblPendTotal = NULL;
static GtkWidget *lblLapHari = NULL, *lblLapHariSub = NULL, *lblLapTotal = NULL, *lblLapTotalSub = NULL;
static GtkWidget *btnJeda = NULL;
static GtkListStore *storeRiwayat = NULL, *storeHari = NULL;

/* ---------- STATUS PETA & SCENE ---------- */
static int     slotSorot   = -1;   /* slot yang disarankan */
static int     sceneJenis  = 1;    /* 1 = area mobil, 2 = area motor (halaman Parkir) */
static int     lantaiAktif = 0;
static int     lantaiDari  = 0;
static int     animating   = 0;
static double  animT       = 0.0;
static gint64  animMulai   = 0;
static guint   tickId      = 0;

/* ---------- PROTOTYPE ---------- */
static void isiPopover(void);
static void prosesKeluar(int idx);
static void refreshSemua(void);
static void toast(const char *t);
static void refreshLaporan(void);
static void updatePendapatan(void);

/* ====================================================== */
/*                  LOGIKA (TANPA TAMPILAN)               */
/* ====================================================== */

static double acak01(void)
{
    return rand() / ((double)RAND_MAX + 1.0);
}

static const char *jenisStr(int j)
{
    return (j == 1) ? "Mobil" : "Motor";
}

static int jumlahMerk(int jenis)
{
    return (jenis == 1) ? N_MERK(merkMobil) : N_MERK(merkMotor);
}

static const char *namaMerk(int jenis, int i)
{
    return (jenis == 1) ? merkMobil[i] : merkMotor[i];
}

static int hariKe(int m)
{
    if (m < 0) m = 0;
    return m / MENIT_PER_HARI + 1;
}

static void formatWaktuSim(int m, char *out, int n)
{
    if (m < 0) m = 0;
    snprintf(out, n, "Hari %d, %02d:%02d", hariKe(m),
             JAM_MULAI + (m % MENIT_PER_HARI) / 60, m % 60);
}

/* jam lengkap dengan detik simulasi, untuk tampilan di bilah atas */
static void formatJamPenuh(double w, char *out, int n)
{
    long long det = (long long)(w * 60.0);
    long long detHari = (long long)MENIT_PER_HARI * 60;
    int dalam = (int)(det % detHari);
    snprintf(out, n, "Hari %d   %02d:%02d:%02d", (int)(det / detHari) + 1,
             JAM_MULAI + dalam / 3600, (dalam % 3600) / 60, dalam % 60);
}

/* 12500 -> "Rp12.500" */
static void formatRp(long long v, char *out, int n)
{
    char tmp[32];
    int len, j = 0;
    snprintf(tmp, sizeof tmp, "%lld", v < 0 ? -v : v);
    len = (int)strlen(tmp);
    if (n < 24) { if (n > 0) out[0] = '\0'; return; }
    out[j++] = 'R'; out[j++] = 'p';
    if (v < 0) out[j++] = '-';
    for (int k = 0; k < len; k++) {
        out[j++] = tmp[k];
        if ((len - k - 1) % 3 == 0 && k < len - 1) out[j++] = '.';
    }
    out[j] = '\0';
}

/* ---------- RIWAYAT & PENDAPATAN ---------- */
static void catatRiwayat(int tipe, const Karcis *k, int waktu, int durasi, int biaya)
{
    Riwayat *r;
    if (nRiwayat >= MAX_RIWAYAT) {                 /* buang yang paling lama */
        if (riwayat[0].tipe == 2) pendapatanLama += riwayat[0].biaya;
        memmove(&riwayat[0], &riwayat[1], sizeof(Riwayat) * (MAX_RIWAYAT - 1));
        nRiwayat--;
    }
    r = &riwayat[nRiwayat++];
    memset(r, 0, sizeof *r);
    r->tipe = tipe;
    r->waktu = waktu;
    r->id = k->id;
    g_strlcpy(r->plat, k->plat, sizeof r->plat);
    g_strlcpy(r->merk, k->merk, sizeof r->merk);
    r->jenis = k->jenis;
    r->slot = k->slot;
    r->durasi = durasi;
    r->biaya = biaya;
}

static long long totalPendapatan(void)
{
    long long t = pendapatanLama;
    for (int i = 0; i < nRiwayat; i++)
        if (riwayat[i].tipe == 2) t += riwayat[i].biaya;
    return t;
}

static long long pendapatanHari(int hari)
{
    long long t = 0;
    for (int i = 0; i < nRiwayat; i++)
        if (riwayat[i].tipe == 2 && hariKe(riwayat[i].waktu) == hari) t += riwayat[i].biaya;
    return t;
}

/* hari <= 0 berarti semua hari */
static int jumlahKejadian(int hari, int tipe)
{
    int c = 0;
    for (int i = 0; i < nRiwayat; i++)
        if (riwayat[i].tipe == tipe && (hari <= 0 || hariKe(riwayat[i].waktu) == hari)) c++;
    return c;
}

/* untuk file lama yang belum punya riwayat */
static void bangunRiwayatDariData(void)
{
    nRiwayat = 0;
    for (int i = 0; i < jumlah; i++) {
        catatRiwayat(1, &data[i], data[i].masukMnt, 0, 0);
        if (data[i].status == 1)
            catatRiwayat(2, &data[i], data[i].keluarMnt,
                         data[i].keluarMnt - data[i].masukMnt, data[i].biaya);
    }
    for (int i = 1; i < nRiwayat; i++) {            /* insertion sort menurut waktu */
        Riwayat t = riwayat[i];
        int j = i - 1;
        while (j >= 0 && riwayat[j].waktu > t.waktu) { riwayat[j + 1] = riwayat[j]; j--; }
        riwayat[j + 1] = t;
    }
}

static void formatDurasi(int m, char *out, int n)
{
    if (m < 60) snprintf(out, n, "%d menit", m);
    else        snprintf(out, n, "%d jam %d menit", m / 60, m % 60);
}

static int durasiKarcis(const Karcis *k)
{
    int d = (k->status == 0) ? (int)waktuSim - k->masukMnt
                             : k->keluarMnt - k->masukMnt;
    return d < 0 ? 0 : d;
}

static int hitungJam(int menit)
{
    int jam = (menit + 59) / 60;
    return jam < 1 ? 1 : jam;
}

static int hitungBiaya(int jam)
{
    return TARIF_AWAL + (jam - 1) * TARIF_PER_JAM;
}

static void rapikanPlat(char *s)
{
    char tmp[128];
    int j = 0, spasi = 0;
    for (int i = 0; s[i] != '\0' && j < (int)sizeof tmp - 2; i++) {
        if (isspace((unsigned char)s[i])) {
            if (j > 0) spasi = 1;
        } else {
            if (spasi) { tmp[j++] = ' '; spasi = 0; }
            tmp[j++] = (char)toupper((unsigned char)s[i]);
        }
    }
    tmp[j] = '\0';
    strcpy(s, tmp);
}

static int platValid(const char *s)
{
    int n = (int)strlen(s), huruf = 0, angka = 0;
    if (n < 3 || n > 12) return 0;
    for (int i = 0; i < n; i++) {
        if (isalpha((unsigned char)s[i])) huruf = 1;
        else if (isdigit((unsigned char)s[i])) angka = 1;
        else if (s[i] != ' ') return 0;
    }
    return huruf && angka;
}

static void initSlot(void)
{
    int i, n = 0;
    for (i = 1; i <= SLOT_MOBIL; i++, n++) {
        sprintf(slotParkir[n].kode, "A%02d", i);
        slotParkir[n].jenis = 1;
        slotParkir[n].terisi = 0;
    }
    for (i = 1; i <= SLOT_MOTOR; i++, n++) {
        sprintf(slotParkir[n].kode, "B%02d", i);
        slotParkir[n].jenis = 2;
        slotParkir[n].terisi = 0;
    }
}

static void sinkronSlot(void)
{
    int i;
    for (i = 0; i < MAX_SLOT; i++) slotParkir[i].terisi = 0;
    for (i = 0; i < jumlah; i++)
        if (data[i].status == 0 && data[i].slot >= 0 && data[i].slot < MAX_SLOT)
            slotParkir[data[i].slot].terisi = 1;
}

static int cariSlotKosong(int jenis)
{
    for (int i = 0; i < MAX_SLOT; i++)
        if (slotParkir[i].jenis == jenis && !slotParkir[i].terisi) return i;
    return -1;
}

static int hitungKosong(int jenis)
{
    int c = 0;
    for (int i = 0; i < MAX_SLOT; i++)
        if (slotParkir[i].jenis == jenis && !slotParkir[i].terisi) c++;
    return c;
}

static int hitungTotal(int jenis)
{
    return (jenis == 1) ? SLOT_MOBIL : SLOT_MOTOR;
}

/* indeks data kendaraan yang sedang parkir di slot s (-1 jika kosong) */
static int idxDiSlot(int s)
{
    for (int j = 0; j < jumlah; j++)
        if (data[j].status == 0 && data[j].slot == s) return j;
    return -1;
}

/* ---------- FILE HANDLING ---------- */
/* Baris 1 : idBerikut waktuSim*100 pendapatanLama
 * Karcis  : id|plat|jenis|slot|masukMnt|keluarMnt|biaya|status|merek
 * Riwayat : R|tipe|waktu|id|plat|merek|jenis|slot|durasi|biaya
 * (format lama tetap bisa dibaca) */
static void simpanFile(void)
{
    FILE *f = fopen(FILE_DATA, "w");
    if (f == NULL) return;
    fprintf(f, "%d %lld %lld\n", idBerikut, (long long)(waktuSim * 100.0), pendapatanLama);
    for (int i = 0; i < jumlah; i++) {
        const Karcis *k = &data[i];
        fprintf(f, "%d|%s|%d|%d|%d|%d|%d|%d|%s\n",
                k->id, k->plat, k->jenis, k->slot,
                k->masukMnt, k->keluarMnt, k->biaya, k->status, k->merk);
    }
    for (int i = 0; i < nRiwayat; i++) {
        const Riwayat *r = &riwayat[i];
        fprintf(f, "R|%d|%d|%d|%s|%s|%d|%d|%d|%d\n",
                r->tipe, r->waktu, r->id, r->plat, r->merk,
                r->jenis, r->slot, r->durasi, r->biaya);
    }
    fclose(f);
}

static void bacaFile(void)
{
    FILE *f = fopen(FILE_DATA, "r");
    char line[300];
    int maxW = 0;
    if (f == NULL) return;

    if (fgets(line, sizeof line, f)) {
        long long w100 = 0, pl = 0;
        int n = sscanf(line, "%d %lld %lld", &idBerikut, &w100, &pl);
        if (n >= 2) waktuSim = w100 / 100.0;
        if (n >= 3) pendapatanLama = pl;
    }
    if (idBerikut < 1) idBerikut = 1;

    while (fgets(line, sizeof line, f)) {
        if (line[0] == 'R' && line[1] == '|') {              /* riwayat */
            Riwayat r;
            memset(&r, 0, sizeof r);
            if (nRiwayat < MAX_RIWAYAT &&
                sscanf(line, "R|%d|%d|%d|%15[^|]|%27[^|]|%d|%d|%d|%d",
                       &r.tipe, &r.waktu, &r.id, r.plat, r.merk,
                       &r.jenis, &r.slot, &r.durasi, &r.biaya) == 9
                && (r.tipe == 1 || r.tipe == 2) && r.slot >= 0 && r.slot < MAX_SLOT)
                riwayat[nRiwayat++] = r;
            continue;
        }
        if (jumlah < MAX_DATA) {
            Karcis k;
            long long m, kl;
            int n;
            memset(&k, 0, sizeof k);
            n = sscanf(line, "%d|%15[^|]|%d|%d|%lld|%lld|%d|%d|%27[^|\n]",
                       &k.id, k.plat, &k.jenis, &k.slot, &m, &kl,
                       &k.biaya, &k.status, k.merk);
            if (n < 8 || k.slot < 0 || k.slot >= MAX_SLOT || (k.jenis != 1 && k.jenis != 2))
                continue;
            if (n == 9) {
                k.masukMnt = (int)m;
                k.keluarMnt = (int)kl;
            } else {                                         /* format lama */
                if (k.status == 0) {
                    k.masukMnt = (int)waktuSim;
                    k.keluarMnt = 0;
                } else {
                    int jam = (k.biaya >= TARIF_AWAL) ? (k.biaya - TARIF_AWAL) / TARIF_PER_JAM + 1 : 1;
                    k.masukMnt = 0;
                    k.keluarMnt = jam * 60;
                }
                strcpy(k.merk, namaMerk(k.jenis, k.id % jumlahMerk(k.jenis)));
            }
            if (k.masukMnt > maxW) maxW = k.masukMnt;
            if (k.keluarMnt > maxW) maxW = k.keluarMnt;
            data[jumlah++] = k;
            if (k.id >= idBerikut) idBerikut = k.id + 1;
        }
    }
    fclose(f);
    if (waktuSim < maxW) waktuSim = maxW;
    if (nRiwayat == 0 && jumlah > 0) bangunRiwayatDariData();
}

/* ---------- SEARCHING & SORTING ---------- */
static int cariIdxById(int id)
{
    for (int i = 0; i < jumlah; i++)
        if (data[i].id == id) return i;
    return -1;
}

static int cariPlatAktif(const char *plat, int kecualiIdx)
{
    for (int i = 0; i < jumlah; i++)
        if (i != kecualiIdx && data[i].status == 0 && strcmp(data[i].plat, plat) == 0)
            return i;
    return -1;
}

static int bandingkan(const Karcis *a, const Karcis *b, int kr)
{
    switch (kr) {
        case 1:  return strcmp(a->plat, b->plat);
        case 2:  return (a->masukMnt > b->masukMnt) - (a->masukMnt < b->masukMnt);
        case 3:  return (a->biaya > b->biaya) - (a->biaya < b->biaya);
        case 5: {
            int x = durasiKarcis(a), y = durasiKarcis(b);
            return (x > y) - (x < y);
        }
        default: return (a->id > b->id) - (a->id < b->id);
    }
}

/* Selection sort */
static void urutArray(Karcis *a, int n, int kr, int naik)
{
    for (int i = 0; i < n - 1; i++) {
        int p = i;
        for (int j = i + 1; j < n; j++) {
            int c = bandingkan(&a[j], &a[p], kr);
            if (naik ? (c < 0) : (c > 0)) p = j;
        }
        if (p != i) {
            Karcis t = a[i];
            a[i] = a[p];
            a[p] = t;
        }
    }
}

/* Binary search (array terurut menurut ID naik) */
static int binarySearchId(const Karcis *a, int n, int id)
{
    int kiri = 0, kanan = n - 1;
    while (kiri <= kanan) {
        int tengah = (kiri + kanan) / 2;
        if (a[tengah].id == id) return tengah;
        if (a[tengah].id < id) kiri = tengah + 1;
        else kanan = tengah - 1;
    }
    return -1;
}

/* ====================================================== */
/*                  GEOMETRI & ANIMASI JALAN              */
/* ====================================================== */

/* Geometri slot pada kanvas virtual (dipakai peta & scene isometrik) */
static void slotGeom(int i, double *x, double *y, double *w, double *h, int *depanAtas)
{
    int row, col;
    if (i < SLOT_MOBIL) {
        row = i / 5; col = i % 5;
        *x = 40 + col * 126; *w = 120;
    } else {
        int n = i - SLOT_MOBIL;
        row = n / 8; col = n % 8;
        *x = 40 + col * 80; *w = 76;
    }
    *y = row ? 262 : 48;
    *h = 150;
    *depanAtas = (row == 0);
}

static void warnaKendaraan(const char *plat, double *r, double *g, double *b)
{
    static const double pal[6][3] = {
        {0.31, 0.27, 0.90},   /* indigo */
        {0.06, 0.64, 0.50},   /* teal   */
        {0.95, 0.55, 0.20},   /* oranye */
        {0.85, 0.28, 0.40},   /* merah muda */
        {0.20, 0.55, 0.90},   /* biru   */
        {0.38, 0.42, 0.50}    /* abu    */
    };
    unsigned h = 0;
    for (const char *p = plat; *p; p++) h = h * 31u + (unsigned char)*p;
    h %= 6;
    *r = pal[h][0]; *g = pal[h][1]; *b = pal[h][2];
}

/* mode 1 = masuk (gerbang -> slot), mode 2 = keluar (slot -> gerbang) */
static void mulaiGerak(int mode, int slot, const Karcis *k)
{
    Gerak *g = NULL;
    double bx, by, bw, bh, cx, cy, dx, dy;
    int atas;

    for (int i = 0; i < MAX_GERAK; i++)
        if (!gerak[i].aktif) { g = &gerak[i]; break; }
    if (g == NULL) {
        if (mode == 1) sembunyi[slot] = 0;
        return;
    }
    memset(g, 0, sizeof *g);
    slotGeom(slot, &bx, &by, &bw, &bh, &atas);
    cx = bx + bw / 2;
    cy = by + bh / 2;

    g->aktif = 1;
    g->mode = mode;
    g->jenis = k->jenis;
    g->slot = slot;
    g->lantai = (k->jenis == 1) ? 0 : 1;
    g_strlcpy(g->plat, k->plat, sizeof g->plat);
    warnaKendaraan(k->plat, &g->r, &g->g, &g->b);

    if (mode == 1) {
        g->px[0] = -130; g->py[0] = LANE_Y;
        g->px[1] = cx;   g->py[1] = LANE_Y;
        g->px[2] = cx;   g->py[2] = cy;
        sembunyi[slot] = 1;
    } else {
        g->px[0] = cx;   g->py[0] = cy;
        g->px[1] = cx;   g->py[1] = LANE_Y;
        g->px[2] = -130; g->py[2] = LANE_Y;
        g->rev[0] = 1;                   /* keluar dari slot dengan mundur */
    }
    g->n = 3;
    g->x = g->px[0];
    g->y = g->py[0];
    dx = g->px[1] - g->px[0];
    dy = g->py[1] - g->py[0];
    g->arah = atan2(dy, dx) + (g->rev[0] ? M_PI : 0);
    g->target = g->arah;
}

static void majuGerak(double dt)
{
    for (int i = 0; i < MAX_GERAK; i++) {
        Gerak *g = &gerak[i];
        double v, sisa, d;
        if (!g->aktif) continue;

        v = (g->jenis == 1) ? 185.0 : 215.0;
        sisa = v * dt;
        while (g->seg < g->n - 1 && sisa > 0) {
            double ax = g->px[g->seg],     ay = g->py[g->seg];
            double bx = g->px[g->seg + 1], by = g->py[g->seg + 1];
            double len = hypot(bx - ax, by - ay);
            double rest = len - g->t;
            if (sisa >= rest) { sisa -= rest; g->seg++; g->t = 0; }
            else              { g->t += sisa; sisa = 0; }
        }

        if (g->seg >= g->n - 1) {            /* sampai tujuan */
            if (g->mode == 1) sembunyi[g->slot] = 0;
            g->aktif = 0;
            continue;
        }
        {
            double ax = g->px[g->seg],     ay = g->py[g->seg];
            double bx = g->px[g->seg + 1], by = g->py[g->seg + 1];
            double len = hypot(bx - ax, by - ay);
            double f = (len > 0) ? g->t / len : 0;
            g->x = ax + (bx - ax) * f;
            g->y = ay + (by - ay) * f;
            g->target = atan2(by - ay, bx - ax) + (g->rev[g->seg] ? M_PI : 0);
        }
        d = g->target - g->arah;
        d = atan2(sin(d), cos(d));
        if (d >  7.0 * dt) d =  7.0 * dt;
        if (d < -7.0 * dt) d = -7.0 * dt;
        g->arah += d;
    }
}

static void batalkanGerakSlot(int slot)
{
    for (int i = 0; i < MAX_GERAK; i++)
        if (gerak[i].aktif && gerak[i].slot == slot && gerak[i].mode == 1)
            gerak[i].aktif = 0;
    sembunyi[slot] = 0;
}

/* kendaraan secara acak ingin keluar: peluang mengikuti waktu simulasi
 * (rata-rata RATA_PARKIR_MNT menit), jadi tetap wajar di semua kecepatan */
static void acakKeluar(void)
{
    double p;
    if (!keluarAcak) return;
    p = 1.0 - exp(-kecepatan / RATA_PARKIR_MNT);       /* dipanggil tiap 1 detik nyata */
    for (int i = 0; i < jumlah; i++) {
        Karcis *k = &data[i];
        if (k->status != 0 || k->menunggu || sembunyi[k->slot]) continue;
        if (durasiKarcis(k) < DURASI_MIN_KELUAR) continue;
        if (acak01() < p) k->menunggu = 1;
    }
}

/* ====================================================== */
/*                  GAMBAR UMUM (CAIRO)                   */
/* ====================================================== */

static void rrect(cairo_t *cr, double x, double y, double w, double h, double r)
{
    cairo_new_sub_path(cr);
    cairo_arc(cr, x + w - r, y + r,     r, -M_PI / 2, 0);
    cairo_arc(cr, x + w - r, y + h - r, r, 0,          M_PI / 2);
    cairo_arc(cr, x + r,     y + h - r, r, M_PI / 2,   M_PI);
    cairo_arc(cr, x + r,     y + r,     r, M_PI,       3 * M_PI / 2);
    cairo_close_path(cr);
}

/* align: 0 = kiri, 1 = tengah, 2 = kanan. y = garis dasar teks */
static void teks(cairo_t *cr, const char *s, double x, double y, double size,
                 int bold, int align, double r, double g, double b, double a)
{
    cairo_text_extents_t e;
    double tx = x;
    cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL,
                           bold ? CAIRO_FONT_WEIGHT_BOLD : CAIRO_FONT_WEIGHT_NORMAL);
    cairo_set_font_size(cr, size);
    cairo_text_extents(cr, s, &e);
    if (align == 1) tx = x - (e.width / 2 + e.x_bearing);
    else if (align == 2) tx = x - e.width - e.x_bearing;
    cairo_move_to(cr, tx, y);
    cairo_set_source_rgba(cr, r, g, b, a);
    cairo_show_text(cr, s);
}

/* dir: 0 = kanan, 1 = atas, 2 = bawah */
static void chevron(cairo_t *cr, double cx, double cy, double s, int dir,
                    double r, double g, double b, double a)
{
    cairo_save(cr);
    cairo_translate(cr, cx, cy);
    cairo_rotate(cr, dir == 1 ? -M_PI / 2 : (dir == 2 ? M_PI / 2 : 0));
    cairo_move_to(cr, -s * 0.5, -s);
    cairo_line_to(cr, s * 0.5, 0);
    cairo_line_to(cr, -s * 0.5, s);
    cairo_set_line_width(cr, 4);
    cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
    cairo_set_line_join(cr, CAIRO_LINE_JOIN_ROUND);
    cairo_set_source_rgba(cr, r, g, b, a);
    cairo_stroke(cr);
    cairo_restore(cr);
}

/* gelembung "ingin keluar": ujung ekor di (cx, yBawah) */
static void gelembung(cairo_t *cr, double cx, double yBawah, const char *t, double fs)
{
    cairo_text_extents_t e;
    double w, h = fs * 2.0;
    cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
    cairo_set_font_size(cr, fs);
    cairo_text_extents(cr, t, &e);
    w = e.width + fs * 1.6;
    rrect(cr, cx - w / 2, yBawah - h, w, h, h / 2);
    cairo_set_source_rgb(cr, 0.99, 0.78, 0.16);
    cairo_fill_preserve(cr);
    cairo_set_source_rgb(cr, 0.83, 0.58, 0.04);
    cairo_set_line_width(cr, 1.2);
    cairo_stroke(cr);
    cairo_move_to(cr, cx - fs * 0.5, yBawah - 0.6);
    cairo_line_to(cr, cx + fs * 0.5, yBawah - 0.6);
    cairo_line_to(cr, cx, yBawah + fs * 0.7);
    cairo_close_path(cr);
    cairo_set_source_rgb(cr, 0.99, 0.78, 0.16);
    cairo_fill(cr);
    teks(cr, t, cx, yBawah - h / 2 + fs * 0.36, fs, 1, 1, 0.36, 0.22, 0.0, 1.0);
}

/* ====================================================== */
/*                  PETA DENAH (TAMPAK ATAS)              */
/* ====================================================== */

/* Mobil tampak atas. ang = arah hadap (0 = ke kanan). */
static void gambarMobilAng(cairo_t *cr, double cx, double cy, double ang,
                           double r, double g, double b, int sinyal, double sk)
{
    cairo_save(cr);
    cairo_translate(cr, cx, cy);
    cairo_rotate(cr, ang + M_PI / 2);
    cairo_scale(cr, sk, sk);

    rrect(cr, -27, -48, 54, 104, 14);
    cairo_set_source_rgba(cr, 0, 0, 0, 0.14);
    cairo_fill(cr);

    cairo_set_source_rgb(cr, 0.12, 0.13, 0.16);
    rrect(cr, -31, -36, 7, 18, 3); cairo_fill(cr);
    rrect(cr,  24, -36, 7, 18, 3); cairo_fill(cr);
    rrect(cr, -31,  20, 7, 18, 3); cairo_fill(cr);
    rrect(cr,  24,  20, 7, 18, 3); cairo_fill(cr);

    rrect(cr, -27, -52, 54, 104, 14);
    cairo_set_source_rgb(cr, r, g, b);
    cairo_fill(cr);

    cairo_set_source_rgba(cr, 0.10, 0.13, 0.20, 0.88);
    rrect(cr, -20, -30, 40, 17, 6); cairo_fill(cr);
    rrect(cr, -20,  18, 40, 13, 5); cairo_fill(cr);
    rrect(cr, -20, -10, 40, 26, 7);
    cairo_set_source_rgb(cr, r * 0.82, g * 0.82, b * 0.82);
    cairo_fill(cr);

    cairo_set_source_rgb(cr, 1.0, 0.93, 0.62);
    rrect(cr, -23, -51, 10, 4, 2); cairo_fill(cr);
    rrect(cr,  13, -51, 10, 4, 2); cairo_fill(cr);
    cairo_set_source_rgb(cr, 0.86, 0.21, 0.21);
    rrect(cr, -23, 47, 10, 4, 2); cairo_fill(cr);
    rrect(cr,  13, 47, 10, 4, 2); cairo_fill(cr);

    if (sinyal) {                            /* lampu hazard berkedip */
        cairo_set_source_rgb(cr, 1.0, 0.62, 0.05);
        rrect(cr, -29, -53, 9, 7, 3); cairo_fill(cr);
        rrect(cr,  20, -53, 9, 7, 3); cairo_fill(cr);
        rrect(cr, -29,  46, 9, 7, 3); cairo_fill(cr);
        rrect(cr,  20,  46, 9, 7, 3); cairo_fill(cr);
    }
    cairo_restore(cr);
}

static void gambarMotorAng(cairo_t *cr, double cx, double cy, double ang,
                           double r, double g, double b, int sinyal, double sk)
{
    cairo_save(cr);
    cairo_translate(cr, cx, cy);
    cairo_rotate(cr, ang + M_PI / 2);
    cairo_scale(cr, sk, sk);

    rrect(cr, -8, -36, 18, 80, 8);
    cairo_set_source_rgba(cr, 0, 0, 0, 0.14);
    cairo_fill(cr);

    cairo_set_source_rgb(cr, 0.12, 0.13, 0.16);
    rrect(cr, -5, -42, 10, 26, 5); cairo_fill(cr);
    rrect(cr, -5,  16, 10, 28, 5); cairo_fill(cr);

    rrect(cr, -9, -22, 18, 46, 8);
    cairo_set_source_rgb(cr, r, g, b);
    cairo_fill(cr);

    rrect(cr, -6, -2, 12, 22, 5);
    cairo_set_source_rgb(cr, r * 0.72, g * 0.72, b * 0.72);
    cairo_fill(cr);

    cairo_set_source_rgb(cr, 0.12, 0.13, 0.16);
    cairo_set_line_width(cr, 4);
    cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
    cairo_move_to(cr, -19, -24);
    cairo_line_to(cr, 19, -24);
    cairo_stroke(cr);

    cairo_set_source_rgb(cr, 1.0, 0.93, 0.62);
    cairo_arc(cr, 0, -28, 3.2, 0, 2 * M_PI);
    cairo_fill(cr);

    if (sinyal) {
        cairo_set_source_rgb(cr, 1.0, 0.62, 0.05);
        cairo_arc(cr, -19, -24, 4, 0, 2 * M_PI); cairo_fill(cr);
        cairo_arc(cr,  19, -24, 4, 0, 2 * M_PI); cairo_fill(cr);
        cairo_arc(cr, -6, 26, 3.5, 0, 2 * M_PI); cairo_fill(cr);
        cairo_arc(cr,  6, 26, 3.5, 0, 2 * M_PI); cairo_fill(cr);
    }
    cairo_restore(cr);
}

/* loket + palang di gerbang masuk/keluar (tampak atas) */
static void gambarGerbang(cairo_t *cr)
{
    double len = 64.0 * (1.0 - 0.9 * barrierT);
    double dash[2] = { 8, 8 };

    rrect(cr, 2, 278, 36, 40, 8);
    cairo_set_source_rgb(cr, 0.98, 0.97, 0.94);
    cairo_fill_preserve(cr);
    cairo_set_source_rgb(cr, 0.80, 0.80, 0.84);
    cairo_set_line_width(cr, 1.5);
    cairo_stroke(cr);
    rrect(cr, 6, 283, 28, 30, 5);
    cairo_set_source_rgb(cr, 0.30, 0.33, 0.42);
    cairo_fill(cr);
    teks(cr, "LOKET", 20, 302, 8, 1, 1, 1, 1, 1, 1);

    rrect(cr, 14, 258, 14, 14, 3);
    cairo_set_source_rgb(cr, 0.96, 0.55, 0.15);
    cairo_fill(cr);

    cairo_set_line_cap(cr, CAIRO_LINE_CAP_BUTT);
    cairo_set_line_width(cr, 7);
    cairo_set_source_rgb(cr, 1, 1, 1);
    cairo_move_to(cr, 21, 262);
    cairo_line_to(cr, 21, 262 - len);
    cairo_stroke(cr);
    cairo_set_dash(cr, dash, 2, 0);
    cairo_set_source_rgb(cr, 0.88, 0.18, 0.18);
    cairo_move_to(cr, 21, 262);
    cairo_line_to(cr, 21, 262 - len);
    cairo_stroke(cr);
    cairo_set_dash(cr, NULL, 0, 0);
}

static void gambarLantai(cairo_t *cr, int f)
{
    int awal = (f == 0) ? 0 : SLOT_MOBIL;
    int akhir = (f == 0) ? SLOT_MOBIL : MAX_SLOT;
    double dash[2] = { 16, 14 };

    /* jalur kendaraan (menerus ke luar kanvas = jalan masuk) */
    cairo_rectangle(cr, -600, 198, 1288, 64);
    cairo_set_source_rgb(cr, 0.865, 0.883, 0.914);
    cairo_fill(cr);
    cairo_set_source_rgba(cr, 1, 1, 1, 0.8);
    cairo_set_line_width(cr, 3);
    cairo_set_dash(cr, dash, 2, 0);
    cairo_move_to(cr, -600, LANE_Y);
    cairo_line_to(cr, 688, LANE_Y);
    cairo_stroke(cr);
    cairo_set_dash(cr, NULL, 0, 0);

    teks(cr, f == 0 ? "LANTAI 1  -  MOBIL" : "LANTAI 2  -  MOTOR",
         60, 254, 12, 1, 0, 0.42, 0.45, 0.52, 1.0);

    /* slot parkir */
    for (int i = awal; i < akhir; i++) {
        double x, y, w, h;
        int atas, idx;
        int terisi = slotParkir[i].terisi;
        int sorot  = (i == slotSorot && !terisi);

        slotGeom(i, &x, &y, &w, &h, &atas);
        idx = terisi ? idxDiSlot(i) : -1;

        rrect(cr, x + 3, y + 3, w - 6, h - 6, 10);
        if (sorot) {
            cairo_set_source_rgb(cr, 0.88, 0.90, 1.0);
            cairo_fill_preserve(cr);
            cairo_set_source_rgb(cr, 0.31, 0.27, 0.90);
            cairo_set_line_width(cr, 3.5);
        } else if (terisi) {
            cairo_set_source_rgb(cr, 0.995, 0.925, 0.925);
            cairo_fill_preserve(cr);
            cairo_set_source_rgb(cr, 0.93, 0.68, 0.68);
            cairo_set_line_width(cr, 2);
        } else {
            cairo_set_source_rgb(cr, 0.90, 0.97, 0.92);
            cairo_fill_preserve(cr);
            cairo_set_source_rgb(cr, 0.58, 0.82, 0.65);
            cairo_set_line_width(cr, 2);
        }
        cairo_stroke(cr);

        if (terisi && !sembunyi[i]) {
            double r, g, b;
            double cx = x + w / 2, cy = y + h / 2;
            const char *plat = (idx >= 0) ? data[idx].plat : "";
            int menunggu = (idx >= 0 && data[idx].menunggu);
            int kedip = menunggu && (sin(animJam * 9.0) > 0);
            double sk = menunggu ? 1.0 + 0.03 * sin(animJam * 7.0) : 1.0;

            warnaKendaraan(plat, &r, &g, &b);

            if (menunggu) {                          /* cincin berdenyut */
                double fr = fmod(animJam * 1.1, 1.0);
                cairo_arc(cr, cx, cy, 56, 0, 2 * M_PI);
                cairo_set_source_rgba(cr, 0.99, 0.78, 0.16, 0.20);
                cairo_fill(cr);
                cairo_arc(cr, cx, cy, 52 + 34 * fr, 0, 2 * M_PI);
                cairo_set_source_rgba(cr, 0.96, 0.62, 0.04, 0.70 * (1 - fr));
                cairo_set_line_width(cr, 3.5);
                cairo_stroke(cr);
            }

            if (f == 0) gambarMobilAng(cr, cx, cy, atas ? -M_PI / 2 : M_PI / 2, r, g, b, kedip, sk);
            else        gambarMotorAng(cr, cx, cy, atas ? -M_PI / 2 : M_PI / 2, r, g, b, kedip, sk);

            if (!menunggu)
                teks(cr, slotParkir[i].kode, cx, atas ? y + 17 : y + h - 8,
                     11, 1, 1, 0.55, 0.40, 0.40, 1.0);

            if (plat[0]) {
                cairo_text_extents_t e;
                double fs = (f == 0) ? 10.5 : 9.0;
                double cw, cyChip = atas ? y + h - 22 : y + 6;
                cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL,
                                       CAIRO_FONT_WEIGHT_BOLD);
                cairo_set_font_size(cr, fs);
                cairo_text_extents(cr, plat, &e);
                cw = e.width + 10;
                if (cw > w - 6) cw = w - 6;
                rrect(cr, cx - cw / 2, cyChip, cw, 16, 5);
                cairo_set_source_rgba(cr, 1, 1, 1, 0.96);
                cairo_fill_preserve(cr);
                cairo_set_source_rgb(cr, 0.85, 0.87, 0.90);
                cairo_set_line_width(cr, 1);
                cairo_stroke(cr);
                teks(cr, plat, cx, cyChip + 12, fs, 1, 1, 0.12, 0.14, 0.20, 1.0);
            }
        } else if (!terisi) {
            double cx = x + w / 2, cy = y + h / 2;
            if (sorot) {
                teks(cr, slotParkir[i].kode, cx, cy + 2, 18, 1, 1, 0.31, 0.27, 0.90, 1.0);
                teks(cr, "Disarankan", cx, cy + 22, 11, 1, 1, 0.31, 0.27, 0.90, 1.0);
            } else {
                teks(cr, slotParkir[i].kode, cx, cy + 6, 16, 1, 1, 0.33, 0.62, 0.42, 1.0);
            }
        }
    }

    /* kendaraan yang sedang berjalan */
    for (int k = 0; k < MAX_GERAK; k++) {
        Gerak *g = &gerak[k];
        if (!g->aktif || g->lantai != f) continue;
        if (g->jenis == 1) gambarMobilAng(cr, g->x, g->y, g->arah, g->r, g->g, g->b, 0, 1.0);
        else               gambarMotorAng(cr, g->x, g->y, g->arah, g->r, g->g, g->b, 0, 1.0);
    }

    gambarGerbang(cr);

    /* gelembung "Ingin keluar" */
    for (int i = awal; i < akhir; i++) {
        double x, y, w, h;
        int atas, idx;
        if (!slotParkir[i].terisi || sembunyi[i]) continue;
        idx = idxDiSlot(i);
        if (idx < 0 || !data[idx].menunggu) continue;
        slotGeom(i, &x, &y, &w, &h, &atas);
        gelembung(cr, x + w / 2, y - 2 + 3 * sin(animJam * 6.0), "Ingin keluar", 11);
    }

    /* zona ramp / penghubung antar lantai */
    cairo_save(cr);
    rrect(cr, 704, 48, 76, 364, 12);
    cairo_set_source_rgb(cr, 0.865, 0.883, 0.914);
    cairo_fill_preserve(cr);
    cairo_clip(cr);
    cairo_set_source_rgba(cr, 1, 1, 1, 0.55);
    cairo_set_line_width(cr, 8);
    for (double d = -400; d < 400; d += 26) {
        cairo_move_to(cr, 704 + d, 412);
        cairo_line_to(cr, 704 + d + 364, 48);
    }
    cairo_stroke(cr);
    cairo_restore(cr);

    teks(cr, "RAMP", 742, 80, 13, 1, 1, 0.42, 0.45, 0.52, 1.0);
    for (int k = 0; k < 3; k++)
        chevron(cr, 742, 200 + k * 34, 11, f == 0 ? 1 : 2,
                0.31, 0.27, 0.90, 0.85 - k * 0.2);
    teks(cr, f == 0 ? "ke Lantai 2" : "ke Lantai 1", 742, 366, 11, 0, 1,
         0.42, 0.45, 0.52, 1.0);
}

/* gambar satu lantai pada offset vertikal py (piksel) */
static void gambarLantaiPx(cairo_t *cr, int f, double py, double w, double h)
{
    double s = fmin(w / VW, h / VH);
    double ox = (w - VW * s) / 2, oy = (h - VH * s) / 2;

    cairo_save(cr);
    cairo_translate(cr, 0, py);
    cairo_rectangle(cr, 0, 0, w, h);
    cairo_clip_preserve(cr);
    cairo_set_source_rgb(cr, 0.945, 0.953, 0.969);
    cairo_fill(cr);
    cairo_translate(cr, ox, oy);
    cairo_scale(cr, s, s);
    gambarLantai(cr, f);
    cairo_restore(cr);
}

static double easeInOut(double t)
{
    return t < 0.5 ? 4 * t * t * t : 1 - pow(-2 * t + 2, 3) / 2;
}

static gboolean on_draw_peta(GtkWidget *wd, cairo_t *cr, gpointer d)
{
    double w = gtk_widget_get_allocated_width(wd);
    double h = gtk_widget_get_allocated_height(wd);
    (void)d;

    rrect(cr, 0, 0, w, h, 14);
    cairo_clip(cr);

    if (!animating) {
        gambarLantaiPx(cr, lantaiAktif, 0, w, h);
    } else {
        double e = easeInOut(animT);
        int naik = (lantaiAktif > lantaiDari);
        double pyDari, pyKe;

        if (naik) {
            pyDari = -h * e;
            pyKe   = h * (1 - e);
        } else {
            pyDari = h * e;
            pyKe   = -h * (1 - e);
        }
        gambarLantaiPx(cr, lantaiDari, pyDari, w, h);
        gambarLantaiPx(cr, lantaiAktif, pyKe, w, h);

        {
            double a = sin(M_PI * animT);
            const char *t = naik ? "Naik ke Lantai 2" : "Turun ke Lantai 1";
            cairo_text_extents_t te;
            double pw, ph = 40;
            cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
            cairo_set_font_size(cr, 14);
            cairo_text_extents(cr, t, &te);
            pw = te.width + 64;
            rrect(cr, (w - pw) / 2, h / 2 - ph / 2, pw, ph, 20);
            cairo_set_source_rgba(cr, 0.07, 0.09, 0.15, 0.82 * a);
            cairo_fill(cr);
            chevron(cr, (w - pw) / 2 + 24, h / 2, 6, naik ? 1 : 2, 1, 1, 1, a);
            teks(cr, t, (w - pw) / 2 + 42, h / 2 + 5, 14, 1, 0, 1, 1, 1, a);
        }
    }
    return FALSE;
}

static gboolean on_tick(GtkWidget *wd, GdkFrameClock *clk, gpointer d)
{
    double t = (double)(g_get_monotonic_time() - animMulai) / (double)ANIM_US;
    (void)clk; (void)d;
    if (t >= 1.0) {
        animT = 1.0;
        animating = 0;
        tickId = 0;
        gtk_widget_queue_draw(wd);
        return G_SOURCE_REMOVE;
    }
    animT = t;
    gtk_widget_queue_draw(wd);
    return G_SOURCE_CONTINUE;
}

static void updateInfoLantai(void)
{
    char b1[64], b2[96];
    int jenis = lantaiAktif + 1;
    if (!lblLantaiJudul) return;
    snprintf(b1, sizeof b1, "Lantai %d  -  %s", lantaiAktif + 1, jenisStr(jenis));
    snprintf(b2, sizeof b2, "%d kosong dari %d slot",
             hitungKosong(jenis), hitungTotal(jenis));
    gtk_label_set_text(GTK_LABEL(lblLantaiJudul), b1);
    gtk_label_set_text(GTK_LABEL(lblLantaiInfo), b2);
    for (int k = 0; k < 2; k++) {
        GtkStyleContext *c = gtk_widget_get_style_context(btnLantai[k]);
        if (k == lantaiAktif) gtk_style_context_add_class(c, "aktif");
        else gtk_style_context_remove_class(c, "aktif");
    }
}

static void pindahLantai(int ke, int animasi)
{
    if (tickId) {
        gtk_widget_remove_tick_callback(peta, tickId);
        tickId = 0;
        animating = 0;
    }
    if (ke == lantaiAktif) {
        updateInfoLantai();
        gtk_widget_queue_draw(peta);
        return;
    }
    lantaiDari = lantaiAktif;
    lantaiAktif = ke;
    updateInfoLantai();

    if (animasi && gtk_widget_get_mapped(peta)) {
        animating = 1;
        animT = 0.0;
        animMulai = g_get_monotonic_time();
        tickId = gtk_widget_add_tick_callback(peta, on_tick, NULL, NULL);
    }
    gtk_widget_queue_draw(peta);
}

static void on_lantai_klik(GtkWidget *w, gpointer d)
{
    (void)w;
    pindahLantai(GPOINTER_TO_INT(d), 1);
}

/* ====================================================== */
/*                  SCENE ISOMETRIK (HALAMAN PARKIR)      */
/* ====================================================== */

static double isoS = 1.0, isoOX = 0.0, isoOY = 0.0;

typedef struct { double d; int tipe; int idx; } ItemIso;

static int    isoHitN = 0;
static int    isoHitSlot[MAX_SLOT];
static double isoHitX[MAX_SLOT], isoHitY[MAX_SLOT];

static void isoP(double x, double y, double z, double *sx, double *sy)
{
    *sx = isoOX + (x - y) * IC * isoS;
    *sy = isoOY + (x + y) * 0.5 * isoS - z * isoS;
}

static void isoPoli(cairo_t *cr, const double *xs, const double *ys, int n, double z)
{
    double sx, sy;
    for (int i = 0; i < n; i++) {
        isoP(xs[i], ys[i], z, &sx, &sy);
        if (i == 0) cairo_move_to(cr, sx, sy);
        else        cairo_line_to(cr, sx, sy);
    }
    cairo_close_path(cr);
}

static void isoRect(cairo_t *cr, double x0, double y0, double x1, double y1, double z,
                    double r, double g, double b, double a)
{
    double xs[4] = { x0, x1, x1, x0 }, ys[4] = { y0, y0, y1, y1 };
    isoPoli(cr, xs, ys, 4, z);
    cairo_set_source_rgba(cr, r, g, b, a);
    cairo_fill(cr);
}

/* prisma tegak dengan alas poligon cembung; sisi menghadap kamera diberi bayangan */
static void isoPrisma(cairo_t *cr, const double *xs, const double *ys, int n,
                      double z0, double z1, double r, double g, double b)
{
    double A = 0, sg, sx, sy;
    int i;
    for (i = 0; i < n; i++) {
        int j = (i + 1) % n;
        A += xs[i] * ys[j] - xs[j] * ys[i];
    }
    sg = (A > 0) ? 1.0 : -1.0;

    for (i = 0; i < n; i++) {
        int j = (i + 1) % n;
        double dx = xs[j] - xs[i], dy = ys[j] - ys[i];
        double nx = sg * dy, ny = -sg * dx;
        double len = hypot(nx, ny), fac;
        if (len < 1e-9) continue;
        nx /= len; ny /= len;
        if (nx + ny <= 0.02) continue;                 /* membelakangi kamera */
        fac = 0.62 + 0.30 * fmax(0.0, nx * (-0.42) + ny * 0.91);

        isoP(xs[i], ys[i], z0, &sx, &sy); cairo_move_to(cr, sx, sy);
        isoP(xs[j], ys[j], z0, &sx, &sy); cairo_line_to(cr, sx, sy);
        isoP(xs[j], ys[j], z1, &sx, &sy); cairo_line_to(cr, sx, sy);
        isoP(xs[i], ys[i], z1, &sx, &sy); cairo_line_to(cr, sx, sy);
        cairo_close_path(cr);
        cairo_set_source_rgb(cr, r * fac, g * fac, b * fac);
        cairo_fill_preserve(cr);
        cairo_set_line_width(cr, 0.6);
        cairo_stroke(cr);
    }
    isoPoli(cr, xs, ys, n, z1);
    cairo_set_source_rgb(cr, fmin(1.0, r * 1.04), fmin(1.0, g * 1.04), fmin(1.0, b * 1.04));
    cairo_fill(cr);
}

static void isoLokal(double cx, double cy, double c, double s, double u, double v,
                     double *x, double *y)
{
    *x = cx + u * c - v * s;
    *y = cy + u * s + v * c;
}

/* kotak pada sistem koordinat kendaraan (u = depan, v = samping) */
static void isoKotak(cairo_t *cr, double cx, double cy, double ang,
                     double u0, double u1, double v0, double v1, double z0, double z1,
                     double r, double g, double b)
{
    double c = cos(ang), s = sin(ang), xs[4], ys[4];
    isoLokal(cx, cy, c, s, u0, v0, &xs[0], &ys[0]);
    isoLokal(cx, cy, c, s, u1, v0, &xs[1], &ys[1]);
    isoLokal(cx, cy, c, s, u1, v1, &xs[2], &ys[2]);
    isoLokal(cx, cy, c, s, u0, v1, &xs[3], &ys[3]);
    isoPrisma(cr, xs, ys, 4, z0, z1, r, g, b);
}

static void isoLingkaran(cairo_t *cr, double cx, double cy, double rad, double z)
{
    double sx, sy;
    for (int i = 0; i < 28; i++) {
        double a = 2 * M_PI * i / 28.0;
        isoP(cx + rad * cos(a), cy + rad * sin(a), z, &sx, &sy);
        if (i == 0) cairo_move_to(cr, sx, sy);
        else        cairo_line_to(cr, sx, sy);
    }
    cairo_close_path(cr);
}

static void isoBayangan(cairo_t *cr, double cx, double cy, double ang, double pu, double pv)
{
    double c = cos(ang), s = sin(ang), xs[4], ys[4];
    isoLokal(cx + 7, cy + 7, c, s, -pu, -pv, &xs[0], &ys[0]);
    isoLokal(cx + 7, cy + 7, c, s,  pu, -pv, &xs[1], &ys[1]);
    isoLokal(cx + 7, cy + 7, c, s,  pu,  pv, &xs[2], &ys[2]);
    isoLokal(cx + 7, cy + 7, c, s, -pu,  pv, &xs[3], &ys[3]);
    isoPoli(cr, xs, ys, 4, 0.05);
    cairo_set_source_rgba(cr, 0, 0, 0, 0.18);
    cairo_fill(cr);
}

static void isoMobil(cairo_t *cr, double cx, double cy, double ang,
                     double r, double g, double b, int sinyal)
{
    double c = cos(ang), s = sin(ang);
    static const double wu[4] = { 31, 31, -31, -31 };
    static const double wv[4] = { 24, -24, 24, -24 };
    int pass, i;

    isoBayangan(cr, cx, cy, ang, 54, 27);

    for (pass = 0; pass < 2; pass++) {
        if (pass == 1) {
            isoKotak(cr, cx, cy, ang, -52, 52, -25, 25, 5, 17, r, g, b);          /* bodi */
            isoKotak(cr, cx, cy, ang, -34, 14, -21, 21, 17, 29, 0.16, 0.22, 0.32); /* kaca */
            isoKotak(cr, cx, cy, ang, -32, 12, -20, 20, 29, 33, r * 0.95, g * 0.95, b * 0.95);
            isoKotak(cr, cx, cy, ang, 51, 54, 14, 22, 9, 13, 1.0, 0.93, 0.62);    /* lampu */
            isoKotak(cr, cx, cy, ang, 51, 54, -22, -14, 9, 13, 1.0, 0.93, 0.62);
            isoKotak(cr, cx, cy, ang, -54, -51, 14, 22, 9, 13, 0.86, 0.21, 0.21);
            isoKotak(cr, cx, cy, ang, -54, -51, -22, -14, 9, 13, 0.86, 0.21, 0.21);
            if (sinyal) {
                isoKotak(cr, cx, cy, ang, 49, 54, 22, 27, 9, 14, 1.0, 0.62, 0.05);
                isoKotak(cr, cx, cy, ang, 49, 54, -27, -22, 9, 14, 1.0, 0.62, 0.05);
                isoKotak(cr, cx, cy, ang, -54, -49, 22, 27, 9, 14, 1.0, 0.62, 0.05);
                isoKotak(cr, cx, cy, ang, -54, -49, -27, -22, 9, 14, 1.0, 0.62, 0.05);
            }
        }
        for (i = 0; i < 4; i++) {                    /* roda: sisi jauh dulu, sisi dekat sesudah bodi */
            double sgn = (wv[i] > 0) ? 1.0 : -1.0;
            int dekat = (sgn * (c - s) >= 0);
            if (dekat != pass) continue;
            isoKotak(cr, cx, cy, ang, wu[i] - 8, wu[i] + 8,
                     sgn * 21, sgn * 29, 0, 9, 0.10, 0.11, 0.14);
        }
    }
}

static void isoMotor(cairo_t *cr, double cx, double cy, double ang,
                     double r, double g, double b, int sinyal)
{
    isoBayangan(cr, cx, cy, ang, 44, 12);
    isoKotak(cr, cx, cy, ang, -36, -18, -4, 4, 0, 14, 0.10, 0.11, 0.14);        /* roda belakang */
    isoKotak(cr, cx, cy, ang, -22, 24, -7, 7, 8, 20, r, g, b);                  /* bodi */
    isoKotak(cr, cx, cy, ang, -20, 2, -6, 6, 20, 25, r * 0.55, g * 0.55, b * 0.55); /* jok */
    isoKotak(cr, cx, cy, ang, 22, 40, -4, 4, 0, 14, 0.10, 0.11, 0.14);          /* roda depan */
    isoKotak(cr, cx, cy, ang, 20, 24, -17, 17, 24, 27, 0.10, 0.11, 0.14);       /* stang */
    isoKotak(cr, cx, cy, ang, 24, 27, -3, 3, 17, 22, 1.0, 0.93, 0.62);          /* lampu */
    if (sinyal) {
        isoKotak(cr, cx, cy, ang, 18, 24, -20, -15, 23, 28, 1.0, 0.62, 0.05);
        isoKotak(cr, cx, cy, ang, 18, 24, 15, 20, 23, 28, 1.0, 0.62, 0.05);
    }
}

static void isoSensor(cairo_t *cr, double cx, double cy, int sorot)
{
    double sx, sy;
    isoLingkaran(cr, cx, cy, 11, 0.1);
    cairo_set_source_rgb(cr, 0.17, 0.19, 0.25);
    cairo_fill(cr);
    isoLingkaran(cr, cx, cy, 6, 0.2);
    cairo_set_source_rgb(cr, 0.30, 0.33, 0.40);
    cairo_fill(cr);

    isoP(cx, cy, 8, &sx, &sy);
    cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
    for (int k = 0; k < 3; k++) {
        double a = 0.30 + 0.70 * fmax(0.0, sin(animJam * 3.2 - k * 0.9));
        double rad = (7 + k * 6.5) * isoS * 1.15;
        if (sorot) cairo_set_source_rgba(cr, 0.31, 0.27, 0.90, a);
        else       cairo_set_source_rgba(cr, 0.16, 0.78, 0.38, a);
        cairo_set_line_width(cr, fmax(1.6, 2.4 * isoS));
        cairo_arc(cr, sx, sy - 3 * isoS, rad, -M_PI * 0.83, -M_PI * 0.17);
        cairo_stroke(cr);
    }
}

static void isoLoket(cairo_t *cr)
{
    double xs[4] = { -70, -22, -22, -70 }, ys[4] = { 272, 272, 318, 318 };
    double rx[4] = { -78, -14, -14, -78 }, ry[4] = { 264, 264, 326, 326 };
    double q[4][3] = { { -64, 318.2, 18 }, { -28, 318.2, 18 }, { -28, 318.2, 36 }, { -64, 318.2, 36 } };
    double p[4][3] = { { -21.8, 278, 18 }, { -21.8, 312, 18 }, { -21.8, 312, 36 }, { -21.8, 278, 36 } };
    double sx, sy;

    isoPrisma(cr, xs, ys, 4, 0, 44, 0.96, 0.94, 0.90);
    for (int i = 0; i < 4; i++) {
        isoP(q[i][0], q[i][1], q[i][2], &sx, &sy);
        if (i == 0) cairo_move_to(cr, sx, sy); else cairo_line_to(cr, sx, sy);
    }
    cairo_close_path(cr);
    cairo_set_source_rgba(cr, 0.45, 0.72, 0.88, 0.95);
    cairo_fill(cr);
    for (int i = 0; i < 4; i++) {
        isoP(p[i][0], p[i][1], p[i][2], &sx, &sy);
        if (i == 0) cairo_move_to(cr, sx, sy); else cairo_line_to(cr, sx, sy);
    }
    cairo_close_path(cr);
    cairo_set_source_rgba(cr, 0.38, 0.62, 0.80, 0.95);
    cairo_fill(cr);
    isoPrisma(cr, rx, ry, 4, 44, 52, 0.30, 0.33, 0.42);
}

static void isoRambu(cairo_t *cr)
{
    double xs[4] = { -10, -6, -6, -10 }, ys[4] = { 268, 268, 272, 272 };
    double q[4][3] = { { -22, 274, 58 }, { 2, 274, 58 }, { 2, 274, 84 }, { -22, 274, 84 } };
    double sx, sy;
    isoPrisma(cr, xs, ys, 4, 0, 62, 0.45, 0.50, 0.58);
    for (int i = 0; i < 4; i++) {
        isoP(q[i][0], q[i][1], q[i][2], &sx, &sy);
        if (i == 0) cairo_move_to(cr, sx, sy); else cairo_line_to(cr, sx, sy);
    }
    cairo_close_path(cr);
    cairo_set_source_rgb(cr, 0.15, 0.39, 0.92);
    cairo_fill(cr);
    isoP(-10, 274, 71, &sx, &sy);
    teks(cr, "P", sx, sy + 6 * isoS * 2.0, fmax(10.0, 30 * isoS), 1, 1, 1, 1, 1, 1);
}

static void isoKotakPalang(cairo_t *cr)
{
    double xs[4] = { 14, 28, 28, 14 }, ys[4] = { 262, 262, 278, 278 };
    isoPrisma(cr, xs, ys, 4, 0, 24, 0.96, 0.55, 0.15);
}

static void isoTiangUjung(cairo_t *cr)
{
    double xs[4] = { 18, 24, 24, 18 }, ys[4] = { 188, 188, 198, 198 };
    isoPrisma(cr, xs, ys, 4, 0, 22, 0.55, 0.58, 0.64);
}

static void isoPalang(cairo_t *cr)
{
    double th = barrierT * M_PI / 2 * 0.92;
    double x0 = 21, y0 = 266, z0 = 36, L = 68;
    double ty = y0 - L * cos(th), tz = z0 + L * sin(th);
    double ax, ay, bx, by;

    cairo_set_line_cap(cr, CAIRO_LINE_CAP_BUTT);
    cairo_set_line_width(cr, fmax(3.0, 6.0 * isoS));
    for (int k = 0; k < 8; k++) {
        double t0 = k / 8.0, t1 = (k + 1) / 8.0;
        isoP(x0, y0 + (ty - y0) * t0, z0 + (tz - z0) * t0, &ax, &ay);
        isoP(x0, y0 + (ty - y0) * t1, z0 + (tz - z0) * t1, &bx, &by);
        cairo_move_to(cr, ax, ay);
        cairo_line_to(cr, bx, by);
        if (k % 2) cairo_set_source_rgb(cr, 1, 1, 1);
        else       cairo_set_source_rgb(cr, 0.88, 0.18, 0.18);
        cairo_stroke(cr);
    }
    {   /* tiang penyangga antara kotak dan palang */
        double xs[4] = { 19, 23, 23, 19 }, ys[4] = { 264, 264, 268, 268 };
        isoPrisma(cr, xs, ys, 4, 24, 37, 0.96, 0.55, 0.15);
    }
}

static int cmpIso(const void *a, const void *b)
{
    double x = ((const ItemIso *)a)->d, y = ((const ItemIso *)b)->d;
    return (x > y) - (x < y);
}

static void gambarIso(cairo_t *cr, double w, double h, int jenis)
{
    int f = (jenis == 1) ? 0 : 1;
    int awal = f ? SLOT_MOBIL : 0, akhir = f ? MAX_SLOT : SLOT_MOBIL;
    const double xmin = -170, xmax = 700, ymin = 24, ymax = 436;
    double minsx = (xmin - ymax) * IC, maxsx = (xmax - ymin) * IC;
    double minsy = (xmin + ymin) * 0.5 - 85, maxsy = (xmax + ymax) * 0.5 + 10;
    double xs[4], ys[4];
    ItemIso it[80];
    int ni = 0, i;
    char buf[96];

    isoS = fmin((w - 36) / (maxsx - minsx), (h - 84) / (maxsy - minsy));
    isoOX = w / 2 - isoS * (minsx + maxsx) / 2;
    isoOY = h / 2 + 22 - isoS * (minsy + maxsy) / 2;
    isoHitN = 0;

    /* lantai dasar (pelat) */
    xs[0] = xmin; xs[1] = xmax; xs[2] = xmax; xs[3] = xmin;
    ys[0] = ymin; ys[1] = ymin; ys[2] = ymax; ys[3] = ymax;
    isoPrisma(cr, xs, ys, 4, -10, 0, 0.72, 0.76, 0.83);
    isoRect(cr, xmin, ymin, xmax, ymax, 0, 0.89, 0.91, 0.95, 1.0);
    isoRect(cr, 24, ymin + 8, xmax - 10, ymax - 8, 0, 0.62, 0.66, 0.72, 1.0);   /* aspal parkir */
    isoRect(cr, xmin, 198, xmax - 10, 262, 0, 0.53, 0.57, 0.64, 1.0);          /* jalur */

    for (double yy = 202; yy < 258; yy += 10)                                    /* zebra cross */
        isoRect(cr, -100, yy, -58, yy + 5, 0.05, 1, 1, 1, 0.85);

    cairo_set_line_cap(cr, CAIRO_LINE_CAP_BUTT);                                 /* marka tengah */
    cairo_set_line_width(cr, fmax(1.5, 3.0 * isoS));
    cairo_set_source_rgba(cr, 1, 1, 1, 0.7);
    for (double xx = 40; xx < 670; xx += 52) {
        double ax, ay, bx, by;
        isoP(xx, LANE_Y, 0.1, &ax, &ay);
        isoP(xx + 30, LANE_Y, 0.1, &bx, &by);
        cairo_move_to(cr, ax, ay);
        cairo_line_to(cr, bx, by);
        cairo_stroke(cr);
    }

    /* garis slot, sensor, sorotan */
    for (i = awal; i < akhir; i++) {
        double x, y, bw, bh, px[4], py[4];
        int atas;
        slotGeom(i, &x, &y, &bw, &bh, &atas);
        px[0] = x + 3;      py[0] = y + 3;
        px[1] = x + bw - 3; py[1] = y + 3;
        px[2] = x + bw - 3; py[2] = y + bh - 3;
        px[3] = x + 3;      py[3] = y + bh - 3;

        if (i == slotSorot && !slotParkir[i].terisi) {
            double pulse = 0.30 + 0.20 * sin(animJam * 4.0);
            isoPoli(cr, px, py, 4, 0.1);
            cairo_set_source_rgba(cr, 0.31, 0.27, 0.90, pulse);
            cairo_fill(cr);
        }
        isoPoli(cr, px, py, 4, 0.2);
        cairo_set_source_rgba(cr, 1, 1, 1, 0.85);
        cairo_set_line_width(cr, fmax(1.4, 2.2 * isoS));
        cairo_stroke(cr);
        if (!slotParkir[i].terisi)
            isoSensor(cr, x + bw / 2, y + bh / 2, i == slotSorot);
    }

    /* objek 3D, diurutkan dari belakang ke depan */
    it[ni].d = -46 + 295; it[ni].tipe = 3; it[ni++].idx = 0;     /* loket */
    it[ni].d = 21 + 190;  it[ni].tipe = 6; it[ni++].idx = 0;     /* tiang ujung */
    it[ni].d = 21 + 230;  it[ni].tipe = 4; it[ni++].idx = 0;     /* palang */
    it[ni].d = 21 + 270;  it[ni].tipe = 7; it[ni++].idx = 0;     /* kotak palang */
    it[ni].d = -8 + 270;  it[ni].tipe = 5; it[ni++].idx = 0;     /* rambu P */
    for (i = awal; i < akhir; i++) {
        double x, y, bw, bh;
        int atas;
        if (!slotParkir[i].terisi || sembunyi[i] || idxDiSlot(i) < 0) continue;
        slotGeom(i, &x, &y, &bw, &bh, &atas);
        it[ni].d = x + bw / 2 + y + bh / 2; it[ni].tipe = 1; it[ni++].idx = i;
    }
    for (i = 0; i < MAX_GERAK; i++) {
        if (!gerak[i].aktif || gerak[i].lantai != f) continue;
        it[ni].d = gerak[i].x + gerak[i].y; it[ni].tipe = 2; it[ni++].idx = i;
    }
    qsort(it, ni, sizeof it[0], cmpIso);

    for (int q = 0; q < ni; q++) {
        switch (it[q].tipe) {
        case 3: isoLoket(cr); break;
        case 4: isoPalang(cr); break;
        case 5: isoRambu(cr); break;
        case 6: isoTiangUjung(cr); break;
        case 7: isoKotakPalang(cr); break;
        case 1: {
            int s = it[q].idx, k = idxDiSlot(s), atas, menunggu, kedip;
            double x, y, bw, bh, cx, cy, ang, r, g, b, sx, sy;
            if (k < 0) break;
            slotGeom(s, &x, &y, &bw, &bh, &atas);
            cx = x + bw / 2; cy = y + bh / 2;
            ang = atas ? -M_PI / 2 : M_PI / 2;
            warnaKendaraan(data[k].plat, &r, &g, &b);
            menunggu = data[k].menunggu;
            kedip = menunggu && (sin(animJam * 9.0) > 0);
            if (menunggu) {
                double fr = fmod(animJam * 1.1, 1.0);
                isoLingkaran(cr, cx, cy, 48 + 36 * fr, 0.3);
                cairo_set_source_rgba(cr, 0.96, 0.62, 0.04, 0.75 * (1 - fr));
                cairo_set_line_width(cr, 2.5);
                cairo_stroke(cr);
            }
            if (f == 0) isoMobil(cr, cx, cy, ang, r, g, b, kedip);
            else        isoMotor(cr, cx, cy, ang, r, g, b, kedip);
            isoP(cx, cy, 16, &sx, &sy);
            isoHitSlot[isoHitN] = s; isoHitX[isoHitN] = sx; isoHitY[isoHitN] = sy; isoHitN++;
            break; }
        case 2: {
            Gerak *g = &gerak[it[q].idx];
            if (g->jenis == 1) isoMobil(cr, g->x, g->y, g->arah, g->r, g->g, g->b, 0);
            else               isoMotor(cr, g->x, g->y, g->arah, g->r, g->g, g->b, 0);
            break; }
        }
    }

    /* gelembung & penanda di atas semuanya */
    for (i = awal; i < akhir; i++) {
        double x, y, bw, bh, sx, sy;
        int atas, k;
        slotGeom(i, &x, &y, &bw, &bh, &atas);
        if (i == slotSorot && !slotParkir[i].terisi) {
            double bob = 3 * sin(animJam * 5.0);
            isoP(x + bw / 2, y + bh / 2, 62, &sx, &sy);
            sy -= bob;
            cairo_arc(cr, sx, sy, 13, 0, 2 * M_PI);
            cairo_set_source_rgb(cr, 0.31, 0.27, 0.90);
            cairo_fill(cr);
            teks(cr, "P", sx, sy + 5, 14, 1, 1, 1, 1, 1, 1);
            cairo_move_to(cr, sx - 5, sy + 11);
            cairo_line_to(cr, sx + 5, sy + 11);
            cairo_line_to(cr, sx, sy + 18);
            cairo_close_path(cr);
            cairo_set_source_rgb(cr, 0.31, 0.27, 0.90);
            cairo_fill(cr);
        }
        if (!slotParkir[i].terisi || sembunyi[i]) continue;
        k = idxDiSlot(i);
        if (k < 0 || !data[k].menunggu) continue;
        isoP(x + bw / 2, y + bh / 2, 46, &sx, &sy);
        gelembung(cr, sx, sy - 4 + 3 * sin(animJam * 6.0), "Ingin keluar", 11);
    }

    /* keterangan area (kiri atas) */
    snprintf(buf, sizeof buf, "Area %s   |   %d kosong dari %d slot",
             jenisStr(jenis), hitungKosong(jenis), hitungTotal(jenis));
    {
        cairo_text_extents_t e;
        cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
        cairo_set_font_size(cr, 12);
        cairo_text_extents(cr, buf, &e);
        rrect(cr, 14, 14, e.width + 40, 30, 15);
        cairo_set_source_rgba(cr, 1, 1, 1, 0.92);
        cairo_fill(cr);
        cairo_arc(cr, 30, 29, 5, 0, 2 * M_PI);
        cairo_set_source_rgb(cr, 0.16, 0.78, 0.38);
        cairo_fill(cr);
        teks(cr, buf, 42, 33, 12, 1, 0, 0.12, 0.14, 0.20, 1.0);
    }
}

static gboolean on_draw_iso(GtkWidget *wd, cairo_t *cr, gpointer d)
{
    double w = gtk_widget_get_allocated_width(wd);
    double h = gtk_widget_get_allocated_height(wd);
    (void)d;
    rrect(cr, 0, 0, w, h, 14);
    cairo_clip_preserve(cr);
    cairo_set_source_rgb(cr, 0.945, 0.953, 0.969);
    cairo_fill(cr);
    gambarIso(cr, w, h, sceneJenis);
    return FALSE;
}

/* ====================================================== */
/*                  BANTUAN TAMPILAN GTK                  */
/* ====================================================== */

static GtkWidget *kelas(GtkWidget *w, const char *c)
{
    gtk_style_context_add_class(gtk_widget_get_style_context(w), c);
    return w;
}

static GtkWidget *label(const char *t, const char *c)
{
    GtkWidget *l = gtk_label_new(t);
    gtk_label_set_xalign(GTK_LABEL(l), 0.0f);
    if (c) kelas(l, c);
    return l;
}

static GtkWindow *jendelaAktif(void)
{
    GtkWindow *hasil = GTK_WINDOW(window);
    GList *l = gtk_window_list_toplevels();
    for (GList *i = l; i != NULL; i = i->next) {
        if (gtk_window_is_active(GTK_WINDOW(i->data))) {
            hasil = GTK_WINDOW(i->data);
            break;
        }
    }
    g_list_free(l);
    return hasil;
}

/* Dialog teks. tanya = 1 -> tombol Tidak/Ya, 0 -> OK. mono = 1 -> huruf monospasi */
static int dialogTeks(const char *judul, const char *teksIsi, int tanya, int mono)
{
    GtkWidget *dlg, *box, *lbl;
    int resp;

    if (tanya)
        dlg = gtk_dialog_new_with_buttons(judul, jendelaAktif(), GTK_DIALOG_MODAL,
                                          "_Tidak", GTK_RESPONSE_NO,
                                          "_Ya", GTK_RESPONSE_YES, NULL);
    else
        dlg = gtk_dialog_new_with_buttons(judul, jendelaAktif(), GTK_DIALOG_MODAL,
                                          "_OK", GTK_RESPONSE_OK, NULL);

    box = gtk_dialog_get_content_area(GTK_DIALOG(dlg));
    gtk_container_set_border_width(GTK_CONTAINER(box), 18);

    lbl = gtk_label_new(NULL);
    if (mono) {
        char *m = g_markup_printf_escaped("<tt>%s</tt>", teksIsi);
        gtk_label_set_markup(GTK_LABEL(lbl), m);
        g_free(m);
    } else {
        gtk_label_set_text(GTK_LABEL(lbl), teksIsi);
    }
    gtk_label_set_xalign(GTK_LABEL(lbl), 0.0f);
    gtk_box_pack_start(GTK_BOX(box), lbl, TRUE, TRUE, 4);

    gtk_widget_show_all(dlg);
    resp = gtk_dialog_run(GTK_DIALOG(dlg));
    gtk_widget_destroy(dlg);
    return (resp == GTK_RESPONSE_YES || resp == GTK_RESPONSE_OK);
}

static void pesan(const char *t)
{
    dialogTeks("Informasi", t, 0, 0);
}

static void setStatus(const char *t)
{
    gtk_label_set_text(GTK_LABEL(lblStatus), t);
}

static gboolean sembunyiToast(gpointer d)
{
    (void)d;
    gtk_widget_hide(lblToast);
    toastId = 0;
    return G_SOURCE_REMOVE;
}

static void toast(const char *t)
{
    if (!lblToast) return;
    gtk_label_set_text(GTK_LABEL(lblToast), t);
    gtk_widget_show(lblToast);
    if (toastId) g_source_remove(toastId);
    toastId = g_timeout_add(5000, sembunyiToast, NULL);
}

static void setHasil(const char *t, int mono)
{
    if (mono) {
        char *m = g_markup_printf_escaped("<tt>%s</tt>", t);
        gtk_label_set_markup(GTK_LABEL(lblHasil), m);
        g_free(m);
    } else {
        gtk_label_set_text(GTK_LABEL(lblHasil), t);
    }
}

/* ---------- Isi tabel data ---------- */
static void isiTabel(const Karcis *arr, int n)
{
    GtkTreeIter it;
    gtk_list_store_clear(store);
    for (int i = 0; i < n; i++) {
        const Karcis *k = &arr[i];
        char idstr[16], masuk[40], dur[40], biaya[24];
        int d = durasiKarcis(k);
        snprintf(idstr, sizeof idstr, "%04d", k->id);
        formatWaktuSim(k->masukMnt, masuk, sizeof masuk);
        formatDurasi(d, dur, sizeof dur);
        if (k->status == 1) snprintf(biaya, sizeof biaya, "Rp%d", k->biaya);
        else snprintf(biaya, sizeof biaya, "~Rp%d", hitungBiaya(hitungJam(d)));
        gtk_list_store_append(store, &it);
        gtk_list_store_set(store, &it,
                           0, k->id,
                           1, idstr,
                           2, k->plat,
                           3, k->merk,
                           4, jenisStr(k->jenis),
                           5, slotParkir[k->slot].kode,
                           6, masuk,
                           7, dur,
                           8, k->status == 0 ? "Parkir" : "Selesai",
                           9, biaya,
                           10, k->status == 0 ? "#4f46e5" : "#6b7280",
                           -1);
    }
}

static void tampilSemua(void)
{
    char buf[64];
    isiTabel(data, jumlah);
    snprintf(buf, sizeof buf, "Menampilkan semua data: %d karcis.", jumlah);
    setStatus(buf);
}

static gboolean perbaruiBaris(GtkTreeModel *m, GtkTreePath *p, GtkTreeIter *it, gpointer d)
{
    int id, idx, dur;
    char b[40], c[24];
    (void)p; (void)d;
    gtk_tree_model_get(m, it, 0, &id, -1);
    idx = cariIdxById(id);
    if (idx < 0 || data[idx].status != 0) return FALSE;
    dur = durasiKarcis(&data[idx]);
    formatDurasi(dur, b, sizeof b);
    snprintf(c, sizeof c, "~Rp%d", hitungBiaya(hitungJam(dur)));
    gtk_list_store_set(store, it, 7, b, 9, c, -1);
    return FALSE;
}

static void perbaruiDurasiTabel(void)
{
    if (store) gtk_tree_model_foreach(GTK_TREE_MODEL(store), perbaruiBaris, NULL);
}

static void updateJam(void)
{
    char t[64];
    if (!lblJam) return;
    formatJamPenuh(waktuSim, t, sizeof t);
    if (jeda) g_strlcat(t, "  (berhenti)", sizeof t);
    gtk_label_set_text(GTK_LABEL(lblJam), t);
}

/* ---------- LAPORAN: pendapatan & riwayat ---------- */
static void updatePendapatan(void)
{
    char a[40], b[40], t[96];
    int hari = hariKe((int)waktuSim);
    if (!lblPendHari || !lblLapHari) return;
    formatRp(pendapatanHari(hari), a, sizeof a);
    formatRp(totalPendapatan(), b, sizeof b);
    gtk_label_set_text(GTK_LABEL(lblPendHari), a);
    gtk_label_set_text(GTK_LABEL(lblPendTotal), b);
    gtk_label_set_text(GTK_LABEL(lblLapHari), a);
    gtk_label_set_text(GTK_LABEL(lblLapTotal), b);
    snprintf(t, sizeof t, "Hari %d  |  %d keluar, %d masuk", hari,
             jumlahKejadian(hari, 2), jumlahKejadian(hari, 1));
    gtk_label_set_text(GTK_LABEL(lblLapHariSub), t);
    snprintf(t, sizeof t, "Semua hari  |  %d kendaraan keluar", jumlahKejadian(0, 2));
    gtk_label_set_text(GTK_LABEL(lblLapTotalSub), t);
}

static void isiRiwayat(void)
{
    int tampil = 0;
    gtk_list_store_clear(storeRiwayat);
    for (int i = nRiwayat - 1; i >= 0 && tampil < 500; i--, tampil++) {
        const Riwayat *r = &riwayat[i];
        GtkTreeIter it;
        char w[40], d[40], b[40];
        formatWaktuSim(r->waktu, w, sizeof w);
        if (r->tipe == 2) {
            formatDurasi(r->durasi, d, sizeof d);
            formatRp(r->biaya, b, sizeof b);
        } else {
            strcpy(d, "-");
            strcpy(b, "-");
        }
        gtk_list_store_append(storeRiwayat, &it);
        gtk_list_store_set(storeRiwayat, &it,
                           0, w,
                           1, r->tipe == 1 ? "Masuk" : "Keluar",
                           2, r->plat,
                           3, r->merk,
                           4, jenisStr(r->jenis),
                           5, slotParkir[r->slot].kode,
                           6, d,
                           7, b,
                           8, r->tipe == 1 ? "#16a34a" : "#4f46e5",
                           -1);
    }
}

static void isiHari(void)
{
    int hs = hariKe((int)waktuSim);
    int awal = (hs > 30) ? hs - 29 : 1;
    gtk_list_store_clear(storeHari);
    for (int h = hs; h >= awal; h--) {
        GtkTreeIter it;
        char a[24], b[16], c[16], rp[40];
        if (h == hs) snprintf(a, sizeof a, "Hari %d (berjalan)", h);
        else         snprintf(a, sizeof a, "Hari %d", h);
        snprintf(b, sizeof b, "%d", jumlahKejadian(h, 1));
        snprintf(c, sizeof c, "%d", jumlahKejadian(h, 2));
        formatRp(pendapatanHari(h), rp, sizeof rp);
        gtk_list_store_append(storeHari, &it);
        gtk_list_store_set(storeHari, &it, 0, a, 1, b, 2, c, 3, rp, -1);
    }
}

static void refreshLaporan(void)
{
    if (!storeRiwayat || !storeHari) return;
    isiRiwayat();
    isiHari();
    updatePendapatan();
}

static void refreshPeta(void)
{
    updateInfoLantai();
    if (peta) gtk_widget_queue_draw(peta);
    if (scene) gtk_widget_queue_draw(scene);
}

static void refreshSemua(void)
{
    refreshPeta();
    tampilSemua();
    refreshLaporan();
}

static int idTerpilih(void)
{
    GtkTreeSelection *sel = gtk_tree_view_get_selection(GTK_TREE_VIEW(tree));
    GtkTreeModel *model;
    GtkTreeIter it;
    int id = 0;
    if (!gtk_tree_selection_get_selected(sel, &model, &it)) {
        pesan("Pilih dulu salah satu baris pada tabel.");
        return 0;
    }
    gtk_tree_model_get(model, &it, 0, &id, -1);
    return id;
}

/* ====================================================== */
/*                  POPUP DETAIL KENDARAAN                */
/* ====================================================== */

static void isiPopover(void)
{
    int idx = cariIdxById(popId);
    char b[64];
    const Karcis *k;
    int d;

    if (idx < 0 || data[idx].status != 0) {
        gtk_widget_hide(pop);
        return;
    }
    k = &data[idx];
    d = durasiKarcis(k);

    gtk_label_set_text(GTK_LABEL(popJudul), k->merk);
    gtk_label_set_text(GTK_LABEL(popVal[0]), k->plat);
    snprintf(b, sizeof b, "%s  (Lantai %d)", slotParkir[k->slot].kode, k->jenis);
    gtk_label_set_text(GTK_LABEL(popVal[1]), b);
    formatWaktuSim(k->masukMnt, b, sizeof b);
    gtk_label_set_text(GTK_LABEL(popVal[2]), b);
    formatDurasi(d, b, sizeof b);
    gtk_label_set_text(GTK_LABEL(popVal[3]), b);
    snprintf(b, sizeof b, "Rp%d", hitungBiaya(hitungJam(d)));
    gtk_label_set_text(GTK_LABEL(popVal[4]), b);

    gtk_widget_set_visible(popStatus, k->menunggu);
    gtk_widget_set_visible(btnPopKeluar, k->menunggu);
}

static void tampilPopover(GtkWidget *rel, double rx, double ry, double rw, double rh, int idx)
{
    GdkRectangle r;
    r.x = (int)rx; r.y = (int)ry; r.width = (int)rw; r.height = (int)rh;
    popId = data[idx].id;
    gtk_widget_hide(pop);
    gtk_popover_set_relative_to(GTK_POPOVER(pop), rel);
    gtk_popover_set_pointing_to(GTK_POPOVER(pop), &r);
    isiPopover();
    gtk_popover_popup(GTK_POPOVER(pop));
}

static void on_pop_keluar(GtkWidget *w, gpointer d)
{
    int idx = cariIdxById(popId);
    (void)w; (void)d;
    gtk_widget_hide(pop);
    if (idx >= 0) prosesKeluar(idx);
}

static GtkWidget *buatPopover(void)
{
    static const char *nama[5] = { "Plat nomor", "Slot parkir", "Masuk", "Durasi", "Biaya sementara" };
    GtkWidget *p = gtk_popover_new(NULL);
    GtkWidget *g = gtk_grid_new();

    gtk_container_set_border_width(GTK_CONTAINER(g), 16);
    gtk_grid_set_row_spacing(GTK_GRID(g), 6);
    gtk_grid_set_column_spacing(GTK_GRID(g), 18);

    popJudul = label("", "h2");
    gtk_grid_attach(GTK_GRID(g), popJudul, 0, 0, 2, 1);
    for (int i = 0; i < 5; i++) {
        gtk_grid_attach(GTK_GRID(g), label(nama[i], "sub"), 0, i + 1, 1, 1);
        popVal[i] = label("", NULL);
        gtk_label_set_selectable(GTK_LABEL(popVal[i]), FALSE);
        gtk_grid_attach(GTK_GRID(g), popVal[i], 1, i + 1, 1, 1);
    }
    popStatus = label("Pengemudi ingin keluar.", "toast");
    gtk_widget_set_margin_top(popStatus, 8);
    gtk_grid_attach(GTK_GRID(g), popStatus, 0, 6, 2, 1);
    btnPopKeluar = kelas(gtk_button_new_with_label("Proses keluar & bayar"), "utama");
    gtk_widget_set_margin_top(btnPopKeluar, 4);
    g_signal_connect(btnPopKeluar, "clicked", G_CALLBACK(on_pop_keluar), NULL);
    gtk_grid_attach(GTK_GRID(g), btnPopKeluar, 0, 7, 2, 1);

    gtk_widget_show_all(g);
    gtk_container_add(GTK_CONTAINER(p), g);
    return p;
}

/* ---------- klik & kursor pada peta ---------- */
static int hitPeta(double mx, double my, double *rx, double *ry, double *rw, double *rh)
{
    double w = gtk_widget_get_allocated_width(peta);
    double h = gtk_widget_get_allocated_height(peta);
    double s = fmin(w / VW, h / VH);
    double ox = (w - VW * s) / 2, oy = (h - VH * s) / 2;
    double vx = (mx - ox) / s, vy = (my - oy) / s;
    int awal = lantaiAktif ? SLOT_MOBIL : 0, akhir = lantaiAktif ? MAX_SLOT : SLOT_MOBIL;

    if (animating) return -1;
    for (int i = awal; i < akhir; i++) {
        double x, y, bw, bh;
        int atas;
        slotGeom(i, &x, &y, &bw, &bh, &atas);
        if (vx >= x && vx <= x + bw && vy >= y && vy <= y + bh &&
            slotParkir[i].terisi && !sembunyi[i] && idxDiSlot(i) >= 0) {
            *rx = x * s + ox; *ry = y * s + oy; *rw = bw * s; *rh = bh * s;
            return i;
        }
    }
    return -1;
}

static int hitIso(double mx, double my, double *sx, double *sy)
{
    int best = -1;
    double bd = 1e18, rad = 34 * isoS + 8;
    for (int i = 0; i < isoHitN; i++) {
        double d = hypot(mx - isoHitX[i], my - isoHitY[i]);
        if (d < rad && d < bd) { bd = d; best = i; }
    }
    if (best < 0) return -1;
    *sx = isoHitX[best]; *sy = isoHitY[best];
    return isoHitSlot[best];
}

static void setKursor(GtkWidget *w, int tangan, int *terakhir)
{
    GdkWindow *gw;
    GdkCursor *c;
    if (*terakhir == tangan) return;
    *terakhir = tangan;
    gw = gtk_widget_get_window(w);
    if (!gw) return;
    c = tangan ? gdk_cursor_new_from_name(gdk_window_get_display(gw), "pointer") : NULL;
    gdk_window_set_cursor(gw, c);
    if (c) g_object_unref(c);
}

static gboolean on_klik_peta(GtkWidget *w, GdkEventButton *e, gpointer d)
{
    double rx, ry, rw, rh;
    int s;
    (void)d;
    if (e->button != 1) return FALSE;
    s = hitPeta(e->x, e->y, &rx, &ry, &rw, &rh);
    if (s >= 0) tampilPopover(w, rx, ry, rw, rh, idxDiSlot(s));
    return TRUE;
}

static gboolean on_gerak_peta(GtkWidget *w, GdkEventMotion *e, gpointer d)
{
    static int terakhir = -1;
    double a, b, c, h;
    (void)d;
    setKursor(w, hitPeta(e->x, e->y, &a, &b, &c, &h) >= 0, &terakhir);
    return FALSE;
}

static gboolean on_klik_iso(GtkWidget *w, GdkEventButton *e, gpointer d)
{
    double sx, sy;
    int s;
    (void)d;
    if (e->button != 1) return FALSE;
    s = hitIso(e->x, e->y, &sx, &sy);
    if (s >= 0) tampilPopover(w, sx - 20, sy - 24, 40, 40, idxDiSlot(s));
    return TRUE;
}

static gboolean on_gerak_iso(GtkWidget *w, GdkEventMotion *e, gpointer d)
{
    static int terakhir = -1;
    double a, b;
    (void)d;
    setKursor(w, hitIso(e->x, e->y, &a, &b) >= 0, &terakhir);
    return FALSE;
}

/* ====================================================== */
/*                  HALAMAN 1: CARI PARKIR                */
/* ====================================================== */

static int jenisDipilih(void)
{
    return gtk_toggle_button_get_active(GTK_TOGGLE_BUTTON(rbMotor)) ? 2 : 1;
}

static void isiMerkCombo(int jenis)
{
    gtk_combo_box_text_remove_all(GTK_COMBO_BOX_TEXT(cmbMerk));
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbMerk), "Merek: acak");
    for (int i = 0; i < jumlahMerk(jenis); i++)
        gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbMerk), namaMerk(jenis, i));
    gtk_combo_box_set_active(GTK_COMBO_BOX(cmbMerk), 0);
}

static void resetCari(void)
{
    slotSorot = -1;
    gtk_widget_set_sensitive(entPlat, FALSE);
    gtk_widget_set_sensitive(cmbMerk, FALSE);
    gtk_widget_set_sensitive(btnAmbil, FALSE);
    gtk_widget_set_sensitive(btnLihatPeta, FALSE);
    setHasil("Pilih jenis kendaraan lalu tekan \"Cari Parkir Kosong\".", 0);
    if (peta) gtk_widget_queue_draw(peta);
    if (scene) gtk_widget_queue_draw(scene);
}

static void on_jenis_berubah(GtkWidget *w, gpointer d)
{
    (void)w; (void)d;
    sceneJenis = jenisDipilih();
    isiMerkCombo(sceneJenis);
    resetCari();
}

static void on_cari_parkir(GtkWidget *w, gpointer d)
{
    int jenis = jenisDipilih();
    int s = cariSlotKosong(jenis);
    char buf[256];
    (void)w; (void)d;

    if (s < 0) {
        slotSorot = -1;
        snprintf(buf, sizeof buf,
                 "Maaf, area parkir %s PENUH.\nSilakan cari lokasi parkir lain.",
                 jenisStr(jenis));
        setHasil(buf, 0);
        gtk_widget_set_sensitive(entPlat, FALSE);
        gtk_widget_set_sensitive(cmbMerk, FALSE);
        gtk_widget_set_sensitive(btnAmbil, FALSE);
        gtk_widget_set_sensitive(btnLihatPeta, FALSE);
    } else {
        slotSorot = s;
        snprintf(buf, sizeof buf,
                 "Parkir tersedia (%d slot kosong).\nAnda diarahkan ke slot %s (Lantai %d, Zona %c).\n"
                 "Isi plat nomor lalu tekan \"Ambil Karcis\".",
                 hitungKosong(jenis), slotParkir[s].kode, jenis,
                 slotParkir[s].kode[0]);
        setHasil(buf, 0);
        gtk_widget_set_sensitive(entPlat, TRUE);
        gtk_widget_set_sensitive(cmbMerk, TRUE);
        gtk_widget_set_sensitive(btnAmbil, TRUE);
        gtk_widget_set_sensitive(btnLihatPeta, TRUE);
        gtk_widget_grab_focus(entPlat);
    }
    if (peta) gtk_widget_queue_draw(peta);
    if (scene) gtk_widget_queue_draw(scene);
}

static gboolean tundaPindah(gpointer d)
{
    pindahLantai(GPOINTER_TO_INT(d), 1);
    return G_SOURCE_REMOVE;
}

static void on_lihat_peta(GtkWidget *w, gpointer d)
{
    (void)w; (void)d;
    if (slotSorot < 0) return;
    gtk_stack_set_visible_child_name(GTK_STACK(stack), "peta");
    g_timeout_add(350, tundaPindah,
                  GINT_TO_POINTER(slotParkir[slotSorot].jenis == 1 ? 0 : 1));
}

static void on_ambil_karcis(GtkWidget *w, gpointer d)
{
    int jenis = jenisDipilih();
    int s, pilihan;
    char plat[64], t[512], waktu[48];
    Karcis k;
    (void)w; (void)d;

    if (jeda) {
        pesan("Simulasi sedang dihentikan (Stop).\nTekan \"Lanjut\" dulu untuk mengambil karcis.");
        return;
    }
    if (jumlah >= MAX_DATA) { pesan("Penyimpanan data penuh."); return; }

    if (slotSorot >= 0 && !slotParkir[slotSorot].terisi && slotParkir[slotSorot].jenis == jenis)
        s = slotSorot;
    else
        s = cariSlotKosong(jenis);
    if (s < 0) {
        pesan("Maaf, parkir sudah penuh.");
        resetCari();
        return;
    }

    g_strlcpy(plat, gtk_entry_get_text(GTK_ENTRY(entPlat)), sizeof plat);
    rapikanPlat(plat);
    if (!platValid(plat)) {
        pesan("Plat tidak valid.\nGunakan huruf/angka/spasi (3-12 karakter),\n"
              "minimal 1 huruf dan 1 angka. Contoh: L 1234 AB");
        return;
    }
    if (cariPlatAktif(plat, -1) >= 0) {
        pesan("Kendaraan dengan plat ini masih tercatat parkir.\nKarcis tidak diterbitkan.");
        return;
    }

    memset(&k, 0, sizeof k);
    k.id = idBerikut++;
    strcpy(k.plat, plat);
    pilihan = gtk_combo_box_get_active(GTK_COMBO_BOX(cmbMerk));
    if (pilihan <= 0) pilihan = 1 + (int)(acak01() * jumlahMerk(jenis));
    if (pilihan > jumlahMerk(jenis)) pilihan = jumlahMerk(jenis);
    g_strlcpy(k.merk, namaMerk(jenis, pilihan - 1), sizeof k.merk);
    k.jenis = jenis;
    k.slot = s;
    k.masukMnt = (int)waktuSim;
    k.keluarMnt = 0;
    k.biaya = 0;
    k.status = 0;

    data[jumlah++] = k;
    slotParkir[s].terisi = 1;
    mulaiGerak(1, s, &data[jumlah - 1]);
    catatRiwayat(1, &data[jumlah - 1], k.masukMnt, 0, 0);
    simpanFile();

    formatWaktuSim(k.masukMnt, waktu, sizeof waktu);
    snprintf(t, sizeof t,
             "KARCIS PARKIR\n"
             "No. Karcis : %04d\n"
             "Plat       : %s\n"
             "Merek      : %s\n"
             "SLOT       : %s (Lantai %d)\n"
             "Masuk      : %s\n"
             "Tarif      : Rp%d + Rp%d/jam",
             k.id, k.plat, k.merk, slotParkir[s].kode, jenis, waktu,
             TARIF_AWAL, TARIF_PER_JAM);

    gtk_entry_set_text(GTK_ENTRY(entPlat), "");
    resetCari();
    refreshSemua();
    setHasil(t, 1);
}

/* ====================================================== */
/*                  HALAMAN 2: DATA PARKIR                */
/* ====================================================== */

static void on_tampil_semua(GtkWidget *w, gpointer d)
{
    (void)w; (void)d;
    gtk_entry_set_text(GTK_ENTRY(entCari), "");
    tampilSemua();
}

static void on_cari_data(GtkWidget *w, gpointer d)
{
    int mode = gtk_combo_box_get_active(GTK_COMBO_BOX(cmbModeCari));
    char kunci[64];
    char msg[160];
    (void)w; (void)d;

    if (jumlah == 0) { setStatus("Belum ada data."); return; }
    g_strlcpy(kunci, gtk_entry_get_text(GTK_ENTRY(entCari)), sizeof kunci);

    if (mode == 0) {                         /* linear search plat */
        static Karcis hasil[MAX_DATA];
        int n = 0;
        rapikanPlat(kunci);
        if (kunci[0] == '\0') { pesan("Kata kunci plat tidak boleh kosong."); return; }
        for (int i = 0; i < jumlah; i++)
            if (strstr(data[i].plat, kunci) != NULL) hasil[n++] = data[i];
        isiTabel(hasil, n);
        snprintf(msg, sizeof msg, "Pencarian plat \"%s\": %d data ditemukan.", kunci, n);
        setStatus(msg);
    } else {                                 /* binary search ID */
        static Karcis salinan[MAX_DATA];
        char *end;
        long id;
        int pos;
        g_strstrip(kunci);
        id = strtol(kunci, &end, 10);
        if (kunci[0] == '\0' || *end != '\0' || id < 1) {
            pesan("ID karcis harus berupa angka, contoh: 0001");
            return;
        }
        memcpy(salinan, data, sizeof(Karcis) * jumlah);
        urutArray(salinan, jumlah, 4, 1);
        pos = binarySearchId(salinan, jumlah, (int)id);
        if (pos < 0) {
            isiTabel(NULL, 0);
            snprintf(msg, sizeof msg, "ID karcis %04ld tidak ditemukan.", id);
        } else {
            isiTabel(&salinan[pos], 1);
            snprintf(msg, sizeof msg, "ID karcis %04ld ditemukan.", id);
        }
        setStatus(msg);
    }
}

static void on_urutkan(GtkWidget *w, gpointer d)
{
    int kr = gtk_combo_box_get_active(GTK_COMBO_BOX(cmbKriteria)) + 1;
    int naik = (gtk_combo_box_get_active(GTK_COMBO_BOX(cmbArah)) == 0);
    (void)w; (void)d;

    if (jumlah == 0) { setStatus("Belum ada data."); return; }
    urutArray(data, jumlah, kr, naik);
    simpanFile();
    tampilSemua();
    setStatus("Data berhasil diurutkan.");
}

static void on_ubah(GtkWidget *w, gpointer d)
{
    int id = idTerpilih(), idx;
    GtkWidget *dlg, *box, *ent;
    char info[64];
    (void)w; (void)d;

    if (id == 0) return;
    idx = cariIdxById(id);
    if (idx < 0) return;

    dlg = gtk_dialog_new_with_buttons("Ubah Plat Nomor", GTK_WINDOW(window), GTK_DIALOG_MODAL,
                                      "_Batal", GTK_RESPONSE_CANCEL,
                                      "_Simpan", GTK_RESPONSE_OK, NULL);
    box = gtk_dialog_get_content_area(GTK_DIALOG(dlg));
    gtk_container_set_border_width(GTK_CONTAINER(box), 16);
    snprintf(info, sizeof info, "Karcis %04d - masukkan plat nomor baru:", id);
    gtk_box_pack_start(GTK_BOX(box), gtk_label_new(info), FALSE, FALSE, 6);
    ent = gtk_entry_new();
    gtk_entry_set_max_length(GTK_ENTRY(ent), 20);
    gtk_entry_set_text(GTK_ENTRY(ent), data[idx].plat);
    gtk_box_pack_start(GTK_BOX(box), ent, FALSE, FALSE, 4);
    gtk_widget_show_all(dlg);

    while (gtk_dialog_run(GTK_DIALOG(dlg)) == GTK_RESPONSE_OK) {
        char plat[64];
        g_strlcpy(plat, gtk_entry_get_text(GTK_ENTRY(ent)), sizeof plat);
        rapikanPlat(plat);
        if (!platValid(plat)) {
            pesan("Plat tidak valid. Contoh: L 1234 AB");
            continue;
        }
        if (data[idx].status == 0 && cariPlatAktif(plat, idx) >= 0) {
            pesan("Plat tersebut sudah dipakai kendaraan lain yang masih parkir.");
            continue;
        }
        strcpy(data[idx].plat, plat);
        simpanFile();
        refreshSemua();
        setStatus("Data berhasil diubah.");
        break;
    }
    gtk_widget_destroy(dlg);
}

static void on_hapus(GtkWidget *w, gpointer d)
{
    int id = idTerpilih(), idx;
    char t[200];
    (void)w; (void)d;

    if (id == 0) return;
    idx = cariIdxById(id);
    if (idx < 0) return;

    snprintf(t, sizeof t,
             "Yakin ingin menghapus data ini?\n\nKarcis : %04d\nPlat   : %s\nStatus : %s",
             data[idx].id, data[idx].plat,
             data[idx].status == 0 ? "Masih parkir" : "Selesai");
    if (!dialogTeks("Konfirmasi Hapus", t, 1, 0)) {
        setStatus("Penghapusan dibatalkan.");
        return;
    }
    if (data[idx].status == 0) {
        batalkanGerakSlot(data[idx].slot);
        slotParkir[data[idx].slot].terisi = 0;
    }
    for (int i = idx; i < jumlah - 1; i++) data[i] = data[i + 1];
    jumlah--;
    simpanFile();
    refreshSemua();
    setStatus("Data berhasil dihapus.");
}

/* selesaikan keluarnya kendaraan (setelah pembayaran dikonfirmasi) */
static void selesaiKeluar(int idx, int durasi, int biaya)
{
    Karcis *k = &data[idx];
    char t[128], rp[40];
    k->keluarMnt = k->masukMnt + durasi;
    k->biaya = biaya;
    k->status = 1;
    k->menunggu = 0;
    slotParkir[k->slot].terisi = 0;
    mulaiGerak(2, k->slot, k);
    catatRiwayat(2, k, k->keluarMnt, durasi, biaya);
    simpanFile();
    refreshSemua();
    formatRp(biaya, rp, sizeof rp);
    snprintf(t, sizeof t, "%s (%s) keluar - %s", k->plat, k->merk, rp);
    toast(t);
    setStatus("Pembayaran diterima. Kendaraan keluar.");
}

static void prosesKeluar(int idx)
{
    Karcis *k = &data[idx];
    int id = k->id, dur, jam, biaya;
    char t[640], wm[40], wk[40], ds[48];

    if (jeda) {
        pesan("Simulasi sedang dihentikan (Stop).\nTekan \"Lanjut\" dulu untuk memproses kendaraan keluar.");
        return;
    }
    if (k->status != 0) {
        pesan("Kendaraan ini sudah keluar (status Selesai).");
        return;
    }
    dur = durasiKarcis(k);
    if (dur < 1) dur = 1;
    jam = hitungJam(dur);
    biaya = hitungBiaya(jam);
    formatWaktuSim(k->masukMnt, wm, sizeof wm);
    formatWaktuSim(k->masukMnt + dur, wk, sizeof wk);
    formatDurasi(dur, ds, sizeof ds);

    snprintf(t, sizeof t,
             "No. Karcis  : %04d\n"
             "Plat        : %s\n"
             "Merek       : %s\n"
             "Slot        : %s\n"
             "Masuk       : %s\n"
             "Keluar      : %s\n"
             "Durasi      : %s\n"
             "Ditagih     : %d jam\n"
             "TOTAL BAYAR : Rp%d\n\n"
             "Konfirmasi pembayaran dan keluar?",
             k->id, k->plat, k->merk, slotParkir[k->slot].kode, wm, wk, ds, jam, biaya);

    if (dialogTeks("Struk Keluar Parkir", t, 1, 1)) {
        idx = cariIdxById(id);
        if (idx >= 0 && data[idx].status == 0) selesaiKeluar(idx, dur, biaya);
    } else {
        setStatus("Pembayaran dibatalkan. Kendaraan tetap tercatat parkir.");
    }
}

static void on_keluar(GtkWidget *w, gpointer d)
{
    int id = idTerpilih(), idx;
    (void)w; (void)d;
    if (id == 0) return;
    idx = cariIdxById(id);
    if (idx < 0) return;
    prosesKeluar(idx);
}

/* ====================================================== */
/*                  WAKTU SIMULASI & PEMICU ACAK          */
/* ====================================================== */

static gboolean on_waktu(gpointer d)
{
    static double acc = 0.0, simpanAcc = 0.0;
    static int frame = 0;
    gint64 now = g_get_monotonic_time();
    double dt = (now - lastTick) / 1e6;
    int dekat = 0, hari;
    (void)d;

    lastTick = now;
    if (jeda) return G_SOURCE_CONTINUE;              /* Stop: semua berhenti */
    if (dt > 0.25) dt = 0.25;
    if (dt < 0) dt = 0;

    waktuSim += dt * kecepatan;
    animJam += dt;
    majuGerak(dt);

    for (int i = 0; i < MAX_GERAK; i++)
        if (gerak[i].aktif && gerak[i].x > -100 && gerak[i].x < 90) dekat = 1;
    barrierT += ((dekat ? 1.0 : 0.0) - barrierT) * fmin(1.0, dt * 6.0);

    hari = hariKe((int)waktuSim);
    if (hari != hariTerakhir) {                      /* pergantian hari */
        char t[96];
        hariTerakhir = hari;
        refreshLaporan();
        snprintf(t, sizeof t, "Hari %d dimulai (pendapatan harian kembali ke Rp0)", hari);
        toast(t);
    }

    if (++frame % 6 == 0) updateJam();

    acc += dt;
    if (acc >= 1.0) {
        acc -= 1.0;
        acakKeluar();
        perbaruiDurasiTabel();
        if (pop && gtk_widget_get_visible(pop)) isiPopover();
    }
    simpanAcc += dt;
    if (simpanAcc >= 10.0) {
        simpanAcc = 0.0;
        simpanFile();
    }

    if (peta && gtk_widget_get_mapped(peta)) gtk_widget_queue_draw(peta);
    if (scene && gtk_widget_get_mapped(scene)) gtk_widget_queue_draw(scene);
    return G_SOURCE_CONTINUE;
}

static void on_kecepatan(GtkWidget *w, gpointer d)
{
    /* menit simulasi per detik nyata:
       1 jam/5 dtk, 1 jam/5 mnt, 1 jam/10 mnt, 1 jam/15 mnt, 1 jam/20 mnt */
    static const double v[5] = { 12.0, 0.2, 0.1, 1.0 / 15.0, 0.05 };
    int i = gtk_combo_box_get_active(GTK_COMBO_BOX(w));
    (void)d;
    if (i >= 0 && i < 5) kecepatan = v[i];
}

static void on_acak(GtkWidget *w, gpointer d)
{
    (void)d;
    keluarAcak = gtk_toggle_button_get_active(GTK_TOGGLE_BUTTON(w));
}

static void on_jeda(GtkWidget *w, gpointer d)
{
    GtkStyleContext *c = gtk_widget_get_style_context(w);
    (void)d;
    jeda = !jeda;
    lastTick = g_get_monotonic_time();
    gtk_button_set_label(GTK_BUTTON(w), jeda ? "Lanjut" : "Stop");
    if (jeda) {
        gtk_style_context_remove_class(c, "bahaya");
        gtk_style_context_add_class(c, "utama");
    } else {
        gtk_style_context_remove_class(c, "utama");
        gtk_style_context_add_class(c, "bahaya");
    }
    updateJam();
    if (peta) gtk_widget_queue_draw(peta);
    if (scene) gtk_widget_queue_draw(scene);
}

static void resetSemua(void)
{
    memset(data, 0, sizeof data);
    memset(gerak, 0, sizeof gerak);
    memset(sembunyi, 0, sizeof sembunyi);
    memset(riwayat, 0, sizeof riwayat);
    jumlah = 0;
    idBerikut = 1;
    nRiwayat = 0;
    pendapatanLama = 0;
    waktuSim = 0.0;
    hariTerakhir = 1;
    barrierT = 0.0;
    popId = 0;
    slotSorot = -1;
    initSlot();
    if (pop) gtk_widget_hide(pop);
    simpanFile();
    refreshSemua();
    updateJam();
    resetCari();
    setStatus("Semua data direset.");
    toast("Reset selesai: kembali ke Hari 1, 08:00");
}

static void on_reset(GtkWidget *w, gpointer d)
{
    (void)w; (void)d;
    if (!dialogTeks("Reset",
                    "Reset akan menghapus SEMUA data parkir, riwayat,\n"
                    "dan pendapatan, lalu mengembalikan jam ke Hari 1, 08:00.\n\n"
                    "Lanjutkan?", 1, 0))
        return;
    resetSemua();
}

/* ====================================================== */
/*                  MEMBANGUN ANTARMUKA                   */
/* ====================================================== */

static void pasangCSS(void)
{
    GtkCssProvider *css = gtk_css_provider_new();
    gtk_css_provider_load_from_data(css,
        "window { background: #f6f7f9; }"
        "headerbar { background: #ffffff; border-bottom: 1px solid #e6e8ec; box-shadow: none; min-height: 52px; }"
        "headerbar button { background-image: none; box-shadow: none; }"
        ".merek { font-size: 16px; font-weight: 700; color: #111827; margin-left: 6px; }"
        ".jam { font-weight: 700; color: #111827; margin-right: 6px; }"
        ".judul { font-size: 26px; font-weight: 700; color: #111827; }"
        ".h2 { font-size: 18px; font-weight: 700; color: #111827; }"
        ".sub { color: #6b7280; }"
        ".kartu { background: #ffffff; border: 1px solid #e6e8ec; border-radius: 14px; padding: 18px; }"
        ".toast { background: #fef3c7; color: #92400e; border-radius: 8px; padding: 4px 12px; font-weight: 600; }"
        "button { background-image: none; background: #ffffff; color: #1f2937; border: 1px solid #dfe3e8;"
        "         border-radius: 10px; padding: 8px 16px; box-shadow: none; text-shadow: none; }"
        "button:hover { background: #f3f4f6; }"
        "button:disabled { color: #b0b6bf; background: #f9fafb; }"
        "button.utama { background: #4f46e5; color: #ffffff; border-color: #4f46e5; font-weight: 600; }"
        "button.utama:hover { background: #4338ca; }"
        "button.utama:disabled { background: #c7c9f5; border-color: #c7c9f5; color: #ffffff; }"
        "button.bahaya { color: #b91c1c; }"
        "button.bahaya:hover { background: #fef2f2; }"
        "button.segmen { border-radius: 0; padding: 8px 22px; }"
        "button.segmen:first-child { border-radius: 10px 0 0 10px; }"
        "button.segmen:last-child { border-radius: 0 10px 10px 0; }"
        "button.segmen:checked { background: #eef2ff; color: #4338ca; border-color: #c7d2fe; font-weight: 600; }"
        "button.lantai { padding: 12px 14px; }"
        "button.lantai.aktif { background: #4f46e5; color: #ffffff; border-color: #4f46e5; }"
        "button.tautan { border: none; background: transparent; color: #4f46e5; padding: 4px 0; font-weight: 600; }"
        "button.tautan:hover { background: transparent; color: #3730a3; }"
        "button.tautan:disabled { color: #b0b6bf; background: transparent; }"
        "entry { background: #ffffff; border: 1px solid #dfe3e8; border-radius: 10px; padding: 8px 10px;"
        "        min-height: 22px; box-shadow: none; }"
        "entry:focus { border-color: #4f46e5; }"
        "entry:disabled { background: #f3f4f6; }"
        "combobox button { padding: 6px 12px; }"
        "scrolledwindow.tabel { background: #ffffff; border: 1px solid #e6e8ec; border-radius: 12px; }"
        "treeview.view { background: #ffffff; color: #1f2937; }"
        "treeview.view:selected { background: #eef2ff; color: #3730a3; }"
        "treeview.view header button { background: #fafafb; color: #6b7280; font-weight: 600;"
        "                              border-radius: 0; border: none; border-bottom: 1px solid #e6e8ec; padding: 8px; }"
        "stackswitcher button { padding: 6px 20px; border-radius: 8px; border: none; background: transparent; color: #6b7280; }"
        "stackswitcher button:checked { background: #eef2ff; color: #4338ca; font-weight: 600; }"
        "stackswitcher { background: #f3f4f6; border-radius: 10px; padding: 3px; }"
        ".bar { background: #ffffff; border-bottom: 1px solid #e6e8ec; padding: 8px 20px; }"
        ".chip { background: #f3f4f6; border-radius: 10px; padding: 6px 14px; }"
        ".chipv { font-weight: 700; color: #111827; }"
        ".angka { font-size: 32px; font-weight: 700; color: #111827; }"
        ".nama { font-size: 12px; font-weight: 700; color: #6b7280; }"
        , -1, NULL);
    gtk_style_context_add_provider_for_screen(gdk_screen_get_default(),
        GTK_STYLE_PROVIDER(css), GTK_STYLE_PROVIDER_PRIORITY_APPLICATION);
    g_object_unref(css);
}

static GtkWidget *buatTabCari(void)
{
    GtkWidget *root, *kiri, *seg, *btnCari, *kartuHasil, *lblTarif;
    char buf[96];

    root = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 18);
    gtk_container_set_border_width(GTK_CONTAINER(root), 20);

    /* kolom kiri: kontrol */
    kiri = gtk_box_new(GTK_ORIENTATION_VERTICAL, 12);
    kelas(kiri, "kartu");
    gtk_widget_set_size_request(kiri, 340, -1);
    gtk_widget_set_valign(kiri, GTK_ALIGN_START);

    gtk_box_pack_start(GTK_BOX(kiri), label("Cari parkir kosong", "judul"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kiri),
                       label("Pilih jenis kendaraan, lalu kami\narahkan ke slot yang tersedia.", "sub"),
                       FALSE, FALSE, 0);

    seg = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0);
    rbMobil = gtk_radio_button_new_with_label(NULL, "Mobil");
    rbMotor = gtk_radio_button_new_with_label_from_widget(GTK_RADIO_BUTTON(rbMobil), "Motor");
    gtk_toggle_button_set_mode(GTK_TOGGLE_BUTTON(rbMobil), FALSE);
    gtk_toggle_button_set_mode(GTK_TOGGLE_BUTTON(rbMotor), FALSE);
    kelas(rbMobil, "segmen");
    kelas(rbMotor, "segmen");
    gtk_box_pack_start(GTK_BOX(seg), rbMobil, TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(seg), rbMotor, TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(kiri), seg, FALSE, FALSE, 0);

    btnCari = kelas(gtk_button_new_with_label("Cari Parkir Kosong"), "utama");
    g_signal_connect(btnCari, "clicked", G_CALLBACK(on_cari_parkir), NULL);
    gtk_box_pack_start(GTK_BOX(kiri), btnCari, FALSE, FALSE, 0);

    kartuHasil = gtk_box_new(GTK_ORIENTATION_VERTICAL, 6);
    lblHasil = label("", NULL);
    gtk_label_set_line_wrap(GTK_LABEL(lblHasil), TRUE);
    gtk_box_pack_start(GTK_BOX(kartuHasil), lblHasil, FALSE, FALSE, 0);
    btnLihatPeta = kelas(gtk_button_new_with_label("Lihat slot di peta  >"), "tautan");
    gtk_widget_set_halign(btnLihatPeta, GTK_ALIGN_START);
    g_signal_connect(btnLihatPeta, "clicked", G_CALLBACK(on_lihat_peta), NULL);
    gtk_box_pack_start(GTK_BOX(kartuHasil), btnLihatPeta, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kiri), kartuHasil, FALSE, FALSE, 4);

    entPlat = gtk_entry_new();
    gtk_entry_set_max_length(GTK_ENTRY(entPlat), 20);
    gtk_entry_set_placeholder_text(GTK_ENTRY(entPlat), "Plat nomor, contoh: L 1234 AB");
    gtk_box_pack_start(GTK_BOX(kiri), entPlat, FALSE, FALSE, 0);

    cmbMerk = gtk_combo_box_text_new();
    isiMerkCombo(1);
    gtk_box_pack_start(GTK_BOX(kiri), cmbMerk, FALSE, FALSE, 0);

    btnAmbil = kelas(gtk_button_new_with_label("Ambil Karcis"), "utama");
    g_signal_connect(btnAmbil, "clicked", G_CALLBACK(on_ambil_karcis), NULL);
    gtk_box_pack_start(GTK_BOX(kiri), btnAmbil, FALSE, FALSE, 0);

    snprintf(buf, sizeof buf, "Tarif: Rp%d jam pertama,\n+Rp%d setiap jam berikutnya.",
             TARIF_AWAL, TARIF_PER_JAM);
    lblTarif = label(buf, "sub");
    gtk_box_pack_start(GTK_BOX(kiri), lblTarif, FALSE, FALSE, 0);

    g_signal_connect(rbMobil, "toggled", G_CALLBACK(on_jenis_berubah), NULL);

    gtk_box_pack_start(GTK_BOX(root), kiri, FALSE, FALSE, 0);

    /* kolom kanan: pemandangan isometrik */
    scene = gtk_drawing_area_new();
    gtk_widget_set_size_request(scene, 560, 420);
    gtk_widget_set_hexpand(scene, TRUE);
    gtk_widget_set_vexpand(scene, TRUE);
    gtk_widget_add_events(scene, GDK_BUTTON_PRESS_MASK | GDK_POINTER_MOTION_MASK);
    g_signal_connect(scene, "draw", G_CALLBACK(on_draw_iso), NULL);
    g_signal_connect(scene, "button-press-event", G_CALLBACK(on_klik_iso), NULL);
    g_signal_connect(scene, "motion-notify-event", G_CALLBACK(on_gerak_iso), NULL);
    gtk_box_pack_start(GTK_BOX(root), scene, TRUE, TRUE, 0);

    resetCari();
    return root;
}

static GtkWidget *buatTabData(void)
{
    GtkWidget *vbox = gtk_box_new(GTK_ORIENTATION_VERTICAL, 10);
    GtkWidget *hb1, *hb3, *btn, *sw;
    const char *judul[] = { "ID", "Plat", "Merek", "Jenis", "Slot", "Masuk", "Durasi", "Status", "Biaya" };

    gtk_container_set_border_width(GTK_CONTAINER(vbox), 20);

    hb1 = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    cmbModeCari = gtk_combo_box_text_new();
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbModeCari), "Plat nomor");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbModeCari), "ID karcis");
    gtk_combo_box_set_active(GTK_COMBO_BOX(cmbModeCari), 0);
    gtk_box_pack_start(GTK_BOX(hb1), cmbModeCari, FALSE, FALSE, 0);
    entCari = gtk_entry_new();
    gtk_entry_set_placeholder_text(GTK_ENTRY(entCari), "Kata kunci pencarian");
    gtk_box_pack_start(GTK_BOX(hb1), entCari, TRUE, TRUE, 0);
    btn = gtk_button_new_with_label("Cari");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_cari_data), NULL);
    gtk_box_pack_start(GTK_BOX(hb1), btn, FALSE, FALSE, 0);
    btn = gtk_button_new_with_label("Tampilkan Semua");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_tampil_semua), NULL);
    gtk_box_pack_start(GTK_BOX(hb1), btn, FALSE, FALSE, 0);

    gtk_box_pack_start(GTK_BOX(hb1), label("   Urutkan:", "sub"), FALSE, FALSE, 0);
    cmbKriteria = gtk_combo_box_text_new();
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKriteria), "Plat nomor");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKriteria), "Waktu masuk");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKriteria), "Biaya");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKriteria), "ID karcis");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKriteria), "Durasi");
    gtk_combo_box_set_active(GTK_COMBO_BOX(cmbKriteria), 3);
    gtk_box_pack_start(GTK_BOX(hb1), cmbKriteria, FALSE, FALSE, 0);
    cmbArah = gtk_combo_box_text_new();
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbArah), "Menaik");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbArah), "Menurun");
    gtk_combo_box_set_active(GTK_COMBO_BOX(cmbArah), 0);
    gtk_box_pack_start(GTK_BOX(hb1), cmbArah, FALSE, FALSE, 0);
    btn = gtk_button_new_with_label("Urutkan");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_urutkan), NULL);
    gtk_box_pack_start(GTK_BOX(hb1), btn, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(vbox), hb1, FALSE, FALSE, 0);

    store = gtk_list_store_new(11, G_TYPE_INT, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING,
                               G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING,
                               G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING);
    tree = gtk_tree_view_new_with_model(GTK_TREE_MODEL(store));
    gtk_tree_view_set_grid_lines(GTK_TREE_VIEW(tree), GTK_TREE_VIEW_GRID_LINES_NONE);
    for (int i = 0; i < 9; i++) {
        GtkCellRenderer *rend = gtk_cell_renderer_text_new();
        GtkTreeViewColumn *col =
            gtk_tree_view_column_new_with_attributes(judul[i], rend, "text", i + 1, NULL);
        g_object_set(rend, "ypad", 7, "xpad", 8, NULL);
        if (i == 7) gtk_tree_view_column_add_attribute(col, rend, "foreground", 10);
        gtk_tree_view_column_set_resizable(col, TRUE);
        gtk_tree_view_column_set_expand(col, TRUE);
        gtk_tree_view_append_column(GTK_TREE_VIEW(tree), col);
    }
    sw = gtk_scrolled_window_new(NULL, NULL);
    kelas(sw, "tabel");
    gtk_container_add(GTK_CONTAINER(sw), tree);
    gtk_box_pack_start(GTK_BOX(vbox), sw, TRUE, TRUE, 0);

    hb3 = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    btn = kelas(gtk_button_new_with_label("Kendaraan Keluar (Bayar)"), "utama");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_keluar), NULL);
    gtk_box_pack_start(GTK_BOX(hb3), btn, FALSE, FALSE, 0);
    btn = gtk_button_new_with_label("Ubah Plat");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_ubah), NULL);
    gtk_box_pack_start(GTK_BOX(hb3), btn, FALSE, FALSE, 0);
    btn = kelas(gtk_button_new_with_label("Hapus"), "bahaya");
    g_signal_connect(btn, "clicked", G_CALLBACK(on_hapus), NULL);
    gtk_box_pack_start(GTK_BOX(hb3), btn, FALSE, FALSE, 0);
    lblStatus = label("", "sub");
    gtk_widget_set_margin_start(lblStatus, 12);
    gtk_box_pack_start(GTK_BOX(hb3), lblStatus, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(vbox), hb3, FALSE, FALSE, 0);

    return vbox;
}

static GtkWidget *legenda(const char *warna, const char *teksLegenda)
{
    GtkWidget *l = gtk_label_new(NULL);
    char *m = g_markup_printf_escaped("<span foreground=\"%s\" size=\"large\">&#9679;</span>  %s",
                                      warna, teksLegenda);
    gtk_label_set_markup(GTK_LABEL(l), m);
    g_free(m);
    kelas(l, "sub");
    return l;
}

static GtkWidget *buatTabPeta(void)
{
    GtkWidget *root = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 18);
    GtkWidget *pilih = gtk_box_new(GTK_ORIENTATION_VERTICAL, 8);
    GtkWidget *kanan = gtk_box_new(GTK_ORIENTATION_VERTICAL, 10);
    GtkWidget *kepala = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    GtkWidget *leg = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 20);

    gtk_container_set_border_width(GTK_CONTAINER(root), 20);

    gtk_widget_set_valign(pilih, GTK_ALIGN_CENTER);
    gtk_box_pack_start(GTK_BOX(pilih), label("Pilih lantai", "sub"), FALSE, FALSE, 4);
    btnLantai[1] = kelas(gtk_button_new_with_label("Lantai 2\nMotor"), "lantai");
    btnLantai[0] = kelas(gtk_button_new_with_label("Lantai 1\nMobil"), "lantai");
    for (int k = 0; k < 2; k++) {
        GtkWidget *l = gtk_bin_get_child(GTK_BIN(btnLantai[k]));
        gtk_label_set_justify(GTK_LABEL(l), GTK_JUSTIFY_CENTER);
        gtk_widget_set_size_request(btnLantai[k], 110, 72);
        g_signal_connect(btnLantai[k], "clicked", G_CALLBACK(on_lantai_klik), GINT_TO_POINTER(k));
    }
    gtk_box_pack_start(GTK_BOX(pilih), btnLantai[1], FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(pilih), btnLantai[0], FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(root), pilih, FALSE, FALSE, 0);

    lblLantaiJudul = label("", "h2");
    lblLantaiInfo = label("", "sub");
    lblToast = label("", "toast");
    gtk_widget_set_no_show_all(lblToast, TRUE);
    gtk_box_pack_start(GTK_BOX(kepala), lblLantaiJudul, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kepala), lblToast, FALSE, FALSE, 12);
    gtk_box_pack_end(GTK_BOX(kepala), lblLantaiInfo, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kanan), kepala, FALSE, FALSE, 0);

    peta = gtk_drawing_area_new();
    gtk_widget_set_size_request(peta, 560, 330);
    gtk_widget_set_hexpand(peta, TRUE);
    gtk_widget_set_vexpand(peta, TRUE);
    gtk_widget_add_events(peta, GDK_BUTTON_PRESS_MASK | GDK_POINTER_MOTION_MASK);
    g_signal_connect(peta, "draw", G_CALLBACK(on_draw_peta), NULL);
    g_signal_connect(peta, "button-press-event", G_CALLBACK(on_klik_peta), NULL);
    g_signal_connect(peta, "motion-notify-event", G_CALLBACK(on_gerak_peta), NULL);
    gtk_box_pack_start(GTK_BOX(kanan), peta, TRUE, TRUE, 0);

    gtk_box_pack_start(GTK_BOX(leg), legenda("#4ade80", "Kosong"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(leg), legenda("#f87171", "Terisi"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(leg), legenda("#4f46e5", "Disarankan"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(leg), legenda("#fbbf24", "Ingin keluar (klik untuk proses)"), FALSE, FALSE, 0);
    gtk_box_pack_end(GTK_BOX(leg), label("Klik kendaraan untuk melihat detail", "sub"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kanan), leg, FALSE, FALSE, 0);

    gtk_box_pack_start(GTK_BOX(root), kanan, TRUE, TRUE, 0);
    return root;
}

static GtkWidget *buatKartuStat(const char *nama, GtkWidget **nilai, GtkWidget **sub)
{
    GtkWidget *b = gtk_box_new(GTK_ORIENTATION_VERTICAL, 4);
    kelas(b, "kartu");
    gtk_box_pack_start(GTK_BOX(b), label(nama, "nama"), FALSE, FALSE, 0);
    *nilai = label("Rp0", "angka");
    gtk_box_pack_start(GTK_BOX(b), *nilai, FALSE, FALSE, 0);
    *sub = label("", "sub");
    gtk_box_pack_start(GTK_BOX(b), *sub, FALSE, FALSE, 0);
    return b;
}

static GtkWidget *buatTabLaporan(void)
{
    GtkWidget *root = gtk_box_new(GTK_ORIENTATION_VERTICAL, 14);
    GtkWidget *stat = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 12);
    GtkWidget *bawah = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 16);
    GtkWidget *kiri = gtk_box_new(GTK_ORIENTATION_VERTICAL, 8);
    GtkWidget *kanan = gtk_box_new(GTK_ORIENTATION_VERTICAL, 8);
    GtkWidget *sw, *tv;
    const char *jr[] = { "Waktu", "Kejadian", "Plat", "Merek", "Jenis", "Slot", "Durasi", "Biaya" };
    const char *jh[] = { "Hari", "Masuk", "Keluar", "Pendapatan" };

    gtk_container_set_border_width(GTK_CONTAINER(root), 20);

    gtk_box_set_homogeneous(GTK_BOX(stat), TRUE);
    gtk_box_pack_start(GTK_BOX(stat),
                       buatKartuStat("PENDAPATAN HARI INI (1 HARI = 5 JAM)", &lblLapHari, &lblLapHariSub),
                       TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(stat),
                       buatKartuStat("TOTAL PENDAPATAN", &lblLapTotal, &lblLapTotalSub),
                       TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(root), stat, FALSE, FALSE, 0);

    /* riwayat keluar-masuk */
    storeRiwayat = gtk_list_store_new(9, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING,
                                      G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING,
                                      G_TYPE_STRING);
    tv = gtk_tree_view_new_with_model(GTK_TREE_MODEL(storeRiwayat));
    gtk_tree_view_set_grid_lines(GTK_TREE_VIEW(tv), GTK_TREE_VIEW_GRID_LINES_NONE);
    for (int i = 0; i < 8; i++) {
        GtkCellRenderer *rend = gtk_cell_renderer_text_new();
        GtkTreeViewColumn *col = gtk_tree_view_column_new_with_attributes(jr[i], rend, "text", i, NULL);
        g_object_set(rend, "ypad", 6, "xpad", 8, NULL);
        if (i == 1) gtk_tree_view_column_add_attribute(col, rend, "foreground", 8);
        gtk_tree_view_column_set_resizable(col, TRUE);
        gtk_tree_view_column_set_expand(col, TRUE);
        gtk_tree_view_append_column(GTK_TREE_VIEW(tv), col);
    }
    sw = gtk_scrolled_window_new(NULL, NULL);
    kelas(sw, "tabel");
    gtk_container_add(GTK_CONTAINER(sw), tv);
    gtk_box_pack_start(GTK_BOX(kiri), label("Riwayat keluar - masuk kendaraan (500 terbaru)", "h2"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kiri), sw, TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(bawah), kiri, TRUE, TRUE, 0);

    /* pendapatan per hari */
    storeHari = gtk_list_store_new(4, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING, G_TYPE_STRING);
    tv = gtk_tree_view_new_with_model(GTK_TREE_MODEL(storeHari));
    gtk_tree_view_set_grid_lines(GTK_TREE_VIEW(tv), GTK_TREE_VIEW_GRID_LINES_NONE);
    for (int i = 0; i < 4; i++) {
        GtkCellRenderer *rend = gtk_cell_renderer_text_new();
        GtkTreeViewColumn *col = gtk_tree_view_column_new_with_attributes(jh[i], rend, "text", i, NULL);
        g_object_set(rend, "ypad", 6, "xpad", 8, NULL);
        gtk_tree_view_column_set_expand(col, TRUE);
        gtk_tree_view_append_column(GTK_TREE_VIEW(tv), col);
    }
    sw = gtk_scrolled_window_new(NULL, NULL);
    kelas(sw, "tabel");
    gtk_widget_set_size_request(sw, 360, -1);
    gtk_container_add(GTK_CONTAINER(sw), tv);
    gtk_box_pack_start(GTK_BOX(kanan), label("Pendapatan per hari", "h2"), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(kanan), sw, TRUE, TRUE, 0);
    gtk_box_pack_start(GTK_BOX(bawah), kanan, FALSE, FALSE, 0);

    gtk_box_pack_start(GTK_BOX(root), bawah, TRUE, TRUE, 0);
    return root;
}

static GtkWidget *buatChip(const char *nama, GtkWidget **nilai)
{
    GtkWidget *b = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    kelas(b, "chip");
    gtk_box_pack_start(GTK_BOX(b), label(nama, "sub"), FALSE, FALSE, 0);
    *nilai = label("Rp0", "chipv");
    gtk_box_pack_start(GTK_BOX(b), *nilai, FALSE, FALSE, 0);
    return b;
}

/* bilah kontrol di atas semua halaman: jam, kecepatan, Stop, Reset, pendapatan */
static GtkWidget *buatBar(void)
{
    GtkWidget *bar = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 10);
    GtkWidget *btnReset;
    GtkWidget *chipHari, *chipTotal;

    kelas(bar, "bar");

    lblJam = label("", "jam");
    gtk_label_set_width_chars(GTK_LABEL(lblJam), 28);
    gtk_box_pack_start(GTK_BOX(bar), lblJam, FALSE, FALSE, 0);

    cmbKecepatan = gtk_combo_box_text_new();
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKecepatan), "1 jam / 5 detik");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKecepatan), "1 jam / 5 menit");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKecepatan), "1 jam / 10 menit");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKecepatan), "1 jam / 15 menit");
    gtk_combo_box_text_append_text(GTK_COMBO_BOX_TEXT(cmbKecepatan), "1 jam / 20 menit");
    gtk_combo_box_set_active(GTK_COMBO_BOX(cmbKecepatan), 1);
    g_signal_connect(cmbKecepatan, "changed", G_CALLBACK(on_kecepatan), NULL);
    gtk_box_pack_start(GTK_BOX(bar), cmbKecepatan, FALSE, FALSE, 0);

    btnJeda = kelas(gtk_button_new_with_label("Stop"), "bahaya");
    g_signal_connect(btnJeda, "clicked", G_CALLBACK(on_jeda), NULL);
    gtk_box_pack_start(GTK_BOX(bar), btnJeda, FALSE, FALSE, 0);

    btnReset = gtk_button_new_with_label("Reset");
    g_signal_connect(btnReset, "clicked", G_CALLBACK(on_reset), NULL);
    gtk_box_pack_start(GTK_BOX(bar), btnReset, FALSE, FALSE, 0);

    chkAcak = gtk_check_button_new_with_label("Keluar acak");
    gtk_toggle_button_set_active(GTK_TOGGLE_BUTTON(chkAcak), TRUE);
    g_signal_connect(chkAcak, "toggled", G_CALLBACK(on_acak), NULL);
    gtk_box_pack_start(GTK_BOX(bar), chkAcak, FALSE, FALSE, 6);

    chipTotal = buatChip("Total", &lblPendTotal);
    chipHari = buatChip("Hari ini", &lblPendHari);
    gtk_box_pack_end(GTK_BOX(bar), chipTotal, FALSE, FALSE, 0);
    gtk_box_pack_end(GTK_BOX(bar), chipHari, FALSE, FALSE, 0);
    return bar;
}

static void on_window_destroy(GtkWidget *w, gpointer d)
{
    (void)w; (void)d;
    simpanFile();
    gtk_main_quit();
}

int main(int argc, char *argv[])
{
    GtkWidget *hb, *sw, *vb;

    gtk_init(&argc, &argv);
    srand((unsigned)time(NULL));
    initSlot();
    bacaFile();
    sinkronSlot();
    hariTerakhir = hariKe((int)waktuSim);
    pasangCSS();

    window = gtk_window_new(GTK_WINDOW_TOPLEVEL);
    gtk_window_set_title(GTK_WINDOW(window), "Smart Parking");
    gtk_window_set_default_size(GTK_WINDOW(window), 1180, 740);
    g_signal_connect(window, "destroy", G_CALLBACK(on_window_destroy), NULL);

    stack = gtk_stack_new();
    gtk_stack_set_transition_type(GTK_STACK(stack), GTK_STACK_TRANSITION_TYPE_CROSSFADE);
    gtk_stack_set_transition_duration(GTK_STACK(stack), 180);
    gtk_stack_add_titled(GTK_STACK(stack), buatTabCari(), "cari", "Parkir");
    gtk_stack_add_titled(GTK_STACK(stack), buatTabData(), "data", "Data");
    gtk_stack_add_titled(GTK_STACK(stack), buatTabPeta(), "peta", "Peta");
    gtk_stack_add_titled(GTK_STACK(stack), buatTabLaporan(), "laporan", "Laporan");

    pop = buatPopover();

    hb = gtk_header_bar_new();
    gtk_header_bar_set_show_close_button(GTK_HEADER_BAR(hb), TRUE);
    gtk_header_bar_pack_start(GTK_HEADER_BAR(hb), label("Smart Parking", "merek"));
    sw = gtk_stack_switcher_new();
    gtk_stack_switcher_set_stack(GTK_STACK_SWITCHER(sw), GTK_STACK(stack));
    gtk_header_bar_set_custom_title(GTK_HEADER_BAR(hb), sw);
    gtk_window_set_titlebar(GTK_WINDOW(window), hb);

    vb = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0);
    gtk_box_pack_start(GTK_BOX(vb), buatBar(), FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(vb), stack, TRUE, TRUE, 0);
    gtk_container_add(GTK_CONTAINER(window), vb);

    refreshSemua();
    updateJam();
    gtk_widget_show_all(window);
    gtk_widget_hide(lblToast);
    resetCari();            /* pastikan input plat nonaktif sebelum "Cari" ditekan */

    lastTick = g_get_monotonic_time();
    g_timeout_add(33, on_waktu, NULL);
    gtk_main();
    return 0;
}
