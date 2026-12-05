// Character sums for the double sextic  w^2 = l_1 ... l_6  (six lines with coefficients in F_p):
//   N_k = sum over x in P^2(F_{p^k}) of chi_k( prod_i l_i(x) ),  k = 1..kmax.
// N_k is the trace of Frobenius^k on the part of H^2 of the K3 surface orthogonal to the hyperplane class and
// the 15 exceptional curves (rank 6 for lines in general position; inertia invariants otherwise).
// Usage: k3count p kmax  c11 c12 c13  c21 c22 c23 ... c61 c62 c63      (one configuration)
//        k3count p kmax  -                                            (configurations from stdin, 18 ints per line)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
typedef long long ll;

struct Field {
    int p, k, q;
    vector<int> irr;            // monic irreducible of degree k: x^k = -(irr[0] + ... + irr[k-1] x^{k-1})
    vector<int8_t> par;         // parity of discrete log (0/1), 2 for zero
    vector<int> pw;             // p^i
    int add(int a, int b) const {
        int r = 0;
        for (int i = 0; i < k; i++) {
            int d = (a / pw[i]) % p + (b / pw[i]) % p;
            if (d >= p) d -= p;
            r += d * pw[i];
        }
        return r;
    }
    int smul(int c, int a) const {   // c in F_p
        int r = 0;
        for (int i = 0; i < k; i++) r += ((ll)c * ((a / pw[i]) % p) % p) * pw[i];
        return r;
    }
    int mulx(int a) const {          // multiply by x
        int top = (a / pw[k - 1]) % p;
        int r = (a % pw[k - 1]) * p;
        for (int i = 0; i < k; i++) {
            int d = (r / pw[i]) % p;
            int nd = ((d - (ll)top * irr[i]) % p + p) % p;
            r += (nd - d) * pw[i];
        }
        return r;
    }
    int mul(int a, int b) const {
        int r = 0, cur = a;
        for (int i = 0; i < k; i++) {
            int c = (b / pw[i]) % p;
            if (c) r = add(r, smul(c, cur));
            cur = mulx(cur);
        }
        return r;
    }
    bool build(int p_, int k_) {
        p = p_; k = k_; q = 1; pw.assign(k + 1, 1);
        for (int i = 0; i < k; i++) { q *= p; pw[i + 1] = q; }
        irr.assign(k, 0);
        // search a primitive polynomial: x generates F_q^*
        vector<int> coef(k, 0);
        for (int code = 1; code < q; code++) {
            for (int i = 0; i < k; i++) irr[i] = (code / pw[i]) % p;
            if (irr[0] == 0) continue;
            int g = (k == 1) ? ((p - irr[0]) % p) : p;      // element x (k=1: x = -irr[0])
            // order test
            ll cnt = 1; int cur = g;
            while (cur != 1 && cnt <= q) { cur = mul(cur, g); cnt++; if (cur == 0) break; }
            if (cur == 1 && cnt == q - 1) {
                par.assign(q, 2);
                cur = 1;
                for (int e = 0; e < q - 1; e++) { par[cur] = e & 1; cur = mul(cur, g); }
                return true;
            }
        }
        return false;
    }
};

ll count(const Field& F, const int c[6][3]) {
    int q = F.q, p = F.p;
    // tables: Lx[i][x] = c_i0 * x,  Ly[i][y] = c_i1 * y + c_i2
    vector<vector<int>> Lx(6, vector<int>(q)), Ly(6, vector<int>(q));
    for (int i = 0; i < 6; i++)
        for (int x = 0; x < q; x++) {
            Lx[i][x] = F.smul(c[i][0], x);
            Ly[i][x] = F.add(F.smul(c[i][1], x), c[i][2]);   // c_i2 in F_p is the constant element
        }
    // digit-wise addition tables are too large; do addition with split representation:
    // precompute for each line the per-x digit vectors is slower; use direct add.
    ll tot = 0;
    int k = F.k;
    vector<int> dig(q * k);
    for (int a = 0; a < q; a++) for (int i = 0; i < k; i++) dig[a * k + i] = (a / F.pw[i]) % p;
    for (int y = 0; y < q; y++) {
        for (int x = 0; x < q; x++) {
            int s = 0; bool zero = false;
            for (int i = 0; i < 6 && !zero; i++) {
                const int* da = &dig[Lx[i][x] * k];
                const int* db = &dig[Ly[i][y] * k];
                int r = 0;
                for (int j = 0; j < k; j++) { int d = da[j] + db[j]; if (d >= p) d -= p; r += d * F.pw[j]; }
                int8_t pr = F.par[r];
                if (pr == 2) zero = true; else s ^= pr;
            }
            if (!zero) tot += s ? -1 : 1;
        }
    }
    // line at infinity: (x : 1 : 0)
    for (int x = 0; x < q; x++) {
        int s = 0; bool zero = false;
        for (int i = 0; i < 6 && !zero; i++) {
            int r = F.add(Lx[i][x], c[i][1]);
            int8_t pr = F.par[r];
            if (pr == 2) zero = true; else s ^= pr;
        }
        if (!zero) tot += s ? -1 : 1;
    }
    // point (1:0:0)
    {
        int s = 0; bool zero = false;
        for (int i = 0; i < 6 && !zero; i++) { int8_t pr = F.par[c[i][0]]; if (pr == 2) zero = true; else s ^= pr; }
        if (!zero) tot += s ? -1 : 1;
    }
    return tot;
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    int p = atoi(argv[1]), kmax = atoi(argv[2]);
    vector<Field> F(kmax + 1);
    for (int k = 1; k <= kmax; k++) if (!F[k].build(p, k)) { fprintf(stderr, "field build failed\n"); return 1; }
    bool fromStdin = (argv[3][0] == '-' && argv[3][1] == 0);
    while (true) {
        int c[6][3];
        if (fromStdin) {
            bool ok = true;
            for (int i = 0; i < 6 && ok; i++) for (int j = 0; j < 3 && ok; j++) ok = (scanf("%d", &c[i][j]) == 1);
            if (!ok) break;
        } else {
            if (argc < 21) { fprintf(stderr, "need 18 coefficients\n"); return 1; }
            for (int i = 0; i < 6; i++) for (int j = 0; j < 3; j++) c[i][j] = atoi(argv[3 + 3 * i + j]);
        }
        for (int i = 0; i < 6; i++) for (int j = 0; j < 3; j++) c[i][j] = ((c[i][j] % p) + p) % p;
        for (int k = 1; k <= kmax; k++) printf("%lld%c", count(F[k], c), k == kmax ? '\n' : ' ');
        fflush(stdout);
        if (!fromStdin) break;
    }
    return 0;
}
