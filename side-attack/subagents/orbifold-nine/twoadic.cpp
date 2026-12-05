// Independent bit-plane elimination over Z/16 on integral Schreier edge rows.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
struct Elim {
  int n, limbs, depth;
  vector<vector<vector<U>>> piv;
  Elim(int n, int depth)
      : n(n), limbs((n + 63) / 64), depth(depth),
        piv(depth, vector<vector<U>>(n)) {}
  void insert(vector<U> &x, int lev = 0) {
    int m = depth - lev;
    int top = limbs - 1;
    while (m) {
      while (top >= 0 && !x[top])
        --top;
      if (top < 0) {
        if (--m == 0)
          break;
        ++lev;
        move(x.begin() + limbs, x.begin() + (m + 1) * limbs, x.begin());
        top = limbs - 1;
        continue;
      }
      int i = 64 * top + 63 - countl_zero(x[top]);
      auto &row = piv[lev][i];
      if (row.empty()) {
        row.assign(x.begin(), x.begin() + m * limbs);
        if (--m == 0)
          break;
        ++lev;
        continue;
      }
      const U *s = row.data();
      U *a = x.data();
      if (m == 1) {
        for (int j = 0; j <= top; j++)
          a[j] ^= s[j];
      } else if (m == 2) {
        for (int j = 0; j < limbs; j++) {
          a[j + limbs] ^= s[j + limbs] ^ (a[j] & s[j]);
          a[j] ^= s[j];
        }
      } else if (m == 3) {
        for (int j = 0; j < limbs; j++) {
          U c = a[j] & s[j], y = a[j + limbs] ^ s[j + limbs];
          a[j + 2 * limbs] ^=
              s[j + 2 * limbs] ^ (a[j + limbs] & s[j + limbs]) ^ (y & c);
          a[j + limbs] = y ^ c;
          a[j] ^= s[j];
        }
      } else if (m == 4) {
        for (int j = 0; j < limbs; j++) {
          U c = a[j] & s[j], y = a[j + limbs] ^ s[j + limbs];
          U d = (a[j + limbs] & s[j + limbs]) ^ (y & c);
          U z = a[j + 2 * limbs] ^ s[j + 2 * limbs];
          a[j + 3 * limbs] ^= s[j + 3 * limbs] ^
                              (a[j + 2 * limbs] & s[j + 2 * limbs]) ^ (z & d);
          a[j + 2 * limbs] = z ^ d;
          a[j + limbs] = y ^ c;
          a[j] ^= s[j];
        }
      }
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  int depth = stoi(argv[2]);
  if (depth < 1 || depth > 4)
    return 1;
  ifstream f(argv[1]);
  int n, r;
  f >> n >> r;
  int N = 1 << n, num = 0;
  vector<int> edge(N * n);
  for (int v = 0; v < N; v++)
    for (int i = 0; i < n; i++) {
      int w = v ^ (1 << i);
      if (w <= v || (w & (w - 1)) == v)
        continue;
      edge[n * v + i] = ++num;
      edge[n * w + i] = -num;
    }
  Elim el(num, depth);
  vector<U> x(depth * el.limbs);
  vector<int> count(num);
  for (int k = 0; k < r; k++) {
    int g;
    vector<int> word;
    while (f >> g && g)
      word.push_back(g - 1);
    if (word.size() <= 2)
      continue;
    for (int v = 0; v < N; v++) {
      fill(x.begin(), x.end(), 0);
      int w = v;
      vector<int> indices;
      for (int a : word) {
        int e = edge[n * w + a];
        w ^= 1 << a;
        if (e) {
          int j = abs(e) - 1;
          count[j] += e > 0 ? 1 : -1;
          indices.push_back(j);
        }
      }
      if (w != v)
        return 2;
      for (int j : indices) {
        for (int b = 0; b < depth; b++)
          if ((count[j] >> b) & 1)
            x[b * el.limbs + j / 64] |= U(1) << (j % 64);
        count[j] = 0;
      }
      el.insert(x);
    }
    cerr << "relator " << k + 1 << " done\n";
  }
  for (auto &lev : el.piv)
    cout << count_if(lev.begin(), lev.end(), [](auto &v) { return v.empty(); })
         << ' ';
  cout << '\n';
}
