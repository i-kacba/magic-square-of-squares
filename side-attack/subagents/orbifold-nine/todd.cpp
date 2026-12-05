// Todd-Coxeter enumeration with HLT two-ended scans. Generators are
// involutions.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
struct Table {
  int n, cap, live = 0;
  vector<array<int, 13>> adj;
  vector<int> uf;
  vector<pair<int, int>> pending;
  int fresh() {
    if ((int)uf.size() >= cap)
      throw runtime_error("coset limit");
    int i = uf.size();
    uf.push_back(i);
    adj.emplace_back();
    adj.back().fill(-1);
    ++live;
    return i;
  }
  int root(int i) {
    while (i != uf[i]) {
      i = uf[i] = uf[uf[i]];
    }
    return i;
  }
  int get(int a, int g) {
    int b = adj[a][g];
    return b < 0 ? -1 : adj[a][g] = root(b);
  }
  void merge(int a, int b) {
    pending.emplace_back(a, b);
    while (!pending.empty()) {
      auto [x, y] = pending.back();
      pending.pop_back();
      x = root(x);
      y = root(y);
      if (x == y)
        continue;
      if (x > y)
        swap(x, y);
      uf[y] = x;
      --live;
      for (int g = 0; g < n; g++) {
        int v = get(y, g);
        if (v < 0)
          continue;
        int u = get(x, g);
        if (u < 0)
          adj[x][g] = v;
        else if (v != u)
          pending.emplace_back(u, v);
      }
    }
  }
  void link(int a, int g, int b) {
    a = root(a);
    b = root(b);
    int u = get(a, g);
    if (u >= 0)
      merge(u, b);
    a = root(a);
    b = root(b);
    u = get(b, g);
    if (u >= 0)
      merge(u, a);
    a = root(a);
    b = root(b);
    adj[a][g] = b;
    adj[b][g] = a;
  }
  bool scan(int x, const vector<int> &w, bool fill) {
    int a = root(x), b = a, i = 0, j = w.size();
    while (i < j) {
      int k = get(a, w[i]);
      if (k < 0)
        break;
      a = k;
      ++i;
    }
    if (i == j) {
      merge(a, b);
      return true;
    }
    while (j > i) {
      int k = get(b, w[j - 1]);
      if (k < 0)
        break;
      b = k;
      --j;
    }
    if (i == j) {
      merge(a, b);
      return true;
    }
    if (j - i > 1 && !fill)
      return false;
    while (i + 1 < j) {
      int k = fresh();
      link(a, w[i++], k);
      a = k;
    }
    link(a, w[i], b);
    return true;
  }
};
int main(int argc, char **argv) {
  ifstream in(argv[1]);
  int n, r;
  in >> n >> r;
  vector<vector<int>> rel(r), sub;
  for (auto &w : rel) {
    int i;
    while (in >> i && i)
      w.push_back(i - 1);
  }
  stable_sort(rel.begin(), rel.end(),
              [](auto &a, auto &b) { return a.size() < b.size(); });
  Table t{n, stoi(argv[2])};
  t.fresh();
  for (int k = 3; k < argc; k++) {
    vector<int> w;
    for (char c : string(argv[k]))
      w.push_back(c - '1');
    sub.push_back(w);
    t.scan(0, w, true);
  }
  try {
    for (int i = 0; i < (int)t.uf.size(); i++) {
      if (t.root(i) != i)
        continue;
      for (auto &w : rel)
        t.scan(i, w, true);
      for (int g = 0; g < n; g++)
        if (t.get(t.root(i), g) < 0) {
          int k = t.fresh();
          t.link(i, g, k);
        }
    }
  } catch (runtime_error &e) {
    cerr << e.what() << " live " << t.live << " created " << t.uf.size()
         << '\n';
    return 2;
  }
  for (int i = 0; i < (int)t.uf.size(); i++)
    if (t.root(i) == i) {
      for (int g = 0; g < n; g++) {
        int v = t.get(i, g);
        if (v < 0 || t.get(v, g) != i)
          throw runtime_error("edge");
      }
      for (auto &w : rel) {
        int v = i;
        for (auto g : w)
          v = t.get(v, g);
        if (v != i)
          throw runtime_error("relator");
      }
    }
  cout << "index " << t.live << " created " << t.uf.size() << "\n";
}
