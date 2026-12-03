# Finite group calculation for the cover

The proof of the counting theorem in §8 of the manuscript uses finiteness of the orbifold group of the nine cell lines. The manuscript gives the braid sweep and the meridian relations. The presentation and enumerator here are from the independent magic-square workshop cited in that proof.

`nine.pres` starts with the number of generators and relators. Each following line is a relator in the eight involutive generators numbered 1 to 8, with a final zero. The first 20 relators describe the crossings, and the last nine impose the meridian squares, including the meridian at infinity.

Run these commands in this directory with a C++17 compiler.

```sh
c++ -O2 -std=c++17 todd.cpp -o /tmp/magic-square-nine-cosets
/tmp/magic-square-nine-cosets nine.pres 400000
```

The recorded output is `index 32768 created 200838`. The index is for the trivial subgroup. The second number counts temporary cosets defined before the required identifications. At closure the enumerator checks the involutions and every defining relator on every surviving coset.
