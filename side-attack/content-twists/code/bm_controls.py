"""Note-9 tangent-symbol test on twists with known rational points (controls) and on the
single middle-line targets.  Expected: every control has a zero-sum family; 417881 (p = 2 mod 3)
has none; 4555489 (p = 1 mod 3) has one."""
from bm2 import bm_test
print("controls (twists carrying a rational point):")
for cont in [{}, {0: 7, 1: 5}, {0: 41, 1: 29}, {0: 31, 1: 41}, {0: 71, 1: 61}, {0: 23, 1: 205},
             {0: 17, 2: 31}, {0: 239}, {0: 161, 1: 689}, {0: 41, 1: 1469}, {1: 5, 2: 7}]:
    bm_test(cont)
print("single middle-line targets:")
for p in [417881, 872561, 4555489, 4769521]:
    print("  p mod 3 =", p % 3, end="")
    bm_test({6: p})
