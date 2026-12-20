"""Independent model of the definitions. Prints the same lines as verification/Runs.lean, then
checks the visible laws exactly on the 4 x 4 torus by a separate weighted count. Standard library only."""
from fractions import Fraction
from itertools import product
F = "LLRLLR" + "L"*4 + "R"*10
G = "L"*8 + "R"*12
V = {"N": -1j, "E": 1, "S": 1j, "W": -1}   # east is real, south is imaginary
NAME = {v: k for k, v in V.items()}

def path(w, T):
    z, v, c = 0, -1j, {}
    out = []
    for _ in range(T+1):
        out.append((z, v))
        k = c.get(z, 0); c[z] = k+1
        v *= 1j if w[k % len(w)] == "R" else -1j
        z += v
    return out

def show(p):
    z, v = p
    return f"{int(complex(z).real)},{int(complex(z).imag)},{NAME[complex(v)]}"

def marks(w): return [i for i in range(len(w)) if w[:i].count("L") % 2]

pF, pG = path(F, 1000), path(G, 1000)
home = lambda p: [t for t, q in enumerate(p) if q == (0, -1j)]
print("F(4,20) poses [" + ", ".join(f"{t}:{show(pF[t])}" for t in [1, 2, 3, 93, 111, 1000]) + "]")
print("F(4,20) homes to 1000", home(pF))
print("G(4,20) homes to 1000", home(pG))
print("marks F(4,20)", marks(F))
print("marks G(4,20)", marks(G))
pe, ps = path("RRLRRL", 1000), path("LLRRRLRLRRRRRRR", 2000)
print("RRLRRL poses [" + ", ".join(f"{t}:{show(pe[t])}" for t in [93, 111, 1000]) + "]")
print("slow word poses [" + ", ".join(f"{t}:{show(ps[t])}" for t in [506, 544, 2000]) + "]")

# Given the pose and every mark, the phases are independent and uniform in their mark classes.
# Marks are revealed when a site is first read and kept in the key, so equal tables mean equal
# conditional laws for every mark field, including marks at sites that are never read.
def conditional(w, T, z0, v0, choices):
    n, ms = len(w), set(marks(w))
    cls = {b: [i for i in range(n) if (i in ms) == b] for b in (False, True)}
    law = {}
    def go(z, v, phase, t, prob, key):
        if t == T:
            law[key] = law.get(key, 0) + prob
            return
        if z in phase:
            options = [(phase[z], Fraction(1), None)]
        else:
            options = [(i, Fraction(1, len(cls[b])), b) for b in choices for i in cls[b]]
        for ph, pr, b in options:
            v2 = complex(v * (1j if w[ph] == "R" else -1j))
            s = z + v2
            s = complex(s.real % 4, s.imag % 4)
            go(s, v2, {**phase, z: (ph+1) % n}, t+1, prob*pr,
               key + ((b, w[ph], s, (ph+1) % n in ms),))
    go(complex(z0), complex(v0), {}, 0, Fraction(1), ())
    return law

starts = [(0, -1j), (0, 1j), (1, 1), (1, -1)]    # even translations give all other starts
same = sum(conditional(F, 4, z, v, (False, True)) == conditional(G, 4, z, v, (False, True))
           for z, v in starts)
print(f"four-move laws given any marks agree for {same} of 4 starting classes")
fF, fG = (conditional(w, 5, 0, -1j, (False,)) for w in (F, G))
word = lambda law, u: sum(p for k, p in law.items() if "".join(x[1] for x in k) == u)
print(f"RRRRL at unmarked home: F {word(fF, 'RRRRL')}, G {word(fG, 'RRRRL')}")
