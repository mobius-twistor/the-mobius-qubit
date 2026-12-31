
import numpy as np
from numpy.polynomial import polynomial as P

# 1. F-states: z = (rx + i ry)/(1+rz) for r = (s1,s2,s3)/sqrt3
roots = []
for s1 in (1,-1):
    for s2 in (1,-1):
        for s3 in (1,-1):
            rx, ry, rz = s1/np.sqrt(3), s2/np.sqrt(3), s3/np.sqrt(3)
            roots.append((rx + 1j*ry)/(1+rz))
roots = np.array(roots)
poly = np.poly1d([1])
for r in roots: poly = poly * np.poly1d([1, -r])
print("F roots:", np.round(roots, 6))
print("monic polynomial of F roots:", np.round(poly.coeffs, 6))

# 2. H-type (edge midpoints): midpoints of edges between adjacent octahedron vertices
verts = [np.array(v, float) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
edges = []
for i in range(6):
    for j in range(i+1,6):
        if np.dot(verts[i], verts[j]) == 0:
            m = verts[i] + verts[j]; m = m/np.linalg.norm(m)
            edges.append((m[0] + 1j*m[1])/(1+m[2]))
edges = np.array(edges)
pe = np.poly1d([1])
for r in edges: pe = pe * np.poly1d([1, -r])
print("num H edges:", len(edges), "edge z:", np.round(edges, 5))
print("edge polynomial:", np.round(pe.coeffs, 5))

# 3. Klein identity: (z^12 - 33 z^8 - 33 z^4 + 1)^2 + 108 z^4 (z^4-1)^4 == (z^8 + 14 z^4 + 1)^3 ?
import itertools
def mul(a,b): return np.polymul(a,b)
z4m1 = [1,0,0,0,-1]  # z^4 - 1 high degree first
# use numpy poly1d
z = np.poly1d([1,0])
V = z*(z**4 - 1)          # vertices finite: z^5 - z
F = z**8 + 14*z**4 + 1
E = z**12 - 33*z**8 - 33*z**4 + 1
lhs = E**2 + 108*(z**4)*(z**4-1)**4
print("Klein identity holds:", (lhs - F**3).coeffs.tolist() == [0] or np.allclose((lhs-F**3).coeffs, 0), " diff:", (lhs-F**3).coeffs)

def E7(zz):
    return 108*zz**4*(zz**4-1)**4/(zz**8+14*zz**4+1)**3
zh = np.tan(np.pi/8)
print("E7 at H state z=tan(pi/8):", E7(zh))
print("E7 at z=1 (vertex):", E7(1+0j), " E7 at 0.3+0.2j:", E7(0.3+0.2j))
# invariance under generators
zz = 0.37 + 0.21j
for name, w in [("X: 1/z", 1/zz), ("S: iz", 1j*zz), ("H: (1-z)/(1+z)", (1-zz)/(1+zz)), ("z->-z", -zz)]:
    print("  ", name, E7(w), "same:", np.isclose(E7(w), E7(zz)))

# 4. 15-to-1 formula
def p15(p):
    q = 1-2*p
    return (1 - 15*q**7 + 15*q**8 - q**15)/(2*(1 + 15*q**8))
for p in (0.1, 0.01, 0.001, 0.05, 0.2):
    print(f"p={p}: exact p_out={p15(p):.6g}, 35p^3={35*p**3:.6g}, ratio exact/p = {p15(p)/p:.4f}")
# leading order via series
ps = np.array([1e-3, 5e-4, 2.5e-4])
print("p_out/p^3 at small p:", [p15(p)/p**3 for p in ps])
# threshold: p_out < p
from scipy.optimize import brentq
try:
    th = brentq(lambda p: p15(p)-p, 0.01, 0.49)
    print("15-to-1 threshold p_out=p at", th)
except Exception as e:
    print("scipy missing", e)
# acceptance probability leading order: not given exactly; skip

# 5. 5-to-1 T protocol
def p5(p):
    t = p/(1-p)
    return (t**5 + 5*t**2)/(1 + 5*t**2 + 5*t**3 + t**5)
thr = 0.5*(1-np.sqrt(3/7))
print("5-to-1 threshold formula:", thr, " fixed point of p5:", end=" ")
try:
    print(brentq(lambda p: p5(p)-p, 0.01, 0.49))
except Exception as e:
    print(e)
for p in (0.1, 0.01, 0.001):
    print(f"  p={p}: p5_out={p5(p):.6g}, 5p^2={5*p**2:.6g}, ratio={p5(p)/(5*p**2):.4f}")

# 6. depolarizing equivalence check on random density matrix
rng = np.random.default_rng(1)
I = np.eye(2)
X = np.array([[0,1],[1,0]], complex)
Y = np.array([[0,-1j],[1j,0]])
Z = np.array([[1,0],[0,-1]], complex)
A = rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2))
rho = A @ A.conj().T; rho /= np.trace(rho)
p = 0.2
e1 = (1-p)*rho + p/3*(X@rho@X + Y@rho@Y + Z@rho@Z)
e2 = (1-4*p/3)*rho + 4*p/3*I/2
print("depolarizing forms equal:", np.allclose(e1, e2))

# 7. purity
r = np.array([0.3,-0.2,0.5])
rho = (I + r[0]*X + r[1]*Y + r[2]*Z)/2
print("purity:", np.trace(rho@rho).real, 0.5*(1+r@r))

# 8. H state density
H = (X+Z)/np.sqrt(2)
ket = np.array([np.cos(np.pi/8), np.sin(np.pi/8)])
print("H eigenstate:", np.allclose(H@ket, ket), " rho_H formula:", np.allclose(np.outer(ket, ket), (I + H)/2))

# 9. echo
def Pg(phi): return np.diag([1, np.exp(1j*phi)]).astype(complex)
eps = 0.37
print("echo:", np.allclose(X@Pg(eps)@X, np.exp(1j*eps)*Pg(-eps)), np.allclose(Pg(eps)@X@Pg(eps)@X, np.exp(1j*eps)*I))
plus = np.array([1,1])/np.sqrt(2)
inf = 1 - abs(plus.conj()@Pg(eps)@plus)**2
print("infidelity:", inf, np.sin(eps/2)**2)

# 10. phase gate conjugation
phi = 0.7
Pp = Pg(phi)
print("PXPdg:", np.allclose(Pp@X@Pp.conj().T, np.cos(phi)*X + np.sin(phi)*Y))

# 11. T state convention: T|+> Bloch
t = np.array([1, np.exp(1j*np.pi/4)])/np.sqrt(2)
bl = [ (t.conj()@M@t).real for M in (X,Y,Z)]
print("T|+> Bloch:", bl)
