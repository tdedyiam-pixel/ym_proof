# Tasks B and C : volume-uniform gap for Tphys

## Rules
- No sorry / admit / axiom / native_decide. Do not edit existing .lean files.
- Never weaken a target statement. If one looks false or unprovable, stop and
  report the exact step (counterexample or missing lemma).
- grep .lake/packages/mathlib before using a lemma name.
- whnf timeouts happen when kSlice/gact unfold: typed haves, local irreducible.
- Each part must compile on its own. End files with #print axioms.
- Work in order. THIS TURN: Task B only, then stop so it can be built.

## Status
YM_Trace.lean BUILDS completely, including section Thm5b and Z4_eq_trace
(axioms: propext, Classical.choice, Quot.sound). Re-read it from disk.

---
## Task B : new file YmProof/YM_Dobrushin.lean (import YmProof.YM_Trace)

### Part 1: generic finite spin system (no SU2)
iota : Fintype, DecidableEq.  X : measurable space.  rho : probability measure.
H : (iota -> X) -> R, measurable, bounded.  pi := Measure.pi (fun _ => rho).
  mu f   := (int f e^H dpi) / (int e^H dpi)
  T i f U := (int f(U[i:=u]) e^{H(U[i:=u])} drho u) / (int e^{H(U[i:=u])} drho u)
- L1  mu (T i f) = mu f.   ((U,u) |-> (U[i:=u], U i) preserves pi x rho.)
- L2  T i f is bounded, measurable, independent of U i.

Oscillation as a predicate (avoid sSup):
  Osc f delta := forall j U V, (forall k, k != j -> U k = V k) ->
                 |f U - f V| <= delta j,       delta >= 0.
Influence, C : iota -> iota -> R, C >= 0.  Let nu_i^U be the one-site
probability used in T i.
  Infl C := forall i j, j != i, forall U V differing only at j, forall bounded
    measurable h : X -> R with |h a - h b| <= D :
    |nu_i^U h - nu_i^V h| <= C i j * D.

- L3  Osc f delta -> Osc (T i f) delta'  where delta' i = 0 and
      delta' j = delta j + C i j * delta i  (j != i).
- L4  w > 0, theta < 1, forall i, sum_{j != i} C i j * w j <= theta * w i.
      Phi delta := sum_j w j * delta j.  Then
      Phi delta' <= Phi delta - (1 - theta) * w i * delta i.
      (Phi delta' = Phi delta - w i delta i + (sum_{j!=i} w j C i j) delta i.)
- L5  Sweep = a list enumerating iota; repeat n sweeps, giving f_k, delta_k.
      Telescoping L4: sum_k (1-theta) w(i_k) delta_k(i_k) <= Phi delta_0.
      So delta after n sweeps -> 0 at every site (after its last update in a
      sweep, delta j only receives C i j * delta i from later updates, all of
      which tend to 0). With L1: sup_U |f_n U - mu f| -> 0.
- L6  g measurable, M <= g <= 2M, M > 0, g independent of coordinates not in B.
      mu_g := same system with H + log g.  For i not in B, T^g i = T i.
      For Osc h delta:  |mu_g h - mu_g (T i h)| <= (if i in B then delta i else 0)
      (use mu_g (T^g i h) = mu_g h).

### Theorem D
A B : Finset iota, d : iota -> Nat, R : Nat with d = 0 on A, R <= d on B,
(C i j != 0 -> d j <= d i + 1), and forall i, sum_{j != i} C i j <= 5/8.
f bounded measurable with Osc f delta, delta = 0 off A.
g bounded measurable depending only on B, |g U - g V| <= M for all U V.
THEN |mu(f*g) - mu f * mu g| <= 32 * M * (sum_j delta j) * (2/3)^R.

Proof. w j := (3/2)^(d j), theta = (3/2)(5/8) = 15/16, 1/(1-theta) = 16.
gt := g - inf g + M, in [M, 2M]  (M = 0 trivial).
mu(f gt) - mu f mu gt = mu gt * (mu_gt f - mu f), and mu gt <= 2M.
Telescope L6 along the sweeps, use L5:
 |mu_gt f - mu f| <= sum_{k : i_k in B} delta_k(i_k)
                  <= (2/3)^R sum_k w(i_k) delta_k(i_k)
                  <= (2/3)^R * 16 * Phi delta_0,
and Phi delta_0 = sum delta because w = 1 on A.

### Part 2: Wilson measure
iota = TLink L N, X = SU2, rho = haarSU2, H U = -(action4 beta U).
Must hold for ALL L, N >= 1, degenerate sizes included.
n i j := number of plaquettes (x, mu<nu) containing both links i and j.
- I1  a link lies in at most 6 plaquettes, each with at most 3 other links:
      sum_{j != i} n i j <= 18, and n i j <= 6.
- I2  C i j := (5/4) * beta * n i j satisfies Infl for 0 <= beta <= 1/36.
      Changing link j changes H(U[i:=.]) by k(u) (plus a constant) with
      |k u| <= a := 2 beta (n i j) <= 1/3.  p := e^k / nu e^k, c := midpoint
      of h. nu' h - nu h = nu[(h-c)(p-1)], |h-c| <= D/2,
      nu|p-1| <= sqrt(Var p) <= sinh a  (p has mean 1, max p / min p <= e^{2a}),
      and sinh a <= (5/4) a.  Any other correct proof of the same bound is fine.
- I3  hence sum_{j != i} C i j <= (5/4)(18)(1/36) = 5/8.

MAIN B1: Theorem D for the Wilson measure for all L, N and 0 <= beta <= 1/36,
with "C i j != 0" replaced by "i and j share a plaquette".

MAIN B2 (time decay): F G : SliceConfig L -> R bounded measurable
(no gauge invariance needed), |F| <= a, |G| <= b, t0 t1 : Fin N,
R := min (t1 - t0).val (t0 - t1).val.
 |<F(uSlice U t0) G(uSlice U t1)> - <F(uSlice U t0)> <G(uSlice U t1)>|
   <= 32 * (2 b) * (card (SliceIdx L) * 2 a) * (2/3)^R
(d link := cyclic time distance of the link's time slice from t0).
Rate 2/3 and threshold 1/36 must not depend on L or N. The prefactor may.

---
## Task C : new file YmProof/YM_UniformGap.lean  (LATER, after B builds)

FINAL TARGET
  theorem gap_uniform (L : Nat) [NeZero L] (beta : Real) (h0 : 0 <= beta)
      (h1 : beta <= 1/36) : HasGap (Tphys L beta) (Real.log (3/2))

k := kP L beta (continuous on a compact space, 0 < kmin <= k <= kmax),
T := Tphys L beta (Tphys_isKernelOp, Tphys_posSymm), lam := norm T,
Kk beta m = (m+1)-step kernel.

Suggested order: C1, C5, C3, C2, C6 (separate files are fine).

C1  ANY bounded measurable F G, 1 <= t < N:
    int F(uSlice U 0) G(uSlice U t) e^{-action4} dHaar
     = e^{-3 beta N L^3} iint F x Kk(t-1) x y G y Kk(N-t-1) y x dx dy.
    Factor s of boltz4_factor involves only g_s and F, G only spatial links,
    so integrate each g_s separately to get kP (as in Z4_eq_cyclic), then
    split the cycle at 0 and t (Kk_add).
    Also <F(0)> = int F x Kk(N-1) x x / int Kk(N-1) x x, and <G(t)> = <G(0)>.

C2  (L fixed)
 a) T is compact: trace_sum at m = 0 gives sum_i norm(T b_i)^2 summable
    (Hilbert-Schmidt), so T is a norm limit of finite-rank maps.
 b) unit f_n with <T f_n, f_n> -> lam gives norm(T f_n - lam f_n) -> 0;
    compactness gives an eigenvector. lam > 0.
 c) <T|v|,|v|> >= <T v, v>, so |v| is an eigenvector too. Set
    psi x := lam^-1 int k x y |v y| dy: unit norm, continuous,
    0 < cmin <= psi <= cmax.
 d) simple: v orth psi, T v = lam v gives |v| and v+ = (v+|v|)/2 eigenvectors,
    so v+ is 0 or strictly positive; contradiction unless v = 0.
 e) lam1 := sup <T f, f> over unit f orth psi is < lam (else repeat b on the
    orthogonal complement). lam1 may depend on L.

C3  For m >= 1: Kk m x y = <k(x,.), T^(m-1) k(.,y)>, and <k(x,.), psi> = lam psi x:
    |Kk m x y / lam^(m+1) - psi x psi y| <= Const (lam1/lam)^(m-1), uniformly.
    Hence as N -> infinity, t fixed:
    <F(0)>_N -> int F psi^2,   <F(0)F(t)>_N -> <F psi, (T/lam)^t (F psi)>.

C4  For N >= 2t, B2 has R = t:
    |<F(0)F(t)>_N - <F(0)>_N <F(t)>_N| <= K (2/3)^t, K independent of N
    (K may depend on L and F). Let N -> infinity. With A := T/lam and
    g := F psi - <psi, F psi> psi:   <g, A^t g> <= K (2/3)^t for all t >= 1.

C5  A positive self-adjoint, g != 0 (induction with Cauchy-Schwarz):
    (<g,Ag>/norm g^2)^(2^n) <= <g, A^(2^n) g>/norm g^2.
    With C4, take 2^n-th roots, n -> infinity: <g,Ag> <= (2/3) norm g^2.

C6  Bounded measurable h orth psi equals the g of C4 for F := h/psi
    (bounded since psi >= cmin). Bounded functions are dense in L^2 and
    projecting off psi keeps them bounded. By continuity,
    forall f orth psi, <T f, f> <= (2/3) lam norm f^2,
    which is HasGap with phi := psi, m := log(3/2).
