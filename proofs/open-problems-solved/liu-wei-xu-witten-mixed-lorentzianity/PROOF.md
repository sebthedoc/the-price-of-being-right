# Counterexample to Conjecture 1.1 of Liu, Wei, and Xu (arXiv:2612.38730v1)

Target: `liu-wei-xu-witten-mixed-lorentzianity` (from `swarm6/scout-helium/TARGETS8.md`).
Paper: Kefeng Liu, Kaige Wei, and Hao Xu, "Two conjectures on Lorentzian polynomial and balancing inequality for Witten r-spin numbers", arXiv:2612.38730v1 [math.AG], cross-listed math.CO, submitted 23 Dec 2026 (46 pp.).

## Result

Conjecture 1.1 (Mixed Lorentzianity, p. 3) is false.

An explicit counterexample occurs at the smallest spin order left open by Theorem 6.1(3) (which proves Conjecture 1.1 for 2 <= r <= 5 in genera 0 and 1), in genus 0, degree d = 2, with no Hodge classes (l = 0):

- Parameters: r = 6, g = 0, n = 7, a = (2, 2, 2, 2, 2, 2, 4), c = 2, d = 2, l = 0, kappa_0 = 2g - 2 + n = 5.
- For every integer s >= 595, the homogeneous quadratic polynomial F_{0, a; s, 0}^{(6)}(x_1, ..., x_7, y_1, ..., y_s) defined in (1.1) is nonzero and not Lorentzian: its Hessian has at least two positive eigenvalues.
- For 0 <= s <= 594, the 3 x 3 reduced Gram matrix below has det(G_s) >= 0 (with det(G_594) = 0).

A second counterexample occurs at r = 6, g = 0, n = 8:

- Parameters: r = 6, g = 0, n = 8, a = (1, 3, 3, 3, 3, 3, 3, 3), c = 3, d = 2, l = 0, kappa_0 = 2g - 2 + n = 6.
- The analogous 3 x 3 reduced Gram matrix has critical value s_crit = 102009 / 143 (about 713.349650), with det(G_713) = 30625 / 449087328 > 0 and det(G_714) = -5425 / 42830208 < 0, and leading 2 x 2 minor -1190105 / 46656 < 0, so F_{0, a; s, 0}^{(6)} fails Lorentzianity for every s >= 714.

Both counterexamples are completely missed by the finite checks reported in Section 11 of the paper (which cover mixed integrals only for n <= 5, and pure descendants only for s = l = 0 and n <= 6). Note that the pure descendant polynomial (s = l = 0) itself passed all our checks in genus 0 (see Scope of Scan below).

## Exact Verification of the Main Counterexample

For r = 6, g = 0, n = 7, and a = (2, 2, 2, 2, 2, 2, 4), we have

  c = (-(r - 2) + sum a_i) / r = (-4 + 16) / 6 = 2,
  d = 3g - 3 + n - c = -3 + 7 - 2 = 2.

Here F_{0, a; s, 0}^{(6)}(x_1, ..., x_7, y_1, ..., y_s) is homogeneous of degree 2. Its Hessian H_s is the (7 + s) x (7 + s) symmetric matrix whose entries are the exact intersection numbers I(e_i + e_j) on M_{0,7} against W = W^6_{0,7}(a):

  int W psi_2^2       = 1/3,
  int W psi_2 psi_2'  = 5/6,
  int W psi_2 psi_4   = 1/2,
  int W psi_4^2       = 7/36,
  int W psi_2 kappa_1 = 20/9,
  int W psi_4 kappa_1 = 25/18,
  int W kappa_1^2     = 235/36,
  int W kappa_2       = 25/36.

Here psi_2 denotes a cotangent class at one of the six markings with label 2, psi_2' at a distinct marking with label 2, and psi_4 at the marking with label 4.

Every one of these eight numbers was verified independently by:
1. Genus-0 primary formula of Pandharipande, Pixton, and Zvonkine (Theorem 2):
   C(a) = ((n - 3)! / r^{n-3}) dim((otimes_i Sym^{r-2-a_i} C^2)^{SL_2}),
   evaluated via the SL_2 character weight count (and cross-checked against WDVV).
2. Genus-0 topological recursion relation (TRR): all choices of the three distinguished markings (i_1, i_2, i_3) agree identically for each of the eight integrals.
3. Genus-0 boundary expansion of kappa_1 (equation (6.2) of the paper),
   kappa_1 = sum_{S|Sc} ((|S|-1)(|Sc|-1)/(n-1)) delta_S,
   which independently reproduces int W psi_2 kappa_1 = 20/9, int W psi_4 kappa_1 = 25/18, and int W kappa_1^2 = 235/36.

In (1.1), each unused kappa-variable contributes a factor of kappa_0 = 2g - 2 + n. For g = 0, n = 7, we have kappa_0 = 5. Dividing the Hessian H_s by the positive scalar kappa_0^{s-2} gives entries:
- psi_i psi_j: kappa_0^2 int W psi_i psi_j,
- psi_i y_u:   kappa_0   int W psi_i kappa_1,
- y_u y_v (u != v): int W kappa_1^2 = 235/36,
- y_u y_u:     kappa_0   int W kappa_2 = 5 * (25/36) = 125/36.

Now consider the three-variable quadratic obtained by the nonnegative linear specialization x_1 = ... = x_6 = u / kappa_0, x_7 = v / kappa_0, y_1 = ... = y_s = w / s (and dividing by kappa_0^{s-2}):

  P_s(u, v, w) = kappa_0^{2-s} F_{0, a; s, 0}^{(6)}(u/kappa_0, ..., u/kappa_0, v/kappa_0; w/s, ..., w/s) = (1/2) (u, v, w) G_s (u, v, w)^T.

Equivalently, G_s is the Gram matrix of the bilinear form defined by kappa_0^{2-s} H_s on the three vectors
  v_1 = (1/kappa_0) (1, 1, 1, 1, 1, 1, 0; 0, ..., 0),
  v_2 = (1/kappa_0) (0, 0, 0, 0, 0, 0, 1; 0, ..., 0),
  v_3 = (0, 0, 0, 0, 0, 0, 0; 1/s, ..., 1/s)
in Q^{7+s}. Computing the inner products gives

  G_s = [  27      3         40/3                ]
        [   3     7/36       25/18               ]
        [ 40/3   25/18   235/36 - 55 / (18 s)    ].

In exact rational arithmetic,

  det(G_s) = 25 (594 - s) / (1296 s).

For every s >= 595, we have det(G_s) < 0 (with det(G_594) = 0 and det(G_595) = -5 / 154224), while G_s[0][0] = 27 > 0 and the leading 2 x 2 principal minor is 27 * (7/36) - 9 = -15/4 < 0. A symmetric 3 x 3 matrix with a positive (0,0) entry, negative leading 2 x 2 minor, and negative determinant has signature (2, 1), i.e., two positive eigenvalues and one negative eigenvalue.

By Cauchy interlacing (or Sylvester's law of inertia), the full (7 + s) x (7 + s) Hessian H_s also has at least two positive eigenvalues for every s >= 595. Explicitly, at s = 595, the vectors
  e_0 = (1, 0, 0)
  w   = (13487/21417, 1, -10710/7139)
(in the basis v_1, v_2, v_3) satisfy
  e_0^T G_595 e_0 = 27 > 0,
  e_0^T G_595 w   = 0,
  w^T   G_595 w   = 5 / 257004 > 0.

Hence F_{0, a; s, 0}^{(6)} is neither Lorentzian nor identically zero for any s >= 595, disproving Conjecture 1.1.

## Scope of Scan

Using exact `fractions.Fraction` arithmetic, we also checked:

- Pure genus-0 descendants (s = l = 0, at least 4 interior labels, all admissible lists up to a cap of 300 in the largest case):
  - r = 6..12, n = 7, c = 2, d = 2 (885 lists, 885 Hessians; 0 failures; r = 12 capped at first 300).
  - r = 6..10, n = 8, c = 3, d = 2 (541 lists, 541 Hessians; 0 failures).
  - r = 6..8, n = 8, c = 2, d = 3 (85 lists, 303 Hessians; 0 failures).
  - r = 6, 7, n = 9, c = 4, d = 2 (38 lists, 38 Hessians; 0 failures).
  - r = 6, n = 9, c = 3, d = 3 (15 lists, 49 Hessians; 0 failures).
  - r = 6, n = 10, c = 5, d = 2 (4 lists, 4 Hessians; 0 failures).
  - r = 6, n = 10, c = 4, d = 3 (17 lists, 54 Hessians; 0 failures).
  Total pure genus-0 scan: 1585 lists, 1874 Hessians, 0 counterexamples.

- Mixed genus-0 (psi, kappa) polynomials (arbitrary s, l = 0, at least 4 interior labels):
  - Sanity check on r = 2..5 (covered by Theorem 6.1(3)): all tested lists passed (0 failures).
  - r = 6, n = 7, c = 2, d = 2 (10 lists): 1 failure, a = (2, 2, 2, 2, 2, 2, 4), s >= 595.
  - r = 6, n = 8, c = 3, d = 2 (12 lists): 1 failure, a = (1, 3, 3, 3, 3, 3, 3, 3), s >= 714.
  - r = 7, n = 7, c = 2, d = 2 (23 lists): 0 failures.
  - r = 8, n = 7, c = 2, d = 2 (46 lists): 0 failures.
  - r = 7, n = 8, c = 3, d = 2 (31 lists): 0 failures.
  - r = 6, n = 8, c = 2, d = 3 (10 lists): 0 failures.
  - r = 6, n = 9, c = 4, d = 2 (9 lists): 0 failures.

## Minor Typo Noted in the Paper

On p. 43 of arXiv:2612.38730v1, the displayed formula writes
  r^{n-3} (n - 3)! C(a) = dim((otimes_i Sym^{b_i} C^2)^{SL_2}).
The factorial (n - 3)! belongs in the numerator of C(a), matching the subsequent display on p. 44:
  sum_a C(a) x^a = ((n - 3)! / r^{n-3}) (x_1 ... x_n)^{r-2} s_{(k,k)}(x^{-1}).

## Reproduction

Run the standalone exact verifier (Python 3 stdlib only, under 1 second):

  python3 swarm6/liu-wei-xu/verify_counterexample.py
