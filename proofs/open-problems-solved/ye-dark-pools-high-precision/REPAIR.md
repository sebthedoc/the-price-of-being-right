# Problem 194: an instance with continuously distributed demand

Paper proof, 28 December 2026. Source: Ye, arXiv:1612.08486v1. Written by one AI session and checked line by line by a second; not machine checked, not refereed.

## Statement

Take sigma_v = 1, mu = 1, G(d) = d/2 on [0,2], and Z+, Z- independent, uniform on [5 - delta, 5 + delta]. There are delta0 > 0 and s > 0 such that for all delta in [0, delta0] and sigma_e in (0, s):

1. exactly one pair 0 < s0 < s1 solves (19)-(20), and it is an equilibrium (Definition 2);
2. Rbar = 1 there;
3. AS = Rbar - R and P = gamma_d - gamma_d(wrong) both strictly increase with precision (strictly decrease in sigma_e) on (0, s).

delta0 and s are not explicit. delta = 0 is the published case. Its Steps 5.2-5.4 ([PROOF.md](PROOF.md)) are used.

## Notation

sigma = 1/sigma_e, t_i = s_i sigma, d_i = tanh(sigma t_i), b1 = (1+d1)/2, g = Phi(t1-sigma) - Phi(t0-sigma), w = Phi(t1+sigma) - Phi(t0+sigma), al = (d1-d0)/2, x = g/al, y = w/al, eta = 2 delta/(5-delta). Because t > 0 gives phi(t-sigma) > phi(t+sigma), x > y. With U, V iid uniform on [5-delta, 5+delta]: R = E min(1,(y+V)/(x+U)), Rbar = E min(1,(x+V)/(y+U)). Write R0 = (5+y)/(5+x). The min is Lipschitz in (U,V) with constant at most 1/(5-delta) in each, and x > y, so |R - R0| <= eta and 1 - eta <= Rbar <= 1. Take delta <= 0.01, so eta < 0.0041.

(19) is d0 = (Rbar-R)/(Rbar+R). (20) is b1(2-R-Rbar) = a + 1 - Rbar, that is b1(1-R) = a + (1-Rbar)(1-b1), with a = A = (ge-we)/(ge+we+10(1-d1/2)), ge = Phi(sigma-t1), we = Phi(-sigma-t1).

## Step 1: localisation of every solution, for sigma large independently of delta

(a) 1 - d1/2 >= 1/2 and ge - we <= 1 give 0 < a <= 1/6. Since b1 >= 1/2, 1 - R <= 2a + eta.

(b) Suppose s1 <= 1/2. Then a >= 1/12 for large sigma, so 1 - R >= b1(1-R) >= a >= 1/12. But 1 - R <= (1 - R0) + eta <= x/5 + eta. If d1 >= 1/2: d0 <= (1-R)/(R+Rbar) <= 0.21, so al >= 0.14, and g <= Phi(-sigma/2), so x tends to 0. If d1 < 1/2: by the mean value theorem al >= (3/8) sigma^2 (s1-s0) and g <= sigma phi(sigma/2)(s1-s0), so again x tends to 0. Both contradict 1 - R >= 1/12. Hence s1 > 1/2.

(c) Now 1 - b1 <= exp(-sigma^2) and we is negligible, so 1 - R = a + o(1) <= 1/6 + o(1). Then d0 <= (1-R)/(R+Rbar) <= 0.092 < 1/10.

(d) Suppose d0 < 1/30. Then Rbar - R = d0(R+Rbar) <= 1/15, so 1 - R <= 1/15 + eta, a <= 0.071 + o(1) and 1 - R0 <= 0.075 + o(1). Here al >= 0.44 and y = o(1), so (x-y)/(5+x) <= 0.075 + o(1) gives x <= 0.42 and g <= 0.21. From g = Phi(t1-sigma) - Phi(t0-sigma), Phi(t1-sigma) <= 0.22, so ge >= 0.78 and a >= 0.78/5.8 > 0.13. Contradiction. So d0 is in [1/30, 1/10].

(e) R >= 5/6 - o(1), so Rbar - R = d0(R+Rbar) >= 0.06, and 1 - R = a + o(1) <= 1/6 + o(1). Hence 0.055 < 1 - R0 < 0.172, so 0.29 < x < 1.05, g = x al lies in (0.12, 0.51), and u := t1 - sigma lies in [-2, 1]. So (d0, u) is in K = [1/30, 1/10] x [-2, 1].

## Step 2: the system on K

x - y >= 0.28 > 2 delta. Hence y + V <= x + U and x + V >= y + U surely, so

Rbar = 1,  R = (5+y) L(x),  L(x) = E 1/(x+U) = log((x+5+delta)/(x+5-delta))/(2 delta)  (1/(x+5) at delta = 0).

(19)-(20) become F1 := d0(1+R) - (1-R) = 0 and F2 := b1 2 d0/(1+d0) - a = 0 (the published F2). L is smooth in (x, delta).

## Step 3: existence and uniqueness

By the tail estimates of the published Step 5.2 and the chain rule, F(.,.,sigma,delta) converges in C^1(K), uniformly in delta, to F*_delta:
F1* = d0(1+5L(x)) - (1-5L(x)) with x = 2 Phi(u)/(1-d0), and F2* = the published F2*.
At delta = 0, F1* = 2 F1pub/((1-d0)(5+x)), where F1pub = d0(Phi(u)+5(1-d0)) - Phi(u). So the zero set is the published one: a single zero in K with nonzero Jacobian determinant. By compactness and the implicit function theorem, for delta small and sigma large there is exactly one zero in K, C^1 in sigma and continuous in delta. It has x >= 0.28, so Step 2 applies and it solves (19)-(20). It is an equilibrium: 0 < R < 1 = Rbar, 0 < a < 1, 0 < d0 < d1 < 1 and R + Rbar < 2 give the cutoff strategies of (21) and (26). With Step 1, the pair is unique.

## Step 4: signs

x = g/al and y = w/al, and by the published Step 5.2 their partial sigma-derivatives are k phi(sigma)(1+o(1))/al and -(1/k) phi(sigma)(1+o(1))/al, where k = sqrt((1+d0)/(1-d0)). Since R_x < 0 < R_y, partial_sigma F1 = (1+d0)(R_x k - R_y/k)(phi/al)(1+o(1)), negative and of exact order phi. partial_sigma F2 = o(phi). So d0' = c(delta) phi (1+o(1)) and u' = e(delta) phi (1+o(1)), uniformly in delta, with c, e continuous in delta. Now

AS = 1 - R = 2 d0/(1+d0),  AS' = 2 d0'/(1+d0)^2,
P' = (phi(u) e + k + 1/k) phi(sigma) + o(phi(sigma)).

At delta = 0 the two leading coefficients are the published -C_adv > 0 and -C_ngd > 0. By continuity they stay positive for small delta. QED

## Numerical check (computed, floating point)

sigma = 7: delta = 0: AS 0.119896, P 0.318854; delta = 0.1: 0.119866, 0.319045; delta = 0.3: 0.119629, 0.320573. Both rise over sigma = 4, 5, 6, 7 in all three.
