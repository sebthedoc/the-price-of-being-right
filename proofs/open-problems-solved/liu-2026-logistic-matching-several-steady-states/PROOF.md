# Logistic match shocks do not make the steady state unique

Question. D. Liu, "When is the steady state of a search-and-matching market unique?", version 2.0.0, December 2026, Section 7: "Two questions remain open: the exact value of the critical ratio [...] and whether the logistic model always has a unique steady state." Also there: "Outside the region covered by Corollaries 1 to 3 we do not know whether logistic shocks permit several steady states."

Model (equations (V) and (F) of that paper, finitely many types, quadratic meetings, bargaining share 1/2, two identical sides). A type x has mass m_x, unmatched mass u_x and value w_x >= 0. With T = w_x + w_y, A_xy(T) = 1/(1 + exp((T - f_xy)/s)) and S_xy(T) = int_T^infinity A_xy = s ln(1 + exp((f_xy - T)/s)),

(V) (r + delta) w_x = (rho/2) sum_y S_xy(w_x + w_y) u_y,
(F) delta (m_x - u_x) = rho u_x sum_y A_xy(w_x + w_y) u_y.

Theorem. For all rho, delta > 0 and r >= 0 there are an economy with two types and a scale s_0 > 0 such that for every 0 < s < s_0 the logistic model has at least three steady states.

Economy. m_1 = m_2 = 1/2, f_11 = f_22 = 1, f_12 = f_21 = c. Put R = rho/delta, theta = rho/(2(r+delta)).

Reduction. Look for w_1 = w_2 = w, u_1 = u_2 = u. Let a(w) = A_1(2w) + A_c(2w) > 0, where the index is the output. (F) becomes R a u^2 + u = 1/2, with one positive root u(w) = 1/(1 + sqrt(1 + 2 R a(w))). (V) becomes F_s(w) = 0,

F_s(w) = w - theta u(w) [ S_1(2w) + S_c(2w) ].

F_s is continuous, and every zero w >= 0 gives a steady state.

Limit s -> 0. For 2w not in {1, c}, A_f(2w) -> 1{2w < f} and S_f(2w) -> max(f - 2w, 0). Let u_S, u_M be the values of u at a = 1, 2; so u_S > u_M > 0. For 0 < c < 1 the limit F_0 is

- on [0, c/2): F_0(w) = w - theta u_M (1 + c - 4w), increasing, zero at w_M = theta u_M (1+c)/(1 + 4 theta u_M);
- on (c/2, 1/2): F_0(w) = w - theta u_S (1 - 2w), increasing, zero at w_S = theta u_S/(1 + 2 theta u_S) < 1/2.

w_M < c/2 iff c > c_M := 2 theta u_M/(1 + 2 theta u_M), and w_S > c/2 iff c < c_S := 2 theta u_S/(1 + 2 theta u_S). Since u_M < u_S, c_M < c_S < 1. Take any c in (c_M, c_S). Then 0 < w_M < c/2 < w_S < 1/2 and F_0 is negative on [0, w_M), positive on (w_M, c/2), negative on (c/2, w_S), positive on (w_S, 1/2).

Conclusion. Pick one point in each of the four intervals. For s small F_s has the sign of F_0 at these four points. By the intermediate value theorem F_s has at least three zeros. QED

Remarks.
1. Only two properties of the shock are used: A_f(T) -> 1{T < f} and S_f(T) -> max(f - T, 0) pointwise as the scale goes to 0. So the same holds for every shock with finite mean, scaled down, whose distribution function is continuous.
2. An example with rational limit values: delta = 1, r = 0, rho = 12, so theta = 6, u_S = 1/6, u_M = 1/8, c_M = 3/5, c_S = 2/3. With c = 19/30: w_M = 49/160, c/2 = 19/60, w_S = 1/3.
3. How close this is to Liu's own text. The economy is the case of two types in the sketch of Liu's Proposition 2 (like pairs produce more than unlike pairs, all types have the same value), where a shock with a kinked hazard rate is used. The equation there, rho l/(2(r+delta)) = w/S_Sigma + 2(1+r/delta) w^2 A_Sigma/S_Sigma^2, holds for any shock, and with a small logistic shock it has the three roots found here. The new step is only that the logistic shock itself produces them.
4. No conflict with Liu's Corollary 1, which gives uniqueness when max f/s is at most about 3.47 (r = 0). The two-type example with equal masses has three steady states only from max f/s of about 74 (r = 0; about 65 at r = δ; floating point search with threshold_two_types.py, not a proof), and the instance checked in Lean uses max f/s = 400. Between 3.47 and these values the question is open. Nothing here suggests several steady states at the shock sizes used in calibrated models.
5. The two types are alike except for whom they match well with.
