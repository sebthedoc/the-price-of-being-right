# Proof of the counterexample: Jackknife interval of synthetic difference-in-differences with few treated units

This is a hand proof; it is not checked in Lean. Assumption, theorem, algorithm and equation numbers are those of arXiv:1812.09970v4.

Y_it iid N(0,1), L = 0, no effect. n = N_tr fixed; m = T_post, N = N_co, T = T_pre to infinity, T/N bounded above and below, N/(m^2 log^2 N) to infinity.
Assumptions: 1 (iid Gaussian rows, Sigma = I); 2 (nm to infinity, ratio bounded, third condition); 3 (L = 0); 4 (oracle weights uniform: norm N^-1/2, T^-1/2; all L terms zero). Penalty: zeta^2 = N^10 satisfies (nm)^1/2 log N = o(zeta^2). Theorem 1 only bounds zeta from below.

1. Unit weights. The objective at w-hat is at most its value at uniform u, so zeta^2 T |w-hat - u|^2 <= fit at u = O_p(T). Hence |w-hat - u| = O_p(N^-5).
2. Time weights. X = controls' earlier outcomes (N x T), a = controls' later means, C = centring, v = lambda-hat - u. Optimality and convexity give |CXv|^2 <= 2 |v|_1 max_t |X_t' C (a - Xu)|. Since a is independent of X, max_t |X_t' C a| = O_p(sqrt(N log N / m)); max_t |X_t' C X u| = O_p(sqrt(log N) + 1). So |CXv|^2 = O_p(sqrt(N log N)). Also v'X'CXv >= (N-1)|v|^2 - |v|_1^2 max |X'CX - (N-1) I| = (N-1)|v|^2 - O_p(sqrt(N log N)). Hence |v|^2 = O_p(sqrt(log N / N)) and m |lambda-hat|^2 -> 0. Holds for every minimiser.
3. Point estimate. D_j = a_j - lambda-hat' Y_j,pre. For treated i, lambda-hat is independent of its row, so sqrt(m) D_i = Z_i + o_p(1), Z_i = sqrt(m) a_i iid N(0,1). For the controls sqrt(m) w-hat' D = o_p(1): u'D = mean(a) - lambda-hat' Xbar, max|Xbar_t| = O_p(sqrt(log N / N)), and (w-hat - u)'D is O_p(N^-4.5). So sqrt(m) tau-hat = mean(Z) + o_p(1).
4. Jackknife. The weighted regression with product weights is the double difference of weighted means, weights renormalised after deletion. Deleting treated i: tau(-i) - tau = -(D_i - mean D_tr)/(n-1). Deleting control j: w_j (D_j - w'D)/(1 - w_j); m times the sum of squares over controls is O_p(m/N) -> 0. So m V = sum (Z_i - mean Z)^2 / (n-1)^2 + o_p(1).
5. Therefore tau-hat / sqrt(V) -> sqrt((n-1)/n) t_{n-1} in distribution. n = 2: t_1/sqrt 2, limit rejection P(|t_1| > 2.7718) = 1 - (2/pi) arctan 2.7718 = 0.2204, coverage 0.7796.
6. (5.3): lambda0-hat = mean(a) - lambda-hat' Xbar, sqrt(m) lambda0-hat -> 0. Effects are constant (zero). So the exact coverage claim fails too.

Limit sizes (numerical integration): n = 2, 3, 4, 5, 10: 0.2204, 0.1384, 0.1086, 0.0936, 0.0688.

The printed proof fails where it says the denominators 1 - w_i lie in [1 - max(|w_co|, 1/N_tr), 1] = [1 - o_p(1), 1], and where the factor (1 - 1/N_tr) is dropped with a law of large numbers over treated units.
