# Search markets with a common pool of buyers: every starting point leads to the steady state

## Model

Assets i = 1..K. x_i: mass of buyers of asset i; y_i: mass of sellers of i (low-type owners); m_i: supply of i; A = 1 - sum m_i > 0 is the mass of non-owners; z = A - sum x_j >= 0 is the pool of non-owners who do not want to buy.

    x_i' = a_i z - b_i x_i - R_i(x_i, y_i)
    y_i' = d_i m_i - g_i y_i - R_i(x_i, y_i),        g_i = c_i + d_i,

with a_i, b_i, c_i, d_i > 0 (rates of becoming a buyer, ceasing to be one, recovering, becoming a seller). R_i is the rate of trade: locally Lipschitz, nondecreasing in y and strictly increasing in x for y > 0, R_i(0,y) = R_i(x,0) = 0, and such that L_i(x,y) = integral_0^x ln(b_i s + R_i(s,y)) ds has a derivative in y that is jointly continuous in (x, y) for x >= 0, y > 0. Examples: lambda x y (the partially segmented market of Bélanger, Giroux and Moisan-Poisson, arXiv 1308.2957, and Bélanger and Ndouné, arXiv 1411.7991; K = 1 is Duffie, Gârleanu and Pedersen, with their 2 lambda as lambda) and lambda x y + rho min(x,y) (the same with their dealers). For the second, the derivative of R in y is lambda s + rho 1{s > y}; its quotient by b s + R(s,y) is bounded and jumps at one point only, so the integral is continuous.

## Theorem

There is exactly one steady state, and every solution starting in S = {x >= 0, sum x <= A, 0 <= y_i <= m_i} converges to it. Any K, all parameters.

## Proof

Existence and uniqueness. For z >= 0 put D_i = d_i m_i. The solution y(x) of g y + R(x,y) = D is nonincreasing in x, so F(x) = b x + R(x,y(x)) = b x + D - g y(x) is strictly increasing from 0. Hence x_i(z) with F_i = a_i z is strictly increasing and continuous with x_i(0) = 0, and z + sum x_i(z) = A has one root.

S is invariant, and solutions enter a compact part of its interior. At x_i = 0, x_i' = a_i z >= 0; at sum x = A, z' = sum (b x + R) > 0; at y_i = 0, y_i' = D_i > 0; at y_i = m_i, y_i' < 0. Since y' >= D - g y - R(A,y) and R(A,0) = 0, y_i is eventually bounded below; near z = 0, z' > 0, so z is bounded below; then x' >= a z_min - b x - R(x,m) bounds x below.

Lyapunov function. Let H_i(x,y) = dL_i/dy = integral_0^x (dR_i/dy)/(b_i s + R_i) ds, nondecreasing in x. Let x*_i(y) in [0,A] be the point where R_i(x,y) = D_i - g_i y, taken as 0 if D_i - g_i y <= 0 and as A if R_i(A,y) <= D_i - g_i y. It is unique because R_i is strictly increasing in x, hence continuous in y. Define

    V = z ln z - z + sum_i [ L_i(x_i,y_i) - x_i ln a_i - integral_1^{y_i} H_i(x*_i(r), r) dr ],   z = A - sum x.

Then dV/dx_i = ln((b_i x_i + R_i)/(a_i z)) and dV/dy_i = H_i(x_i,y_i) - H_i(x*_i(y_i),y_i). So

    V' = - sum (a_i z - b_i x_i - R_i) ln( a_i z / (b_i x_i + R_i) ) + sum y_i' [ H_i(x_i,y_i) - H_i(x*_i(y_i), y_i) ].

Each term of the first sum is >= 0 before the minus sign, zero only if x_i' = 0. In the second, if x_i > x*_i then y_i' = D - g y - R(x_i,y) <= 0 while the bracket is >= 0; if x_i < x*_i the signs are reversed. So V' <= 0.

LaSalle. A limit point of a solution lies on a whole orbit in the compact interior part on which V is constant, hence x_i' = 0 for all i. So x and z are constant, R_i(x_i, y_i(t)) = a_i z - b_i x_i is constant, and y_i' = D_i - g_i y_i - constant has a bounded solution on the whole line only if y_i is constant. The limit set is the steady state. QED

## The case R = lambda x y in closed form

    V = z ln z - z + sum [ x ln(x (b + lambda y)/a) - x - (D/b) ln y + (D/b + g/lambda) ln(b + lambda y) ]
    V' = - sum [ (x(b + lambda y) - a z) ln( x(b + lambda y)/(a z) ) + y'^2 / ( y (b + lambda y) ) ].

Local exponential stability also follows in a few lines: at the steady state an eigenvalue s with Re s >= 0 would need sum_i a_i / f_i(s) = -1 with f_i(s) = s + b_i + lambda y_i (s + g_i)/(s + lambda x_i + g_i), and Re f_i > 0.

## The lemma of arXiv 1806.01924 fails

Its Lemma C.1 (p. 22) says the Jacobian at the steady state is diagonally dominant: positive weights w exist with w_i |J_ii| > sum_{j != i} w_j |J_ij| (definition on p. 7). Take K = 3, a = 10, b = c = lambda = 1, x = 1/100, y = 1/10, z = 11/10000, m = 9689/30000 and d = 3030/6689 for each asset; this is a steady state (exact arithmetic in check.py). In the row of x_i, |J_ii| = lambda y + a + b = 11.1 and the entries for the other two x_j are a = 10. At the asset with the smallest weight w_i the inequality needs 11.1 w_i > 20 w_i. So no weights exist. (The text also asks, p. 8, for d > 0 with J d > 0 although all entries of J are zero or negative.) The stability statement itself is true, by the theorem above.
