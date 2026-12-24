# DECISION_CARD — release_kling_macaulay_n3
- Source: Kling–Lundqvist–Mohammadi–Orth, arXiv:2612.36742v1 (paper/short_main.tex), Section 2 & Section 5.
- Leading monomial convention: degrevlex with x_1 > x_2 > x_3; equal degree compares from the LAST variable, smaller exponent in x_3 is larger (paper ex:not: x_2^2 x_3^2 > x_1 x_3^3).
- alpha_D: degree-D monomials of the unique almost reverse lex ideal J_d with Hilbert series prod_i (1 - t^{d_i}) / (1 - t)^3.
- beta_D: columns m * f_i with deg m = D - d_i and m not in (x_1^{d_1}, ..., x_{i-1}^{d_{i-1}}), using 1-based variable indices i = 1..3.
- [alpha_D | beta_D]: square submatrix of the degree-D Macaulay matrix with rows alpha_D and columns beta_D; rows/columns ordered by descending degrevlex (determinant non-vanishing independent of order).
- phi_M(f)(x) = f(M x), so phi_A(phi_B(f)) = phi_{B A}(f) and phi_U(phi_D(phi_L(f))) = phi_{L D U}(f).
- Standing hypothesis: char(k) = 0 and 2 <= d_1 <= d_2 <= d_3 (edge d_1 = 1 is outside the paper's standing assumption).
- Scope: PARTIAL_CLOSURE for n = 3; n >= 4 and conj:Non-vanishing_tails remain open.
- No spec ambiguity required an appeal; all citations match the primary source and Referee Gate 5 polish notes.
