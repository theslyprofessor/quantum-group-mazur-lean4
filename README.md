# palomar-sarang-gv-v1

Palomar-ready Lean 4.36.0 + Mathlib formalization of exact Mazur-Suzuki sharpenings of S. Gopalakrishnan & R. Vasseur, *Long-lived local coherences at high temperature from frozen domain walls* (`arXiv:2610.20724`).

Author: Nakul Tiruviluamala (ORCID `0009-0006-0839-4667`, Zenodo DOI `10.5281/zenodo.25461844`).

`Solution.lean` proves without importing `Challenge.lean`, with zero `sorry`, zero `admit`, zero `native_decide`, and only standard axioms `[propext, Classical.choice, Quot.sound]`:

- `GopalakrishnanVasseur.theorem1_O_a0_lower_bound`: For all `r ≥ 2` and `q ≥ 1`, `O_a0 r q ≥ (q + 1) / Real.sqrt (q ^ 2 + 1)`.
- `GopalakrishnanVasseur.theorem1_finite_q_sharpening`: For all `L ≥ 2`, `1 ≤ x ≤ L`, `q ≥ 1`, `Phi L x q ≥ pLx L x * gamma (x - 1) q * gamma (L - x) q > pLx L x`, strictly sharpening SM Eq. (15).
- `GopalakrishnanVasseur.theorem1_odd_odd_exact_boost`: For odd `x - 1` and odd `L - x`, exact rational Mazur boost `((q + 1) ^ 2 / (q ^ 2 + 1)) ^ 2` over Main Text Eq. (4).
- `GopalakrishnanVasseur.theorem1_benchmark_factors`: Exact benchmark Mazur boost values (`324 / 169` at `q = 5`, `4` at `q = 1`, `81 / 25` at `q = 2`, `64 / 25` at `q = 3`, `14641 / 10201` at `q = 10`).
- `GopalakrishnanVasseur.theorem2_finite_size_strict_dominance`: For all `L ≥ 2` and `1 ≤ x ≤ L`, `B_GV L x < B_sec L x` strictly in the crystal limit `q = ∞`.
- `GopalakrishnanVasseur.theorem2_crystal_constant_sharpening`: `C_sec > 3.27 * (4 / Real.pi ^ 2)` and exact ratio `C_sec / (4 / Real.pi ^ 2) > 3.27003`, where `C_sec = (Real.sqrt 3 + (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.pi`.
- `GopalakrishnanVasseur.theorem2_B_sec_eq_orthogonal_mazur_bound`: For all `L ≥ 1` and `1 ≤ x ≤ L`, identifies `B_sec L x` with the exact orthogonal-charge Mazur-Suzuki bound over `{R_{d,u} = ẽ P_{d,u}}` (mutual Hilbert-Schmidt orthogonality, exact sector norms `2^{-L} m_{(d+u)/2}^{(L)}`, exact overlaps with `σ_x⁺`, exact Mazur sum identity, and Mazur-Suzuki lower bound `B_sec L x ≤ hsInner Abar Abar`).
- `GopalakrishnanVasseur.theorem2_crystal_asymptotic_scaling`: Proves the large-`L` center scaling `Filter.Tendsto (fun L : ℕ => ((L : ℝ) ^ 2) * B_sec L (L / 2)) Filter.atTop (nhds C_sec)`.
