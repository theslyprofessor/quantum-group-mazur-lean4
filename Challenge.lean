module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact Mazur-Suzuki Sharpenings of Gopalakrishnan & Vasseur (`arXiv:2610.20724`)

This challenge declares the exact mathematical objects and compared theorems for two
complementary strict sharpenings of S. Gopalakrishnan & R. Vasseur,
*Long-lived local coherences at high temperature from frozen domain walls* (`arXiv:2610.20724`):

1. **Theorem 1 (Finite `q ≥ 1`, all `L ≥ 2`):**
   - `theorem1_O_a0_lower_bound`: Uniform lower bound `O_a0 r q ≥ (q + 1) / √(q² + 1)` for `r ≥ 2, q ≥ 1`.
   - `theorem1_finite_q_sharpening`: Strict finite-`q` all-`L` sharpening over SM Eq. (15)
     (`pLx L x < pLx L x * gamma (x - 1) q * gamma (L - x) q ≤ Phi L x q`).
   - `theorem1_odd_odd_exact_boost`: Exact rational Mazur boost `((q + 1)² / (q² + 1))²` over
     Main Text Eq. (4) whenever `x - 1` and `L - x` are both odd.
   - `theorem1_benchmark_factors`: Exact benchmark values (`324/169` at `q = 5`, `4` at `q = 1`,
     `81/25` at `q = 2`, `64/25` at `q = 3`, `14641/10201` at `q = 10`).

2. **Theorem 2 (Crystal limit `q = ∞`):**
   - `theorem2_finite_size_strict_dominance`: Strict finite-size dominance `B_GV L x < B_sec L x`
     for all `L ≥ 2` and `1 ≤ x ≤ L`.
   - `theorem2_crystal_constant_sharpening`: Exact asymptotic crystal-limit constant
     `C_sec = (√3 + (3 / √2) * log (√3 + √2)) / π` satisfies `C_sec > 3.27 * (4 / π²)` and
     exact ratio `C_sec / (4 / π²) > 3.27003`.
   - `theorem2_B_sec_eq_orthogonal_mazur_bound`: Exact identification of `B_sec L x` with the
     orthogonal-charge Mazur-Suzuki bound over `{R_{d,u} = ẽ P_{d,u}}` (mutual HS orthogonality,
     exact sector norms, exact overlaps with `σ_x⁺`, exact Mazur sum identity, and Mazur-Suzuki
     lower bound `B_sec L x ≤ ⟨Abar, Abar⟩_HS`).
   - `theorem2_crystal_asymptotic_scaling`: Exact large-`L` center scaling
     `L² B_sec(L, ⌊L/2⌋) → C_sec` as `L → ∞`.
-/

namespace GopalakrishnanVasseur

/-- The `q`-integer `[n]_x = 1 + x + ... + x^{n-1}`. -/
@[expose] public def qInt (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, x ^ i

/-- Normalized cosine parameter `u_k = √([k]_{q^{-2}} / [r]_{q^{-2}})` from SM Eq. (A17)-(A21). -/
@[expose] public noncomputable def uVal (r : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (qInt k (q⁻¹ ^ 2) / qInt r (q⁻¹ ^ 2))

/-- Normalized sine parameter `v_k = q^{-k} √([r-k]_{q^{-2}} / [r]_{q^{-2}})` from SM Eq. (A17)-(A21). -/
@[expose] public noncomputable def vVal (r : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q⁻¹ ^ k * Real.sqrt (qInt (r - k) (q⁻¹ ^ 2) / qInt r (q⁻¹ ^ 2))

/-- Overlap factor `O_{(r-1)/2, 0}(q) = ∑_{k=0}^{r-1} (u_{k+1} v_k - u_k v_{k+1})` from SM Eq. (A16)-(A21). -/
@[expose] public noncomputable def O_a0 (r : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, (uVal r q (k + 1) * vVal r q k - uVal r q k * vVal r q (k + 1))

/-- Ballot / spin-`(h/2)` multiplicity `m_{h/2}^{(n)} = C(n, (n-h)/2) - C(n, (n-h)/2 - 1)` from SM Eq. (A29). -/
@[expose] public def ballotMult (n h : ℕ) : ℕ :=
  if h ≤ n ∧ (n - h) % 2 = 0 then
    let k := (n - h) / 2
    if k = 0 then 1 else Nat.choose n k - Nat.choose n (k - 1)
  else 0

/-- Crystal static overlap `p_{L,x} = 2^{-L} C(x-1, ⌊(x-1)/2⌋) C(L-x, ⌊(L-x)/2⌋)` from SM Eq. (15). -/
@[expose] public noncomputable def pLx (L x : ℕ) : ℝ :=
  ((Nat.choose (x - 1) ((x - 1) / 2) * Nat.choose (L - x) ((L - x) / 2) : ℕ) : ℝ) / (2 : ℝ) ^ L

/-- Gopalakrishnan-Vasseur single-charge Mazur bound `B_GV(L, x)` from Main Text Eq. (4) / SM Eq. (17). -/
@[expose] public noncomputable def B_GV (L x : ℕ) : ℝ :=
  (pLx L x) ^ 2 / (1 - (Nat.choose L (L / 2) : ℝ) / (2 : ℝ) ^ L)

/-- Singlet fraction `r_n = m_0^{(n)} / C(n, ⌊n/2⌋)` (0 for odd `n`, `2/(n+2)` for even `n`). -/
@[expose] public noncomputable def rFrac (n : ℕ) : ℝ :=
  if n % 2 = 1 then 0 else 2 / ((n : ℝ) + 2)

/-- Per-side finite-`q` enhancement factor `γ_n(q) = r_n + (1 - r_n) (q + 1) / √(q² + 1)`. -/
@[expose] public noncomputable def gamma (n : ℕ) (q : ℝ) : ℝ :=
  rFrac n + (1 - rFrac n) * ((q + 1) / Real.sqrt (q ^ 2 + 1))

/-- Factorized finite-`q` overlap lower bound `Φ_{L,x}(q)` from Appendix A Eq. (A23) & (A28). -/
@[expose] public noncomputable def Phi (L x : ℕ) (q : ℝ) : ℝ :=
  ((∑ h1 ∈ Finset.range x, (ballotMult (x - 1) h1 : ℝ) * O_a0 (h1 + 1) q) *
   (∑ h2 ∈ Finset.range (L - x + 1), (ballotMult (L - x) h2 : ℝ) * O_a0 (h2 + 1) q)) /
  (2 : ℝ) ^ L

/-- Crystal-limit sector-resolved Mazur bound `B_sec(L, x)` using orthogonal charges `R_{d,u} = ẽ P_{d,u}`. -/
@[expose] public noncomputable def B_sec (L x : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 x, ∑ u ∈ Finset.range (L - x + 1),
    if (d - 1) % 2 = (x - 1) % 2 ∧ u % 2 = (L - x) % 2 then
      (((ballotMult (x - 1) (d - 1) * ballotMult (L - x) u : ℕ) : ℝ) ^ 2) /
        (ballotMult L (d + u) : ℝ)
    else 0) / (2 : ℝ) ^ L

/-- Exact crystal-limit asymptotic center constant `C_sec = (√3 + (3/√2) log(√3 + √2)) / π`. -/
@[expose] public noncomputable def C_sec : ℝ :=
  (Real.sqrt 3 + (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.pi

/-- Gopalakrishnan-Vasseur asymptotic center constant `C_GV = 4 / π²` from Main Text Eq. (4). -/
@[expose] public noncomputable def C_GV : ℝ :=
  4 / Real.pi ^ 2

/-- Lemma 1: Uniform lower bound on `O_{a,0}(q)` for `r = 2a + 1 ≥ 2` and `q ≥ 1`. -/
public theorem theorem1_O_a0_lower_bound (r : ℕ) (q : ℝ) (hr : 2 ≤ r) (hq : 1 ≤ q) :
    (q + 1) / Real.sqrt (q ^ 2 + 1) ≤ O_a0 r q := by
  sorry

/-- Theorem 1 (all-`L`, finite-`q ≥ 1`): Strict sharpening of SM Eq. (15) for every `L ≥ 2` and `1 ≤ x ≤ L`. -/
public theorem theorem1_finite_q_sharpening (L x : ℕ) (q : ℝ)
    (hL : 2 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L) (hq : 1 ≤ q) :
    pLx L x * gamma (x - 1) q * gamma (L - x) q ≤ Phi L x q ∧
      1 < gamma (x - 1) q * gamma (L - x) q ∧
      pLx L x < Phi L x q := by
  sorry

/-- Theorem 1 (odd-odd exact rational boost): Exact Mazur enhancement `((q+1)² / (q²+1))²` over Main Text Eq. (4). -/
public theorem theorem1_odd_odd_exact_boost (L x : ℕ) (q : ℝ)
    (hL : 2 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L)
    (hodd1 : (x - 1) % 2 = 1) (hodd2 : (L - x) % 2 = 1) (hq : 1 ≤ q) :
    gamma (x - 1) q * gamma (L - x) q = (q + 1) ^ 2 / (q ^ 2 + 1) ∧
      (gamma (x - 1) q * gamma (L - x) q) ^ 2 * B_GV L x =
        ((q + 1) ^ 2 / (q ^ 2 + 1)) ^ 2 * B_GV L x := by
  sorry

/-- Theorem 1 benchmark exact rational Mazur factors (`324/169` at `q=5`, `4` at `q=1`, etc.). -/
public theorem theorem1_benchmark_factors :
    (((5 + 1 : ℝ) ^ 2 / (5 ^ 2 + 1)) ^ 2 = 324 / 169) ∧
      (((1 + 1 : ℝ) ^ 2 / (1 ^ 2 + 1)) ^ 2 = 4) ∧
      (((2 + 1 : ℝ) ^ 2 / (2 ^ 2 + 1)) ^ 2 = 81 / 25) ∧
      (((3 + 1 : ℝ) ^ 2 / (3 ^ 2 + 1)) ^ 2 = 64 / 25) ∧
      (((10 + 1 : ℝ) ^ 2 / (10 ^ 2 + 1)) ^ 2 = 14641 / 10201) := by
  sorry

/-- Theorem 2 (finite-size): Strict dominance `B_GV(L, x) < B_sec(L, x)` for all `L ≥ 2` and `1 ≤ x ≤ L`. -/
public theorem theorem2_finite_size_strict_dominance (L x : ℕ)
    (hL : 2 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L) :
    B_GV L x < B_sec L x := by
  sorry

/-- Theorem 2 (asymptotic constant): `C_sec > 3.27 * (4 / π²)` and exact ratio `C_sec / (4 / π²) > 3.27003`. -/
public theorem theorem2_crystal_constant_sharpening :
    (327 / 100 : ℝ) * C_GV < C_sec ∧ (327003 / 100000 : ℝ) < C_sec / C_GV := by
  sorry

/-- Computational basis configuration of an open spin-1/2 chain of length `L`
(`false` = down spin `↓`, `true` = up spin `↑`). -/
public abbrev SpinConf (L : ℕ) := Fin L → Bool

/-- Single left-to-right bracket-cancellation transition on `(d, u)`
(unmatched down spins, unmatched up spins). -/
@[expose] public def crystalStep (st : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then (st.1, st.2 + 1)
  else if st.2 = 0 then (st.1 + 1, 0)
  else (st.1, st.2 - 1)

/-- Unmatched `(d, u)` crystal counts of a spin word `w`. -/
@[expose] public def crystalCountsList (w : List Bool) : ℕ × ℕ :=
  w.foldl crystalStep (0, 0)

/-- Unmatched `(d, u)` crystal counts of a basis configuration `c : SpinConf L`. -/
@[expose] public def crystalCounts {L : ℕ} (c : SpinConf L) : ℕ × ℕ :=
  crystalCountsList (List.ofFn c)

/-- Auxiliary scan locating the index of the last unmatched down spin. -/
@[expose] public def crystalRaiseIdxAux : List Bool → ℕ → ℕ → Option ℕ → Option ℕ
  | [], _, _, last => last
  | true :: rest, idx, u, last => crystalRaiseIdxAux rest (idx + 1) (u + 1) last
  | false :: rest, idx, 0, _ => crystalRaiseIdxAux rest (idx + 1) 0 (some idx)
  | false :: rest, idx, u + 1, last => crystalRaiseIdxAux rest (idx + 1) u last

/-- Index of the last unmatched down spin (the site flipped by Kashiwara's `ẽ`), or `none` if `d = 0`. -/
@[expose] public def crystalRaiseIdx (w : List Bool) : Option ℕ :=
  crystalRaiseIdxAux w 0 0 none

/-- Action of Kashiwara's crystal raising operator `ẽ` on computational basis states. -/
@[expose] public def crystalRaise {L : ℕ} (c : SpinConf L) : Option (SpinConf L) :=
  match crystalRaiseIdx (List.ofFn c) with
  | none => none
  | some i =>
      if h : i < L then some (Function.update c ⟨i, h⟩ true) else none

/-- Infinite-temperature Hilbert-Schmidt inner product `⟨A, B⟩_HS = 2^{-L} Tr(Aᵀ B)`. -/
@[expose] public noncomputable def hsInner {L : ℕ} (A B : SpinConf L → SpinConf L → ℝ) : ℝ :=
  (∑ c' : SpinConf L, ∑ c : SpinConf L, A c' c * B c' c) / (2 : ℝ) ^ L

/-- Local spin-raising operator `σ_x⁺` at 1-indexed site `x`. -/
@[expose] public def sigmaPlus (L x : ℕ) : SpinConf L → SpinConf L → ℝ :=
  fun c' c =>
    if h : 1 ≤ x ∧ x ≤ L then
      let i : Fin L := ⟨x - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.zero_lt_one) h.2⟩
      if c i = false ∧ c' = Function.update c i true then 1 else 0
    else 0

/-- Orthogonal projector `P_{d,u}` onto crystal sector `(d, u)`. -/
@[expose] public def crystalSectorProj (L d u : ℕ) : SpinConf L → SpinConf L → ℝ :=
  fun c' c => if c' = c ∧ crystalCounts c = (d, u) then 1 else 0

/-- Kashiwara crystal raising operator `ẽ` in the computational basis. -/
@[expose] public def crystalRaiseOp (L : ℕ) : SpinConf L → SpinConf L → ℝ :=
  fun c' c => if crystalRaise c = some c' then 1 else 0

/-- Crystal-sector raising charge `R_{d,u} = ẽ P_{d,u}`. -/
@[expose] public def R_du (L d u : ℕ) : SpinConf L → SpinConf L → ℝ :=
  fun c' c => ∑ c'' : SpinConf L, crystalRaiseOp L c' c'' * crystalSectorProj L d u c'' c

/-- Theorem 2 (orthogonal-charge Mazur-Suzuki identification): The crystal-sector charges
`R_{d,u} = ẽ P_{d,u}` are mutually Hilbert-Schmidt orthogonal, have norms `2^{-L} m_{(d+u)/2}^{(L)}`
and overlaps `2^{-L} m_{(d-1)/2}^{(x-1)} m_{u/2}^{(L-x)}` with `σ_x⁺`, their orthogonal-charge
Mazur sum equals `B_sec L x` identically, and `B_sec L x` lower-bounds `⟨Abar, Abar⟩_HS`
for any time-averaged operator `Abar` preserving overlaps with `{R_{d,u}}`. -/
public theorem theorem2_B_sec_eq_orthogonal_mazur_bound (L x : ℕ)
    (hL : 1 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L) :
    (∀ d u d' u', (d, u) ≠ (d', u') → hsInner (R_du L d u) (R_du L d' u') = 0) ∧
    (∀ d u, 1 ≤ d → hsInner (R_du L d u) (R_du L d u) = (ballotMult L (d + u) : ℝ) / (2 : ℝ) ^ L) ∧
    (∀ d u, 1 ≤ d → hsInner (sigmaPlus L x) (R_du L d u) =
      ((ballotMult (x - 1) (d - 1) * ballotMult (L - x) u : ℕ) : ℝ) / (2 : ℝ) ^ L) ∧
    (B_sec L x =
      ∑ d ∈ Finset.Icc 1 x, ∑ u ∈ Finset.range (L - x + 1),
        (hsInner (sigmaPlus L x) (R_du L d u)) ^ 2 / hsInner (R_du L d u) (R_du L d u)) ∧
    (∀ Abar : SpinConf L → SpinConf L → ℝ,
      (∀ d u, 1 ≤ d → hsInner Abar (R_du L d u) = hsInner (sigmaPlus L x) (R_du L d u)) →
      B_sec L x ≤ hsInner Abar Abar) := by
  sorry

/-- Theorem 2 (asymptotic center scaling): `L² B_sec(L, ⌊L/2⌋) → C_sec` as `L → ∞`. -/
public theorem theorem2_crystal_asymptotic_scaling :
    Filter.Tendsto (fun L : ℕ => ((L : ℝ) ^ 2) * B_sec L (L / 2)) Filter.atTop (nhds C_sec) := by
  sorry

end GopalakrishnanVasseur
