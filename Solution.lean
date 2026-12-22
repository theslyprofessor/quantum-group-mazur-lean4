module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Self-Contained Lean 4.36.0 Proofs of Exact Mazur-Suzuki Sharpenings (`arXiv:2610.20724`)

Complete, self-contained formalization of Theorems 1 and 2 sharpening S. Gopalakrishnan & R. Vasseur,
*Long-lived local coherences at high temperature from frozen domain walls* (`arXiv:2610.20724`).
Does NOT import `Challenge.lean`. Uses only standard axioms `[propext, Classical.choice, Quot.sound]`.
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

/-! ## Section 1: `q`-integer identities and Lemma 1 (`theorem1_O_a0_lower_bound`) -/

private lemma qInt_zero (x : ℝ) : qInt 0 x = 0 := by
  simp [qInt]

private lemma qInt_one (x : ℝ) : qInt 1 x = 1 := by
  simp [qInt]

private lemma qInt_two (x : ℝ) : qInt 2 x = 1 + x := by
  simp [qInt, Finset.sum_range_succ]

private lemma qInt_succ (n : ℕ) (x : ℝ) : qInt (n + 1) x = qInt n x + x ^ n := by
  simp [qInt, Finset.sum_range_succ]

private lemma qInt_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ qInt n x :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg hx _)

private lemma qInt_add (a b : ℕ) (x : ℝ) : qInt (a + b) x = qInt a x + x ^ a * qInt b x := by
  induction b with
  | zero => simp [qInt]
  | succ b ih =>
    rw [← Nat.add_assoc, qInt_succ, ih, qInt_succ]
    ring

private lemma qInt_mono {a b : ℕ} (hab : a ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    qInt a x ≤ qInt b x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [qInt_add]
  have hnonneg : 0 ≤ x ^ a * qInt c x := mul_nonneg (pow_nonneg hx a) (qInt_nonneg c hx)
  linarith

private lemma qInt_ge_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ qInt n x := by
  calc (1 : ℝ) = qInt 1 x := (qInt_one x).symm
    _ ≤ qInt n x := qInt_mono hn hx

private lemma qInt_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 0 < qInt n x :=
  lt_of_lt_of_le zero_lt_one (qInt_ge_one hn hx)

private lemma qInt_le_one_add_mul {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    qInt m x ≤ (1 + x) * qInt (m - 1) x := by
  have hm1 : 1 ≤ m - 1 := by omega
  have h1 : m = 1 + (m - 1) := by omega
  conv_lhs => rw [h1, qInt_add, qInt_one, pow_one]
  have hge : 1 ≤ qInt (m - 1) x := qInt_ge_one hm1 hx
  linarith

private lemma uVal_nonneg (r : ℕ) (q : ℝ) (k : ℕ) : 0 ≤ uVal r q k :=
  Real.sqrt_nonneg _

private lemma vVal_nonneg (r : ℕ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ vVal r q k :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hq) k) (Real.sqrt_nonneg _)

private lemma uVal_sq_add_vVal_sq {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) {q : ℝ} (_hq : 1 ≤ q) :
    uVal r q k ^ 2 + vVal r q k ^ 2 = 1 := by
  set x : ℝ := q⁻¹ ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hqr : 0 < qInt r x := qInt_pos hr hx
  have hqk : 0 ≤ qInt k x := qInt_nonneg k hx
  have hqrk : 0 ≤ qInt (r - k) x := qInt_nonneg (r - k) hx
  have hu : uVal r q k ^ 2 = qInt k x / qInt r x := by
    simp only [uVal, x]
    exact Real.sq_sqrt (div_nonneg hqk hqr.le)
  have hv : vVal r q k ^ 2 = x ^ k * (qInt (r - k) x / qInt r x) := by
    simp only [vVal, x, mul_pow]
    rw [Real.sq_sqrt (div_nonneg hqrk hqr.le)]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hu, hv]
  have hsum : qInt k x + x ^ k * qInt (r - k) x = qInt r x := by
    rw [← qInt_add, Nat.add_sub_of_le hk]
  field_simp [hqr.ne']
  linarith

private lemma uVal_le_one {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) {q : ℝ} (hq : 1 ≤ q) :
    uVal r q k ≤ 1 := by
  have hsq : uVal r q k ^ 2 ≤ 1 ^ 2 := by
    have h := uVal_sq_add_vVal_sq hr hk hq
    nlinarith [sq_nonneg (vVal r q k)]
  nlinarith [uVal_nonneg r q k]

private lemma uVal_zero (r : ℕ) (q : ℝ) : uVal r q 0 = 0 := by
  simp [uVal, qInt_zero]

private lemma vVal_zero {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (_hq : 1 ≤ q) : vVal r q 0 = 1 := by
  have hqr : 0 < qInt r (q⁻¹ ^ 2) := qInt_pos hr (sq_nonneg _)
  rw [vVal, Nat.sub_zero, pow_zero, one_mul, div_self hqr.ne', Real.sqrt_one]

private lemma uVal_self {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (_hq : 1 ≤ q) : uVal r q r = 1 := by
  have hqr : 0 < qInt r (q⁻¹ ^ 2) := qInt_pos hr (sq_nonneg _)
  rw [uVal, div_self hqr.ne', Real.sqrt_one]

private lemma vVal_self (r : ℕ) (q : ℝ) : vVal r q r = 0 := by
  simp [vVal, qInt_zero]

private lemma uVal_mono {r k : ℕ} (hr : 1 ≤ r) {q : ℝ} (_hq : 1 ≤ q) :
    uVal r q k ≤ uVal r q (k + 1) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right (qInt_mono (Nat.le_succ k) (sq_nonneg _))
  exact (qInt_pos hr (sq_nonneg _)).le

private lemma sin_arccos_uVal {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) {q : ℝ} (hq : 1 ≤ q) :
    Real.sin (Real.arccos (uVal r q k)) = vVal r q k := by
  rw [Real.sin_arccos]
  have h := uVal_sq_add_vVal_sq hr hk hq
  have h1 : 1 - uVal r q k ^ 2 = vVal r q k ^ 2 := by linarith
  rw [h1, Real.sqrt_sq (vVal_nonneg r (by linarith) k)]

private lemma cos_arccos_uVal {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) {q : ℝ} (hq : 1 ≤ q) :
    Real.cos (Real.arccos (uVal r q k)) = uVal r q k := by
  exact Real.cos_arccos (by linarith [uVal_nonneg r q k]) (uVal_le_one hr hk hq)

private lemma arccos_uVal_bounds {r k : ℕ} (_hr : 1 ≤ r) (_hk : k ≤ r) {q : ℝ} (_hq : 1 ≤ q) :
    0 ≤ Real.arccos (uVal r q k) ∧ Real.arccos (uVal r q k) ≤ Real.pi / 2 := by
  constructor
  · exact Real.arccos_nonneg _
  · rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (uVal_nonneg r q k)

private lemma step_sin_le {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) {q : ℝ} (hq : 1 ≤ q) :
    uVal r q (k + 1) * vVal r q k - uVal r q k * vVal r q (k + 1) ≤
      q / Real.sqrt (q ^ 2 + 1) := by
  set x : ℝ := q⁻¹ ^ 2
  have hqpos : 0 < q := by linarith
  have hxpos : 0 < x := sq_pos_of_pos (inv_pos.mpr hqpos)
  have hxle1 : x ≤ 1 := by
    have hinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
    nlinarith [inv_nonneg.mpr hqpos.le]
  have h1px : 0 < 1 + x := by linarith
  have hqr : 0 < qInt r x := qInt_pos (by omega) hxpos.le
  have h2r : 1 + x ≤ qInt r x := by
    rw [← qInt_two]
    exact qInt_mono hr hxpos.le
  have htarget : 1 / Real.sqrt (1 + x) = q / Real.sqrt (q ^ 2 + 1) := by
    have hq2 : q ^ 2 + 1 > 0 := by positivity
    have h1px_eq : 1 + x = (q ^ 2 + 1) / q ^ 2 := by
      simp only [x]
      field_simp [hqpos.ne']
    rw [h1px_eq, Real.sqrt_div hq2.le, Real.sqrt_sq hqpos.le]
    field_simp [(Real.sqrt_pos.mpr hq2).ne', hqpos.ne']
  rw [← htarget]
  by_cases hk0 : k = 0
  · subst hk0
    rw [uVal_zero, vVal_zero (by omega) hq]
    simp only [mul_one, zero_mul, sub_zero, uVal, zero_add, qInt_one]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1px) (Real.sqrt_le_sqrt h2r)
  · by_cases hkr : k + 1 = r
    · rw [hkr, uVal_self (by omega) hq, vVal_self]
      simp only [one_mul, mul_zero, sub_zero, vVal]
      have hsub : r - k = 1 := by omega
      rw [hsub, qInt_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hpow : q⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hqpos.le) (inv_le_one_of_one_le₀ hq)
      calc q⁻¹ ^ k * (1 / Real.sqrt (qInt r x))
          ≤ 1 * (1 / Real.sqrt (qInt r x)) := by
            apply mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 1 / Real.sqrt (qInt r x) := one_mul _
        _ ≤ 1 / Real.sqrt (1 + x) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1px) (Real.sqrt_le_sqrt h2r)
    · -- Interior step: 1 ≤ k and k + 2 ≤ r
      have hk1 : 1 ≤ k := by omega
      have hm2 : 2 ≤ r - k := by omega
      set m : ℕ := r - k
      have hm1 : r - (k + 1) = m - 1 := by omega
      have hqk_pos : 0 < qInt k x := qInt_pos hk1 hxpos.le
      have hqk1_ge : qInt k x ≤ qInt (k + 1) x := qInt_mono (Nat.le_succ k) hxpos.le
      have hqm_pos : 0 < qInt m x := qInt_pos (by omega) hxpos.le
      have hqm1_pos : 0 < qInt (m - 1) x := qInt_pos (by omega) hxpos.le
      -- Compute cos(Δ k) = u_{k+1} u_k + v_{k+1} v_k ≥ √(x / (1 + x))
      have hterm1 : Real.sqrt (x / (1 + x)) * qInt k x / qInt r x ≤
          uVal r q (k + 1) * uVal r q k := by
        have hratio : Real.sqrt (x / (1 + x)) ≤ 1 := by
          rw [Real.sqrt_le_one]
          rw [div_le_one h1px]
          linarith
        have hstep1 : Real.sqrt (x / (1 + x)) * qInt k x / qInt r x ≤ qInt k x / qInt r x := by
          apply div_le_div_of_nonneg_right _ hqr.le
          nlinarith
        have hstep2 : qInt k x / qInt r x ≤ uVal r q (k + 1) * uVal r q k := by
          simp only [uVal]
          rw [← Real.sqrt_mul (div_nonneg (qInt_nonneg (k + 1) hxpos.le) hqr.le)]
          conv_lhs => rw [← Real.sqrt_sq (div_nonneg hqk_pos.le hqr.le)]
          apply Real.sqrt_le_sqrt
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hqk1_ge hqr.le)
            (div_nonneg hqk_pos.le hqr.le)
        exact le_trans hstep1 hstep2
      have hterm2 : Real.sqrt (x / (1 + x)) * (x ^ k * qInt m x) / qInt r x ≤
          vVal r q (k + 1) * vVal r q k := by
        have hle_m : qInt m x ≤ (1 + x) * qInt (m - 1) x := qInt_le_one_add_mul hm2 hxpos.le
        have hsq_le : (x / (1 + x)) * (x ^ k * qInt m x / qInt r x) ^ 2 ≤
            (vVal r q (k + 1) * vVal r q k) ^ 2 := by
          simp only [vVal, hm1, mul_pow]
          rw [Real.sq_sqrt (div_nonneg hqm1_pos.le hqr.le),
              Real.sq_sqrt (div_nonneg hqm_pos.le hqr.le)]
          have hpow_eq : (q⁻¹ ^ (k + 1)) ^ 2 * (q⁻¹ ^ k) ^ 2 = x * (x ^ k) ^ 2 := by
            simp only [x]
            ring
          have hrearr :
              (q⁻¹ ^ (k + 1)) ^ 2 * (qInt (m - 1) x / qInt r x) *
                ((q⁻¹ ^ k) ^ 2 * (qInt m x / qInt r x)) =
              (x * (x ^ k) ^ 2) * (qInt (m - 1) x * qInt m x / (qInt r x) ^ 2) := by
            rw [← hpow_eq]
            ring
          rw [hrearr]
          have hdiv_le : qInt m x ^ 2 / (1 + x) ≤ qInt (m - 1) x * qInt m x := by
            rw [div_le_iff₀ h1px]
            nlinarith
          have hmul : (x / (1 + x)) * (x ^ k * qInt m x / qInt r x) ^ 2 =
              (x * (x ^ k) ^ 2) * ((qInt m x ^ 2 / (1 + x)) / (qInt r x) ^ 2) := by
            ring
          rw [hmul]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hdiv_le (sq_nonneg _)
        have hlhs_nn : 0 ≤ Real.sqrt (x / (1 + x)) * (x ^ k * qInt m x) / qInt r x := by
          positivity
        have hrhs_nn : 0 ≤ vVal r q (k + 1) * vVal r q k :=
          mul_nonneg (vVal_nonneg r hqpos.le _) (vVal_nonneg r hqpos.le _)
        have hsq_lhs : (Real.sqrt (x / (1 + x)) * (x ^ k * qInt m x) / qInt r x) ^ 2 =
            (x / (1 + x)) * (x ^ k * qInt m x / qInt r x) ^ 2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt (div_nonneg hxpos.le h1px.le)]
        rw [← hsq_lhs] at hsq_le
        nlinarith
      have hcos_ge : Real.sqrt (x / (1 + x)) ≤
          uVal r q (k + 1) * uVal r q k + vVal r q (k + 1) * vVal r q k := by
        have hpart : qInt k x + x ^ k * qInt m x = qInt r x := by
          rw [← qInt_add, Nat.add_sub_of_le (by omega)]
        calc Real.sqrt (x / (1 + x))
            = Real.sqrt (x / (1 + x)) * (qInt k x + x ^ k * qInt m x) / qInt r x := by
              rw [hpart, mul_div_cancel_right₀ _ hqr.ne']
          _ = Real.sqrt (x / (1 + x)) * qInt k x / qInt r x +
              Real.sqrt (x / (1 + x)) * (x ^ k * qInt m x) / qInt r x := by ring
          _ ≤ uVal r q (k + 1) * uVal r q k + vVal r q (k + 1) * vVal r q k :=
              add_le_add hterm1 hterm2
      -- Use sin² + cos² = 1 via algebraic identity (u'v - uv')² + (u'u + v'v)² = (u'² + v'²)(u² + v²) = 1
      have hpyth : (uVal r q (k + 1) * vVal r q k - uVal r q k * vVal r q (k + 1)) ^ 2 +
          (uVal r q (k + 1) * uVal r q k + vVal r q (k + 1) * vVal r q k) ^ 2 = 1 := by
        have h1 := uVal_sq_add_vVal_sq (by omega) (Nat.le_of_lt hk) hq
        have h2 := uVal_sq_add_vVal_sq (by omega) hk hq
        nlinarith
      have hcos_sq : x / (1 + x) ≤
          (uVal r q (k + 1) * uVal r q k + vVal r q (k + 1) * vVal r q k) ^ 2 := by
        have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hcos_ge
        rw [← sq, ← sq, Real.sq_sqrt (div_nonneg hxpos.le h1px.le)] at h
        exact h
      have hsin_sq : (uVal r q (k + 1) * vVal r q k - uVal r q k * vVal r q (k + 1)) ^ 2 ≤
          (1 / Real.sqrt (1 + x)) ^ 2 := by
        rw [one_div, inv_pow, Real.sq_sqrt h1px.le]
        have : 1 - x / (1 + x) = (1 + x)⁻¹ := by
          field_simp [h1px.ne']
          ring
        linarith
      have hrhs_nn : 0 ≤ 1 / Real.sqrt (1 + x) := by positivity
      nlinarith

private lemma sin_concave_Icc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) Real.sin := by
  have h := strictConcaveOn_sin_Icc.concaveOn
  exact h.subset (fun x hx => ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩) (convex_Icc 0 (Real.pi / 2))

private lemma sin_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi / 2) :
    Real.sin (a + b) ≤ Real.sin a + Real.sin b := by
  by_cases h0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_refl 0, by linarith [Real.pi_pos]⟩
    have hmemS : a + b ∈ Set.Icc 0 (Real.pi / 2) := ⟨hpos.le, hab⟩
    have h1 := sin_concave_Icc.2 hmemS hmem0 (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
      (by rw [← add_div, div_self hpos.ne'])
    have h2 := sin_concave_Icc.2 hmemS hmem0 (div_nonneg hb hpos.le) (div_nonneg ha hpos.le)
      (by rw [← add_div, add_comm, div_self hpos.ne'])
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h1 h2
    rw [show a / (a + b) * (a + b) = a by field_simp [hpos.ne']] at h1
    rw [show b / (a + b) * (a + b) = b by field_simp [hpos.ne']] at h2
    have hsum : a / (a + b) * Real.sin (a + b) + b / (a + b) * Real.sin (a + b) =
        Real.sin (a + b) := by
      rw [← add_mul, ← add_div, div_self hpos.ne', one_mul]
    linarith

private lemma sin_pair_push {M a b : ℝ} (hM0 : 0 ≤ M) (hMpi : M ≤ Real.pi / 2)
    (_ha0 : 0 ≤ a) (haM : a ≤ M) (_hb0 : 0 ≤ b) (hbM : b ≤ M)
    (hsumM : M ≤ a + b) (_hsumPi : a + b ≤ Real.pi / 2) :
    Real.sin M + Real.sin (a + b - M) ≤ Real.sin a + Real.sin b := by
  by_cases hD : 2 * M - (a + b) = 0
  · have ha : a = M := by linarith
    have hb : b = M := by linarith
    rw [ha, hb]
    have : M + M - M = M := by ring
    rw [this]
  · have hDpos : 0 < 2 * M - (a + b) := lt_of_le_of_ne (by linarith) (Ne.symm hD)
    set t : ℝ := (M - b) / (2 * M - (a + b))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hDpos.le
    have h1t0 : 0 ≤ 1 - t := by
      simp only [t]
      rw [sub_nonneg, div_le_one hDpos]
      linarith
    have hmemM : M ∈ Set.Icc 0 (Real.pi / 2) := ⟨hM0, hMpi⟩
    have hmemR : a + b - M ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have h1 := sin_concave_Icc.2 hmemM hmemR ht0 h1t0 (by ring)
    have h2 := sin_concave_Icc.2 hmemM hmemR h1t0 ht0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    have heq1 : t * M + (1 - t) * (a + b - M) = a := by
      simp only [t]
      have hne : 2 * M - (a + b) ≠ 0 := hDpos.ne'
      rw [div_mul_eq_mul_div, one_sub_div hne, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
      ring
    have heq2 : (1 - t) * M + t * (a + b - M) = b := by
      simp only [t]
      have hne : 2 * M - (a + b) ≠ 0 := hDpos.ne'
      rw [one_sub_div hne, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
      ring
    rw [heq1] at h1
    rw [heq2] at h2
    linarith

private lemma sin_sum_lower_bound (n : ℕ) (M : ℝ) (hM0 : 0 ≤ M) (hMpi : M ≤ Real.pi / 2)
    (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i ∧ d i ≤ M)
    (hS2M : ∑ i ∈ Finset.range n, d i ≤ 2 * M)
    (hSpi : ∑ i ∈ Finset.range n, d i ≤ Real.pi / 2) :
    (∑ i ∈ Finset.range n, d i ≤ M →
      Real.sin (∑ i ∈ Finset.range n, d i) ≤ ∑ i ∈ Finset.range n, Real.sin (d i)) ∧
    (M ≤ ∑ i ∈ Finset.range n, d i →
      Real.sin M + Real.sin (∑ i ∈ Finset.range n, d i - M) ≤
        ∑ i ∈ Finset.range n, Real.sin (d i)) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero, Real.sin_zero]
    constructor
    · intro _; exact le_refl 0
    · intro hMle0
      have hM : M = 0 := le_antisymm hMle0 hM0
      simp [hM]
  | succ n ih =>
    have hd' : ∀ i < n, 0 ≤ d i ∧ d i ≤ M := fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have hdn := hd n (Nat.lt_succ_self n)
    set S' : ℝ := ∑ i ∈ Finset.range n, d i
    have hS'_nn : 0 ≤ S' := Finset.sum_nonneg (fun i hi => (hd' i (Finset.mem_range.mp hi)).1)
    have hS_eq : ∑ i ∈ Finset.range (n + 1), d i = S' + d n := Finset.sum_range_succ d n
    have hsin_eq : ∑ i ∈ Finset.range (n + 1), Real.sin (d i) =
        (∑ i ∈ Finset.range n, Real.sin (d i)) + Real.sin (d n) := Finset.sum_range_succ _ n
    rw [hS_eq] at hS2M hSpi ⊢
    rw [hsin_eq]
    have ih' := ih hd' (by linarith [hdn.1]) (by linarith [hdn.1])
    constructor
    · intro hSleM
      have hS'leM : S' ≤ M := by linarith [hdn.1]
      have h1 := ih'.1 hS'leM
      have h2 := sin_subadd hS'_nn hdn.1 hSpi
      linarith
    · intro hMleS
      by_cases hS'leM : S' ≤ M
      · have h1 := ih'.1 hS'leM
        have h2 := sin_pair_push hM0 hMpi hS'_nn hS'leM hdn.1 hdn.2 hMleS hSpi
        linarith
      · push Not at hS'leM
        have h1 := ih'.2 hS'leM.le
        have h2 := sin_subadd (by linarith : 0 ≤ S' - M) hdn.1 (by linarith : (S' - M) + d n ≤ Real.pi / 2)
        have heq : (S' - M) + d n = S' + d n - M := by ring
        rw [heq] at h2
        linarith

/-- Lemma 1: Uniform lower bound on `O_{a,0}(q)` for `r = 2a + 1 ≥ 2` and `q ≥ 1`. -/
public theorem theorem1_O_a0_lower_bound (r : ℕ) (q : ℝ) (hr : 2 ≤ r) (hq : 1 ≤ q) :
    (q + 1) / Real.sqrt (q ^ 2 + 1) ≤ O_a0 r q := by
  have hr1 : 1 ≤ r := by omega
  have hqpos : 0 < q := by linarith
  have hq2p : 0 < q ^ 2 + 1 := by positivity
  have hsqpos : 0 < Real.sqrt (q ^ 2 + 1) := Real.sqrt_pos.mpr hq2p
  set θ : ℕ → ℝ := fun k => Real.arccos (uVal r q k)
  set Δ : ℕ → ℝ := fun k => θ k - θ (k + 1)
  set sM : ℝ := q / Real.sqrt (q ^ 2 + 1)
  set M : ℝ := Real.arcsin sM
  have hsM_pos : 0 < sM := div_pos hqpos hsqpos
  have hsM_le1 : sM ≤ 1 := by
    rw [div_le_one hsqpos]
    conv_lhs => rw [← Real.sqrt_sq hqpos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsM_ge_inv_sqrt2 : 1 / Real.sqrt 2 ≤ sM := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ hsq2 hsqpos]
    have h1 : (Real.sqrt (q ^ 2 + 1)) ^ 2 ≤ (q * Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt hq2p.le, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [mul_nonneg hqpos.le hsq2.le]
  have hM_ge_pi4 : Real.pi / 4 ≤ M := by
    conv_lhs => rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    apply Real.arcsin_le_arcsin
    rw [Real.sin_pi_div_four]
    have : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq2]
      norm_num
    rw [this]
    exact hsM_ge_inv_sqrt2
  have hM0 : 0 ≤ M := by linarith [Real.pi_pos]
  have hMpi : M ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two sM
  have hsinM : Real.sin M = sM := Real.sin_arcsin (by linarith) hsM_le1
  have hcosM : Real.cos M = 1 / Real.sqrt (q ^ 2 + 1) := by
    rw [Real.cos_arcsin]
    have h1 : 1 - sM ^ 2 = (1 / Real.sqrt (q ^ 2 + 1)) ^ 2 := by
      simp only [sM, div_pow, Real.sq_sqrt hq2p.le]
      field_simp [hq2p.ne']
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hsin_eq : ∀ k ∈ Finset.range r,
      uVal r q (k + 1) * vVal r q k - uVal r q k * vVal r q (k + 1) = Real.sin (Δ k) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    simp only [Δ, θ, Real.sin_sub, sin_arccos_uVal hr1 (Nat.le_of_lt hkr) hq,
      cos_arccos_uVal hr1 (Nat.le_of_lt hkr) hq,
      sin_arccos_uVal hr1 hkr hq, cos_arccos_uVal hr1 hkr hq]
    ring
  have hΔ_bounds : ∀ k < r, 0 ≤ Δ k ∧ Δ k ≤ M := by
    intro k hk
    have hθk := arccos_uVal_bounds hr1 (Nat.le_of_lt hk) hq
    have hθk1 := arccos_uVal_bounds hr1 hk hq
    have hΔ0 : 0 ≤ Δ k := by
      simp only [Δ, θ]
      linarith [Real.arccos_le_arccos (uVal_mono (k := k) hr1 hq)]
    have hΔpi : Δ k ≤ Real.pi / 2 := by linarith
    have hsin_le : Real.sin (Δ k) ≤ Real.sin M := by
      rw [hsinM, ← hsin_eq k (Finset.mem_range.mpr hk)]
      exact step_sin_le hr hk hq
    have hΔM : Δ k ≤ M := by
      by_contra hlt
      push Not at hlt
      have hstrict := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], hMpi⟩
        ⟨by linarith [Real.pi_pos], hΔpi⟩ hlt
      linarith
    exact ⟨hΔ0, hΔM⟩
  have hsum_Δ : ∑ k ∈ Finset.range r, Δ k = Real.pi / 2 := by
    have htele := Finset.sum_range_sub' θ r
    simp only [Δ]
    rw [htele]
    simp only [θ, uVal_zero, uVal_self hr1 hq, Real.arccos_zero, Real.arccos_one, sub_zero]
  have hbound := (sin_sum_lower_bound r M hM0 hMpi Δ hΔ_bounds
    (by rw [hsum_Δ]; linarith) (by rw [hsum_Δ])).2 (by rw [hsum_Δ]; exact hMpi)
  rw [hsum_Δ, Real.sin_pi_div_two_sub, hsinM, hcosM] at hbound
  have hOa0 : O_a0 r q = ∑ k ∈ Finset.range r, Real.sin (Δ k) := by
    unfold O_a0
    exact Finset.sum_congr rfl hsin_eq
  rw [hOa0]
  have hsum_target : sM + 1 / Real.sqrt (q ^ 2 + 1) = (q + 1) / Real.sqrt (q ^ 2 + 1) := by
    simp only [sM]
    ring
  linarith

/-! ## Section 2: Ballot identities and Theorem 1 all-`L` & odd-odd sharpenings -/

private lemma choose_le_choose_half {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n / 2) :
    Nat.choose n (k - 1) ≤ Nat.choose n k := by
  have h := Nat.choose_succ_right_eq n (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h
  -- h : choose n k * k = choose n (k - 1) * (n - (k - 1))
  have hle : k ≤ n - (k - 1) := by omega
  have hmul : Nat.choose n (k - 1) * k ≤ Nat.choose n k * k := by
    rw [h]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma choose_lt_choose_half {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    Nat.choose n (k - 1) < Nat.choose n k := by
  have h := Nat.choose_succ_right_eq n (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h
  have hlt : k < n - (k - 1) := by omega
  have hpos : 0 < Nat.choose n (k - 1) := Nat.choose_pos (by omega)
  have hmul : Nat.choose n (k - 1) * k < Nat.choose n k * k := by
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ballotMult_pos {n h : ℕ} (hle : h ≤ n) (heven : (n - h) % 2 = 0) :
    0 < ballotMult n h := by
  unfold ballotMult
  simp only [hle, heven, and_self, ↓reduceIte]
  split_ifs with hk0
  · exact Nat.zero_lt_one
  · have hk1 : 1 ≤ (n - h) / 2 := by omega
    have h2k : 2 * ((n - h) / 2) ≤ n := by omega
    exact Nat.sub_pos_of_lt (choose_lt_choose_half hk1 h2k)

private lemma sum_ballotMult_aux (n m : ℕ) (hm : m ≤ n / 2) :
    ∑ k ∈ Finset.range (m + 1),
      (if k = 0 then 1 else Nat.choose n k - Nat.choose n (k - 1)) = Nat.choose n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle := choose_le_choose_half (n := n) (k := m + 1) (by omega) hm
    exact Nat.add_sub_of_le hle

private lemma sum_ballotMult_filter (n : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ Finset.range (n + 1), (ballotMult n h : ℝ) * f h =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((if k = 0 then 1 else Nat.choose n k - Nat.choose n (k - 1) : ℕ) : ℝ) * f (n - 2 * k) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun h => (n - h) % 2 = 0)]
  have hzero : ∑ h ∈ (Finset.range (n + 1)).filter (fun h => ¬ (n - h) % 2 = 0),
      (ballotMult n h : ℝ) * f h = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    rw [Finset.mem_filter] at hh
    have hb : ballotMult n h = 0 := by
      unfold ballotMult
      simp only [show ¬(h ≤ n ∧ (n - h) % 2 = 0) from fun hc => hh.2 hc.2, ↓reduceIte]
    simp [hb]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij' (fun k => n - 2 * k) (fun h => (n - h) / 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_range] at hh
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_range] at hh
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    unfold ballotMult
    have hcond1 : n - 2 * k ≤ n := by omega
    have hcond2 : (n - (n - 2 * k)) % 2 = 0 := by omega
    simp only [hcond1, hcond2, and_self, ↓reduceIte]
    have hdiv : (n - (n - 2 * k)) / 2 = k := by omega
    simp [hdiv]

private lemma sum_ballotMult_real (n : ℕ) :
    ∑ h ∈ Finset.range (n + 1), (ballotMult n h : ℝ) = (Nat.choose n (n / 2) : ℝ) := by
  have h := sum_ballotMult_filter n (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  norm_cast
  exact sum_ballotMult_aux n (n / 2) (le_refl _)

private lemma ballotMult_zero_real (n : ℕ) :
    (ballotMult n 0 : ℝ) = rFrac n * (Nat.choose n (n / 2) : ℝ) := by
  by_cases hodd : n % 2 = 1
  · unfold ballotMult rFrac
    simp [hodd]
  · have heven : n % 2 = 0 := by omega
    unfold rFrac
    simp only [hodd, ↓reduceIte]
    set m : ℕ := n / 2
    have hn : n = 2 * m := by omega
    rw [hn]
    unfold ballotMult
    have hcond1 : 0 ≤ 2 * m := Nat.zero_le _
    have hcond2 : (2 * m - 0) % 2 = 0 := by omega
    simp only [hcond1, hcond2, and_self, ↓reduceIte]
    have hdiv : (2 * m - 0) / 2 = m := by omega
    rw [hdiv]
    by_cases hm0 : m = 0
    · rw [hm0]; norm_num
    · simp only [hm0, ↓reduceIte]
      have hrel := Nat.choose_succ_right_eq (2 * m) (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      have hsub : 2 * m - (m - 1) = m + 1 := by omega
      rw [hm1, hsub] at hrel
      have hle : Nat.choose (2 * m) (m - 1) ≤ Nat.choose (2 * m) m :=
        choose_le_choose_half (by omega) (by omega)
      have hnat : (m + 1) * (Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)) =
          Nat.choose (2 * m) m := by
        zify [hle]
        have hrel_z : (Nat.choose (2 * m) m : ℤ) * m =
            (Nat.choose (2 * m) (m - 1) : ℤ) * (m + 1) := by exact_mod_cast hrel
        linarith
      have hreal : ((m : ℝ) + 1) * ((Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1) : ℕ) : ℝ) =
          (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hnat
      have hden : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hden1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
      linarith

private lemma O_a0_one {q : ℝ} (hq : 1 ≤ q) : O_a0 1 q = 1 := by
  simp only [O_a0, Finset.sum_range_one, zero_add, uVal_self (le_refl 1) hq,
    vVal_zero (le_refl 1) hq, uVal_zero, vVal_self, mul_one, zero_mul, sub_zero]

private lemma single_side_lower_bound (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    (Nat.choose n (n / 2) : ℝ) * gamma n q ≤
      ∑ h ∈ Finset.range (n + 1), (ballotMult n h : ℝ) * O_a0 (h + 1) q := by
  set c : ℝ := (q + 1) / Real.sqrt (q ^ 2 + 1)
  have hsplit : ∑ h ∈ Finset.range (n + 1), (ballotMult n h : ℝ) * O_a0 (h + 1) q =
      (ballotMult n 0 : ℝ) * O_a0 1 q +
        ∑ h ∈ Finset.range n, (ballotMult n (h + 1) : ℝ) * O_a0 (h + 2) q := by
    rw [Finset.sum_range_succ']
    ring
  rw [hsplit, O_a0_one hq, mul_one]
  have htail : (∑ h ∈ Finset.range n, (ballotMult n (h + 1) : ℝ)) * c ≤
      ∑ h ∈ Finset.range n, (ballotMult n (h + 1) : ℝ) * O_a0 (h + 2) q := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro h _
    apply mul_le_mul_of_nonneg_left (theorem1_O_a0_lower_bound (h + 2) q (by omega) hq)
      (Nat.cast_nonneg _)
  have hsum_tail : ∑ h ∈ Finset.range n, (ballotMult n (h + 1) : ℝ) =
      (Nat.choose n (n / 2) : ℝ) - (ballotMult n 0 : ℝ) := by
    have h := sum_ballotMult_real n
    rw [Finset.sum_range_succ'] at h
    linarith
  have hgamma_eq : (Nat.choose n (n / 2) : ℝ) * gamma n q =
      (ballotMult n 0 : ℝ) + ((Nat.choose n (n / 2) : ℝ) - (ballotMult n 0 : ℝ)) * c := by
    simp only [gamma, c]
    rw [ballotMult_zero_real n]
    ring
  rw [hsum_tail] at htail
  linarith

private lemma c_gt_one {q : ℝ} (hq : 1 ≤ q) : 1 < (q + 1) / Real.sqrt (q ^ 2 + 1) := by
  have hq2p : 0 < q ^ 2 + 1 := by positivity
  rw [one_lt_div (Real.sqrt_pos.mpr hq2p)]
  rw [← Real.sqrt_sq (by linarith : 0 ≤ q + 1)]
  apply Real.sqrt_lt_sqrt hq2p.le
  nlinarith

private lemma gamma_ge_one (n : ℕ) {q : ℝ} (hq : 1 ≤ q) : 1 ≤ gamma n q := by
  have hc := c_gt_one hq
  have hr : rFrac n ≤ 1 := by
    unfold rFrac
    split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold gamma
  nlinarith

private lemma gamma_gt_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q) : 1 < gamma n q := by
  have hc := c_gt_one hq
  have hr : rFrac n < 1 := by
    unfold rFrac
    split_ifs
    · norm_num
    · rw [div_lt_one (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  unfold gamma
  nlinarith

/-- Theorem 1 (all-`L`, finite-`q ≥ 1`): Strict sharpening of SM Eq. (15) for every `L ≥ 2` and `1 ≤ x ≤ L`. -/
public theorem theorem1_finite_q_sharpening (L x : ℕ) (q : ℝ)
    (hL : 2 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L) (hq : 1 ≤ q) :
    pLx L x * gamma (x - 1) q * gamma (L - x) q ≤ Phi L x q ∧
      1 < gamma (x - 1) q * gamma (L - x) q ∧
      pLx L x < Phi L x q := by
  have h1 : (Nat.choose (x - 1) ((x - 1) / 2) : ℝ) * gamma (x - 1) q ≤
      ∑ h1 ∈ Finset.range x, (ballotMult (x - 1) h1 : ℝ) * O_a0 (h1 + 1) q := by
    have hx_eq : x - 1 + 1 = x := by omega
    simpa only [hx_eq] using single_side_lower_bound (x - 1) hq
  have h2 := single_side_lower_bound (L - x) hq
  have hg1 : 1 ≤ gamma (x - 1) q := gamma_ge_one (x - 1) hq
  have hg2 : 1 ≤ gamma (L - x) q := gamma_ge_one (L - x) hq
  have hprod_ge : pLx L x * gamma (x - 1) q * gamma (L - x) q ≤ Phi L x q := by
    unfold pLx Phi
    have hmul := mul_le_mul h1 h2
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) h1)
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [Nat.cast_mul]
    have hlhs : (Nat.choose (x - 1) ((x - 1) / 2) : ℝ) *
          (Nat.choose (L - x) ((L - x) / 2) : ℝ) / (2 : ℝ) ^ L *
          gamma (x - 1) q * gamma (L - x) q =
        ((Nat.choose (x - 1) ((x - 1) / 2) : ℝ) * gamma (x - 1) q *
          ((Nat.choose (L - x) ((L - x) / 2) : ℝ) * gamma (L - x) q)) / (2 : ℝ) ^ L := by
      ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right hmul h2L.le
  have hgg_gt : 1 < gamma (x - 1) q * gamma (L - x) q := by
    by_cases h1pos : 1 ≤ x - 1
    · have := gamma_gt_one h1pos hq
      nlinarith
    · have h2pos : 1 ≤ L - x := by omega
      have := gamma_gt_one h2pos hq
      nlinarith
  have hpLx_pos : 0 < pLx L x := by
    unfold pLx
    apply div_pos
    · have hc1 : 0 < Nat.choose (x - 1) ((x - 1) / 2) := Nat.choose_pos (Nat.div_le_self _ _)
      have hc2 : 0 < Nat.choose (L - x) ((L - x) / 2) := Nat.choose_pos (Nat.div_le_self _ _)
      exact_mod_cast Nat.mul_pos hc1 hc2
    · positivity
  have hstrict : pLx L x < Phi L x q := by
    have : pLx L x < pLx L x * (gamma (x - 1) q * gamma (L - x) q) :=
      lt_mul_of_one_lt_right hpLx_pos hgg_gt
    linarith [mul_assoc (pLx L x) (gamma (x - 1) q) (gamma (L - x) q)]
  exact ⟨hprod_ge, hgg_gt, hstrict⟩

/-- Theorem 1 (odd-odd exact rational boost): Exact Mazur enhancement `((q+1)² / (q²+1))²` over Main Text Eq. (4). -/
public theorem theorem1_odd_odd_exact_boost (L x : ℕ) (q : ℝ)
    (_hL : 2 ≤ L) (_hx1 : 1 ≤ x) (_hxL : x ≤ L)
    (hodd1 : (x - 1) % 2 = 1) (hodd2 : (L - x) % 2 = 1) (hq : 1 ≤ q) :
    gamma (x - 1) q * gamma (L - x) q = (q + 1) ^ 2 / (q ^ 2 + 1) ∧
      (gamma (x - 1) q * gamma (L - x) q) ^ 2 * B_GV L x =
        ((q + 1) ^ 2 / (q ^ 2 + 1)) ^ 2 * B_GV L x := by
  have hq2p : 0 < q ^ 2 + 1 := by positivity
  have hprod : gamma (x - 1) q * gamma (L - x) q = (q + 1) ^ 2 / (q ^ 2 + 1) := by
    simp only [gamma, rFrac, hodd1, hodd2, ↓reduceIte, sub_zero, zero_add, one_mul]
    rw [← sq, div_pow, Real.sq_sqrt hq2p.le]
  exact ⟨hprod, by rw [hprod]⟩

/-- Theorem 1 benchmark exact rational Mazur factors (`324/169` at `q=5`, `4` at `q=1`, etc.). -/
public theorem theorem1_benchmark_factors :
    (((5 + 1 : ℝ) ^ 2 / (5 ^ 2 + 1)) ^ 2 = 324 / 169) ∧
      (((1 + 1 : ℝ) ^ 2 / (1 ^ 2 + 1)) ^ 2 = 4) ∧
      (((2 + 1 : ℝ) ^ 2 / (2 ^ 2 + 1)) ^ 2 = 81 / 25) ∧
      (((3 + 1 : ℝ) ^ 2 / (3 ^ 2 + 1)) ^ 2 = 64 / 25) ∧
      (((10 + 1 : ℝ) ^ 2 / (10 ^ 2 + 1)) ^ 2 = 14641 / 10201) := by
  norm_num

/-! ## Section 3: Theorem 2 finite-size strict dominance (`B_GV L x < B_sec L x`) -/

private lemma sum_weighted_ballot_aux (L m : ℕ) (hm : m ≤ L / 2) :
    ∑ k ∈ Finset.range (m + 1),
      (L - 2 * k + 1) * (if k = 0 then 1 else Nat.choose L k - Nat.choose L (k - 1)) =
      2 * (∑ k ∈ Finset.range m, Nat.choose L k) + (L - 2 * m + 1) * Nat.choose L m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    have hle : Nat.choose L m ≤ Nat.choose L (m + 1) :=
      choose_le_choose_half (by omega) hm
    zify [hle, show 2 * m ≤ L by omega, show 2 * (m + 1) ≤ L by omega]
    ring

private lemma sum_choose_half_eq_pow (L : ℕ) :
    2 * (∑ k ∈ Finset.range (L / 2), Nat.choose L k) +
      (L - 2 * (L / 2) + 1) * Nat.choose L (L / 2) = 2 ^ L := by
  have htot := Nat.sum_range_choose L
  have hsplit : ∑ k ∈ Finset.range (L + 1), Nat.choose L k =
      (∑ k ∈ Finset.range (L / 2), Nat.choose L k) +
      (∑ k ∈ Finset.Ico (L / 2) (L + 1), Nat.choose L k) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : L / 2 ≤ L + 1)]
  have hsymm : ∑ k ∈ Finset.Ico (L - L / 2 + 1) (L + 1), Nat.choose L k =
      ∑ k ∈ Finset.range (L / 2), Nat.choose L k := by
    refine Finset.sum_nbij' (fun k => L - k) (fun k => L - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact (Nat.choose_symm (by omega : k ≤ L)).symm
  by_cases heven : L % 2 = 0
  · have hhalf : L - L / 2 = L / 2 := by omega
    have hcoeff : L - 2 * (L / 2) + 1 = 1 := by omega
    rw [hcoeff, one_mul]
    have hmid : ∑ k ∈ Finset.Ico (L / 2) (L + 1), Nat.choose L k =
        Nat.choose L (L / 2) + ∑ k ∈ Finset.Ico (L / 2 + 1) (L + 1), Nat.choose L k := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : L / 2 < L + 1)]
    rw [hhalf] at hsymm
    linarith
  · have hhalf : L - L / 2 = L / 2 + 1 := by omega
    have hcoeff : L - 2 * (L / 2) + 1 = 2 := by omega
    rw [hcoeff]
    have hmid : ∑ k ∈ Finset.Ico (L / 2) (L + 1), Nat.choose L k =
        Nat.choose L (L / 2) + Nat.choose L (L / 2 + 1) +
        ∑ k ∈ Finset.Ico (L / 2 + 2) (L + 1), Nat.choose L k := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : L / 2 < L + 1)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : L / 2 + 1 < L + 1)]
      ring
    have hsymm_mid : Nat.choose L (L / 2 + 1) = Nat.choose L (L / 2) := by
      have := Nat.choose_symm (n := L) (k := L / 2) (by omega)
      rw [hhalf] at this
      exact this
    rw [hhalf] at hsymm
    linarith

private lemma sum_h_ballotMult (L : ℕ) :
    ∑ h ∈ Finset.Icc 1 L, h * ballotMult L h = 2 ^ L - Nat.choose L (L / 2) := by
  have h1 : ∑ h ∈ Finset.range (L + 1), (h + 1) * ballotMult L h = 2 ^ L := by
    have hreal := sum_ballotMult_filter L (fun h => ((h + 1 : ℕ) : ℝ))
    have hnat : ∑ h ∈ Finset.range (L + 1), ballotMult L h * (h + 1) =
        ∑ k ∈ Finset.range (L / 2 + 1),
          (if k = 0 then 1 else Nat.choose L k - Nat.choose L (k - 1)) * (L - 2 * k + 1) := by
      exact_mod_cast hreal
    have hcomm1 : ∑ h ∈ Finset.range (L + 1), (h + 1) * ballotMult L h =
        ∑ h ∈ Finset.range (L + 1), ballotMult L h * (h + 1) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hcomm2 : ∑ k ∈ Finset.range (L / 2 + 1),
          (if k = 0 then 1 else Nat.choose L k - Nat.choose L (k - 1)) * (L - 2 * k + 1) =
        ∑ k ∈ Finset.range (L / 2 + 1),
          (L - 2 * k + 1) * (if k = 0 then 1 else Nat.choose L k - Nat.choose L (k - 1)) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm1, hnat, hcomm2, sum_weighted_ballot_aux L (L / 2) (le_refl _),
        sum_choose_half_eq_pow L]
  have h2 : ∑ h ∈ Finset.range (L + 1), ballotMult L h = Nat.choose L (L / 2) := by
    exact_mod_cast sum_ballotMult_real L
  have h3 : ∑ h ∈ Finset.range (L + 1), h * ballotMult L h +
      ∑ h ∈ Finset.range (L + 1), ballotMult L h = 2 ^ L := by
    rw [← Finset.sum_add_distrib]
    simpa only [add_mul, one_mul] using h1
  have h4 : ∑ h ∈ Finset.range (L + 1), h * ballotMult L h =
      ∑ h ∈ Finset.Icc 1 L, h * ballotMult L h := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    refine Finset.sum_nbij' (fun i => i + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro i _; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro i _; rfl
  omega

/-- Theorem 2 (finite-size): Strict dominance `B_GV(L, x) < B_sec(L, x)` for all `L ≥ 2` and `1 ≤ x ≤ L`. -/
public theorem theorem2_finite_size_strict_dominance (L x : ℕ)
    (hL : 2 ≤ L) (hx1 : 1 ≤ x) (hxL : x ≤ L) :
    B_GV L x < B_sec L x := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 x ×ˢ Finset.range (L - x + 1)).filter
      (fun p => (p.1 - 1) % 2 = (x - 1) % 2 ∧ p.2 % 2 = (L - x) % 2)
  set a : ℕ × ℕ → ℝ := fun p => ((ballotMult (x - 1) (p.1 - 1) * ballotMult (L - x) p.2 : ℕ) : ℝ)
  set b : ℕ × ℕ → ℝ := fun p => (ballotMult L (p.1 + p.2) : ℝ)
  have hb_pos : ∀ p ∈ S, 0 < b p := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    have hle : p.1 + p.2 ≤ L := by omega
    have hev : (L - (p.1 + p.2)) % 2 = 0 := by omega
    change (0 : ℝ) < (ballotMult L (p.1 + p.2) : ℝ)
    exact_mod_cast ballotMult_pos hle hev
  -- Express B_sec L x as (∑ p ∈ S, a p ^ 2 / b p) / 2 ^ L
  have hBsec_eq : B_sec L x = (∑ p ∈ S, a p ^ 2 / b p) / (2 : ℝ) ^ L := by
    unfold B_sec
    congr 1
    rw [← Finset.sum_product']
    rw [Finset.sum_filter]
  -- Sum of a p over S equals C(x-1, (x-1)/2) * C(L-x, (L-x)/2) = 2^L * pLx L x
  have hsum_a : ∑ p ∈ S, a p = (2 : ℝ) ^ L * pLx L x := by
    have h2L : ((2 : ℝ) ^ L) ≠ 0 := by positivity
    unfold pLx
    rw [mul_div_cancel₀ _ h2L, Nat.cast_mul]
    rw [← sum_ballotMult_real (x - 1), ← sum_ballotMult_real (L - x)]
    rw [Finset.sum_mul_sum]
    have hx_eq : x - 1 + 1 = x := by omega
    rw [hx_eq]
    rw [← Finset.sum_product']
    -- Match S with the product of range x × range (L - x + 1) shifted by 1
    have hshift : ∑ p ∈ S, a p =
        ∑ p ∈ Finset.Icc 1 x ×ˢ Finset.range (L - x + 1), a p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      split_ifs with hc
      · rfl
      · simp only [a, Nat.cast_mul]
        by_cases hc1 : (p.1 - 1) % 2 = (x - 1) % 2
        · have hc2 : ¬ p.2 % 2 = (L - x) % 2 := fun h => hc ⟨hc1, h⟩
          have hb0 : ballotMult (L - x) p.2 = 0 := by
            unfold ballotMult
            simp only [show ¬(p.2 ≤ L - x ∧ (L - x - p.2) % 2 = 0) from fun h => hc2 (by omega), ↓reduceIte]
          simp [hb0]
        · have hb0 : ballotMult (x - 1) (p.1 - 1) = 0 := by
            unfold ballotMult
            simp only [show ¬(p.1 - 1 ≤ x - 1 ∧ (x - 1 - (p.1 - 1)) % 2 = 0) from fun h => hc1 (by omega), ↓reduceIte]
          simp [hb0]
    rw [hshift]
    refine Finset.sum_nbij' (fun p => (p.1 - 1, p.2)) (fun q => (q.1 + 1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
    · intro q hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega
    · intro p hp; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      exact Prod.ext (by omega) rfl
    · intro q _; exact Prod.ext (by omega) rfl
    · intro p _; simp [a]
  -- Strict bound on ∑ p ∈ S, b p < 2^L - C(L, L/2)
  have hsum_b_lt : ∑ p ∈ S, b p < (2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ) := by
    have hchoose_lt : Nat.choose L (L / 2) < 2 ^ L := by
      have htot := Nat.sum_range_choose L
      have hmem : L / 2 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have h0mem : 0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have hne : (0 : ℕ) ≠ L / 2 := by omega
      have hle : Nat.choose L 0 + Nat.choose L (L / 2) ≤ ∑ k ∈ Finset.range (L + 1), Nat.choose L k := by
        have hsub : ({0, L / 2} : Finset ℕ) ⊆ Finset.range (L + 1) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose L k) hsub
        rw [Finset.sum_pair hne] at hs
        exact hs
      rw [Nat.choose_zero_right, htot] at hle
      omega
    have hnat_lt : ∑ p ∈ S, ballotMult L (p.1 + p.2) < 2 ^ L - Nat.choose L (L / 2) := by
      rw [← sum_h_ballotMult L]
      set T : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 L).sigma (fun h => Finset.Icc 1 h)
      have hsumT : ∑ q ∈ T, ballotMult L q.1 = ∑ h ∈ Finset.Icc 1 L, h * ballotMult L h := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro h _
        simp [Finset.sum_const, Nat.card_Icc]
      rw [← hsumT]
      set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 + p.2, p.1⟩
      have hfinj : Set.InjOn f S := by
        intro p1 _ p2 _ heq
        have h1 : p1.1 + p1.2 = p2.1 + p2.2 := congrArg Sigma.fst heq
        have h2 : p1.1 = p2.1 := by
          have := Sigma.mk.inj heq
          exact eq_of_heq this.2
        ext
        · exact h2
        · omega
      have hfsub : S.image f ⊆ T := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
        simp only [T, f, Finset.mem_sigma, Finset.mem_Icc]
        omega
      have hsumS : ∑ p ∈ S, ballotMult L (p.1 + p.2) = ∑ q ∈ S.image f, ballotMult L q.1 := by
        rw [Finset.sum_image hfinj]
      rw [hsumS]
      -- Witness q0 ∈ T \ S.image f with ballotMult L q0.1 = 1 > 0
      set q0 : (Σ _ : ℕ, ℕ) := if x < L then ⟨L, L⟩ else ⟨L, 1⟩
      have hq0T : q0 ∈ T := by
        by_cases hlt : x < L <;>
          simp only [q0, hlt, ↓reduceIte, T, Finset.mem_sigma, Finset.mem_Icc] <;> omega
      have hq0_not : q0 ∉ S.image f := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
        simp only [q0, f] at hpeq
        split_ifs at hpeq with hlt
        · have hfst : p.1 + p.2 = L := congrArg Sigma.fst hpeq
          have hsnd : p.1 = L := eq_of_heq (Sigma.mk.inj hpeq).2
          omega
        · have hfst : p.1 + p.2 = L := congrArg Sigma.fst hpeq
          have hsnd : p.1 = 1 := eq_of_heq (Sigma.mk.inj hpeq).2
          omega
      have hq0_pos : 0 < ballotMult L q0.1 := by
        have hfst : q0.1 = L := by simp only [q0]; split_ifs <;> rfl
        rw [hfst]
        exact ballotMult_pos (le_refl L) (by simp)
      have hsplitT := Finset.sum_sdiff hfsub (f := fun q => ballotMult L q.1)
      have hsdiff_pos : 0 < ∑ q ∈ T \ S.image f, ballotMult L q.1 := by
        have hq0_sdiff : q0 ∈ T \ S.image f := Finset.mem_sdiff.mpr ⟨hq0T, hq0_not⟩
        exact lt_of_lt_of_le hq0_pos
          (Finset.single_le_sum (f := fun q => ballotMult L q.1) (fun _ _ => Nat.zero_le _) hq0_sdiff)
      omega
    have hcast : ((∑ p ∈ S, ballotMult L (p.1 + p.2) : ℕ) : ℝ) <
        ((2 ^ L - Nat.choose L (L / 2) : ℕ) : ℝ) := by exact_mod_cast hnat_lt
    rw [Nat.cast_sum] at hcast
    rw [Nat.cast_sub hchoose_lt.le, Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast
  -- Cauchy-Schwarz (Titu's lemma) on S: (∑ a)^2 ≤ (∑ a^2 / b) * (∑ b)
  have hCS : (∑ p ∈ S, a p) ^ 2 ≤ (∑ p ∈ S, a p ^ 2 / b p) * (∑ p ∈ S, b p) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun p => a p / Real.sqrt (b p)) (fun p => Real.sqrt (b p))
    have h1 : ∑ p ∈ S, a p / Real.sqrt (b p) * Real.sqrt (b p) = ∑ p ∈ S, a p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hb_pos p hp)).ne'
    have h2 : ∑ p ∈ S, (a p / Real.sqrt (b p)) ^ 2 = ∑ p ∈ S, a p ^ 2 / b p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [div_pow, Real.sq_sqrt (hb_pos p hp).le]
    have h3 : ∑ p ∈ S, (Real.sqrt (b p)) ^ 2 = ∑ p ∈ S, b p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Real.sq_sqrt (hb_pos p hp).le
    rw [h1, h2, h3] at h
    exact h
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpLx_pos : 0 < pLx L x := by
    unfold pLx
    apply div_pos
    · have hc1 : 0 < Nat.choose (x - 1) ((x - 1) / 2) := Nat.choose_pos (Nat.div_le_self _ _)
      have hc2 : 0 < Nat.choose (L - x) ((L - x) / 2) := Nat.choose_pos (Nat.div_le_self _ _)
      exact_mod_cast Nat.mul_pos hc1 hc2
    · exact h2L_pos
  have hsum_a_pos : 0 < ∑ p ∈ S, a p := by
    rw [hsum_a]; positivity
  have hsum_b_pos : 0 < ∑ p ∈ S, b p := by
    have hsq_pos : 0 < (∑ p ∈ S, a p) ^ 2 := sq_pos_of_pos hsum_a_pos
    have hsum_nn : 0 ≤ ∑ p ∈ S, a p ^ 2 / b p :=
      Finset.sum_nonneg (fun p hp => div_nonneg (sq_nonneg _) (hb_pos p hp).le)
    have hb_nn : 0 ≤ ∑ p ∈ S, b p :=
      Finset.sum_nonneg (fun p hp => (hb_pos p hp).le)
    by_contra h0
    have hb0 : ∑ p ∈ S, b p = 0 := le_antisymm (not_lt.mp h0) hb_nn
    rw [hb0, mul_zero] at hCS
    linarith
  have hdenom_pos : 0 < (2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ) := lt_trans hsum_b_pos hsum_b_lt
  have hBGV_eq : B_GV L x = ((2 : ℝ) ^ L * pLx L x) ^ 2 /
      ((2 : ℝ) ^ L * ((2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ))) := by
    unfold B_GV
    have h1 : 1 - (Nat.choose L (L / 2) : ℝ) / (2 : ℝ) ^ L =
        ((2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ)) / (2 : ℝ) ^ L := by
      field_simp [h2L_pos.ne']
    rw [h1]
    field_simp [h2L_pos.ne', hdenom_pos.ne']
  rw [hBGV_eq, hBsec_eq, ← hsum_a]
  rw [div_lt_div_iff₀ (mul_pos h2L_pos hdenom_pos) h2L_pos]
  have h1 : (∑ p ∈ S, a p) ^ 2 < (∑ p ∈ S, a p ^ 2 / b p) * ((2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ)) := by
    have hsum_pos : 0 < ∑ p ∈ S, a p ^ 2 / b p := by
      have hsq_pos : 0 < (∑ p ∈ S, a p) ^ 2 := sq_pos_of_pos hsum_a_pos
      nlinarith
    calc (∑ p ∈ S, a p) ^ 2
        ≤ (∑ p ∈ S, a p ^ 2 / b p) * (∑ p ∈ S, b p) := hCS
      _ < (∑ p ∈ S, a p ^ 2 / b p) * ((2 : ℝ) ^ L - (Nat.choose L (L / 2) : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_b_lt hsum_pos
  nlinarith

/-! ## Section 4: Theorem 2 crystal-limit constant sharpening (`C_sec / C_GV > 3.27003`) -/

private lemma exp_half_bound : Real.exp (1146215 / 2000000 : ℝ) < 17737707 / 10000000 := by
  have h := Real.exp_bound (x := (1146215 / 2000000 : ℝ)) (n := 10)
    (by norm_num) (by norm_num)
  have h1 := (abs_sub_le_iff.mp h).1
  have hsum : (∑ m ∈ Finset.range 10, (1146215 / 2000000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(1146215 / 2000000 : ℝ)| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) <
      17737707 / 10000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith

private lemma log_sqrt3_add_sqrt2_gt :
    (1146215 / 1000000 : ℝ) < Real.log (Real.sqrt 3 + Real.sqrt 2) := by
  have hsq3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq2 : (14142135 / 10000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsum_pos : 0 < Real.sqrt 3 + Real.sqrt 2 := by linarith
  rw [Real.lt_log_iff_exp_lt hsum_pos]
  have hexp_eq : Real.exp (1146215 / 1000000 : ℝ) = (Real.exp (1146215 / 2000000 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp_eq]
  have hb := exp_half_bound
  have hb_nn : 0 ≤ Real.exp (1146215 / 2000000 : ℝ) := (Real.exp_pos _).le
  have hsq : (Real.exp (1146215 / 2000000 : ℝ)) ^ 2 < (17737707 / 10000000 : ℝ) ^ 2 := by
    nlinarith
  have hnum : (17737707 / 10000000 : ℝ) ^ 2 < 17320508 / 10000000 + 14142135 / 10000000 := by
    norm_num
  linarith

/-- Theorem 2 (asymptotic constant): `C_sec > 3.27 * (4 / π²)` and exact ratio `C_sec / (4 / π²) > 3.27003`. -/
public theorem theorem2_crystal_constant_sharpening :
    (327 / 100 : ℝ) * C_GV < C_sec ∧ (327003 / 100000 : ℝ) < C_sec / C_GV := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 14142136 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog : (1146215 / 1000000 : ℝ) < Real.log (Real.sqrt 3 + Real.sqrt 2) :=
    log_sqrt3_add_sqrt2_gt
  have hdiv2 : (3 : ℝ) / (14142136 / 10000000 : ℝ) < 3 / Real.sqrt 2 :=
    div_lt_div_of_pos_left (by norm_num) hsq2_pos hsq2_lt
  have hprod : (3 : ℝ) / (14142136 / 10000000 : ℝ) * (1146215 / 1000000 : ℝ) <
      (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2) :=
    mul_lt_mul'' hdiv2 hlog (by positivity) (by positivity)
  have hnum_gt : (17320508 / 10000000 : ℝ) +
      (3 : ℝ) / (14142136 / 10000000 : ℝ) * (1146215 / 1000000 : ℝ) <
      Real.sqrt 3 + (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2) := by
    linarith
  have hratio_eq : C_sec / C_GV =
      Real.pi * (Real.sqrt 3 + (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2)) / 4 := by
    unfold C_sec C_GV
    field_simp [hpi_pos.ne']
  have hratio_gt : (327003 / 100000 : ℝ) < C_sec / C_GV := by
    rw [hratio_eq]
    have hmul := mul_lt_mul'' hpi hnum_gt (by norm_num) (by positivity)
    have hcheck : (327003 / 100000 : ℝ) * 4 <
        (3.141592 : ℝ) * ((17320508 / 10000000 : ℝ) +
          (3 : ℝ) / (14142136 / 10000000 : ℝ) * (1146215 / 1000000 : ℝ)) := by
      norm_num
    linarith
  have hCGV_pos : 0 < C_GV := by
    unfold C_GV
    positivity
  have hCsec_gt : (327 / 100 : ℝ) * C_GV < C_sec := by
    have h1 : (327 / 100 : ℝ) < C_sec / C_GV := lt_trans (by norm_num) hratio_gt
    exact (lt_div_iff₀ hCGV_pos).mp h1
  exact ⟨hCsec_gt, hratio_gt⟩

/-! ## Section 5: Crystal-sector orthogonal charges and Mazur-Suzuki identification -/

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

private lemma R_du_apply (L d u : ℕ) (c' c : SpinConf L) :
    R_du L d u c' c = if crystalCounts c = (d, u) ∧ crystalRaise c = some c' then 1 else 0 := by
  unfold R_du crystalRaiseOp crystalSectorProj
  have hsum :
      (∑ c'' : SpinConf L,
        (if crystalRaise c'' = some c' then (1 : ℝ) else 0) *
          (if c'' = c ∧ crystalCounts c = (d, u) then (1 : ℝ) else 0)) =
      (if crystalRaise c = some c' then (1 : ℝ) else 0) *
        (if crystalCounts c = (d, u) then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro c'' _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ c) hnot
  rw [hsum]
  by_cases h1 : crystalCounts c = (d, u) <;> by_cases h2 : crystalRaise c = some c' <;> simp [h1, h2]

private lemma foldl_crystalStep_append (w1 w2 : List Bool) (st : ℕ × ℕ) :
    (w1 ++ w2).foldl crystalStep st = w2.foldl crystalStep (w1.foldl crystalStep st) :=
  List.foldl_append

private lemma foldl_crystalStep_fst_shift (w : List Bool) (d0 d1 u : ℕ) :
    w.foldl crystalStep (d0 + d1, u) =
      let p := w.foldl crystalStep (d1, u)
      (d0 + p.1, p.2) := by
  induction w generalizing d1 u with
  | nil => simp
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [List.foldl_cons, crystalStep, ite_true]
      exact ih d1 (u + 1)
    | false =>
      cases u with
      | zero =>
        simp only [List.foldl_cons, crystalStep, Bool.false_eq_true, ite_false, ite_true]
        have h : d0 + d1 + 1 = d0 + (d1 + 1) := by omega
        rw [h]
        exact ih (d1 + 1) 0
      | succ u' =>
        simp only [List.foldl_cons, crystalStep, Bool.false_eq_true, ite_false, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        exact ih d1 u'

private lemma crystalCountsList_append_of_snd_zero (w1 w2 : List Bool)
    (h1 : (crystalCountsList w1).2 = 0) :
    crystalCountsList (w1 ++ w2) =
      ((crystalCountsList w1).1 + (crystalCountsList w2).1, (crystalCountsList w2).2) := by
  unfold crystalCountsList
  rw [List.foldl_append]
  have hst : w1.foldl crystalStep (0, 0) = ((w1.foldl crystalStep (0, 0)).1 + 0, 0) := by
    ext
    · simp
    · exact h1
  rw [hst, foldl_crystalStep_fst_shift]
  simp

private lemma crystalRaiseIdxAux_none_iff (w : List Bool) (idx d u : ℕ) :
    crystalRaiseIdxAux w idx u none = none ↔ (w.foldl crystalStep (d, u)).1 = d := by
  induction w generalizing idx d u with
  | nil => simp [crystalRaiseIdxAux]
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [crystalRaiseIdxAux, List.foldl_cons, crystalStep, ite_true]
      exact ih (idx + 1) d (u + 1)
    | false =>
      cases u with
      | zero =>
        simp only [crystalRaiseIdxAux, List.foldl_cons, crystalStep, Bool.false_eq_true,
          ite_false, ite_true]
        have hne_none : ∀ (rest' : List Bool) (i' u' k : ℕ),
            crystalRaiseIdxAux rest' i' u' (some k) ≠ none := by
          intro rest'
          induction rest' with
          | nil => intro _ _ _; simp [crystalRaiseIdxAux]
          | cons b' r' ihr =>
            intro i' u' k
            cases b' with
            | true => exact ihr _ _ _
            | false =>
              cases u' with
              | zero => exact ihr _ _ _
              | succ u'' => exact ihr _ _ _
        have hfst_ge : ∀ (rest' : List Bool) (d' u' : ℕ),
            d' ≤ (rest'.foldl crystalStep (d', u')).1 := by
          intro rest'
          induction rest' with
          | nil => intro _ _; exact le_rfl
          | cons b' r' ihr =>
            intro d' u'
            cases b' with
            | true => exact ihr d' (u' + 1)
            | false =>
              cases u' with
              | zero => exact le_trans (Nat.le_succ d') (ihr (d' + 1) 0)
              | succ u'' => exact ihr d' u''
        constructor
        · intro h; exact absurd h (hne_none rest (idx + 1) 0 idx)
        · intro h
          have hge := hfst_ge rest (d + 1) 0
          omega
      | succ u' =>
        simp only [crystalRaiseIdxAux, List.foldl_cons, crystalStep, Bool.false_eq_true,
          ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        exact ih (idx + 1) d u'

private lemma crystalRaiseIdx_none_iff (w : List Bool) :
    crystalRaiseIdx w = none ↔ (crystalCountsList w).1 = 0 :=
  crystalRaiseIdxAux_none_iff w 0 0 0

private lemma crystalRaiseIdxAux_spec (w : List Bool) (idx u : ℕ) (last : Option ℕ)
    (hlast : ∀ k, last = some k → k < idx) :
    ∀ i, crystalRaiseIdxAux w idx u last = some i →
      (last = some i ∧ (w.foldl crystalStep (0, u)).1 = 0) ∨
      (idx ≤ i ∧ i < idx + w.length ∧
        w[i - idx]? = some false ∧
        ((w.take (i - idx)).foldl crystalStep (0, u)).2 = 0 ∧
        ((w.drop (i - idx + 1)).foldl crystalStep (0, 0)).1 = 0) := by
  induction w generalizing idx u last with
  | nil =>
    intro i hi
    simp only [crystalRaiseIdxAux] at hi
    exact Or.inl ⟨hi, rfl⟩
  | cons b rest ih =>
    intro i hi
    cases b with
    | true =>
      simp only [crystalRaiseIdxAux] at hi
      have hlast' : ∀ k, last = some k → k < idx + 1 := fun k hk =>
        Nat.lt_succ_of_lt (hlast k hk)
      rcases ih (idx + 1) (u + 1) last hlast' i hi with ⟨hl, h0⟩ | ⟨hle, hlt, hget, hu, hd⟩
      · exact Or.inl ⟨hl, by simpa [List.foldl_cons, crystalStep] using h0⟩
      · right
        have hpos : 1 ≤ i - idx := by omega
        have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_, ?_, ?_⟩
        · rw [hsub]; simpa using hget
        · rw [hsub, List.take_succ_cons]
          simpa [List.foldl_cons, crystalStep] using hu
        · have hsub2 : i - idx + 1 = (i - (idx + 1) + 1) + 1 := by omega
          rw [hsub2, List.drop_succ_cons]
          exact hd
    | false =>
      cases u with
      | zero =>
        simp only [crystalRaiseIdxAux] at hi
        have hlast' : ∀ k, some idx = some k → k < idx + 1 := by
          intro k hk; cases hk; omega
        rcases ih (idx + 1) 0 (some idx) hlast' i hi with ⟨hl, h0⟩ | ⟨hle, hlt, hget, hu, hd⟩
        · cases hl
          right
          refine ⟨le_rfl, by simp, ?_, ?_, ?_⟩
          · simp
          · simp
          · simpa using h0
        · right
          have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_, ?_, ?_⟩
          · rw [hsub]; simpa using hget
          · rw [hsub, List.take_succ_cons]
            simp only [List.foldl_cons, crystalStep, Bool.false_eq_true, ite_false, ite_true]
            have hshift := foldl_crystalStep_fst_shift (rest.take (i - (idx + 1))) 1 0 0
            simp only [Nat.add_zero] at hshift
            rw [hshift]
            exact hu
          · have hsub2 : i - idx + 1 = (i - (idx + 1) + 1) + 1 := by omega
            rw [hsub2, List.drop_succ_cons]
            exact hd
      | succ u' =>
        simp only [crystalRaiseIdxAux] at hi
        have hlast' : ∀ k, last = some k → k < idx + 1 := fun k hk =>
          Nat.lt_succ_of_lt (hlast k hk)
        rcases ih (idx + 1) u' last hlast' i hi with ⟨hl, h0⟩ | ⟨hle, hlt, hget, hu, hd⟩
        · exact Or.inl ⟨hl, by simpa [List.foldl_cons, crystalStep] using h0⟩
        · right
          have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_, ?_, ?_⟩
          · rw [hsub]; simpa using hget
          · rw [hsub, List.take_succ_cons]
            simpa [List.foldl_cons, crystalStep] using hu
          · have hsub2 : i - idx + 1 = (i - (idx + 1) + 1) + 1 := by omega
            rw [hsub2, List.drop_succ_cons]
            exact hd

private lemma crystalRaiseIdxAux_append (w1 w2 : List Bool) (idx u : ℕ) (last : Option ℕ) :
    crystalRaiseIdxAux (w1 ++ w2) idx u last =
      crystalRaiseIdxAux w2 (idx + w1.length) ((w1.foldl crystalStep (0, u)).2)
        (crystalRaiseIdxAux w1 idx u last) := by
  induction w1 generalizing idx u last with
  | nil => simp [crystalRaiseIdxAux]
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [List.cons_append, crystalRaiseIdxAux, List.length_cons, List.foldl_cons,
        crystalStep, ite_true]
      rw [ih (idx + 1) (u + 1) last]
      congr 1; omega
    | false =>
      cases u with
      | zero =>
        simp only [List.cons_append, crystalRaiseIdxAux, List.length_cons, List.foldl_cons,
          crystalStep, Bool.false_eq_true, ite_false, ite_true]
        rw [ih (idx + 1) 0 (some idx)]
        have hshift := foldl_crystalStep_fst_shift rest 1 0 0
        simp only [Nat.add_zero] at hshift
        rw [hshift]
        congr 1; omega
      | succ u' =>
        simp only [List.cons_append, crystalRaiseIdxAux, List.length_cons, List.foldl_cons,
          crystalStep, Bool.false_eq_true, ite_false, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
        rw [ih (idx + 1) u' last]
        congr 1; omega

private lemma crystalRaiseIdxAux_of_fst_zero (w : List Bool) (idx : ℕ) (last : Option ℕ)
    (h0 : (w.foldl crystalStep (0, 0)).1 = 0) :
    crystalRaiseIdxAux w idx 0 last = last := by
  have hgen : ∀ (w : List Bool) (idx u : ℕ) (last : Option ℕ),
      (w.foldl crystalStep (0, u)).1 = 0 → crystalRaiseIdxAux w idx u last = last := by
    intro w'
    induction w' with
    | nil => intro _ _ _ _; rfl
    | cons b rest ih =>
      intro idx' u' last' h
      cases b with
      | true =>
        simp only [crystalRaiseIdxAux]
        exact ih (idx' + 1) (u' + 1) last' (by simpa [List.foldl_cons, crystalStep] using h)
      | false =>
        cases u' with
        | zero =>
          simp only [List.foldl_cons, crystalStep, Bool.false_eq_true, ite_false, ite_true] at h
          have hshift := foldl_crystalStep_fst_shift rest 1 0 0
          simp only [Nat.add_zero] at hshift
          rw [hshift] at h
          simp at h
        | succ u'' =>
          simp only [crystalRaiseIdxAux]
          exact ih (idx' + 1) u'' last' (by simpa [List.foldl_cons, crystalStep] using h)
  exact hgen w idx 0 last h0

private lemma crystalRaiseIdx_eq_some_iff (w : List Bool) (i : ℕ) (hi : i < w.length) :
    crystalRaiseIdx w = some i ↔
      w[i]? = some false ∧
      (crystalCountsList (w.take i)).2 = 0 ∧
      (crystalCountsList (w.drop (i + 1))).1 = 0 := by
  constructor
  · intro h
    rcases crystalRaiseIdxAux_spec w 0 0 none (fun _ hk => by cases hk) i h with
      ⟨hl, _⟩ | ⟨_, _, hget, hu, hd⟩
    · cases hl
    · simpa [crystalCountsList] using ⟨hget, hu, hd⟩
  · rintro ⟨hget, hu, hd⟩
    have hw : w = w.take i ++ [false] ++ w.drop (i + 1) := by
      have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      have h2 : w.drop i = false :: w.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi]
        have hval : w[i] = false := by
          rw [List.getElem?_eq_getElem hi] at hget
          exact Option.some.inj hget
        rw [hval]
      rw [h2] at h1
      simpa [List.append_assoc] using h1
    unfold crystalRaiseIdx
    conv_lhs => rw [hw]
    rw [List.append_assoc, crystalRaiseIdxAux_append]
    have hlen : (w.take i).length = i := List.length_take_of_le (le_of_lt hi)
    unfold crystalCountsList at hu hd
    rw [Nat.zero_add, hlen, hu]
    simp only [List.cons_append, List.nil_append, crystalRaiseIdxAux]
    exact crystalRaiseIdxAux_of_fst_zero (w.drop (i + 1)) (i + 1) (some i) hd

private lemma choose_le_choose_succ_of_two_mul_lt (n r : ℕ) (hr : 2 * r + 1 ≤ n) :
    Nat.choose n r ≤ Nat.choose n (r + 1) := by
  have h := Nat.choose_succ_right_eq n r
  have hle : r + 1 ≤ n - r := by omega
  have hmul : Nat.choose n r * (r + 1) ≤ Nat.choose n (r + 1) * (r + 1) := by
    calc Nat.choose n r * (r + 1) ≤ Nat.choose n r * (n - r) := Nat.mul_le_mul_left _ hle
      _ = Nat.choose n (r + 1) * (r + 1) := h.symm
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

private lemma ballotMult_rec_zero (n : ℕ) : ballotMult (n + 1) 0 = ballotMult n 1 := by
  unfold ballotMult
  by_cases hn : n % 2 = 0
  · have h1 : ¬ (0 ≤ n + 1 ∧ (n + 1 - 0) % 2 = 0) := by omega
    have h2 : ¬ (1 ≤ n ∧ (n - 1) % 2 = 0) := by omega
    simp only [h1, h2, ite_false]
  · have hn1 : n % 2 = 1 := by omega
    have h1 : 0 ≤ n + 1 ∧ (n + 1 - 0) % 2 = 0 := ⟨Nat.zero_le _, by omega⟩
    have h2 : 1 ≤ n ∧ (n - 1) % 2 = 0 := ⟨by omega, by omega⟩
    simp only [h1, h2, and_self, ite_true]
    set m := (n - 1) / 2
    have hm1 : (n + 1 - 0) / 2 = m + 1 := by omega
    have hn_eq : n = 2 * m + 1 := by omega
    rw [hm1]
    by_cases hm0 : m = 0
    · rw [hm0] at hn_eq ⊢
      rw [hn_eq]
      decide
    · simp only [Nat.succ_ne_zero m, hm0, ite_false, Nat.add_sub_cancel]
      rw [hn_eq]
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rwa [hsub] at this
      have hpascal1 : Nat.choose (2 * m + 1 + 1) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have hpascal2 : Nat.choose (2 * m + 1 + 1) m =
          Nat.choose (2 * m + 1) (m - 1) + Nat.choose (2 * m + 1) m := by
        have h := Nat.choose_succ_succ (2 * m + 1) (m - 1)
        have hm' : m - 1 + 1 = m := by omega
        simp only [Nat.succ_eq_add_one, hm'] at h
        exact h
      rw [hpascal1, hpascal2, hsym]
      omega

private lemma ballotMult_rec_succ (n h : ℕ) :
    ballotMult (n + 1) (h + 1) = ballotMult n h + ballotMult n (h + 2) := by
  unfold ballotMult
  by_cases hpar : (n - h) % 2 = 0
  · by_cases hle : h ≤ n
    · have h1 : h + 1 ≤ n + 1 ∧ (n + 1 - (h + 1)) % 2 = 0 := ⟨by omega, by omega⟩
      have h2 : h ≤ n ∧ (n - h) % 2 = 0 := ⟨hle, hpar⟩
      simp only [h1, h2, and_self, ite_true]
      have hk_eq : (n + 1 - (h + 1)) / 2 = (n - h) / 2 := by omega
      rw [hk_eq]
      set k := (n - h) / 2
      by_cases hk0 : k = 0
      · have h3 : ¬ (h + 2 ≤ n ∧ (n - (h + 2)) % 2 = 0) := by omega
        simp only [hk0, h3, ite_true, ite_false]
      · have h3 : h + 2 ≤ n ∧ (n - (h + 2)) % 2 = 0 := ⟨by omega, by omega⟩
        simp only [hk0, h3, and_self, ite_false, ite_true]
        have hk2 : (n - (h + 2)) / 2 = k - 1 := by omega
        rw [hk2]
        by_cases hk1 : k - 1 = 0
        · have hk_val : k = 1 := by omega
          simp only [hk1, ite_true]
          rw [hk_val]
          simp only [Nat.choose_one_right, Nat.choose_zero_right]
          omega
        · simp only [hk1, ite_false]
          have hp1 : Nat.choose (n + 1) k = Nat.choose n (k - 1) + Nat.choose n k := by
            have h := Nat.choose_succ_succ n (k - 1)
            have hk' : k - 1 + 1 = k := by omega
            simp only [Nat.succ_eq_add_one, hk'] at h
            exact h
          have hp2 : Nat.choose (n + 1) (k - 1) =
              Nat.choose n (k - 2) + Nat.choose n (k - 1) := by
            have h := Nat.choose_succ_succ n (k - 2)
            have hk' : k - 2 + 1 = k - 1 := by omega
            simp only [Nat.succ_eq_add_one, hk'] at h
            exact h
          have hsub : k - 1 - 1 = k - 2 := by omega
          rw [hp1, hp2, hsub]
          have hmono1 : Nat.choose n (k - 1) ≤ Nat.choose n k := by
            have h := choose_le_choose_succ_of_two_mul_lt n (k - 1) (by omega)
            have hk' : k - 1 + 1 = k := by omega
            rwa [hk'] at h
          have hmono2 : Nat.choose n (k - 2) ≤ Nat.choose n (k - 1) := by
            have h := choose_le_choose_succ_of_two_mul_lt n (k - 2) (by omega)
            have hk' : k - 2 + 1 = k - 1 := by omega
            rwa [hk'] at h
          omega
    · have h1 : ¬ (h + 1 ≤ n + 1 ∧ (n + 1 - (h + 1)) % 2 = 0) := by omega
      have h2 : ¬ (h ≤ n ∧ (n - h) % 2 = 0) := by omega
      have h3 : ¬ (h + 2 ≤ n ∧ (n - (h + 2)) % 2 = 0) := by omega
      simp only [h1, h2, h3, ite_false]
  · have h1 : ¬ (h + 1 ≤ n + 1 ∧ (n + 1 - (h + 1)) % 2 = 0) := by omega
    have h2 : ¬ (h ≤ n ∧ (n - h) % 2 = 0) := by omega
    have h3 : ¬ (h + 2 ≤ n ∧ (n - (h + 2)) % 2 = 0) := by omega
    simp only [h1, h2, h3, ite_false]

private lemma card_crystalCounts_eq_ballotMult (L d u : ℕ) :
    (Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d, u))).card =
      ballotMult L (d + u) := by
  induction L generalizing d u with
  | zero =>
    have hc : ∀ c : SpinConf 0, crystalCounts c = (0, 0) := by
      intro c; simp [crystalCounts, crystalCountsList]
    by_cases h0 : d = 0 ∧ u = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [hc, ballotMult]
    · have hne : ∀ c : SpinConf 0, crystalCounts c ≠ (d, u) := by
        intro c heq; rw [hc c] at heq; exact h0 ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      have hfilt : (Finset.univ.filter (fun c : SpinConf 0 => crystalCounts c = (d, u))) = ∅ := by
        ext c; simp [hne c]
      rw [hfilt, Finset.card_empty]
      unfold ballotMult
      have hgt : ¬ (d + u ≤ 0 ∧ (0 - (d + u)) % 2 = 0) := by omega
      simp only [hgt, ite_false]
  | succ L ih =>
    -- Split SpinConf (L + 1) by last spin c (Fin.last L)
    let split : SpinConf (L + 1) ≃ SpinConf L × Bool :=
      { toFun := fun c => (Fin.init c, c (Fin.last L))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun c => Fin.snoc_init_self c
        right_inv := fun p => by
          apply Prod.ext
          · ext i; simp [Fin.init, Fin.snoc]
          · simp [Fin.snoc] }
    have hcounts : ∀ c : SpinConf (L + 1),
        crystalCounts c = crystalStep (crystalCounts (Fin.init c)) (c (Fin.last L)) := by
      intro c
      unfold crystalCounts crystalCountsList
      have hlist : List.ofFn c = List.ofFn (Fin.init c) ++ [c (Fin.last L)] := by
        have h := List.ofFn_succ' c
        rw [List.concat_eq_append] at h
        exact h
      rw [hlist, List.foldl_append]
      simp
    -- Rewrite card over SpinConf L × Bool
    have hcard_eq :
        (Finset.univ.filter (fun c : SpinConf (L + 1) => crystalCounts c = (d, u))).card =
        (Finset.univ.filter (fun p : SpinConf L × Bool =>
          crystalStep (crystalCounts p.1) p.2 = (d, u))).card := by
      refine Finset.card_bij (fun c _ => split c) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        simpa [split, hcounts c] using hc
      · intro c1 _ c2 _ h; exact split.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcounts]
        have h1 : Fin.init (split.symm p) = p.1 := by
          change (split (split.symm p)).1 = p.1
          rw [split.apply_symm_apply]
        have h2 : (split.symm p) (Fin.last L) = p.2 := by
          change (split (split.symm p)).2 = p.2
          rw [split.apply_symm_apply]
        rw [h1, h2]
        exact hp
    rw [hcard_eq]
    -- Split by b = true and b = false
    have hpair :
        (Finset.univ.filter (fun p : SpinConf L × Bool =>
          crystalStep (crystalCounts p.1) p.2 = (d, u))).card =
        (Finset.univ.filter (fun c : SpinConf L =>
          crystalStep (crystalCounts c) true = (d, u))).card +
        (Finset.univ.filter (fun c : SpinConf L =>
          crystalStep (crystalCounts c) false = (d, u))).card := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : SpinConf L × Bool =>
            crystalStep (crystalCounts p.1) p.2 = (d, u) ∧ p.2 = true))
          (Finset.univ.filter (fun p : SpinConf L × Bool =>
            crystalStep (crystalCounts p.1) p.2 = (d, u) ∧ p.2 = false)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          Finset.univ.filter (fun p : SpinConf L × Bool =>
            crystalStep (crystalCounts p.1) p.2 = (d, u)) =
          (Finset.univ.filter (fun p : SpinConf L × Bool =>
            crystalStep (crystalCounts p.1) p.2 = (d, u) ∧ p.2 = true)) ∪
          (Finset.univ.filter (fun p : SpinConf L × Bool =>
            crystalStep (crystalCounts p.1) p.2 = (d, u) ∧ p.2 = false)) := by
        ext ⟨c, b⟩; cases b <;> simp
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨c, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨h1, rfl⟩; exact h1
        · intro ⟨c1, b1⟩ h1 ⟨c2, b2⟩ h2 hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext hc (h1.2.trans h2.2.symm)
        · intro c hc; refine ⟨(c, true), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact ⟨hc, trivial⟩
      · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨c, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨h1, rfl⟩; exact h1
        · intro ⟨c1, b1⟩ h1 ⟨c2, b2⟩ h2 hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext hc (h1.2.trans h2.2.symm)
        · intro c hc; refine ⟨(c, false), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact ⟨hc, trivial⟩
    rw [hpair]
    cases u with
    | zero =>
      have htrue : Finset.univ.filter (fun c : SpinConf L =>
          crystalStep (crystalCounts c) true = (d, 0)) = ∅ := by
        ext c; simp [crystalStep]
      rw [htrue, Finset.card_empty, Nat.zero_add]
      cases d with
      | zero =>
        have hfalse : Finset.univ.filter (fun c : SpinConf L =>
            crystalStep (crystalCounts c) false = (0, 0)) =
          Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (0, 1)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, crystalStep, Bool.false_eq_true,
            ite_false]
          rcases h : crystalCounts c with ⟨a, b⟩
          cases b with
          | zero => simp
          | succ b' => simp [Prod.ext_iff]
        rw [hfalse, ih 0 1, Nat.zero_add, Nat.zero_add]
        exact (ballotMult_rec_zero L).symm
      | succ d' =>
        have hdisj : Disjoint
            (Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d', 0)))
            (Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d' + 1, 1))) := by
          rw [Finset.disjoint_filter]
          intro c _ h1 h2; rw [h1] at h2; cases h2
        have hfalse : Finset.univ.filter (fun c : SpinConf L =>
            crystalStep (crystalCounts c) false = (d' + 1, 0)) =
          Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d', 0)) ∪
          Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d' + 1, 1)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            crystalStep, Bool.false_eq_true, ite_false]
          rcases h : crystalCounts c with ⟨a, b⟩
          cases b with
          | zero => simp [Prod.ext_iff]
          | succ b' => simp [Prod.ext_iff]
        rw [hfalse, Finset.card_union_of_disjoint hdisj, ih d' 0, ih (d' + 1) 1]
        have hsum1 : d' + 0 = d' := by omega
        have hsum2 : d' + 1 + 1 = d' + 2 := by omega
        have hsum3 : d' + 1 + 0 = d' + 1 := by omega
        rw [hsum1, hsum2, hsum3]
        exact (ballotMult_rec_succ L d').symm
    | succ u' =>
      have htrue : Finset.univ.filter (fun c : SpinConf L =>
          crystalStep (crystalCounts c) true = (d, u' + 1)) =
        Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d, u')) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, crystalStep, ite_true]
        rcases h : crystalCounts c with ⟨a, b⟩
        simp [Prod.ext_iff]
      have hfalse : Finset.univ.filter (fun c : SpinConf L =>
          crystalStep (crystalCounts c) false = (d, u' + 1)) =
        Finset.univ.filter (fun c : SpinConf L => crystalCounts c = (d, u' + 2)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, crystalStep, Bool.false_eq_true,
          ite_false]
        rcases h : crystalCounts c with ⟨a, b⟩
        cases b with
        | zero => simp
        | succ b' => simp [Prod.ext_iff]
      rw [htrue, hfalse, ih d u', ih d (u' + 2)]
      have hsum1 : d + (u' + 2) = (d + u') + 2 := by omega
      have hsum2 : d + (u' + 1) = (d + u') + 1 := by omega
      rw [hsum1, hsum2]
      exact (ballotMult_rec_succ L (d + u')).symm

private lemma hsInner_R_du_orth (L d u d' u' : ℕ) (hne : (d, u) ≠ (d', u')) :
    hsInner (R_du L d u) (R_du L d' u') = 0 := by
  unfold hsInner
  have hzero : ∀ c' c : SpinConf L, R_du L d u c' c * R_du L d' u' c' c = 0 := by
    intro c' c
    rw [R_du_apply, R_du_apply]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.1) hne
    · ring
    · ring
    · ring
  simp [hzero]

private lemma hsInner_R_du_self (L d u : ℕ) (hd : 1 ≤ d) :
    hsInner (R_du L d u) (R_du L d u) = (ballotMult L (d + u) : ℝ) / (2 : ℝ) ^ L := by
  unfold hsInner
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ c : SpinConf L,
      (∑ c' : SpinConf L, R_du L d u c' c * R_du L d u c' c) =
        if crystalCounts c = (d, u) then (1 : ℝ) else 0 := by
    intro c
    by_cases hdu : crystalCounts c = (d, u)
    · have hne_none : crystalRaiseIdx (List.ofFn c) ≠ none := by
        intro hnone
        have h0 := (crystalRaiseIdx_none_iff (List.ofFn c)).mp hnone
        change (crystalCounts c).1 = 0 at h0
        rw [hdu] at h0
        omega
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne_none
      have hilt : i < L := by
        rcases crystalRaiseIdxAux_spec (List.ofFn c) 0 0 none (fun _ hk => by cases hk) i hi with
          ⟨hl, _⟩ | ⟨_, hlt, _, _, _⟩
        · cases hl
        · simpa using hlt
      have hraise : crystalRaise c = some (Function.update c ⟨i, hilt⟩ true) := by
        simp [crystalRaise, hi, hilt]
      rw [Finset.sum_eq_single (Function.update c ⟨i, hilt⟩ true)]
      · simp [R_du_apply, hdu, hraise]
      · intro c' _ hc'
        simp [R_du_apply, hdu, hraise, Ne.symm hc']
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp [R_du_apply, hdu]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  exact_mod_cast card_crystalCounts_eq_ballotMult L d u

private lemma hsInner_sigmaPlus_R_du (L x d u : ℕ)
    (hx1 : 1 ≤ x) (hxL : x ≤ L) (hd : 1 ≤ d) :
    hsInner (sigmaPlus L x) (R_du L d u) =
      ((ballotMult (x - 1) (d - 1) * ballotMult (L - x) u : ℕ) : ℝ) / (2 : ℝ) ^ L := by
  unfold hsInner
  congr 1
  rw [Finset.sum_comm]
  have hx : 1 ≤ x ∧ x ≤ L := ⟨hx1, hxL⟩
  let idx : Fin L := ⟨x - 1, by omega⟩
  have hinner : ∀ c : SpinConf L,
      (∑ c' : SpinConf L, sigmaPlus L x c' c * R_du L d u c' c) =
        if crystalCounts c = (d, u) ∧ crystalRaiseIdx (List.ofFn c) = some (x - 1)
        then (1 : ℝ) else 0 := by
    intro c
    by_cases hcond : crystalCounts c = (d, u) ∧ crystalRaiseIdx (List.ofFn c) = some (x - 1)
    · have hc_false : c idx = false := by
        have hspec := (crystalRaiseIdx_eq_some_iff (List.ofFn c) (x - 1) (by simp; omega)).mp hcond.2
        have hget := hspec.1
        rw [List.getElem?_eq_getElem (by simp; omega)] at hget
        simpa [idx] using Option.some.inj hget
      have hraise : crystalRaise c = some (Function.update c idx true) := by
        have hlt : x - 1 < L := by omega
        simp [crystalRaise, hcond.2, hlt, idx]
      rw [Finset.sum_eq_single (Function.update c idx true)]
      · simp [sigmaPlus, hx, idx, hc_false, R_du_apply, hcond.1, hraise, hcond.2]
      · intro c' _ hc'
        have hne : c' ≠ Function.update c idx true := hc'
        simp [sigmaPlus, hx, idx, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hcond, ite_false]
      apply Finset.sum_eq_zero
      intro c' _
      rw [R_du_apply]
      unfold sigmaPlus
      simp only [hx]
      by_cases h1 : c idx = false ∧ c' = Function.update c idx true
      · by_cases h2 : crystalCounts c = (d, u) ∧ crystalRaise c = some c'
        · exfalso
          apply hcond
          refine ⟨h2.1, ?_⟩
          have hraise := h2.2
          unfold crystalRaise at hraise
          cases hidx : crystalRaiseIdx (List.ofFn c) with
          | none => rw [hidx] at hraise; cases hraise
          | some j =>
            rw [hidx] at hraise
            dsimp only at hraise
            split_ifs at hraise with hj
            · have hupd : Function.update c ⟨j, hj⟩ true = Function.update c idx true := by
                have hval := Option.some.inj hraise
                exact hval.trans h1.2
              by_contra hne
              have hne_fin : (⟨j, hj⟩ : Fin L) ≠ idx := by
                intro heq; exact hne (congrArg some (congrArg Fin.val heq))
              have hfalse_j : c ⟨j, hj⟩ = false := by
                have hspec := (crystalRaiseIdx_eq_some_iff (List.ofFn c) j (by simp; exact hj)).mp hidx
                have hget := hspec.1
                rw [List.getElem?_eq_getElem (by simp; exact hj)] at hget
                simpa using Option.some.inj hget
              have heval := congrFun hupd ⟨j, hj⟩
              simp [Function.update, hne_fin, hfalse_j] at heval
        · simp [h2]
      · simp [idx, h1]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  -- Bijection between valid configs c and (pref : SpinConf (x-1)) × (suff : SpinConf (L-x))
  have hbij :
      (Finset.univ.filter (fun c : SpinConf L =>
        crystalCounts c = (d, u) ∧ crystalRaiseIdx (List.ofFn c) = some (x - 1))).card =
      (Finset.univ.filter (fun p : SpinConf (x - 1) => crystalCounts p = (d - 1, 0))).card *
      (Finset.univ.filter (fun s : SpinConf (L - x) => crystalCounts s = (0, u))).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun c _ =>
        ((fun i : Fin (x - 1) => c ⟨i.1, by omega⟩),
         (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩))) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hc ⊢
      have hspec := (crystalRaiseIdx_eq_some_iff (List.ofFn c) (x - 1) (by simp; omega)).mp hc.2
      have htake : (List.ofFn c).take (x - 1) = List.ofFn (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2; simp
      have hdrop : (List.ofFn c).drop (x - 1 + 1) = List.ofFn (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro j h1 h2
          simp only [List.getElem_drop, List.getElem_ofFn]
          congr 1; apply Fin.ext; dsimp; omega
      have hpref_u : (crystalCounts (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩)).2 = 0 := by
        unfold crystalCounts; rw [← htake]; exact hspec.2.1
      have hsuff_d : (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).1 = 0 := by
        unfold crystalCounts; rw [← hdrop]; exact hspec.2.2
      have hw : List.ofFn c =
          List.ofFn (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩) ++
            [false] ++
          List.ofFn (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩) := by
        rw [← htake, ← hdrop]
        have h1 : List.ofFn c = (List.ofFn c).take (x - 1) ++ (List.ofFn c).drop (x - 1) :=
          (List.take_append_drop (x - 1) (List.ofFn c)).symm
        have h2 : (List.ofFn c).drop (x - 1) = false :: (List.ofFn c).drop (x - 1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          have hget := hspec.1
          rw [List.getElem?_eq_getElem (by simp; omega)] at hget
          rw [Option.some.inj hget]
        rw [h2] at h1
        simpa [List.append_assoc] using h1
      have htot : crystalCounts c =
          ((crystalCounts (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩)).1 + 1,
           (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).2) := by
        unfold crystalCounts
        rw [hw, List.append_assoc, crystalCountsList_append_of_snd_zero _ _ hpref_u]
        have hstep : crystalCountsList ([false] ++
            List.ofFn (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)) =
            (1 + (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).1,
             (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).2) := by
          unfold crystalCounts crystalCountsList
          simp only [List.cons_append, List.nil_append, List.foldl_cons, crystalStep,
            Bool.false_eq_true, ite_false, ite_true]
          have hshift := foldl_crystalStep_fst_shift
            (List.ofFn (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)) 1 0 0
          simp only [Nat.add_zero] at hshift
          exact hshift
        rw [hstep]
        change ((crystalCounts (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩)).1 +
            (1 + (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).1),
          (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).2) = _
        rw [hsuff_d]
        exact Prod.ext (by simp [crystalCounts]) (by simp [crystalCounts])
      rw [hc.1] at htot
      have hd_eq : (crystalCounts (fun i : Fin (x - 1) => c ⟨i.1, by omega⟩)).1 = d - 1 := by
        have := (Prod.mk.inj htot).1; omega
      have hu_eq : (crystalCounts (fun j : Fin (L - x) => c ⟨x + j.1, by omega⟩)).2 = u :=
        (Prod.mk.inj htot).2.symm
      exact ⟨Prod.ext hd_eq hpref_u, Prod.ext hsuff_d hu_eq⟩
    · intro c1 hc1 c2 hc2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      have hspec1 := (crystalRaiseIdx_eq_some_iff (List.ofFn c1) (x - 1) (by simp; omega)).mp hc1.2
      have hspec2 := (crystalRaiseIdx_eq_some_iff (List.ofFn c2) (x - 1) (by simp; omega)).mp hc2.2
      have h1_false : c1 ⟨x - 1, by omega⟩ = false := by
        have hget := hspec1.1
        rw [List.getElem?_eq_getElem (by simp; omega)] at hget
        simpa using Option.some.inj hget
      have h2_false : c2 ⟨x - 1, by omega⟩ = false := by
        have hget := hspec2.1
        rw [List.getElem?_eq_getElem (by simp; omega)] at hget
        simpa using Option.some.inj hget
      ext ⟨k, hk⟩
      by_cases hlt : k < x - 1
      · exact congrFun (Prod.mk.inj heq).1 ⟨k, hlt⟩
      · by_cases heqk : k = x - 1
        · subst heqk; rw [h1_false, h2_false]
        · have hgt : x ≤ k := by omega
          have hsub : x + (k - x) = k := by omega
          have h := congrFun (Prod.mk.inj heq).2 ⟨k - x, by omega⟩
          simpa [hsub] using h
    · intro ⟨p, s⟩ hps
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hps
      let c : SpinConf L := fun ⟨k, hk⟩ =>
        if h1 : k < x - 1 then p ⟨k, h1⟩
        else if h2 : k = x - 1 then false
        else s ⟨k - x, by omega⟩
      have htake : (List.ofFn c).take (x - 1) = List.ofFn p := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          have hi : i < x - 1 := by simp at h2; exact h2
          simp [c, hi]
      have hdrop : (List.ofFn c).drop (x - 1 + 1) = List.ofFn s := by
        apply List.ext_getElem
        · simp; omega
        · intro j h1 h2
          simp only [List.getElem_drop, List.getElem_ofFn, c]
          have hnot1 : ¬ (x - 1 + 1 + j < x - 1) := by omega
          have hnot2 : ¬ (x - 1 + 1 + j = x - 1) := by omega
          simp only [hnot1, dite_false, hnot2]
          congr 1; apply Fin.ext; dsimp; omega
      have hget : (List.ofFn c)[x - 1]? = some false := by
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp [c]
      have hpref_u : (crystalCountsList ((List.ofFn c).take (x - 1))).2 = 0 := by
        rw [htake]; change (crystalCounts p).2 = 0; rw [hps.1]
      have hsuff_d : (crystalCountsList ((List.ofFn c).drop (x - 1 + 1))).1 = 0 := by
        rw [hdrop]; change (crystalCounts s).1 = 0; rw [hps.2]
      have hidx : crystalRaiseIdx (List.ofFn c) = some (x - 1) :=
        (crystalRaiseIdx_eq_some_iff (List.ofFn c) (x - 1) (by simp; omega)).mpr
          ⟨hget, hpref_u, hsuff_d⟩
      have hw : List.ofFn c = List.ofFn p ++ [false] ++ List.ofFn s := by
        rw [← htake, ← hdrop]
        have h1 : List.ofFn c = (List.ofFn c).take (x - 1) ++ (List.ofFn c).drop (x - 1) :=
          (List.take_append_drop (x - 1) (List.ofFn c)).symm
        have h2 : (List.ofFn c).drop (x - 1) = false :: (List.ofFn c).drop (x - 1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          rw [List.getElem?_eq_getElem (by simp; omega)] at hget
          rw [Option.some.inj hget]
        rw [h2] at h1
        simpa [List.append_assoc] using h1
      have hcnt : crystalCounts c = (d, u) := by
        unfold crystalCounts
        rw [hw, List.append_assoc, crystalCountsList_append_of_snd_zero _ _ (by
          change (crystalCounts p).2 = 0; rw [hps.1])]
        have hstep : crystalCountsList ([false] ++ List.ofFn s) =
            (1 + (crystalCounts s).1, (crystalCounts s).2) := by
          unfold crystalCounts crystalCountsList
          simp only [List.cons_append, List.nil_append, List.foldl_cons, crystalStep,
            Bool.false_eq_true, ite_false, ite_true]
          have hshift := foldl_crystalStep_fst_shift (List.ofFn s) 1 0 0
          simp only [Nat.add_zero] at hshift
          exact hshift
        rw [hstep]
        change ((crystalCounts p).1 + (1 + (crystalCounts s).1), (crystalCounts s).2) = (d, u)
        rw [hps.1, hps.2]
        ext
        · simp; omega
        · simp
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcnt, hidx⟩
      · apply Prod.ext
        · ext i; simp [c, i.isLt]
        · ext i
          simp only [c]
          have hnot1 : ¬ (x + i.1 < x - 1) := by omega
          have hnot2 : ¬ (x + i.1 = x - 1) := by omega
          simp only [hnot1, dite_false, hnot2]
          congr 1; apply Fin.ext; dsimp; omega
  rw [hbij, card_crystalCounts_eq_ballotMult, card_crystalCounts_eq_ballotMult]
  simp only [Nat.add_zero, Nat.zero_add]

private lemma hsInner_symm {L : ℕ} (A B : SpinConf L → SpinConf L → ℝ) :
    hsInner A B = hsInner B A := by
  unfold hsInner
  congr 1
  apply Finset.sum_congr rfl; intro c' _
  apply Finset.sum_congr rfl; intro c _
  ring

private lemma hsInner_self_nonneg {L : ℕ} (A : SpinConf L → SpinConf L → ℝ) :
    0 ≤ hsInner A A := by
  unfold hsInner
  apply div_nonneg
  · apply Finset.sum_nonneg; intro c' _
    apply Finset.sum_nonneg; intro c _
    exact mul_self_nonneg _
  · positivity

private lemma hsInner_sub_left {L : ℕ} (A B C : SpinConf L → SpinConf L → ℝ) :
    hsInner (fun c' c => A c' c - B c' c) C = hsInner A C - hsInner B C := by
  unfold hsInner
  rw [← sub_div]
  congr 1
  simp_rw [sub_mul, Finset.sum_sub_distrib]

private lemma hsInner_sub_right {L : ℕ} (A B C : SpinConf L → SpinConf L → ℝ) :
    hsInner A (fun c' c => B c' c - C c' c) = hsInner A B - hsInner A C := by
  rw [hsInner_symm, hsInner_sub_left, hsInner_symm B A, hsInner_symm C A]

private lemma hsInner_sum_left {L : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SpinConf L → SpinConf L → ℝ) (B : SpinConf L → SpinConf L → ℝ) :
    hsInner (fun c' c => ∑ i ∈ S, F i c' c) B = ∑ i ∈ S, hsInner (F i) B := by
  unfold hsInner
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  calc ∑ c' : SpinConf L, ∑ c : SpinConf L, ∑ i ∈ S, F i c' c * B c' c
      = ∑ c' : SpinConf L, ∑ i ∈ S, ∑ c : SpinConf L, F i c' c * B c' c := by
          apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ c' : SpinConf L, ∑ c : SpinConf L, F i c' c * B c' c := Finset.sum_comm

private lemma hsInner_smul_left {L : ℕ} (a : ℝ) (A B : SpinConf L → SpinConf L → ℝ) :
    hsInner (fun c' c => a * A c' c) B = a * hsInner A B := by
  unfold hsInner
  rw [mul_div_assoc']
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Theorem 2 (orthogonal-charge Mazur-Suzuki identification):
For all `L ≥ 1` and `1 ≤ x ≤ L`, the crystal-sector charges `R_{d,u} = ẽ P_{d,u}` are
mutually Hilbert-Schmidt orthogonal, have exact norms `2^{-L} m_{(d+u)/2}^{(L)}` and
overlaps `2^{-L} m_{(d-1)/2}^{(x-1)} m_{u/2}^{(L-x)}` with `σ_x⁺`, their orthogonal-charge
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
  have _ := hL
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have horth : ∀ d u d' u', (d, u) ≠ (d', u') → hsInner (R_du L d u) (R_du L d' u') = 0 :=
    hsInner_R_du_orth L
  have hnorm : ∀ d u, 1 ≤ d →
      hsInner (R_du L d u) (R_du L d u) = (ballotMult L (d + u) : ℝ) / (2 : ℝ) ^ L :=
    hsInner_R_du_self L
  have hov : ∀ d u, 1 ≤ d →
      hsInner (sigmaPlus L x) (R_du L d u) =
        ((ballotMult (x - 1) (d - 1) * ballotMult (L - x) u : ℕ) : ℝ) / (2 : ℝ) ^ L :=
    fun d u hd => hsInner_sigmaPlus_R_du L x d u hx1 hxL hd
  have hBsec_eq : B_sec L x =
      ∑ d ∈ Finset.Icc 1 x, ∑ u ∈ Finset.range (L - x + 1),
        (hsInner (sigmaPlus L x) (R_du L d u)) ^ 2 / hsInner (R_du L d u) (R_du L d u) := by
    unfold B_sec
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd_mem
    have hd : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu_mem
    rw [hov d u hd, hnorm d u hd]
    by_cases hpar : (d - 1) % 2 = (x - 1) % 2 ∧ u % 2 = (L - x) % 2
    · simp only [hpar, and_self, ite_true]
      by_cases hb0 : (ballotMult L (d + u) : ℝ) = 0
      · simp [hb0]
      · field_simp [h2L.ne', hb0]
    · simp only [hpar, ite_false, zero_div]
      have hzero_num : ballotMult (x - 1) (d - 1) * ballotMult (L - x) u = 0 := by
        by_cases h1 : (d - 1) % 2 = (x - 1) % 2
        · have h2 : u % 2 ≠ (L - x) % 2 := fun h2 => hpar ⟨h1, h2⟩
          have hm : ballotMult (L - x) u = 0 := by
            unfold ballotMult
            have hcond : ¬ (u ≤ L - x ∧ (L - x - u) % 2 = 0) := by omega
            simp only [hcond, ite_false]
          simp [hm]
        · have hm : ballotMult (x - 1) (d - 1) = 0 := by
            unfold ballotMult
            have hcond : ¬ (d - 1 ≤ x - 1 ∧ (x - 1 - (d - 1)) % 2 = 0) := by omega
            simp only [hcond, ite_false]
          simp [hm]
      simp [hzero_num]
  refine ⟨horth, hnorm, hov, hBsec_eq, ?_⟩
  intro Abar hAbar
  rw [hBsec_eq]
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 x) ×ˢ (Finset.range (L - x + 1))
  let coeff : ℕ × ℕ → ℝ := fun p =>
    hsInner Abar (R_du L p.1 p.2) / hsInner (R_du L p.1 p.2) (R_du L p.1 p.2)
  let proj : SpinConf L → SpinConf L → ℝ := fun c' c =>
    ∑ p ∈ S, coeff p * R_du L p.1 p.2 c' c
  have hnonneg : 0 ≤ hsInner (fun c' c => Abar c' c - proj c' c)
      (fun c' c => Abar c' c - proj c' c) :=
    hsInner_self_nonneg _
  have hcross : hsInner proj Abar =
      ∑ p ∈ S, (hsInner Abar (R_du L p.1 p.2)) ^ 2 / hsInner (R_du L p.1 p.2) (R_du L p.1 p.2) := by
    change hsInner (fun c' c => ∑ p ∈ S, coeff p * R_du L p.1 p.2 c' c) Abar = _
    rw [hsInner_sum_left]
    apply Finset.sum_congr rfl
    intro p _
    rw [hsInner_smul_left, hsInner_symm (R_du L p.1 p.2) Abar]
    dsimp [coeff]
    ring
  have hproj_norm : hsInner proj proj =
      ∑ p ∈ S, (hsInner Abar (R_du L p.1 p.2)) ^ 2 / hsInner (R_du L p.1 p.2) (R_du L p.1 p.2) := by
    change hsInner (fun c' c => ∑ p ∈ S, coeff p * R_du L p.1 p.2 c' c) proj = _
    rw [hsInner_sum_left]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hsInner_smul_left, hsInner_symm (R_du L p.1 p.2) proj]
    change coeff p * hsInner (fun c' c => ∑ q ∈ S, coeff q * R_du L q.1 q.2 c' c) (R_du L p.1 p.2) = _
    rw [hsInner_sum_left]
    rw [Finset.sum_eq_single p]
    · rw [hsInner_smul_left]
      dsimp [coeff]
      by_cases h0 : hsInner (R_du L p.1 p.2) (R_du L p.1 p.2) = 0
      · simp [h0]
      · field_simp [h0]
    · intro q _ hqp
      rw [hsInner_smul_left, horth q.1 q.2 p.1 p.2 (by
        intro heq; exact hqp (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)), mul_zero]
    · intro hnot; exact absurd hp hnot
  have hexpand : hsInner (fun c' c => Abar c' c - proj c' c) (fun c' c => Abar c' c - proj c' c) =
      hsInner Abar Abar -
        ∑ p ∈ S, (hsInner Abar (R_du L p.1 p.2)) ^ 2 / hsInner (R_du L p.1 p.2) (R_du L p.1 p.2) := by
    rw [hsInner_sub_left, hsInner_sub_right, hsInner_sub_right, hsInner_symm Abar proj,
      hcross, hproj_norm]
    ring
  rw [hexpand] at hnonneg
  have hsum_eq :
      (∑ d ∈ Finset.Icc 1 x, ∑ u ∈ Finset.range (L - x + 1),
        (hsInner (sigmaPlus L x) (R_du L d u)) ^ 2 / hsInner (R_du L d u) (R_du L d u)) =
      ∑ p ∈ S, (hsInner Abar (R_du L p.1 p.2)) ^ 2 / hsInner (R_du L p.1 p.2) (R_du L p.1 p.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd_mem
    have hd : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
    apply Finset.sum_congr rfl
    intro u _
    rw [hAbar d u hd]
  linarith

/-! ## Section 6: Theorem 2 large-`L` center scaling (`L² B_sec(L, L/2) → C_sec`) -/

section CrystalAsymptotics

open MeasureTheory Filter Topology Set

/-- Limiting 2D kernel `F(x₁, x₂)` for `L² B_sec(L, L/2)` on `(0, ∞)²`. -/
private noncomputable def crystalKernel (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then
    (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
      (p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2)) *
      Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2)
  else 0

private lemma crystalKernel_nonneg (p : ℝ × ℝ) : 0 ≤ crystalKernel p := by
  unfold crystalKernel
  split_ifs with h
  · have hsum : 0 < p.1 + p.2 := by linarith
    positivity
  · exact le_rfl

/-- Elementary Gaussian fourth moment on `(0, ∞)`: `∫₀^∞ x⁴ exp(-a x²) dx = 3√π / (8 a² √a)`. -/
private lemma integral_pow_four_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-a * x ^ 2) =
      3 * Real.sqrt Real.pi / (8 * a ^ 2 * Real.sqrt a) := by
  let f : ℝ → ℝ := fun x => -(x ^ 3 / (2 * a) + 3 * x / (4 * a ^ 2)) * Real.exp (-a * x ^ 2)
  let f' : ℝ → ℝ := fun x => (x ^ 4 - 3 / (4 * a ^ 2)) * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3 / (2 * a) + 3 * x / (4 * a ^ 2)))
        (-(3 * x ^ 2 / (2 * a) + 3 / (4 * a ^ 2))) x := by
      have ha1 : HasDerivAt (fun x : ℝ => x ^ 3 / (2 * a)) (3 * x ^ 2 / (2 * a)) x := by
        simpa using (hasDerivAt_pow 3 x).div_const (2 * a)
      have ha2 : HasDerivAt (fun x : ℝ => 3 * x / (4 * a ^ 2)) (3 / (4 * a ^ 2)) x := by
        simpa using ((hasDerivAt_id x).const_mul 3).div_const (4 * a ^ 2)
      exact (ha1.add ha2).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := by
      have hsq : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-a)
      exact hsq.exp
    have hprod := h1.mul h2
    convert hprod using 1
    dsimp only [f']
    field_simp [ha.ne']
    ring
  have hint_g : IntegrableOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr ha)
  have hint_x4 : IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-a * x ^ 2)) (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (16 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2)) (Ioi 0) :=
      (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by linarith)).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hhalf : (a / 4 * x ^ 2) ^ 2 ≤ Real.exp (a / 2 * x ^ 2) := by
      have h' : a / 4 * x ^ 2 ≤ Real.exp (a / 4 * x ^ 2) :=
        le_trans (by linarith) (Real.add_one_le_exp (a / 4 * x ^ 2))
      have hsq' := pow_le_pow_left₀ (by positivity) h' 2
      have hpow' : (Real.exp (a / 4 * x ^ 2)) ^ 2 = Real.exp (a / 2 * x ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [hpow'] at hsq'
    have h1 : x ^ 4 ≤ (16 / a ^ 2) * Real.exp (a / 2 * x ^ 2) := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      have hsq : a ^ 2 / 16 * x ^ 4 ≤ Real.exp (a / 2 * x ^ 2) := by linarith
      calc x ^ 4 = (16 / a ^ 2) * (a ^ 2 / 16 * x ^ 4) := by field_simp [ha2.ne']
        _ ≤ (16 / a ^ 2) * Real.exp (a / 2 * x ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : Real.exp (a / 2 * x ^ 2) * Real.exp (-a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x ^ 4 * Real.exp (-a * x ^ 2)
        ≤ ((16 / a ^ 2) * Real.exp (a / 2 * x ^ 2)) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (16 / a ^ 2) * (Real.exp (a / 2 * x ^ 2) * Real.exp (-a * x ^ 2)) := by ring
      _ = (16 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by rw [h2]
  have hint_f' : IntegrableOn f' (Ioi 0) := by
    have heq : f' = fun x => x ^ 4 * Real.exp (-a * x ^ 2) - (3 / (4 * a ^ 2)) * Real.exp (-a * x ^ 2) := by
      ext x; dsimp [f']; ring
    rw [heq]
    exact hint_x4.sub (hint_g.const_mul _)
  have htend : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => (16 / a ^ 3) / x) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (4 / a))] with x hx
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hxa : 4 / a ≤ x := le_trans (le_max_right _ _) hx
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_eq_abs]
      dsimp only [f]
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      have hexp_ge : (a * x ^ 2 / 2) ^ 2 ≤ Real.exp (a * x ^ 2) := by
        have h' : a * x ^ 2 / 2 ≤ Real.exp (a * x ^ 2 / 2) :=
          le_trans (by linarith) (Real.add_one_le_exp (a * x ^ 2 / 2))
        have hsq' := pow_le_pow_left₀ (by positivity) h' 2
        have hpow' : (Real.exp (a * x ^ 2 / 2)) ^ 2 = Real.exp (a * x ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [hpow'] at hsq'
      have hexp_inv : Real.exp (-a * x ^ 2) ≤ 4 / (a ^ 2 * x ^ 4) := by
        rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg]
        have hpos : 0 < (a * x ^ 2 / 2) ^ 2 := by positivity
        have h1 : (Real.exp (a * x ^ 2))⁻¹ ≤ ((a * x ^ 2 / 2) ^ 2)⁻¹ :=
          inv_anti₀ hpos hexp_ge
        convert h1 using 1
        field_simp [ha.ne', hx_pos.ne']
        ring
      have hpoly : x ^ 3 / (2 * a) + 3 * x / (4 * a ^ 2) ≤ 4 * x ^ 3 / a := by
        have hax : 4 ≤ a * x := by
          have := mul_le_mul_of_nonneg_left hxa ha.le
          rwa [mul_div_cancel₀ _ ha.ne'] at this
        have h1 : 3 * x / (4 * a ^ 2) ≤ 3 * x ^ 3 / a := by
          rw [div_le_div_iff₀ (by positivity) ha]
          have hax2 : 4 * x ≤ a * x ^ 2 := by nlinarith
          have hax3 : 1 ≤ a * x ^ 2 := by nlinarith
          nlinarith [sq_nonneg x]
        have h2 : x ^ 3 / (2 * a) ≤ x ^ 3 / a :=
          div_le_div_of_nonneg_left (by positivity) ha (by linarith)
        calc x ^ 3 / (2 * a) + 3 * x / (4 * a ^ 2)
            ≤ x ^ 3 / a + 3 * x ^ 3 / a := add_le_add h2 h1
          _ = 4 * x ^ 3 / a := by ring
      calc (x ^ 3 / (2 * a) + 3 * x / (4 * a ^ 2)) * Real.exp (-a * x ^ 2)
          ≤ (4 * x ^ 3 / a) * (4 / (a ^ 2 * x ^ 4)) :=
            mul_le_mul hpoly hexp_inv (Real.exp_pos _).le (by positivity)
        _ = (16 / a ^ 3) / x := by field_simp [ha.ne', hx_pos.ne']; ring
    · simpa using (tendsto_const_nhds.div_atTop tendsto_id)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' htend
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  have heq : (∫ x in Ioi (0 : ℝ), f' x) =
      (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-a * x ^ 2)) -
      (3 / (4 * a ^ 2)) * (∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2)) := by
    have hfun : f' = fun x => x ^ 4 * Real.exp (-a * x ^ 2) - (3 / (4 * a ^ 2)) * Real.exp (-a * x ^ 2) := by
      ext x; dsimp [f']; ring
    rw [hfun, integral_sub hint_x4 (hint_g.const_mul _), integral_const_mul]
  rw [heq] at hftc
  have hg := integral_gaussian_Ioi a
  rw [hg] at hftc
  have hsqrt : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi / Real.sqrt a :=
    Real.sqrt_div Real.pi_pos.le a
  rw [hsqrt] at hftc
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsub0 : ∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-a * x ^ 2) =
      3 / (4 * a ^ 2) * (Real.sqrt Real.pi / Real.sqrt a / 2) := by linarith
  rw [hsub0]
  field_simp [ha.ne', hsqa]
  ring

/-- Exact 1D rational-algebraic integral arising from `x₂ = t x₁`:
`∫₀^∞ 32 t² / ((1 + t) (3 - 2t + 3t²)^(5/2)) dt = (π / 6) * C_sec`. -/
private lemma integral_t_rational_eq :
    ∫ t in Ioi (0 : ℝ),
      32 * t ^ 2 / ((1 + t) * (3 - 2 * t + 3 * t ^ 2) ^ (2 : ℕ) * Real.sqrt (3 - 2 * t + 3 * t ^ 2)) =
      (Real.sqrt 3 + (3 / Real.sqrt 2) * Real.log (Real.sqrt 3 + Real.sqrt 2)) / 6 := by
  let Q : ℝ → ℝ := fun t => 3 - 2 * t + 3 * t ^ 2
  let w : ℝ → ℝ := fun t => (1 - t) / Real.sqrt (Q t)
  let H : ℝ → ℝ := fun u =>
    -(3 / 2 : ℝ) * u ^ 3 + (3 / 4 : ℝ) * u +
      (1 / (8 * Real.sqrt 2)) * Real.log ((1 + Real.sqrt 2 * u) / (1 - Real.sqrt 2 * u))
  let F : ℝ → ℝ := fun t => -H (w t)
  let F' : ℝ → ℝ := fun t =>
    32 * t ^ 2 / ((1 + t) * (Q t) ^ 2 * Real.sqrt (Q t))
  have hQ_pos : ∀ t : ℝ, 0 < Q t := by
    intro t; dsimp only [Q]; nlinarith [sq_nonneg (t - 1 / 3)]
  have hQ_ge : ∀ t : ℝ, 8 / 3 ≤ Q t := by
    intro t; dsimp only [Q]; nlinarith [sq_nonneg (t - 1 / 3)]
  have hw_sq_lt : ∀ t : ℝ, 0 ≤ t → 2 * (w t) ^ 2 < 1 := by
    intro t ht
    dsimp only [w]
    rw [div_pow, Real.sq_sqrt (hQ_pos t).le]
    have h1 : 2 * (1 - t) ^ 2 < Q t := by dsimp only [Q]; nlinarith
    have := (div_lt_one (hQ_pos t)).mpr h1
    linarith [mul_div_assoc (2 : ℝ) ((1 - t) ^ 2) (Q t)]
  have hw_abs_lt : ∀ t : ℝ, 0 ≤ t → |Real.sqrt 2 * w t| < 1 := by
    intro t ht
    rw [abs_lt]
    have hsq : (Real.sqrt 2 * w t) ^ 2 < 1 ^ 2 := by
      have h := hw_sq_lt t ht
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have h1 : |Real.sqrt 2 * w t| < 1 := by
      nlinarith [sq_abs (Real.sqrt 2 * w t), abs_nonneg (Real.sqrt 2 * w t)]
    exact abs_lt.mp h1
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have hQt : 0 < Q t := hQ_pos t
    have hsqQ : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQt
    have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    have hQ_deriv : HasDerivAt Q (-2 + 6 * t) t := by
      dsimp only [Q]
      have h1 : HasDerivAt (fun x : ℝ => (3 : ℝ) - 2 * x) (-2) t := by
        convert (hasDerivAt_const t (3 : ℝ)).sub ((hasDerivAt_id' t).const_mul (2 : ℝ)) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
      convert h1.add h2 using 1; ring
    have hsq_deriv : HasDerivAt (fun x => Real.sqrt (Q x)) ((-2 + 6 * t) / (2 * Real.sqrt (Q t))) t := by
      have hfun : (fun x => Real.sqrt (Q x)) = fun x => (Q x) ^ ((1 : ℝ) / 2) :=
        funext fun x => Real.sqrt_eq_rpow (Q x)
      rw [hfun]
      have hpow : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * (Q t) ^ (((1 : ℝ) / 2) - 1)) (Q t) :=
        Real.hasDerivAt_rpow_const (Or.inl hQt.ne')
      have hcomp : HasDerivAt (fun x => (Q x) ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * (Q t) ^ (((1 : ℝ) / 2) - 1) * (-2 + 6 * t)) t :=
        hpow.comp t hQ_deriv
      convert hcomp using 1
      have hrp : (Q t) ^ (((1 : ℝ) / 2) - 1) = (Real.sqrt (Q t))⁻¹ := by
        rw [show ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hQt.le,
          ← Real.sqrt_eq_rpow]
      rw [hrp]; ring
    have hw_deriv : HasDerivAt w (-2 * (1 + t) / (Q t * Real.sqrt (Q t))) t := by
      have hnum : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
      have hq := hnum.div hsq_deriv hsqQ.ne'
      convert hq using 1
      have hsq3 : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt hQt.le
      field_simp [hsqQ.ne', hQt.ne']
      rw [hsq3]
      dsimp only [Q]; ring
    set u := w t
    have hu_lt : |Real.sqrt 2 * u| < 1 := hw_abs_lt t (mem_Ici.mp ht)
    have h1pu : 0 < 1 + Real.sqrt 2 * u := by linarith [(abs_lt.mp hu_lt).1]
    have h1mu : 0 < 1 - Real.sqrt 2 * u := by linarith [(abs_lt.mp hu_lt).2]
    have hH_deriv : HasDerivAt H ((1 - 3 * u ^ 2) ^ 2 / (1 - 2 * u ^ 2)) u := by
      have hp1 : HasDerivAt (fun v : ℝ => -(3 / 2 : ℝ) * v ^ 3 + (3 / 4 : ℝ) * v)
          (-(9 / 2 : ℝ) * u ^ 2 + 3 / 4) u := by
        have ha := ((hasDerivAt_pow 3 u).const_mul (-(3 / 2 : ℝ)))
        have hb := ((hasDerivAt_id' u).const_mul (3 / 4 : ℝ))
        convert ha.add hb using 1; norm_num; ring
      have hquot : HasDerivAt (fun v : ℝ => (1 + Real.sqrt 2 * v) / (1 - Real.sqrt 2 * v))
          (2 * Real.sqrt 2 / (1 - Real.sqrt 2 * u) ^ 2) u := by
        have h1 : HasDerivAt (fun v : ℝ => 1 + Real.sqrt 2 * v) (Real.sqrt 2) u := by
          convert (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id' u).const_mul (Real.sqrt 2)) using 1
          ring
        have h2 : HasDerivAt (fun v : ℝ => 1 - Real.sqrt 2 * v) (-Real.sqrt 2) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul (Real.sqrt 2)) using 1
          ring
        convert h1.div h2 h1mu.ne' using 1; ring
      have hlog : HasDerivAt (fun v : ℝ => Real.log ((1 + Real.sqrt 2 * v) / (1 - Real.sqrt 2 * v)))
          ((2 * Real.sqrt 2 / (1 - Real.sqrt 2 * u) ^ 2) / ((1 + Real.sqrt 2 * u) / (1 - Real.sqrt 2 * u))) u :=
        hquot.log (div_pos h1pu h1mu).ne'
      have hterm := hlog.const_mul (1 / (8 * Real.sqrt 2))
      convert hp1.add hterm using 1
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq2_pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hden : 1 - 2 * u ^ 2 ≠ 0 := by linarith [hw_sq_lt t (mem_Ici.mp ht)]
      field_simp [h1pu.ne', h1mu.ne', hsq2_pos, hden]
      ring_nf
      rw [hsq2]
      have hden' : 1 - u ^ 2 * 2 ≠ 0 := by intro h; apply hden; linarith
      field_simp [hden']
      ring
    have hcomp1 : HasDerivAt (H ∘ w)
        ((1 - 3 * u ^ 2) ^ 2 / (1 - 2 * u ^ 2) * (-2 * (1 + t) / (Q t * Real.sqrt (Q t)))) t :=
      hH_deriv.comp t hw_deriv
    have hcomp : HasDerivAt F
        (-((1 - 3 * u ^ 2) ^ 2 / (1 - 2 * u ^ 2) * (-2 * (1 + t) / (Q t * Real.sqrt (Q t))))) t :=
      hcomp1.neg
    convert hcomp using 1
    dsimp only [F', u, w]
    have hsq3 : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt hQt.le
    have h1m3 : 1 - 3 * ((1 - t) / Real.sqrt (Q t)) ^ 2 = 4 * t / Q t := by
      rw [div_pow, hsq3]; field_simp [hQt.ne']; dsimp only [Q]; ring
    have h1m2 : 1 - 2 * ((1 - t) / Real.sqrt (Q t)) ^ 2 = (1 + t) ^ 2 / Q t := by
      rw [div_pow, hsq3]; field_simp [hQt.ne']; dsimp only [Q]; ring
    rw [h1m3, h1m2]
    field_simp [hQt.ne', hsqQ.ne', h1t.ne']
    ring
  have hint_F' : IntegrableOn F' (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => (32 : ℝ) * ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
      have hbase : IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi (0 : ℝ)) := by
        refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(1 + t)⁻¹) (l := (0 : ℝ)) ?_ ?_ ?_ ?_
        · exact ((continuousAt_const.add continuousAt_id).inv₀
            (by norm_num)).neg.continuousWithinAt
        · intro x hx
          have hx1 : 1 + x ≠ 0 := by linarith [mem_Ioi.mp hx]
          have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
            convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) using 1; ring
          have hinv := (hadd.inv hx1).neg
          convert hinv using 1; ring
        · intro x hx; positivity
        · have htend : Tendsto (fun t : ℝ => -(1 + t)⁻¹) atTop (𝓝 (0 : ℝ)) := by
            have h1 : Tendsto (fun t : ℝ => (1 : ℝ) + t) atTop atTop :=
              tendsto_atTop_add_const_left atTop 1 tendsto_id
            simpa using (tendsto_inv_atTop_zero.comp h1).neg
          exact htend
      exact hbase.const_mul (32 : ℝ)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp only [F', Q]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hQt : 0 < Q t := hQ_pos t
    rw [Real.norm_of_nonneg (by dsimp [F']; positivity)]
    dsimp only [F']
    have hQ1 : 1 ≤ Q t := by linarith [hQ_ge t]
    have hsq1 : 1 ≤ Real.sqrt (Q t) := by
      rw [Real.le_sqrt (by norm_num) hQt.le]; linarith
    have hbound : t ^ 2 / ((1 + t) * (Q t) ^ 2 * Real.sqrt (Q t)) ≤ ((1 + t) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hstep1 : t ^ 2 ≤ Q t := by dsimp only [Q]; nlinarith [sq_nonneg (t - 1)]
      have hstep2 : (1 + t) ^ 2 ≤ (1 + t) * Q t * Real.sqrt (Q t) := by
        have hlt1 : 1 + t ≤ Q t := by dsimp only [Q]; nlinarith [sq_nonneg (t - 1)]
        have hlt2 : (1 + t) ^ 2 ≤ (1 + t) * Q t := by nlinarith
        have hlt3 : (1 + t) * Q t ≤ (1 + t) * Q t * Real.sqrt (Q t) :=
          le_mul_of_one_le_right (by positivity) hsq1
        linarith
      have hge1 : 1 ≤ (1 + t) * Q t * Real.sqrt (Q t) * ((1 + t) ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]; linarith
      calc t ^ 2 ≤ Q t := hstep1
        _ ≤ Q t * ((1 + t) * Q t * Real.sqrt (Q t) * ((1 + t) ^ 2)⁻¹) :=
            le_mul_of_one_le_right hQt.le hge1
        _ = ((1 + t) ^ 2)⁻¹ * ((1 + t) * Q t ^ 2 * Real.sqrt (Q t)) := by ring
    have h32 := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 32)
    simpa [mul_div_assoc] using h32
  have hw_tend : Tendsto w atTop (𝓝 (-(1 / Real.sqrt 3))) := by
    have hrew : ∀ᶠ t in atTop, w t = (1 / t - 1) / Real.sqrt (3 / t ^ 2 - 2 / t + 3) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [w, Q]
      have hsq : Real.sqrt (3 - 2 * t + 3 * t ^ 2) = t * Real.sqrt (3 / t ^ 2 - 2 / t + 3) := by
        calc Real.sqrt (3 - 2 * t + 3 * t ^ 2)
            = Real.sqrt (t ^ 2 * (3 / t ^ 2 - 2 / t + 3)) := by
                congr 1; field_simp [ht.ne']
          _ = Real.sqrt (t ^ 2) * Real.sqrt (3 / t ^ 2 - 2 / t + 3) :=
                Real.sqrt_mul (sq_nonneg t) _
          _ = t * Real.sqrt (3 / t ^ 2 - 2 / t + 3) := by rw [Real.sqrt_sq ht.le]
      rw [hsq]
      field_simp [ht.ne']
    rw [tendsto_congr' hrew]
    have ht1 : Tendsto (fun t : ℝ => (1 : ℝ) / t - 1) atTop (𝓝 ((0 : ℝ) - 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds
    have ht2 : Tendsto (fun t : ℝ => (3 : ℝ) / t ^ 2 - 2 / t + 3) atTop (𝓝 ((0 : ℝ) - 0 + 3)) := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      exact ((tendsto_const_nhds.div_atTop hsq).sub
        (tendsto_const_nhds.div_atTop tendsto_id)).add tendsto_const_nhds
    have ht3 : Tendsto (fun t : ℝ => Real.sqrt ((3 : ℝ) / t ^ 2 - 2 / t + 3)) atTop (𝓝 (Real.sqrt 3)) := by
      have ht2' : Tendsto (fun t : ℝ => (3 : ℝ) / t ^ 2 - 2 / t + 3) atTop (𝓝 3) := by
        simpa using ht2
      exact (Real.continuous_sqrt.tendsto 3).comp ht2'
    have hdiv := ht1.div ht3 (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa [Pi.div_def, neg_div] using hdiv
  have hH_cont : ContinuousAt H (-(1 / Real.sqrt 3)) := by
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hden : 1 - Real.sqrt 2 * (-(1 / Real.sqrt 3)) ≠ 0 := by
      have h1 : 0 < Real.sqrt 2 / Real.sqrt 3 := by positivity
      have h2 : Real.sqrt 2 * (-(1 / Real.sqrt 3)) = -(Real.sqrt 2 / Real.sqrt 3) := by ring
      linarith
    have hnum : (1 + Real.sqrt 2 * (-(1 / Real.sqrt 3))) / (1 - Real.sqrt 2 * (-(1 / Real.sqrt 3))) ≠ 0 := by
      apply ne_of_gt
      apply div_pos
      · have hlt : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h1 : Real.sqrt 2 / Real.sqrt 3 < 1 := (div_lt_one hsq3_pos).mpr hlt
        have h2 : Real.sqrt 2 * (-(1 / Real.sqrt 3)) = -(Real.sqrt 2 / Real.sqrt 3) := by ring
        linarith
      · have h1 : 0 < Real.sqrt 2 / Real.sqrt 3 := by positivity
        have h2 : Real.sqrt 2 * (-(1 / Real.sqrt 3)) = -(Real.sqrt 2 / Real.sqrt 3) := by ring
        linarith
    dsimp only [H]
    fun_prop (disch := assumption)
  have hF_tend : Tendsto F atTop (𝓝 (-H (-(1 / Real.sqrt 3)))) :=
    (hH_cont.tendsto.comp hw_tend).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_F' hF_tend
  rw [hftc]
  have hw0 : w 0 = 1 / Real.sqrt 3 := by simp [w, Q]
  have hodd : -H (-(1 / Real.sqrt 3)) = H (1 / Real.sqrt 3) := by
    dsimp only [H]
    have hlog_inv : Real.log ((1 + Real.sqrt 2 * -(1 / Real.sqrt 3)) / (1 - Real.sqrt 2 * -(1 / Real.sqrt 3))) =
        -Real.log ((1 + Real.sqrt 2 * (1 / Real.sqrt 3)) / (1 - Real.sqrt 2 * (1 / Real.sqrt 3))) := by
      rw [← Real.log_inv, inv_div]
      congr 1; ring
    rw [hlog_inv]
    ring
  have hF0 : F 0 = -H (1 / Real.sqrt 3) := by dsimp [F]; rw [hw0]
  rw [hF0, hodd, sub_neg_eq_add]
  dsimp only [H]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog_eq : Real.log ((1 + Real.sqrt 2 * (1 / Real.sqrt 3)) / (1 - Real.sqrt 2 * (1 / Real.sqrt 3))) =
      2 * Real.log (Real.sqrt 3 + Real.sqrt 2) := by
    have harg : (1 + Real.sqrt 2 * (1 / Real.sqrt 3)) / (1 - Real.sqrt 2 * (1 / Real.sqrt 3)) =
        (Real.sqrt 3 + Real.sqrt 2) ^ 2 := by
      have hdiff : Real.sqrt 3 - Real.sqrt 2 ≠ 0 := by
        have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)
        linarith
      have h1m : 1 - Real.sqrt 2 * (1 / Real.sqrt 3) ≠ 0 := by
        have : (Real.sqrt 3 - Real.sqrt 2) / Real.sqrt 3 = 1 - Real.sqrt 2 * (1 / Real.sqrt 3) := by
          field_simp [hsq3_pos.ne']
        rw [← this]; exact div_ne_zero hdiff hsq3_pos.ne'
      field_simp [hsq3_pos.ne', h1m]
      have hmul : (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) = 1 := by
        nlinarith [hsq3, hsq2]
      exact hmul.symm
    rw [harg, Real.log_pow]
    norm_num
  rw [hlog_eq]
  have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  field_simp [hsq3_pos.ne', hsq2_pos.ne']
  rw [hsq3_3]
  ring_nf
  rw [hsq3]
  ring

private lemma integrable_crystalKernel : Integrable crystalKernel := by
  have h1 : Integrable (fun x : ℝ => if 0 < x then x ^ 2 * Real.exp (-x ^ 2) else 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
      (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num)).const_mul _
    have hint_on : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) (Ioi 0) := by
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 / 2 : ℝ) * x ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have h2 : Real.exp ((1 / 2 : ℝ) * x ^ 2) * Real.exp (-x ^ 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : x ^ 2 * Real.exp (-x ^ 2) ≤ (2 * Real.exp ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith [show (2 * Real.exp ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-x ^ 2) =
        2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by rw [mul_assoc, h2]]
    have hEq : (fun x : ℝ => if 0 < x then x ^ 2 * Real.exp (-x ^ 2) else 0) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) := by
      ext x; simp [Set.indicator, Set.mem_Ioi]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hint_on
  have h2 : Integrable (fun x : ℝ => if 0 < x then x * Real.exp (-x ^ 2) else 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (1 + x ^ 2) * Real.exp (-x ^ 2)) (Ioi 0) := by
      have hg : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2)) (Ioi 0) := by
        simpa using integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1)
      have hx2 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) (Ioi 0) := by
        have hEq : (fun x : ℝ => if 0 < x then x ^ 2 * Real.exp (-x ^ 2) else 0) =
            (Ioi (0 : ℝ)).indicator (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) := by
          ext x; simp [Set.indicator, Set.mem_Ioi]
        rw [hEq] at h1
        exact (integrable_indicator_iff measurableSet_Ioi).mp h1
      have hfun : (fun x : ℝ => (1 + x ^ 2) * Real.exp (-x ^ 2)) =
          fun x => Real.exp (-x ^ 2) + x ^ 2 * Real.exp (-x ^ 2) := by ext x; ring
      rw [hfun]
      exact hg.add hx2
    have hint_on : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2)) (Ioi 0) := by
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hEq : (fun x : ℝ => if 0 < x then x * Real.exp (-x ^ 2) else 0) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => x * Real.exp (-x ^ 2)) := by
      ext x; simp [Set.indicator, Set.mem_Ioi]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hint_on
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
        ((if 0 < p.1 then p.1 ^ 2 * Real.exp (-p.1 ^ 2) else 0) *
         (if 0 < p.2 then p.2 * Real.exp (-p.2 ^ 2) else 0))) :=
    (h1.mul_prod h2).const_mul _
  refine hprod.mono' ?_ ?_
  · unfold crystalKernel
    have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite hmeas (by fun_prop) measurable_const
  · filter_upwards with p
    rw [Real.norm_of_nonneg (crystalKernel_nonneg p)]
    unfold crystalKernel
    by_cases h1p : 0 < p.1
    · by_cases h2p : 0 < p.2
      · simp only [h1p, h2p, and_self, ite_true]
        have hfrac : p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2) ≤ p.1 ^ 2 * p.2 := by
          rw [div_le_iff₀ (by linarith)]
          have hpos3 : 0 ≤ p.1 ^ 3 * p.2 := by positivity
          nlinarith
        have hexp : Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2) ≤
            Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (p.1 - p.2)]
        have hmul : (p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2)) *
              Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2) ≤
            (p.1 ^ 2 * p.2) * (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)) :=
          mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)
        have hconst : (0 : ℝ) ≤ 128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2) := by positivity
        calc (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
                (p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2)) *
                Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2)
            = (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
                ((p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2)) *
                  Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2)) := by ring
          _ ≤ (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
                ((p.1 ^ 2 * p.2) * (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2))) :=
              mul_le_mul_of_nonneg_left hmul hconst
          _ = (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) *
                (p.1 ^ 2 * Real.exp (-p.1 ^ 2) * (p.2 * Real.exp (-p.2 ^ 2))) := by ring
      · simp only [h1p, h2p, and_false, ite_false, mul_zero, le_rfl]
    · simp only [h1p, false_and, ite_false, zero_mul, mul_zero, le_rfl]

/-- Exact evaluation of the 2D limiting integral: `∫ crystalKernel = C_sec`. -/
private lemma integral_crystalKernel_eq_C_sec :
    ∫ p : ℝ × ℝ, crystalKernel p = C_sec := by
  let c0 : ℝ := 128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)
  rw [Measure.volume_eq_prod, integral_prod crystalKernel
    (by simpa [Measure.volume_eq_prod] using integrable_crystalKernel)]
  -- Restrict outer integral to Ioi 0 and inner integral to Ioi 0
  have houter : (∫ x₁ : ℝ, ∫ x₂ : ℝ, crystalKernel (x₁, x₂)) =
      ∫ x₁ in Ioi (0 : ℝ), ∫ x₂ in Ioi (0 : ℝ),
        c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
          Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2) := by
    have h1 : (fun x₁ : ℝ => ∫ x₂ : ℝ, crystalKernel (x₁, x₂)) =
        (Ioi (0 : ℝ)).indicator (fun x₁ : ℝ => ∫ x₂ in Ioi (0 : ℝ),
          c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
            Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) := by
      ext x₁
      by_cases hx1 : 0 < x₁
      · simp only [Set.indicator_of_mem (mem_Ioi.mpr hx1)]
        have h2 : (fun x₂ : ℝ => crystalKernel (x₁, x₂)) =
            (Ioi (0 : ℝ)).indicator (fun x₂ : ℝ =>
              c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
                Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) := by
          ext x₂
          by_cases hx2 : 0 < x₂
          · simp [crystalKernel, hx1, hx2, c0]
          · simp [crystalKernel, hx1, hx2]
        rw [h2, integral_indicator measurableSet_Ioi]
      · simp only [Set.indicator_of_notMem (show x₁ ∉ Ioi (0 : ℝ) by simpa using hx1)]
        have h0 : ∀ x₂, crystalKernel (x₁, x₂) = 0 := fun x₂ => by simp [crystalKernel, hx1]
        simp [h0]
    rw [h1, integral_indicator measurableSet_Ioi]
  rw [houter]
  -- Substitute x₂ = x₁ * t in the inner integral for each x₁ > 0
  have hsubst : ∀ x₁ ∈ Ioi (0 : ℝ),
      (∫ x₂ in Ioi (0 : ℝ),
        c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
          Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) =
      ∫ t in Ioi (0 : ℝ),
        c0 * (t ^ 2 / (1 + t)) *
          (x₁ ^ 4 * Real.exp (-((3 - 2 * t + 3 * t ^ 2) / 2) * x₁ ^ 2)) := by
    intro x₁ hx1
    have hx1_pos : 0 < x₁ := mem_Ioi.mp hx1
    have hsc := integral_comp_mul_left_Ioi
      (fun x₂ => c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
        Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) 0 hx1_pos
    simp only [mul_zero] at hsc
    -- hsc : ∫ t in Ioi 0, g (x₁ * t) = x₁⁻¹ • ∫ x₂ in Ioi 0, g x₂
    have hsc' : (∫ x₂ in Ioi (0 : ℝ),
        c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
          Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) =
        x₁ * ∫ t in Ioi (0 : ℝ),
          c0 * (x₁ ^ 2 * (x₁ * t) ^ 2 / (x₁ + x₁ * t)) *
            Real.exp (-2 * x₁ ^ 2 - 2 * (x₁ * t) ^ 2 + (x₁ + x₁ * t) ^ 2 / 2) := by
      rw [hsc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx1_pos.ne', one_mul]
    rw [hsc', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have h1t : 1 + t ≠ 0 := by linarith
    have hexp_eq : -2 * x₁ ^ 2 - 2 * (x₁ * t) ^ 2 + (x₁ + x₁ * t) ^ 2 / 2 =
        -((3 - 2 * t + 3 * t ^ 2) / 2) * x₁ ^ 2 := by ring
    rw [hexp_eq]
    field_simp [hx1_pos.ne', h1t]
  rw [setIntegral_congr_fun measurableSet_Ioi hsubst]
  -- Swap the order of integration over (Ioi 0) × (Ioi 0)
  let G : ℝ × ℝ → ℝ := fun p =>
    c0 * (p.2 ^ 2 / (1 + p.2)) *
      (p.1 ^ 4 * Real.exp (-((3 - 2 * p.2 + 3 * p.2 ^ 2) / 2) * p.1 ^ 2))
  have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x₁ hx1
        have hx1_pos : 0 < x₁ := mem_Ioi.mp hx1
        have hdom : IntegrableOn (fun t : ℝ => c0 * x₁ ^ 4 * (t * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2))) (Ioi 0) := by
          have h1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)) (Ioi 0) := by
            have hg : IntegrableOn (fun t : ℝ => Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)) (Ioi 0) :=
              integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity)
            have ht2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)) (Ioi 0) := by
              have hdom2 : IntegrableOn (fun t : ℝ => (4 / x₁ ^ 2) * Real.exp (-(x₁ ^ 2 / 4) * t ^ 2)) (Ioi 0) :=
                (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity)).const_mul _
              refine hdom2.mono' (by fun_prop) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              rw [Real.norm_of_nonneg (by positivity)]
              have he : x₁ ^ 2 / 4 * t ^ 2 ≤ Real.exp (x₁ ^ 2 / 4 * t ^ 2) :=
                le_trans (by linarith) (Real.add_one_le_exp _)
              have hmul : t ^ 2 ≤ (4 / x₁ ^ 2) * Real.exp (x₁ ^ 2 / 4 * t ^ 2) := by
                have hx2 : 0 < x₁ ^ 2 := sq_pos_of_pos hx1_pos
                calc t ^ 2 = (4 / x₁ ^ 2) * (x₁ ^ 2 / 4 * t ^ 2) := by field_simp [hx2.ne']
                  _ ≤ (4 / x₁ ^ 2) * Real.exp (x₁ ^ 2 / 4 * t ^ 2) :=
                      mul_le_mul_of_nonneg_left he (by positivity)
              have hcomb : Real.exp (x₁ ^ 2 / 4 * t ^ 2) * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2) =
                  Real.exp (-(x₁ ^ 2 / 4) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
              calc t ^ 2 * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)
                  ≤ (4 / x₁ ^ 2) * Real.exp (x₁ ^ 2 / 4 * t ^ 2) * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2) :=
                    mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
                _ = (4 / x₁ ^ 2) * Real.exp (-(x₁ ^ 2 / 4) * t ^ 2) := by rw [mul_assoc, hcomb]
            have hfun : (fun t : ℝ => (1 + t ^ 2) * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)) =
                fun t => Real.exp (-(x₁ ^ 2 / 2) * t ^ 2) + t ^ 2 * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2) := by
              ext t; ring
            rw [hfun]; exact hg.add ht2
          refine (h1.const_mul (c0 * x₁ ^ 4)).mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [Real.norm_of_nonneg (by dsimp [c0]; positivity)]
          have hle : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (by dsimp [c0]; positivity)
        refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp only [G]; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by dsimp [G, c0]; positivity)]
        dsimp only [G]
        have hfrac : t ^ 2 / (1 + t) ≤ t := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hexp : Real.exp (-((3 - 2 * t + 3 * t ^ 2) / 2) * x₁ ^ 2) ≤
            Real.exp (-(x₁ ^ 2 / 2) * t ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : t ^ 2 ≤ 3 - 2 * t + 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
          nlinarith [sq_nonneg x₁]
        have h1 : (t ^ 2 / (1 + t)) * (x₁ ^ 4 * Real.exp (-((3 - 2 * t + 3 * t ^ 2) / 2) * x₁ ^ 2)) ≤
            t * (x₁ ^ 4 * Real.exp (-(x₁ ^ 2 / 2) * t ^ 2)) :=
          mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c0 by dsimp [c0]; positivity)
        linarith
      · -- Outer integrability: ∫ t, ‖G (x₁, t)‖ = ∫ x₂, crystalKernel (x₁, x₂), which is integrable by integrable_crystalKernel!
        have houter_int : Integrable (fun x₁ : ℝ => ∫ x₂ : ℝ, crystalKernel (x₁, x₂)) :=
          integrable_crystalKernel.integral_prod_left
        have houter_on : IntegrableOn (fun x₁ : ℝ => ∫ x₂ : ℝ, crystalKernel (x₁, x₂)) (Ioi 0) :=
          houter_int.integrableOn
        refine houter_on.congr_fun ?_ measurableSet_Ioi
        intro x₁ hx1
        have hx1_pos : 0 < x₁ := mem_Ioi.mp hx1
        have h2 : (fun x₂ : ℝ => crystalKernel (x₁, x₂)) =
            (Ioi (0 : ℝ)).indicator (fun x₂ : ℝ =>
              c0 * (x₁ ^ 2 * x₂ ^ 2 / (x₁ + x₂)) *
                Real.exp (-2 * x₁ ^ 2 - 2 * x₂ ^ 2 + (x₁ + x₂) ^ 2 / 2)) := by
          ext x₂
          by_cases hx2 : 0 < x₂
          · simp [crystalKernel, hx1_pos, hx2, c0]
          · simp [crystalKernel, hx1_pos, hx2]
        dsimp only
        rw [h2, integral_indicator measurableSet_Ioi, hsubst x₁ hx1]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by dsimp [G, c0]; positivity)]
    · exact (by dsimp only [G]; fun_prop : Measurable G).aestronglyMeasurable
  rw [integral_integral_swap hG_int]
  -- Evaluate the inner x₁-integral for each t > 0
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x₁ in Ioi (0 : ℝ), G (x₁, t)) =
      (6 / Real.pi) * (32 * t ^ 2 /
        ((1 + t) * (3 - 2 * t + 3 * t ^ 2) ^ (2 : ℕ) * Real.sqrt (3 - 2 * t + 3 * t ^ 2))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hQ : 0 < 3 - 2 * t + 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 3)]
    have ha : 0 < (3 - 2 * t + 3 * t ^ 2) / 2 := by linarith
    dsimp only [G]
    rw [integral_const_mul, integral_pow_four_mul_exp_neg_sq ha]
    dsimp only [c0]
    have hsq_div : Real.sqrt ((3 - 2 * t + 3 * t ^ 2) / 2) =
        Real.sqrt (3 - 2 * t + 3 * t ^ 2) / Real.sqrt 2 :=
      Real.sqrt_div hQ.le 2
    rw [hsq_div]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqQ_ne : Real.sqrt (3 - 2 * t + 3 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    have h1t_ne : 1 + t ≠ 0 := by linarith
    field_simp [hpi_ne, hsqpi_ne, hsq2_ne, hsqQ_ne, hQ.ne', h1t_ne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, integral_t_rational_eq]
  unfold C_sec
  ring

/-! ### Step B2: Exact Ballot identity, binary KL entropy, Stirling, Hoeffding, Vandermonde -/

private lemma ballotMult_eq_choose_mul (n h : ℕ) (hle : h ≤ n) (hpar : (n - h) % 2 = 0) :
    (ballotMult n h : ℝ) =
      ((h + 1 : ℝ) / (n + 1 : ℝ)) * (Nat.choose (n + 1) ((n - h) / 2) : ℝ) := by
  unfold ballotMult
  have hcond : h ≤ n ∧ (n - h) % 2 = 0 := ⟨hle, hpar⟩
  simp only [hcond, and_self, ite_true]
  set k := (n - h) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hn_pos.ne']
  by_cases hk0 : k = 0
  · simp only [hk0, ite_true, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
    have hhn : h = n := by omega
    rw [hhn]
  · simp only [hk0, ite_false]
    have hnat : (Nat.choose n k - Nat.choose n (k - 1)) * (n + 1) =
        (h + 1) * Nat.choose (n + 1) k := by
      have h1 : (n + 1) * Nat.choose n (k - 1) = Nat.choose (n + 1) k * k := by
        have h := Nat.add_one_mul_choose_eq n (k - 1)
        have hk' : k - 1 + 1 = k := by omega
        rwa [hk'] at h
      have hpascal : Nat.choose (n + 1) k = Nat.choose n (k - 1) + Nat.choose n k := by
        have hk' : k - 1 + 1 = k := by omega
        have h := Nat.choose_succ_succ n (k - 1)
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hk'] at h
        exact h
      have h2 : (n + 1) * Nat.choose n k = Nat.choose (n + 1) k * (n + 1 - k) := by
        have hmul : (n + 1) * Nat.choose (n + 1) k =
            (n + 1) * Nat.choose n (k - 1) + (n + 1) * Nat.choose n k := by
          rw [hpascal, Nat.mul_add]
        have hle_k : k ≤ n + 1 := by omega
        have hsplit : Nat.choose (n + 1) k * (n + 1) =
            Nat.choose (n + 1) k * k + Nat.choose (n + 1) k * (n + 1 - k) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hle_k]
        have hcomm : (n + 1) * Nat.choose (n + 1) k = Nat.choose (n + 1) k * (n + 1) :=
          Nat.mul_comm _ _
        omega
      have hmono : Nat.choose n (k - 1) ≤ Nat.choose n k := by
        have h := choose_le_choose_succ_of_two_mul_lt n (k - 1) (by omega)
        have hk' : k - 1 + 1 = k := by omega
        rwa [hk'] at h
      have hsub : (Nat.choose n k - Nat.choose n (k - 1)) * (n + 1) =
          (n + 1) * Nat.choose n k - (n + 1) * Nat.choose n (k - 1) := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib]
      rw [hsub, h2, h1, ← Nat.mul_sub_left_distrib]
      have hdiff : n + 1 - k - k = h + 1 := by omega
      rw [hdiff, Nat.mul_comm]
    have hcast : ((Nat.choose n k - Nat.choose n (k - 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        ((h : ℝ) + 1) * (Nat.choose (n + 1) k : ℝ) := by
      exact_mod_cast hnat
    exact hcast

/-- Binary KL divergence `φ(t) = ((1+t)/2) log(1+t) + ((1-t)/2) log(1-t)` on `[0, 1)`. -/
private noncomputable def binKL (t : ℝ) : ℝ :=
  ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)

private lemma binKL_zero : binKL 0 = 0 := by
  simp [binKL]

private lemma hasDerivAt_binKL {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt binKL ((1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have ha1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).div_const (2 : ℝ) using 1
    ring
  have ha2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    have h : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1; ring
    simpa using h.log h1p.ne'
  have hb1 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).div_const (2 : ℝ) using 1
    ring
  have hb2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - t))) t := by
    have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
    convert h.log h1m.ne' using 1; ring
  have hsum : HasDerivAt binKL
      ((1 / 2) * Real.log (1 + t) + ((1 + t) / 2) * (1 / (1 + t)) +
        ((-(1 / 2)) * Real.log (1 - t) + ((1 - t) / 2) * (-(1 / (1 - t))))) t :=
    (ha1.mul ha2).add (hb1.mul hb2)
  convert hsum using 1
  rw [Real.log_div h1p.ne' h1m.ne']
  field_simp [h1p.ne', h1m.ne']
  ring

private lemma binKL_ge_half_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ binKL t := by
  -- Show g(s) = binKL s - s^2/2 has nonnegative derivative on [0, t]
  have hderiv_nonneg : ∀ s ∈ Icc (0 : ℝ) t,
      0 ≤ (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s)) - s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    -- Show h(u) = (1/2) log((1+u)/(1-u)) - u is monotone on [0, s]
    have hmono : MonotoneOn (fun u : ℝ => (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - u) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · refine ContinuousOn.sub ?_ continuousOn_id
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun u hu => by linarith [hu.2])
        · intro u hu
          exact (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne'
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : u < 1 := lt_of_lt_of_le hu.2 hs1.le
        have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 < 1 - u := by linarith
        have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
            convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u) using 1; ring
          have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
          convert h1.div h2 h1m.ne' using 1; ring
        have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - x)
            ((1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u))) - 1) u :=
          ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id' u)
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : u < 1 := lt_of_lt_of_le hu.2 hs1.le
        have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 < 1 - u := by linarith
        have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
            convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u) using 1; ring
          have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
          convert h1.div h2 h1m.ne' using 1; ring
        have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - x)
            ((1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u))) - 1) u :=
          ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id' u)
        rw [hd.deriv]
        have heq : (1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u))) - 1 =
            u ^ 2 / (1 - u ^ 2) := by
          have hden : 1 - u ^ 2 ≠ 0 := by nlinarith
          field_simp [h1p.ne', h1m.ne', hden]; ring
        rw [heq]
        exact div_nonneg (sq_nonneg u) (by nlinarith)
    have h0 := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    simpa using h0
  have hmono_g : MonotoneOn (fun s : ℝ => binKL s - s ^ 2 / 2) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · refine ContinuousOn.sub ?_ (continuousOn_pow 2 |>.div_const 2)
      unfold binKL
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).div_const 2).mul
          ((continuousOn_const.add continuousOn_id).log (fun u hu => by dsimp; linarith [hu.1]))
      · exact ((continuousOn_const.sub continuousOn_id).div_const 2).mul
          ((continuousOn_const.sub continuousOn_id).log (fun u hu => by dsimp; linarith [hu.2]))
    · intro u hu
      rw [interior_Icc] at hu
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring
      have hd : HasDerivAt (fun s : ℝ => binKL s - s ^ 2 / 2)
          ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - u) u :=
        (hasDerivAt_binKL (by linarith [hu.1]) (lt_of_lt_of_le hu.2 ht1.le)).sub h2
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun s : ℝ => binKL s - s ^ 2 / 2)
          ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - u) u := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring
        exact (hasDerivAt_binKL (by linarith [hu.1]) (lt_of_lt_of_le hu.2 ht1.le)).sub h2
      rw [hd.deriv]
      exact hderiv_nonneg u ⟨hu.1.le, hu.2.le⟩
  have h0 := hmono_g ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [binKL_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

private lemma binKL_le_half_sq_add_fourth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    binKL t ≤ t ^ 2 / 2 + t ^ 4 := by
  have hderiv_nonneg : ∀ s ∈ Icc (0 : ℝ) t,
      0 ≤ s + 4 * s ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 2 := le_trans hs.2 ht1
    have hmono : MonotoneOn
        (fun u : ℝ => u + 4 * u ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · refine ContinuousOn.sub (continuousOn_id.add (continuousOn_const.mul (continuousOn_pow 3))) ?_
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun u hu => by linarith [hu.2])
        · intro u hu
          exact (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne'
      · intro u hu
        rw [interior_Icc] at hu
        have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 < 1 - u := by linarith [hu.2]
        have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
            convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u) using 1; ring
          have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
          convert h1.div h2 h1m.ne' using 1; ring
        have hp : HasDerivAt (fun x : ℝ => x + 4 * x ^ 3) (1 + 12 * u ^ 2) u := by
          convert (hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).const_mul 4) using 1; ring
        have hd : HasDerivAt (fun x : ℝ => x + 4 * x ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
            (1 + 12 * u ^ 2 - (1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u)))) u :=
          hp.sub ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ))
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : u ≤ 1 / 2 := le_trans hu.2.le hs1
        have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 < 1 - u := by linarith
        have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
            convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u) using 1; ring
          have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
          convert h1.div h2 h1m.ne' using 1; ring
        have hp : HasDerivAt (fun x : ℝ => x + 4 * x ^ 3) (1 + 12 * u ^ 2) u := by
          convert (hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).const_mul 4) using 1; ring
        have hd : HasDerivAt (fun x : ℝ => x + 4 * x ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
            (1 + 12 * u ^ 2 - (1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u)))) u :=
          hp.sub ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ))
        rw [hd.deriv]
        have heq : 1 + 12 * u ^ 2 - (1 / 2 : ℝ) * (2 / (1 - u) ^ 2 / ((1 + u) / (1 - u))) =
            u ^ 2 * (11 - 12 * u ^ 2) / (1 - u ^ 2) := by
          have hden : 1 - u ^ 2 ≠ 0 := by nlinarith
          field_simp [h1p.ne', h1m.ne', hden]; ring
        rw [heq]
        apply div_nonneg
        · apply mul_nonneg (sq_nonneg u); nlinarith [hu.1, hu1]
        · nlinarith
    have h0 := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    simpa using h0
  have hmono_g : MonotoneOn (fun s : ℝ => s ^ 2 / 2 + s ^ 4 - binKL s) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · refine ContinuousOn.sub ((continuousOn_pow 2 |>.div_const 2).add (continuousOn_pow 4)) ?_
      unfold binKL
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).div_const 2).mul
          ((continuousOn_const.add continuousOn_id).log (fun u hu => by dsimp; linarith [hu.1]))
      · exact ((continuousOn_const.sub continuousOn_id).div_const 2).mul
          ((continuousOn_const.sub continuousOn_id).log (fun u hu => by dsimp; linarith [hu.2]))
    · intro u hu
      rw [interior_Icc] at hu
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + s ^ 4) (u + 4 * u ^ 3) u := by
        convert ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).add (hasDerivAt_pow 4 u) using 1; ring
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + s ^ 4 - binKL s)
          (u + 4 * u ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) u :=
        h2.sub (hasDerivAt_binKL (by linarith [hu.1]) (by linarith [hu.2]))
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + s ^ 4) (u + 4 * u ^ 3) u := by
        convert ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).add (hasDerivAt_pow 4 u) using 1; ring
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + s ^ 4 - binKL s)
          (u + 4 * u ^ 3 - (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) u :=
        h2.sub (hasDerivAt_binKL (by linarith [hu.1]) (by linarith [hu.2]))
      rw [hd.deriv]
      exact hderiv_nonneg u ⟨hu.1.le, hu.2.le⟩
  have h0 := hmono_g ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [binKL_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_self] at h0
  linarith

private lemma binKL_convex {t1 t2 w1 w2 : ℝ}
    (ht1 : -1 < t1) (ht1' : t1 < 1) (ht2 : -1 < t2) (ht2' : t2 < 1)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw : w1 + w2 = 1) :
    binKL (w1 * t1 + w2 * t2) ≤ w1 * binKL t1 + w2 * binKL t2 := by
  have hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) binKL := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo (-1) 1) ?_ ?_ ?_
    · unfold binKL
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).div_const 2).mul
          ((continuousOn_const.add continuousOn_id).log (fun u hu => by dsimp; linarith [hu.1]))
      · exact ((continuousOn_const.sub continuousOn_id).div_const 2).mul
          ((continuousOn_const.sub continuousOn_id).log (fun u hu => by dsimp; linarith [hu.2]))
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_binKL hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [interior_Ioo] at hx hy
      rw [(hasDerivAt_binKL hx.1 hx.2).deriv, (hasDerivAt_binKL hy.1 hy.2).deriv]
      have hx1p : 0 < 1 + x := by linarith [hx.1]
      have hx1m : 0 < 1 - x := by linarith [hx.2]
      have hy1p : 0 < 1 + y := by linarith [hy.1]
      have hy1m : 0 < 1 - y := by linarith [hy.2]
      have hdiv : (1 + x) / (1 - x) ≤ (1 + y) / (1 - y) := by
        rw [div_le_div_iff₀ hx1m hy1m]; nlinarith
      have hlog := Real.log_le_log (div_pos hx1p hx1m) hdiv
      linarith
  have h := hconv.2 ⟨ht1, ht1'⟩ ⟨ht2, ht2'⟩ hw1 hw2 hw
  simpa [smul_eq_mul] using h

private lemma factorial_eq_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  unfold Stirling.stirlingSeq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  rw [mul_assoc, div_mul_cancel₀ _ hden]

private lemma choose_div_two_pow_eq_stirling (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    (Nat.choose N k : ℝ) / (2 : ℝ) ^ N =
      (Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
        (1 / Real.sqrt 2) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
        Real.exp (-(N : ℝ) * binKL (((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hNk1 : 1 ≤ N - k := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast hNk1
  have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkN)
  have hchoose : (Nat.choose N k : ℝ) =
      (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkN)
    have hcast : (Nat.choose N k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) =
        (N.factorial : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast hnat
    have hden : (k.factorial : ℝ) * ((N - k).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden hcast
  rw [hchoose, factorial_eq_stirling N hN1, factorial_eq_stirling k hk1,
    factorial_eq_stirling (N - k) hNk1]
  -- Simplify exp(-N * binKL t)
  set t := ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)
  have h1pt : 1 + t = 2 * ((N - k : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [t]; rw [hNk_cast]; field_simp [hN_pos.ne']; ring
  have h1mt : 1 - t = 2 * (k : ℝ) / (N : ℝ) := by
    dsimp only [t]; field_simp [hN_pos.ne']; ring
  have hexp_kl : Real.exp (-(N : ℝ) * binKL t) =
      ((N : ℝ) / (2 * (k : ℝ))) ^ k * ((N : ℝ) / (2 * ((N - k : ℕ) : ℝ))) ^ (N - k) := by
    unfold binKL
    rw [h1pt, h1mt]
    have h1 : -(N : ℝ) * (2 * ((N - k : ℕ) : ℝ) / (N : ℝ) / 2 * Real.log (2 * ((N - k : ℕ) : ℝ) / (N : ℝ)) +
        2 * (k : ℝ) / (N : ℝ) / 2 * Real.log (2 * (k : ℝ) / (N : ℝ))) =
        ((k : ℝ) * Real.log ((N : ℝ) / (2 * (k : ℝ))) +
         ((N - k : ℕ) : ℝ) * Real.log ((N : ℝ) / (2 * ((N - k : ℕ) : ℝ)))) := by
      have hl1 : Real.log (2 * ((N - k : ℕ) : ℝ) / (N : ℝ)) =
          -Real.log ((N : ℝ) / (2 * ((N - k : ℕ) : ℝ))) := by
        rw [← Real.log_inv, inv_div]
      have hl2 : Real.log (2 * (k : ℝ) / (N : ℝ)) = -Real.log ((N : ℝ) / (2 * (k : ℝ))) := by
        rw [← Real.log_inv, inv_div]
      rw [hl1, hl2]
      field_simp [hN_pos.ne']
      ring
    rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [hexp_kl]
  -- Simplify powers of e and powers of N, k, N-k, 2
  have hpow_e : ((N : ℝ) / Real.exp 1) ^ N /
      (((k : ℝ) / Real.exp 1) ^ k * (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) =
      (N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
    rw [div_pow, div_pow, div_pow]
    have heN : (Real.exp 1) ^ N = (Real.exp 1) ^ k * (Real.exp 1) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkN)]
    have he1 : (Real.exp 1) ^ k ≠ 0 := by positivity
    have he2 : (Real.exp 1) ^ (N - k) ≠ 0 := by positivity
    have hk_ne : (k : ℝ) ^ k ≠ 0 := by positivity
    have hNk_ne : ((N - k : ℕ) : ℝ) ^ (N - k) ≠ 0 := by positivity
    rw [heN]
    field_simp [he1, he2, hk_ne, hNk_ne]
  have hpow_2 : ((N : ℝ) / (2 * (k : ℝ))) ^ k * ((N : ℝ) / (2 * ((N - k : ℕ) : ℝ))) ^ (N - k) =
      (N : ℝ) ^ N / ((2 : ℝ) ^ N * (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
    rw [div_pow, div_pow, mul_pow, mul_pow]
    have hNpow : (N : ℝ) ^ k * (N : ℝ) ^ (N - k) = (N : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkN)]
    have h2pow : (2 : ℝ) ^ k * (2 : ℝ) ^ (N - k) = (2 : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkN)]
    have hk_ne : (k : ℝ) ^ k ≠ 0 := by positivity
    have hNk_ne : ((N - k : ℕ) : ℝ) ^ (N - k) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2Nk : (2 : ℝ) ^ (N - k) ≠ 0 := by positivity
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [← hNpow, ← h2pow]
    field_simp [hk_ne, hNk_ne, h2k, h2Nk]
  have hsqrt_eq : Real.sqrt (2 * (N : ℝ)) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((N - k : ℕ) : ℝ))) =
      (1 / Real.sqrt 2) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div hN_pos.le, Real.sqrt_mul hk_pos.le]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsqNk : Real.sqrt ((N - k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNk_pos).ne'
    field_simp [hsq2, hsqk, hsqNk]
  rw [hpow_2]
  have hsk : Stirling.stirlingSeq k ≠ 0 := by
    have := Stirling.sqrt_pi_le_stirlingSeq (by omega : k ≠ 0)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    linarith
  have hsNk : Stirling.stirlingSeq (N - k) ≠ 0 := by
    have := Stirling.sqrt_pi_le_stirlingSeq (by omega : N - k ≠ 0)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    linarith
  calc Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N /
          (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            (Stirling.stirlingSeq (N - k) * Real.sqrt (2 * ((N - k : ℕ) : ℝ)) *
              (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) / (2 : ℝ) ^ N
      = (Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
          (Real.sqrt (2 * (N : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((N - k : ℕ) : ℝ)))) *
          (((N : ℝ) / Real.exp 1) ^ N /
            (((k : ℝ) / Real.exp 1) ^ k * (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) / (2 : ℝ) ^ N := by
        ring
    _ = (Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
          ((1 / Real.sqrt 2) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ)))) *
          ((N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) / (2 : ℝ) ^ N := by
        rw [hsqrt_eq, hpow_e]
    _ = Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k)) *
          (1 / Real.sqrt 2) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
          ((N : ℝ) ^ N / ((2 : ℝ) ^ N * (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) := by
        ring

private lemma cosh_le_exp_half_sq {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  -- Show f(s) = exp(s^2/2) - (exp s + exp (-s))/2 ≥ 0 via derivative
  have hsinh : ∀ s : ℝ, 0 ≤ s → (Real.exp s - Real.exp (-s)) / 2 ≤ s * ((Real.exp s + Real.exp (-s)) / 2) := by
    intro s hs
    have hmono : MonotoneOn (fun u : ℝ => u * ((Real.exp u + Real.exp (-u)) / 2) - (Real.exp u - Real.exp (-u)) / 2) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · fun_prop
      · intro u _
        exact (by fun_prop : Differentiable ℝ _).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt (fun u : ℝ => u * ((Real.exp u + Real.exp (-u)) / 2) - (Real.exp u - Real.exp (-u)) / 2)
            (u * ((Real.exp u - Real.exp (-u)) / 2)) u := by
          have h1 : HasDerivAt (fun u : ℝ => (Real.exp u + Real.exp (-u)) / 2) ((Real.exp u - Real.exp (-u)) / 2) u := by
            have he1 := Real.hasDerivAt_exp u
            have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
              simpa using (hasDerivAt_neg u).exp
            convert (he1.add he2).div_const 2 using 1
          have h2 : HasDerivAt (fun u : ℝ => (Real.exp u - Real.exp (-u)) / 2) ((Real.exp u + Real.exp (-u)) / 2) u := by
            have he1 := Real.hasDerivAt_exp u
            have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
              simpa using (hasDerivAt_neg u).exp
            convert (he1.sub he2).div_const 2 using 1
            ring
          have hsub : HasDerivAt (fun u : ℝ => u * ((Real.exp u + Real.exp (-u)) / 2) - (Real.exp u - Real.exp (-u)) / 2)
              (1 * ((Real.exp u + Real.exp (-u)) / 2) + u * ((Real.exp u - Real.exp (-u)) / 2) - (Real.exp u + Real.exp (-u)) / 2) u :=
            ((hasDerivAt_id' u).mul h1).sub h2
          have heq : 1 * ((Real.exp u + Real.exp (-u)) / 2) + u * ((Real.exp u - Real.exp (-u)) / 2) - (Real.exp u + Real.exp (-u)) / 2 =
              u * ((Real.exp u - Real.exp (-u)) / 2) := by ring
          rwa [heq] at hsub
        rw [hd.deriv]
        have hu0 : 0 ≤ u := hu.1.le
        have hexp_ge : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        nlinarith
    have h0 := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, zero_div] at h0
    linarith
  have hanti : AntitoneOn (fun s : ℝ => Real.exp (-(s ^ 2 / 2)) * ((Real.exp s + Real.exp (-s)) / 2)) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · fun_prop
    · intro u _
      exact (by fun_prop : Differentiable ℝ _).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)) * ((Real.exp s + Real.exp (-s)) / 2))
          (Real.exp (-(u ^ 2 / 2)) * ((Real.exp u - Real.exp (-u)) / 2 - u * ((Real.exp u + Real.exp (-u)) / 2))) u := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(u ^ 2 / 2)) * (-u)) u := by
          have hs : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-u) u := by
            convert ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).neg using 1; ring
          exact hs.exp
        have h2 : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2) ((Real.exp u - Real.exp (-u)) / 2) u := by
          have he1 := Real.hasDerivAt_exp u
          have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_neg u).exp
          convert (he1.add he2).div_const 2 using 1
        have hmul : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)) * ((Real.exp s + Real.exp (-s)) / 2))
            ((Real.exp (-(u ^ 2 / 2)) * (-u)) * ((Real.exp u + Real.exp (-u)) / 2) +
              Real.exp (-(u ^ 2 / 2)) * ((Real.exp u - Real.exp (-u)) / 2)) u :=
          h1.mul h2
        have heq : (Real.exp (-(u ^ 2 / 2)) * (-u)) * ((Real.exp u + Real.exp (-u)) / 2) +
            Real.exp (-(u ^ 2 / 2)) * ((Real.exp u - Real.exp (-u)) / 2) =
            Real.exp (-(u ^ 2 / 2)) * ((Real.exp u - Real.exp (-u)) / 2 - u * ((Real.exp u + Real.exp (-u)) / 2)) := by ring
        rwa [heq] at hmul
      rw [hd.deriv]
      have hs := hsinh u hu.1.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, one_mul] at hle
  have h1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  rw [h1] at hle
  have hexp_pos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hexp_pos.le
  have hcancel : Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  linarith [show Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)) =
    (Real.exp t + Real.exp (-t)) / 2 by rw [← mul_assoc, hcancel, one_mul]]

private lemma choose_div_two_pow_le_exp (N k : ℕ) (hN : 1 ≤ N) (h2k : 2 * k ≤ N) :
    (Nat.choose N k : ℝ) / (2 : ℝ) ^ N ≤
      Real.exp (-(((N : ℝ) - 2 * (k : ℝ)) ^ 2 / (2 * (N : ℝ)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set t := ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    apply div_nonneg _ hN_pos.le
    have : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2k
    linarith
  have hk_le : k ≤ N := by omega
  have hbinom : (Real.exp t + Real.exp (-t)) ^ N =
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * (Real.exp (-t)) ^ j * (Real.exp t) ^ (N - j) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hterm_le : (Nat.choose N k : ℝ) * (Real.exp (-t)) ^ k * (Real.exp t) ^ (N - k) ≤
      (Real.exp t + Real.exp (-t)) ^ N := by
    rw [hbinom]
    exact Finset.single_le_sum (f := fun j => (Nat.choose N j : ℝ) * (Real.exp (-t)) ^ j * (Real.exp t) ^ (N - j))
      (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hpow_eq : (Real.exp (-t)) ^ k * (Real.exp t) ^ (N - k) =
      Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [Nat.cast_sub hk_le]
    ring
  have hcosh : (Real.exp t + Real.exp (-t)) ^ N ≤ (2 : ℝ) ^ N * Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by
    have hc := cosh_le_exp_half_sq ht0
    have h2c : Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by linarith
    calc (Real.exp t + Real.exp (-t)) ^ N
        ≤ (2 * Real.exp (t ^ 2 / 2)) ^ N := pow_le_pow_left₀ (by positivity) h2c N
      _ = (2 : ℝ) ^ N * (Real.exp (t ^ 2 / 2)) ^ N := mul_pow _ _ _
      _ = (2 : ℝ) ^ N * Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
  have hcomb : (Nat.choose N k : ℝ) * Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) ≤
      (2 : ℝ) ^ N * Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by
    calc (Nat.choose N k : ℝ) * Real.exp (t * ((N : ℝ) - 2 * (k : ℝ)))
        = (Nat.choose N k : ℝ) * (Real.exp (-t)) ^ k * (Real.exp t) ^ (N - k) := by
            rw [mul_assoc, hpow_eq]
      _ ≤ (Real.exp t + Real.exp (-t)) ^ N := hterm_le
      _ ≤ (2 : ℝ) ^ N * Real.exp ((N : ℝ) * (t ^ 2 / 2)) := hcosh
  have hdiv : (Nat.choose N k : ℝ) / (2 : ℝ) ^ N ≤
      Real.exp ((N : ℝ) * (t ^ 2 / 2)) / Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  rw [← Real.exp_sub] at hdiv
  convert hdiv using 2
  dsimp only [t]
  field_simp [hN_pos.ne']
  ring

private lemma choose_mul_choose_le_choose_add (a b k1 k2 : ℕ) :
    Nat.choose a k1 * Nat.choose b k2 ≤ Nat.choose (a + b) (k1 + k2) := by
  rw [Nat.add_choose_eq]
  have hmem : (k1, k2) ∈ Finset.antidiagonal (k1 + k2) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose a p.1 * Nat.choose b p.2)
    (fun _ _ => Nat.zero_le _) hmem

/-! ### Step B3: Step-function representation, uniform domination, and Dominated Convergence -/

private def validPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (L / 2)) ×ˢ (Finset.range (L - L / 2 + 1))).filter
    (fun q => (q.1 - 1) % 2 = (L / 2 - 1) % 2 ∧ q.2 % 2 = (L - L / 2) % 2)

private noncomputable def cellRect (L : ℕ) (q : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioc (((q.1 - 1 : ℕ) : ℝ) / Real.sqrt (L : ℝ)) ((((q.1 - 1 : ℕ) : ℝ) + 2) / Real.sqrt (L : ℝ)) ×ˢ
    Ioc ((q.2 : ℝ) / Real.sqrt (L : ℝ)) (((q.2 : ℝ) + 2) / Real.sqrt (L : ℝ))

private noncomputable def cellVal (L : ℕ) (q : ℕ × ℕ) : ℝ :=
  ((L : ℝ) ^ 3 / (4 * (2 : ℝ) ^ L)) *
    ((((ballotMult (L / 2 - 1) (q.1 - 1) * ballotMult (L - L / 2) q.2 : ℕ) : ℝ) ^ 2) /
      (ballotMult L (q.1 + q.2) : ℝ))

private noncomputable def crystalStepFn (L : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ q ∈ validPairs L, (cellRect L q).indicator (fun _ => cellVal L q) p

private lemma cellVal_nonneg (L : ℕ) (q : ℕ × ℕ) : 0 ≤ cellVal L q := by
  unfold cellVal; positivity

private lemma crystalStepFn_nonneg (L : ℕ) (p : ℝ × ℝ) : 0 ≤ crystalStepFn L p := by
  unfold crystalStepFn
  apply Finset.sum_nonneg
  intro q _
  exact Set.indicator_nonneg (fun _ _ => cellVal_nonneg L q) p

private lemma measurable_crystalStepFn (L : ℕ) : Measurable (crystalStepFn L) := by
  unfold crystalStepFn
  refine Finset.measurable_sum _ (fun q _ => ?_)
  exact measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)

private lemma integral_crystalStepFn_eq (L : ℕ) (hL : 2 ≤ L) :
    ∫ p : ℝ × ℝ, crystalStepFn L p = ((L : ℝ) ^ 2) * B_sec L (L / 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hint_term : ∀ q ∈ validPairs L,
      Integrable ((cellRect L q).indicator (fun _ => cellVal L q)) := by
    intro q _
    unfold cellRect
    rw [integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine integrableOn_const (hs := ?_)
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    refine (ENNReal.mul_lt_top ?_ ?_).ne
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  unfold crystalStepFn
  have hsum_int : ∀ (S : Finset (ℕ × ℕ)),
      (∀ q ∈ S, Integrable ((cellRect L q).indicator (fun _ => cellVal L q))) →
      Integrable (fun p : ℝ × ℝ => ∑ q ∈ S, (cellRect L q).indicator (fun _ => cellVal L q) p) ∧
      (∫ p : ℝ × ℝ, ∑ q ∈ S, (cellRect L q).indicator (fun _ => cellVal L q) p) =
      ∑ q ∈ S, ∫ p : ℝ × ℝ, (cellRect L q).indicator (fun _ => cellVal L q) p := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; exact ⟨integrable_zero _ _ _, by simp⟩
    | cons a s ha ih =>
      intro hs
      have h1 := hs a (Finset.mem_cons_self a s)
      have h2 := ih (fun q hq => hs q (Finset.mem_cons_of_mem hq))
      have hfun : (fun p : ℝ × ℝ => ∑ q ∈ Finset.cons a s ha, (cellRect L q).indicator (fun _ => cellVal L q) p) =
          fun p => (cellRect L a).indicator (fun _ => cellVal L a) p +
            ∑ q ∈ s, (cellRect L q).indicator (fun _ => cellVal L q) p := by
        ext p; exact Finset.sum_cons ha
      refine ⟨?_, ?_⟩
      · rw [hfun]; exact h1.add h2.1
      · simp only [Finset.sum_cons]
        rw [integral_add h1 h2.1, h2.2]
  rw [(hsum_int _ hint_term).2]
  have heval : ∀ q ∈ validPairs L,
      (∫ p : ℝ × ℝ, (cellRect L q).indicator (fun _ => cellVal L q) p) =
      ((L : ℝ) ^ 2 / (2 : ℝ) ^ L) *
        ((((ballotMult (L / 2 - 1) (q.1 - 1) * ballotMult (L - L / 2) q.2 : ℕ) : ℝ) ^ 2) /
          (ballotMult L (q.1 + q.2) : ℝ)) := by
    intro q _
    unfold cellRect
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), setIntegral_const,
      smul_eq_mul, Measure.real_def]
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    have hvol1 : volume (Ioc (((q.1 - 1 : ℕ) : ℝ) / Real.sqrt (L : ℝ))
        ((((q.1 - 1 : ℕ) : ℝ) + 2) / Real.sqrt (L : ℝ))) =
        ENNReal.ofReal (2 / Real.sqrt (L : ℝ)) := by
      rw [Real.volume_Ioc]
      congr 1; ring
    have hvol2 : volume (Ioc ((q.2 : ℝ) / Real.sqrt (L : ℝ))
        (((q.2 : ℝ) + 2) / Real.sqrt (L : ℝ))) =
        ENNReal.ofReal (2 / Real.sqrt (L : ℝ)) := by
      rw [Real.volume_Ioc]
      congr 1; ring
    rw [hvol1, hvol2, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have harea : 2 / Real.sqrt (L : ℝ) * (2 / Real.sqrt (L : ℝ)) = 4 / (L : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hL_pos.le]; norm_num
    rw [harea]
    unfold cellVal
    field_simp [hL_pos.ne']
  rw [Finset.sum_congr rfl heval, ← Finset.mul_sum]
  unfold B_sec validPairs
  rw [Finset.sum_filter, Finset.sum_product]
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  field_simp [h2L.ne']

private lemma cellRect_disjoint {L : ℕ} (hL : 1 ≤ L) {q1 q2 : ℕ × ℕ}
    (hq1 : q1 ∈ validPairs L) (hq2 : q2 ∈ validPairs L) (hne : q1 ≠ q2) :
    Disjoint (cellRect L q1) (cellRect L q2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hq1 hq2
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases hp1 with ⟨⟨hp1a, hp1b⟩, ⟨hp1c, hp1d⟩⟩
  rcases hp2 with ⟨⟨hp2a, hp2b⟩, ⟨hp2c, hp2d⟩⟩
  apply hne
  apply Prod.ext
  · by_contra hne1
    have hpar : (q1.1 - 1) % 2 = (q2.1 - 1) % 2 := hq1.2.1.trans hq2.2.1.symm
    have hdiff : q1.1 - 1 + 2 ≤ q2.1 - 1 ∨ q2.1 - 1 + 2 ≤ q1.1 - 1 := by omega
    rcases hdiff with h | h
    · have hreal : (((q1.1 - 1 : ℕ) : ℝ) + 2) ≤ ((q2.1 - 1 : ℕ) : ℝ) := by exact_mod_cast h
      have hdiv := div_le_div_of_nonneg_right hreal hsqL_pos.le
      linarith
    · have hreal : (((q2.1 - 1 : ℕ) : ℝ) + 2) ≤ ((q1.1 - 1 : ℕ) : ℝ) := by exact_mod_cast h
      have hdiv := div_le_div_of_nonneg_right hreal hsqL_pos.le
      linarith
  · by_contra hne2
    have hpar : q1.2 % 2 = q2.2 % 2 := hq1.2.2.trans hq2.2.2.symm
    have hdiff : q1.2 + 2 ≤ q2.2 ∨ q2.2 + 2 ≤ q1.2 := by omega
    rcases hdiff with h | h
    · have hreal : ((q1.2 : ℝ) + 2) ≤ (q2.2 : ℝ) := by exact_mod_cast h
      have hdiv := div_le_div_of_nonneg_right hreal hsqL_pos.le
      linarith
    · have hreal : ((q2.2 : ℝ) + 2) ≤ (q1.2 : ℝ) := by exact_mod_cast h
      have hdiv := div_le_div_of_nonneg_right hreal hsqL_pos.le
      linarith

private lemma crystalStepFn_eq_of_mem {L : ℕ} (hL : 1 ≤ L) {q : ℕ × ℕ}
    (hq : q ∈ validPairs L) {p : ℝ × ℝ} (hp : p ∈ cellRect L q) :
    crystalStepFn L p = cellVal L q := by
  unfold crystalStepFn
  rw [Finset.sum_eq_single q]
  · simp [hp]
  · intro q' hq' hne
    have hdisj := cellRect_disjoint hL hq hq' (Ne.symm hne)
    have hnot : p ∉ cellRect L q' := Set.disjoint_left.mp hdisj hp
    simp [hnot]
  · intro hnot; exact absurd hq hnot

private noncomputable def domFn (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then
    (20000000 : ℝ) * (p.1 + 1) ^ 2 * (p.2 + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16)
  else 0

private lemma domFn_nonneg (p : ℝ × ℝ) : 0 ≤ domFn p := by
  unfold domFn
  split_ifs with h
  · have h1 : 0 < p.1 := h.1
    have h2 : 0 < p.2 := h.2
    positivity
  · exact le_rfl

private lemma integrable_domFn : Integrable domFn := by
  have h1 : Integrable (fun x : ℝ => if 0 < x then (x + 1) ^ 2 * Real.exp (-x ^ 2 / 16) else 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (64 : ℝ) * Real.exp (-(1 / 32 : ℝ) * x ^ 2)) (Ioi 0) :=
      (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num)).const_mul _
    have hint_on : IntegrableOn (fun x : ℝ => (x + 1) ^ 2 * Real.exp (-x ^ 2 / 16)) (Ioi 0) := by
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_of_nonneg (by positivity)]
      have he : (1 / 32 : ℝ) * x ^ 2 + 1 ≤ Real.exp ((1 / 32 : ℝ) * x ^ 2) :=
        by linarith [Real.add_one_le_exp ((1 / 32 : ℝ) * x ^ 2)]
      have hpoly : (x + 1) ^ 2 ≤ 64 * ((1 / 32 : ℝ) * x ^ 2 + 1) := by
        nlinarith [sq_nonneg (x - 1)]
      have h1 : (x + 1) ^ 2 ≤ 64 * Real.exp ((1 / 32 : ℝ) * x ^ 2) := by linarith
      have hcomb : Real.exp ((1 / 32 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 16) =
          Real.exp (-(1 / 32 : ℝ) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      calc (x + 1) ^ 2 * Real.exp (-x ^ 2 / 16)
          ≤ (64 * Real.exp ((1 / 32 : ℝ) * x ^ 2)) * Real.exp (-x ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 64 * (Real.exp ((1 / 32 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 16)) := by ring
        _ = 64 * Real.exp (-(1 / 32 : ℝ) * x ^ 2) := by rw [hcomb]
    have hEq : (fun x : ℝ => if 0 < x then (x + 1) ^ 2 * Real.exp (-x ^ 2 / 16) else 0) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => (x + 1) ^ 2 * Real.exp (-x ^ 2 / 16)) := by
      ext x; simp [Set.indicator, Set.mem_Ioi]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hint_on
  have h2 : Integrable (fun y : ℝ => if 0 < y then (y + 1) * Real.exp (-y ^ 2 / 16) else 0) := by
    refine h1.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    · filter_upwards with y
      by_cases hy : 0 < y
      · simp only [hy, ite_true]
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      · simp [hy]
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (20000000 : ℝ) *
        ((if 0 < p.1 then (p.1 + 1) ^ 2 * Real.exp (-p.1 ^ 2 / 16) else 0) *
         (if 0 < p.2 then (p.2 + 1) * Real.exp (-p.2 ^ 2 / 16) else 0))) :=
    (h1.mul_prod h2).const_mul _
  refine hprod.congr ?_
  filter_upwards with p
  unfold domFn
  by_cases h1p : 0 < p.1 <;> by_cases h2p : 0 < p.2
  · simp only [h1p, h2p, and_self, ite_true]
    have hexp : Real.exp (-p.1 ^ 2 / 16) * Real.exp (-p.2 ^ 2 / 16) =
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by rw [← Real.exp_add]; congr 1; ring
    calc (20000000 : ℝ) * ((p.1 + 1) ^ 2 * Real.exp (-p.1 ^ 2 / 16) * ((p.2 + 1) * Real.exp (-p.2 ^ 2 / 16)))
        = (20000000 : ℝ) * (p.1 + 1) ^ 2 * (p.2 + 1) * (Real.exp (-p.1 ^ 2 / 16) * Real.exp (-p.2 ^ 2 / 16)) := by ring
      _ = (20000000 : ℝ) * (p.1 + 1) ^ 2 * (p.2 + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by rw [hexp]
  · simp [h1p, h2p]
  · simp [h1p, h2p]
  · simp [h1p, h2p]

private lemma stirlingSeq_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Stirling.stirlingSeq n ∧ Stirling.stirlingSeq n ≤ 2 := by
  have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hlo : (1 : ℝ) ≤ Stirling.stirlingSeq n :=
    le_trans hpi (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hhi : Stirling.stirlingSeq n ≤ 2 := by
    have h1 : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
      have hanti := Stirling.stirlingSeq'_antitone (show (0 : ℕ) ≤ n - 1 by omega)
      have hn' : (n - 1) + 1 = n := by omega
      change Stirling.stirlingSeq ((n - 1) + 1) ≤ Stirling.stirlingSeq (0 + 1) at hanti
      simpa [hn'] using hanti
    rw [Stirling.stirlingSeq_one] at h1
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hsq2 : (1.41 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiv : Real.exp 1 / Real.sqrt 2 ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    exact le_trans h1 hdiv
  exact ⟨hlo, hhi⟩

set_option maxHeartbeats 800000 in
private lemma binom_ratio_bulk_bound {L n1 n2 h1 h2 : ℕ} {p : ℝ × ℝ}
    (hL : 16 ≤ L) (hn1_eq : n1 = L / 2 - 1) (hn2_eq : n2 = L - L / 2)
    (hh1_le : h1 ≤ n1) (hh2_le : h2 ≤ n2)
    (hh1_par : (n1 - h1) % 2 = 0) (hh2_par : (n2 - h2) % 2 = 0)
    (hbulk : 2 * h1 ≤ n1 ∧ 2 * h2 ≤ n2)
    (hexp_base :
      Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
        ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) ≤
      8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) :
    (Nat.choose (n1 + 1) ((n1 - h1) / 2) : ℝ) ^ 2 * (Nat.choose (n2 + 1) ((n2 - h2) / 2) : ℝ) ^ 2 /
      ((2 : ℝ) ^ L * (Nat.choose (L + 1) ((n1 - h1) / 2 + (n2 - h2) / 2) : ℝ)) ≤
    (2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hN1_pos : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have hN2_pos : (0 : ℝ) < (n2 : ℝ) + 1 := by positivity
  have hNL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set k1 := (n1 - h1) / 2
  set k2 := (n2 - h2) / 2
  have hchoL_pos : (0 : ℝ) < (Nat.choose (L + 1) (k1 + k2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k1 + k2 ≤ L + 1)
  have hk1_lo : 1 ≤ k1 := by omega
  have hk1_hi : k1 < n1 + 1 := by omega
  have hk2_lo : 1 ≤ k2 := by omega
  have hk2_hi : k2 < n2 + 1 := by omega
  have hkL_lo : 1 ≤ k1 + k2 := by omega
  have hkL_hi : k1 + k2 < L + 1 := by omega
  have hS1 := choose_div_two_pow_eq_stirling (n1 + 1) k1 hk1_lo hk1_hi
  have hS2 := choose_div_two_pow_eq_stirling (n2 + 1) k2 hk2_lo hk2_hi
  have hSL := choose_div_two_pow_eq_stirling (L + 1) (k1 + k2) hkL_lo hkL_hi
  have hpow2_eq :
      (Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2 /
        ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)) =
      2 * (((Nat.choose (n1 + 1) k1 : ℝ) / (2 : ℝ) ^ (n1 + 1)) ^ 2 *
        ((Nat.choose (n2 + 1) k2 : ℝ) / (2 : ℝ) ^ (n2 + 1)) ^ 2 /
        ((Nat.choose (L + 1) (k1 + k2) : ℝ) / (2 : ℝ) ^ (L + 1))) := by
    have h2a : ((2 : ℝ) ^ (n1 + 1)) ^ 2 * ((2 : ℝ) ^ (n2 + 1)) ^ 2 =
        2 * (2 : ℝ) ^ L * (2 : ℝ) ^ (L + 1) := by
      rw [← mul_pow, ← pow_add, show n1 + 1 + (n2 + 1) = L + 1 by omega,
        sq, pow_succ (2 : ℝ) L]; ring
    have h2n1 : (2 : ℝ) ^ (n1 + 1) ≠ 0 := by positivity
    have h2n2 : (2 : ℝ) ^ (n2 + 1) ≠ 0 := by positivity
    have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
    have h2L1 : (2 : ℝ) ^ (L + 1) ≠ 0 := by positivity
    field_simp [h2n1, h2n2, h2L, h2L1, hchoL_pos.ne']
    rw [mul_assoc, h2a]; ring
  rw [hpow2_eq, hS1, hS2, hSL]
  set t1 := (((n1 + 1 : ℕ) : ℝ) - 2 * (k1 : ℝ)) / ((n1 + 1 : ℕ) : ℝ)
  set t2 := (((n2 + 1 : ℕ) : ℝ) - 2 * (k2 : ℝ)) / ((n2 + 1 : ℕ) : ℝ)
  set tL := (((L + 1 : ℕ) : ℝ) - 2 * ((k1 + k2 : ℕ) : ℝ)) / ((L + 1 : ℕ) : ℝ)
  have ht1_eq : t1 = ((h1 : ℝ) + 1) / ((n1 : ℝ) + 1) := by
    dsimp only [t1]; push_cast
    have : n1 + 1 = 2 * k1 + (h1 + 1) := by omega
    have hcast : (n1 : ℝ) + 1 = 2 * (k1 : ℝ) + ((h1 : ℝ) + 1) := by exact_mod_cast this
    congr 1; linarith
  have ht2_eq : t2 = ((h2 : ℝ) + 1) / ((n2 : ℝ) + 1) := by
    dsimp only [t2]; push_cast
    have : n2 + 1 = 2 * k2 + (h2 + 1) := by omega
    have hcast : (n2 : ℝ) + 1 = 2 * (k2 : ℝ) + ((h2 : ℝ) + 1) := by exact_mod_cast this
    congr 1; linarith
  have htL_eq : tL = ((h1 : ℝ) + (h2 : ℝ) + 2) / ((L : ℝ) + 1) := by
    dsimp only [tL]; push_cast
    have : L + 1 = 2 * (k1 + k2) + (h1 + h2 + 2) := by omega
    have hcast : (L : ℝ) + 1 = 2 * ((k1 : ℝ) + (k2 : ℝ)) + ((h1 : ℝ) + (h2 : ℝ) + 2) := by
      exact_mod_cast this
    congr 1; linarith
  have ht1_nn : 0 ≤ t1 := by rw [ht1_eq]; positivity
  have ht2_nn : 0 ≤ t2 := by rw [ht2_eq]; positivity
  have ht1_lt1 : t1 < 1 := by
    rw [ht1_eq, div_lt_one hN1_pos]
    have : h1 < n1 := by omega
    exact_mod_cast Nat.add_lt_add_right this 1
  have ht2_lt1 : t2 < 1 := by
    rw [ht2_eq, div_lt_one hN2_pos]
    have : h2 < n2 := by omega
    exact_mod_cast Nat.add_lt_add_right this 1
  set P1 := Stirling.stirlingSeq (n1 + 1) / (Stirling.stirlingSeq k1 * Stirling.stirlingSeq (n1 + 1 - k1)) *
    (1 / Real.sqrt 2) * Real.sqrt (((n1 + 1 : ℕ) : ℝ) / ((k1 : ℝ) * ((n1 + 1 - k1 : ℕ) : ℝ)))
  set P2 := Stirling.stirlingSeq (n2 + 1) / (Stirling.stirlingSeq k2 * Stirling.stirlingSeq (n2 + 1 - k2)) *
    (1 / Real.sqrt 2) * Real.sqrt (((n2 + 1 : ℕ) : ℝ) / ((k2 : ℝ) * ((n2 + 1 - k2 : ℕ) : ℝ)))
  set PL := Stirling.stirlingSeq (L + 1) / (Stirling.stirlingSeq (k1 + k2) * Stirling.stirlingSeq (L + 1 - (k1 + k2))) *
    (1 / Real.sqrt 2) * Real.sqrt (((L + 1 : ℕ) : ℝ) / (((k1 + k2 : ℕ) : ℝ) * ((L + 1 - (k1 + k2) : ℕ) : ℝ)))
  have hS1_pre : P1 ≤ 16 / (Real.sqrt 2 * Real.sqrt (L : ℝ)) := by
    have hs1 := stirlingSeq_bounds (by omega : 1 ≤ n1 + 1)
    have hsk1 := stirlingSeq_bounds hk1_lo
    have hsm1 := stirlingSeq_bounds (by omega : 1 ≤ n1 + 1 - k1)
    have hrat : Stirling.stirlingSeq (n1 + 1) / (Stirling.stirlingSeq k1 * Stirling.stirlingSeq (n1 + 1 - k1)) ≤ 2 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    have hsq : Real.sqrt (((n1 + 1 : ℕ) : ℝ) / ((k1 : ℝ) * ((n1 + 1 - k1 : ℕ) : ℝ))) ≤ 8 / Real.sqrt (L : ℝ) := by
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1_lo
      have hm1_pos : (0 : ℝ) < ((n1 + 1 - k1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n1 + 1 - k1)
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num), ← Real.sqrt_div (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (mul_pos hk1_pos hm1_pos) hL_pos]
      have hl1 : (L : ℝ) ≤ 16 * (k1 : ℝ) := by exact_mod_cast (by omega : L ≤ 16 * k1)
      have hl2 : (L : ℝ) ≤ 4 * ((n1 + 1 - k1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 4 * (n1 + 1 - k1))
      have hl3 : ((n1 + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ L)
      have hprod := mul_le_mul hl1 hl2 hL_pos.le (by positivity)
      calc ((n1 + 1 : ℕ) : ℝ) * (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hl3 hL_pos.le
        _ ≤ (16 * (k1 : ℝ)) * (4 * ((n1 + 1 - k1 : ℕ) : ℝ)) := hprod
        _ = 8 ^ 2 * ((k1 : ℝ) * ((n1 + 1 - k1 : ℕ) : ℝ)) := by ring
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hrat (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2))
      hsq (Real.sqrt_nonneg _) (by positivity)
    calc P1 ≤ 2 * (1 / Real.sqrt 2) * (8 / Real.sqrt (L : ℝ)) := hmul
      _ = 16 / (Real.sqrt 2 * Real.sqrt (L : ℝ)) := by ring
  have hS2_pre : P2 ≤ 16 / (Real.sqrt 2 * Real.sqrt (L : ℝ)) := by
    have hs2 := stirlingSeq_bounds (by omega : 1 ≤ n2 + 1)
    have hsk2 := stirlingSeq_bounds hk2_lo
    have hsm2 := stirlingSeq_bounds (by omega : 1 ≤ n2 + 1 - k2)
    have hrat : Stirling.stirlingSeq (n2 + 1) / (Stirling.stirlingSeq k2 * Stirling.stirlingSeq (n2 + 1 - k2)) ≤ 2 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    have hsq : Real.sqrt (((n2 + 1 : ℕ) : ℝ) / ((k2 : ℝ) * ((n2 + 1 - k2 : ℕ) : ℝ))) ≤ 8 / Real.sqrt (L : ℝ) := by
      have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast hk2_lo
      have hm2_pos : (0 : ℝ) < ((n2 + 1 - k2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n2 + 1 - k2)
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num), ← Real.sqrt_div (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (mul_pos hk2_pos hm2_pos) hL_pos]
      have hl1 : (L : ℝ) ≤ 16 * (k2 : ℝ) := by exact_mod_cast (by omega : L ≤ 16 * k2)
      have hl2 : (L : ℝ) ≤ 4 * ((n2 + 1 - k2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 4 * (n2 + 1 - k2))
      have hl3 : ((n2 + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : n2 + 1 ≤ L)
      have hprod := mul_le_mul hl1 hl2 hL_pos.le (by positivity)
      calc ((n2 + 1 : ℕ) : ℝ) * (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hl3 hL_pos.le
        _ ≤ (16 * (k2 : ℝ)) * (4 * ((n2 + 1 - k2 : ℕ) : ℝ)) := hprod
        _ = 8 ^ 2 * ((k2 : ℝ) * ((n2 + 1 - k2 : ℕ) : ℝ)) := by ring
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hrat (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2))
      hsq (Real.sqrt_nonneg _) (by positivity)
    calc P2 ≤ 2 * (1 / Real.sqrt 2) * (8 / Real.sqrt (L : ℝ)) := hmul
      _ = 16 / (Real.sqrt 2 * Real.sqrt (L : ℝ)) := by ring
  have hSL_pre : 1 / (4 * Real.sqrt (L : ℝ)) ≤ PL := by
    have hsL := stirlingSeq_bounds (by omega : 1 ≤ L + 1)
    have hskL := stirlingSeq_bounds hkL_lo
    have hsmL := stirlingSeq_bounds (by omega : 1 ≤ L + 1 - (k1 + k2))
    have hrat : (1 / 4 : ℝ) ≤
        Stirling.stirlingSeq (L + 1) / (Stirling.stirlingSeq (k1 + k2) * Stirling.stirlingSeq (L + 1 - (k1 + k2))) := by
      rw [le_div_iff₀ (by nlinarith)]; nlinarith
    have hsq : Real.sqrt 2 / Real.sqrt (L : ℝ) ≤
        Real.sqrt (((L + 1 : ℕ) : ℝ) / (((k1 + k2 : ℕ) : ℝ) * ((L + 1 - (k1 + k2) : ℕ) : ℝ))) := by
      have hkL_pos : (0 : ℝ) < ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast hkL_lo
      have hmL_pos : (0 : ℝ) < ((L + 1 - (k1 + k2) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + 1 - (k1 + k2))
      rw [← Real.sqrt_div (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hL_pos (mul_pos hkL_pos hmL_pos)]
      have hsum_k : ((k1 + k2 : ℕ) : ℝ) + ((L + 1 - (k1 + k2) : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (le_of_lt hkL_hi)
      have hamgm : 4 * (((k1 + k2 : ℕ) : ℝ) * ((L + 1 - (k1 + k2) : ℕ) : ℝ)) ≤ (((L + 1 : ℕ) : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (((k1 + k2 : ℕ) : ℝ) - ((L + 1 - (k1 + k2) : ℕ) : ℝ))]
      have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        push_cast
        have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        linarith
      have hmul2 : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ ((L + 1 : ℕ) : ℝ) * (2 * (L : ℝ)) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hL1 (by positivity)
      linarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hrat (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2))
      hsq (by positivity) (by positivity)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc 1 / (4 * Real.sqrt (L : ℝ))
        = (1 / 4) * (1 / Real.sqrt 2) * (Real.sqrt 2 / Real.sqrt (L : ℝ)) := by
          field_simp [hsq2_ne]
      _ ≤ PL := hmul
  have hexp_bulk :
      (Real.exp (-(((n1 + 1 : ℕ) : ℝ) * binKL t1))) ^ 2 *
        (Real.exp (-(((n2 + 1 : ℕ) : ℝ) * binKL t2))) ^ 2 /
        Real.exp (-(((L + 1 : ℕ) : ℝ) * binKL tL)) ≤
      8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
    have hconv : ((L + 1 : ℕ) : ℝ) * binKL tL ≤
        ((n1 + 1 : ℕ) : ℝ) * binKL t1 + ((n2 + 1 : ℕ) : ℝ) * binKL t2 := by
      set w1 := ((n1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
      set w2 := ((n2 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
      have hw : w1 + w2 = 1 := by
        dsimp only [w1, w2]; push_cast
        have hsum_n : (n1 : ℝ) + 1 + ((n2 : ℝ) + 1) = (L : ℝ) + 1 := by
          exact_mod_cast (by omega : n1 + 1 + (n2 + 1) = L + 1)
        rw [← add_div, hsum_n, div_self hNL_pos.ne']
      have htcomb : w1 * t1 + w2 * t2 = tL := by
        rw [ht1_eq, ht2_eq, htL_eq]; dsimp only [w1, w2]; push_cast
        field_simp [hN1_pos.ne', hN2_pos.ne', hNL_pos.ne']; ring
      have hc := binKL_convex (by linarith) ht1_lt1 (by linarith) ht2_lt1
        (by positivity) (by positivity) hw
      rw [htcomb] at hc
      have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) by positivity)
      dsimp only [w1, w2] at hmul
      have hL1_ne : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((L + 1 : ℕ) : ℝ) * binKL tL
          ≤ ((L + 1 : ℕ) : ℝ) * (((n1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) * binKL t1 +
              ((n2 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) * binKL t2) := hmul
        _ = ((n1 + 1 : ℕ) : ℝ) * binKL t1 + ((n2 + 1 : ℕ) : ℝ) * binKL t2 := by
            field_simp [hL1_ne]
    have hkl1 : t1 ^ 2 / 2 ≤ binKL t1 := binKL_ge_half_sq ht1_nn ht1_lt1
    have hkl2 : t2 ^ 2 / 2 ≤ binKL t2 := binKL_ge_half_sq ht2_nn ht2_lt1
    have hsq1 : ((n1 + 1 : ℕ) : ℝ) * (t1 ^ 2 / 2) = ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) := by
      rw [ht1_eq]; push_cast; field_simp [hN1_pos.ne']
    have hsq2 : ((n2 + 1 : ℕ) : ℝ) * (t2 ^ 2 / 2) = ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) := by
      rw [ht2_eq]; push_cast; field_simp [hN2_pos.ne']
    have hexp_le1 : Real.exp ((2 : ℕ) * -(((n1 + 1 : ℕ) : ℝ) * binKL t1) +
          (2 : ℕ) * -(((n2 + 1 : ℕ) : ℝ) * binKL t2) - -(((L + 1 : ℕ) : ℝ) * binKL tL)) ≤
        Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
          ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) := by
      apply Real.exp_le_exp.mpr
      have hb1 := mul_le_mul_of_nonneg_left hkl1 (show (0 : ℝ) ≤ ((n1 + 1 : ℕ) : ℝ) by positivity)
      have hb2 := mul_le_mul_of_nonneg_left hkl2 (show (0 : ℝ) ≤ ((n2 + 1 : ℕ) : ℝ) by positivity)
      rw [hsq1] at hb1
      rw [hsq2] at hb2
      push_cast at hconv hb1 hb2 ⊢
      linarith
    have hexp_le2 : 8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) ≤
        8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
      have := Real.exp_le_exp.mpr (show -(p.1 ^ 2 + p.2 ^ 2) / 4 ≤ -(p.1 ^ 2 + p.2 ^ 2) / 16 by
        nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      linarith
    exact le_trans hexp_le1 (le_trans hexp_base hexp_le2)
  have hP1_nn : 0 ≤ P1 := by
    have hs1 := (stirlingSeq_bounds (by omega : 1 ≤ n1 + 1)).1
    have hsk1 := (stirlingSeq_bounds hk1_lo).1
    have hsm1 := (stirlingSeq_bounds (by omega : 1 ≤ n1 + 1 - k1)).1
    dsimp only [P1]; positivity
  have hP2_nn : 0 ≤ P2 := by
    have hs2 := (stirlingSeq_bounds (by omega : 1 ≤ n2 + 1)).1
    have hsk2 := (stirlingSeq_bounds hk2_lo).1
    have hsm2 := (stirlingSeq_bounds (by omega : 1 ≤ n2 + 1 - k2)).1
    dsimp only [P2]; positivity
  simp_rw [neg_mul]
  have hrearr :
      2 * ((P1 * Real.exp (-(((n1 + 1 : ℕ) : ℝ) * binKL t1))) ^ 2 *
        (P2 * Real.exp (-(((n2 + 1 : ℕ) : ℝ) * binKL t2))) ^ 2 /
        (PL * Real.exp (-(((L + 1 : ℕ) : ℝ) * binKL tL)))) =
      (2 * (P1 ^ 2 * P2 ^ 2 / PL)) *
        ((Real.exp (-(((n1 + 1 : ℕ) : ℝ) * binKL t1))) ^ 2 *
          (Real.exp (-(((n2 + 1 : ℕ) : ℝ) * binKL t2))) ^ 2 /
          Real.exp (-(((L + 1 : ℕ) : ℝ) * binKL tL))) := by ring
  rw [hrearr]
  have hP_le : 2 * (P1 ^ 2 * P2 ^ 2 / PL) ≤ 131072 / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
    have hP1_sq : P1 ^ 2 ≤ (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hP1_nn hS1_pre 2
    have hP2_sq : P2 ^ 2 ≤ (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hP2_nn hS2_pre 2
    have hnum : P1 ^ 2 * P2 ^ 2 ≤ (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 *
        (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 :=
      mul_le_mul hP1_sq hP2_sq (sq_nonneg _) (by positivity)
    have hdiv : P1 ^ 2 * P2 ^ 2 / PL ≤
        ((16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 *
          (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2) / (1 / (4 * Real.sqrt (L : ℝ))) :=
      div_le_div₀ (by positivity) hnum (by positivity) hSL_pre
    have hsimp : 2 * (((16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2 *
          (16 / (Real.sqrt 2 * Real.sqrt (L : ℝ))) ^ 2) / (1 / (4 * Real.sqrt (L : ℝ)))) =
        131072 / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqL : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
      rw [div_pow, mul_pow, hsq2, hsqL]
      field_simp [hL_pos.ne', hsqL_pos.ne']
      rw [hsqL]
      ring
    linarith
  calc (2 * (P1 ^ 2 * P2 ^ 2 / PL)) *
          ((Real.exp (-(((n1 + 1 : ℕ) : ℝ) * binKL t1))) ^ 2 *
            (Real.exp (-(((n2 + 1 : ℕ) : ℝ) * binKL t2))) ^ 2 /
            Real.exp (-(((L + 1 : ℕ) : ℝ) * binKL tL)))
      ≤ (131072 / ((L : ℝ) * Real.sqrt (L : ℝ))) * (8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16)) :=
        mul_le_mul hP_le hexp_bulk (by positivity) (by positivity)
    _ = 1048576 / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by ring
    _ ≤ (2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
private lemma binom_ratio_tail_bound {L n1 n2 h1 h2 : ℕ} {p : ℝ × ℝ}
    (hL : 16 ≤ L) (hn1_eq : n1 = L / 2 - 1) (hn2_eq : n2 = L - L / 2)
    (hh1_le : h1 ≤ n1) (hh2_le : h2 ≤ n2)
    (hh1_par : (n1 - h1) % 2 = 0) (hh2_par : (n2 - h2) % 2 = 0)
    (htail : ¬ (2 * h1 ≤ n1 ∧ 2 * h2 ≤ n2))
    (hexp_base :
      Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
        ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) ≤
      8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) :
    (Nat.choose (n1 + 1) ((n1 - h1) / 2) : ℝ) ^ 2 * (Nat.choose (n2 + 1) ((n2 - h2) / 2) : ℝ) ^ 2 /
      ((2 : ℝ) ^ L * (Nat.choose (L + 1) ((n1 - h1) / 2 + (n2 - h2) / 2) : ℝ)) ≤
    (2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hn1_leL : (n1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ L)
  have hn2_leL : (n2 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : n2 + 1 ≤ L)
  set k1 := (n1 - h1) / 2
  set k2 := (n2 - h2) / 2
  have hchoL_pos : (0 : ℝ) < (Nat.choose (L + 1) (k1 + k2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k1 + k2 ≤ L + 1)
  have hvand : (Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ) ≤
      (Nat.choose (L + 1) (k1 + k2) : ℝ) := by
    have h := choose_mul_choose_le_choose_add (n1 + 1) (n2 + 1) k1 k2
    have hadd : n1 + 1 + (n2 + 1) = L + 1 := by omega
    rw [hadd] at h
    exact_mod_cast h
  have hstep1 :
      (Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2 /
        ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)) ≤
      2 * (((Nat.choose (n1 + 1) k1 : ℝ) / (2 : ℝ) ^ (n1 + 1)) *
        ((Nat.choose (n2 + 1) k2 : ℝ) / (2 : ℝ) ^ (n2 + 1))) := by
    have h2eq : (2 : ℝ) ^ (n1 + 1) * (2 : ℝ) ^ (n2 + 1) = 2 * (2 : ℝ) ^ L := by
      rw [← pow_add, show n1 + 1 + (n2 + 1) = L + 1 by omega, pow_succ, mul_comm]
    rw [div_le_iff₀ (by positivity)]
    calc (Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2
        = ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) *
          ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) := by ring
      _ ≤ ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) *
          (Nat.choose (L + 1) (k1 + k2) : ℝ) :=
          mul_le_mul_of_nonneg_left hvand (by positivity)
      _ = 2 * ((Nat.choose (n1 + 1) k1 : ℝ) / (2 : ℝ) ^ (n1 + 1) *
            ((Nat.choose (n2 + 1) k2 : ℝ) / (2 : ℝ) ^ (n2 + 1))) *
          ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)) := by
          have h2n1 : (2 : ℝ) ^ (n1 + 1) ≠ 0 := by positivity
          have h2n2 : (2 : ℝ) ^ (n2 + 1) ≠ 0 := by positivity
          have hcancel : (2 * (2 : ℝ) ^ L) / ((2 : ℝ) ^ (n1 + 1) * (2 : ℝ) ^ (n2 + 1)) = 1 := by
            rw [h2eq, div_self (by positivity)]
          calc ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) * (Nat.choose (L + 1) (k1 + k2) : ℝ)
              = ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) * (Nat.choose (L + 1) (k1 + k2) : ℝ) * 1 := (mul_one _).symm
            _ = ((Nat.choose (n1 + 1) k1 : ℝ) * (Nat.choose (n2 + 1) k2 : ℝ)) * (Nat.choose (L + 1) (k1 + k2) : ℝ) *
                  ((2 * (2 : ℝ) ^ L) / ((2 : ℝ) ^ (n1 + 1) * (2 : ℝ) ^ (n2 + 1))) := by rw [hcancel]
            _ = 2 * ((Nat.choose (n1 + 1) k1 : ℝ) / (2 : ℝ) ^ (n1 + 1) *
                  ((Nat.choose (n2 + 1) k2 : ℝ) / (2 : ℝ) ^ (n2 + 1))) *
                ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)) := by ring
  have hh1_exp := choose_div_two_pow_le_exp (n1 + 1) k1 (by omega) (by omega)
  have hh2_exp := choose_div_two_pow_le_exp (n2 + 1) k2 (by omega) (by omega)
  have heq1 : ((n1 + 1 : ℕ) : ℝ) - 2 * (k1 : ℝ) = (h1 : ℝ) + 1 := by
    have : n1 + 1 = 2 * k1 + (h1 + 1) := by omega
    have hcast : ((n1 + 1 : ℕ) : ℝ) = 2 * (k1 : ℝ) + ((h1 : ℝ) + 1) := by exact_mod_cast this
    linarith
  have heq2 : ((n2 + 1 : ℕ) : ℝ) - 2 * (k2 : ℝ) = (h2 : ℝ) + 1 := by
    have : n2 + 1 = 2 * k2 + (h2 + 1) := by omega
    have hcast : ((n2 + 1 : ℕ) : ℝ) = 2 * (k2 : ℝ) + ((h2 : ℝ) + 1) := by exact_mod_cast this
    linarith
  rw [heq1, Nat.cast_add, Nat.cast_one] at hh1_exp
  rw [heq2, Nat.cast_add, Nat.cast_one] at hh2_exp
  have hhoeff : ((Nat.choose (n1 + 1) k1 : ℝ) / (2 : ℝ) ^ (n1 + 1)) *
        ((Nat.choose (n2 + 1) k2 : ℝ) / (2 : ℝ) ^ (n2 + 1)) ≤
      Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
        ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) := by
    have hmul := mul_le_mul hh1_exp hh2_exp (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show -(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1))) +
      -(((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1))) =
      -(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
        ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1))) by ring] at hmul
  set E := ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) + ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1))
  have hE_ge : (L : ℝ) / 32 ≤ E := by
    have hcases : n1 < 2 * h1 ∨ n2 < 2 * h2 := by omega
    rcases hcases with hc | hc
    · have hl1 : (L : ℝ) / 4 ≤ (h1 : ℝ) + 1 := by
        have : L ≤ 4 * (h1 + 1) := by omega
        have hcast : (L : ℝ) ≤ 4 * ((h1 : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hsq : (L : ℝ) ^ 2 / 16 ≤ ((h1 : ℝ) + 1) ^ 2 := by nlinarith
      have hd : (L : ℝ) / 32 ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) := by
        calc (L : ℝ) / 32 = ((L : ℝ) ^ 2 / 16) / (2 * (L : ℝ)) := by field_simp [hL_pos.ne']; ring
          _ ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * (L : ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
          _ ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hnn : 0 ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) := by positivity
      linarith
    · have hl2 : (L : ℝ) / 4 ≤ (h2 : ℝ) + 1 := by
        have : L ≤ 4 * (h2 + 1) := by omega
        have hcast : (L : ℝ) ≤ 4 * ((h2 : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hsq : (L : ℝ) ^ 2 / 16 ≤ ((h2 : ℝ) + 1) ^ 2 := by nlinarith
      have hd : (L : ℝ) / 32 ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) := by
        calc (L : ℝ) / 32 = ((L : ℝ) ^ 2 / 16) / (2 * (L : ℝ)) := by field_simp [hL_pos.ne']; ring
          _ ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * (L : ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
          _ ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hnn : 0 ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) := by positivity
      linarith
  have hsplit : Real.exp (-E) = Real.exp (-E / 2) * Real.exp (-E / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hhalf1 : Real.exp (-E / 2) ≤ 3 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
    have hsq : (Real.exp (-E / 2)) ^ 2 = Real.exp (-E) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hle : Real.exp (-E) ≤ 8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) := hexp_base
    have hle2 : 8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) ≤
        (3 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_m : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) ≤
          Real.exp ((2 : ℕ) * (-(p.1 ^ 2 + p.2 ^ 2) / 16)) := by
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hpos := Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2) / 4)
      calc 8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)
          ≤ 9 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) := by linarith
        _ ≤ 9 * Real.exp ((2 : ℕ) * (-(p.1 ^ 2 + p.2 ^ 2) / 16)) := by linarith
        _ = 3 ^ 2 * Real.exp ((2 : ℕ) * (-(p.1 ^ 2 + p.2 ^ 2) / 16)) := by norm_num
    have hsq_le : (Real.exp (-E / 2)) ^ 2 ≤ (3 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16)) ^ 2 := by
      linarith
    have hpos1 := Real.exp_pos (-E / 2)
    have hpos2 := Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2) / 16)
    nlinarith
  have hhalf2 : Real.exp (-E / 2) ≤ 10 ^ 5 / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
    have hu : (L : ℝ) / 64 ≤ E / 2 := by linarith
    have h1 : Real.exp (-E / 2) ≤ Real.exp (-(L : ℝ) / 64) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : ((L : ℝ) / 128) ^ 2 ≤ Real.exp ((L : ℝ) / 64) := by
      have h' : (L : ℝ) / 128 ≤ Real.exp ((L : ℝ) / 128) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have hsq := pow_le_pow_left₀ (by positivity) h' 2
      have hpow : (Real.exp ((L : ℝ) / 128)) ^ 2 = Real.exp ((L : ℝ) / 64) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [hpow] at hsq
    have h3 : Real.exp (-(L : ℝ) / 64) ≤ 16384 / (L : ℝ) ^ 2 := by
      rw [show -(L : ℝ) / 64 = -((L : ℝ) / 64) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < ((L : ℝ) / 128) ^ 2) h2
      convert hinv using 1
      field_simp [hL_pos.ne']; ring
    have h4 : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have hsq : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        rw [Real.sqrt_le_left hL_pos.le]; nlinarith
      nlinarith
    have h5 : 16384 / (L : ℝ) ^ 2 ≤ 10 ^ 5 / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  calc (Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2 /
          ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ))
      ≤ 2 * Real.exp (-E) := by linarith [hstep1, hhoeff]
    _ = 2 * (Real.exp (-E / 2) * Real.exp (-E / 2)) := by rw [hsplit]
    _ ≤ 2 * ((10 ^ 5 / ((L : ℝ) * Real.sqrt (L : ℝ))) * (3 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16))) := by
        have hmul := mul_le_mul hhalf2 hhalf1 (Real.exp_pos _).le (by positivity)
        linarith
    _ = 600000 / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by ring
    _ ≤ (2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
private lemma crystalStepFn_le_domFn (L : ℕ) (hL : 16 ≤ L) (p : ℝ × ℝ) :
    ‖crystalStepFn L p‖ ≤ domFn p := by
  rw [Real.norm_of_nonneg (crystalStepFn_nonneg L p)]
  by_cases hex : ∃ q ∈ validPairs L, p ∈ cellRect L q
  · rcases hex with ⟨q, hq, hp⟩
    rw [crystalStepFn_eq_of_mem (by omega) hq hp]
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    have hsqL_ge4 : 4 ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hL_pos.le]; exact_mod_cast hL
    rcases hp with ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
    have hp1_pos : 0 < p.1 := lt_of_le_of_lt (by positivity) hp1a
    have hp2_pos : 0 < p.2 := lt_of_le_of_lt (by positivity) hp2a
    unfold domFn
    simp only [hp1_pos, hp2_pos, and_self, ite_true]
    simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hq
    set n1 := L / 2 - 1
    set n2 := L - L / 2
    set h1 := q.1 - 1
    set h2 := q.2
    have hn1_ge : 7 ≤ n1 := by omega
    have hn2_ge : 8 ≤ n2 := by omega
    have hsum_n : n1 + n2 + 1 = L := by omega
    have hh1_le : h1 ≤ n1 := by omega
    have hh2_le : h2 ≤ n2 := by omega
    have hh1_par : (n1 - h1) % 2 = 0 := by omega
    have hh2_par : (n2 - h2) % 2 = 0 := by omega
    have hhL_eq : q.1 + q.2 = h1 + h2 + 1 := by omega
    have hhL_le : h1 + h2 + 1 ≤ L := by omega
    have hhL_par : (L - (h1 + h2 + 1)) % 2 = 0 := by omega
    set k1 := (n1 - h1) / 2
    set k2 := (n2 - h2) / 2
    have hkL_eq : (L - (h1 + h2 + 1)) / 2 = k1 + k2 := by omega
    -- Rewrite cellVal using ballotMult_eq_choose_mul
    have hm1 := ballotMult_eq_choose_mul n1 h1 hh1_le hh1_par
    have hm2 := ballotMult_eq_choose_mul n2 h2 hh2_le hh2_par
    have hmL := ballotMult_eq_choose_mul L (h1 + h2 + 1) hhL_le hhL_par
    rw [hkL_eq] at hmL
    -- Cell bounds: h1 + 1 ≤ (p.1 + 1) * √L and (h1 + 1)^2 ≥ L * p.1^2 / 2 - 1
    have hh1_lt : (h1 : ℝ) < p.1 * Real.sqrt (L : ℝ) := (div_lt_iff₀ hsqL_pos).mp hp1a
    have hh2_lt : (h2 : ℝ) < p.2 * Real.sqrt (L : ℝ) := (div_lt_iff₀ hsqL_pos).mp hp2a
    have hh1_ge : p.1 * Real.sqrt (L : ℝ) ≤ (h1 : ℝ) + 2 := (le_div_iff₀ hsqL_pos).mp hp1b
    have hh2_ge : p.2 * Real.sqrt (L : ℝ) ≤ (h2 : ℝ) + 2 := (le_div_iff₀ hsqL_pos).mp hp2b
    have hh1_up : (h1 : ℝ) + 1 ≤ (p.1 + 1) * Real.sqrt (L : ℝ) := by nlinarith
    have hh2_up : (h2 : ℝ) + 1 ≤ (p.2 + 1) * Real.sqrt (L : ℝ) := by nlinarith
    have hh1_sq : (L : ℝ) * p.1 ^ 2 / 2 - 1 ≤ ((h1 : ℝ) + 1) ^ 2 := by
      have hsq : (p.1 * Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) * p.1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
      nlinarith [sq_nonneg ((h1 : ℝ) + 1 - 1)]
    have hh2_sq : (L : ℝ) * p.2 ^ 2 / 2 - 1 ≤ ((h2 : ℝ) + 1) ^ 2 := by
      have hsq : (p.2 * Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) * p.2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
      nlinarith [sq_nonneg ((h2 : ℝ) + 1 - 1)]
    -- Factor cellVal L q into prefactor * poly * binomRatio
    have hN1_pos : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
    have hN2_pos : (0 : ℝ) < (n2 : ℝ) + 1 := by positivity
    have hNL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hchoL_pos : (0 : ℝ) < (Nat.choose (L + 1) (k1 + k2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k1 + k2 ≤ L + 1)
    have hcell_eq : cellVal L q =
        ((L : ℝ) ^ 3 * ((L : ℝ) + 1) / (4 * ((n1 : ℝ) + 1) ^ 2 * ((n2 : ℝ) + 1) ^ 2)) *
        ((((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ^ 2) / (((h1 : ℝ) + (h2 : ℝ) + 2))) *
        (((Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2) /
          ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ))) := by
      unfold cellVal
      rw [hhL_eq, Nat.cast_mul, hm1, hm2, hmL]
      have hsum_h : ((h1 + h2 + 1 : ℕ) : ℝ) + 1 = (h1 : ℝ) + (h2 : ℝ) + 2 := by push_cast; ring
      rw [hsum_h]
      have hden1 : (h1 : ℝ) + (h2 : ℝ) + 2 ≠ 0 := by positivity
      have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [hN1_pos.ne', hN2_pos.ne', hNL_pos.ne', hchoL_pos.ne', hden1, h2L]
      ring
    rw [hcell_eq]
    -- Bound prefactor ≤ 10
    have hpref_le : (L : ℝ) ^ 3 * ((L : ℝ) + 1) / (4 * ((n1 : ℝ) + 1) ^ 2 * ((n2 : ℝ) + 1) ^ 2) ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hn1_lo : (3 / 8 : ℝ) * (L : ℝ) ≤ (n1 : ℝ) + 1 := by
        have : 3 * L ≤ 8 * (n1 + 1) := by omega
        have hcast : (3 * L : ℝ) ≤ 8 * ((n1 : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hn2_lo : (1 / 2 : ℝ) * (L : ℝ) ≤ (n2 : ℝ) + 1 := by
        have : L ≤ 2 * (n2 + 1) := by omega
        have hcast : (L : ℝ) ≤ 2 * ((n2 : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hL1_hi : (L : ℝ) + 1 ≤ (17 / 16 : ℝ) * (L : ℝ) := by
        have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hsq1 : (9 / 64 : ℝ) * (L : ℝ) ^ 2 ≤ ((n1 : ℝ) + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hn1_lo 2
        linarith [show ((3 / 8 : ℝ) * (L : ℝ)) ^ 2 = (9 / 64 : ℝ) * (L : ℝ) ^ 2 by ring]
      have hsq2 : (1 / 4 : ℝ) * (L : ℝ) ^ 2 ≤ ((n2 : ℝ) + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hn2_lo 2
        linarith [show ((1 / 2 : ℝ) * (L : ℝ)) ^ 2 = (1 / 4 : ℝ) * (L : ℝ) ^ 2 by ring]
      have hmul : (9 / 256 : ℝ) * (L : ℝ) ^ 4 ≤ ((n1 : ℝ) + 1) ^ 2 * ((n2 : ℝ) + 1) ^ 2 := by
        have := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        linarith [show (9 / 64 : ℝ) * (L : ℝ) ^ 2 * ((1 / 4 : ℝ) * (L : ℝ) ^ 2) = (9 / 256 : ℝ) * (L : ℝ) ^ 4 by ring]
      have hlhs : (L : ℝ) ^ 3 * ((L : ℝ) + 1) ≤ (17 / 16 : ℝ) * (L : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hL1_hi (pow_nonneg hL_pos.le 3)
        linarith [show (L : ℝ) ^ 3 * ((17 / 16 : ℝ) * (L : ℝ)) = (17 / 16 : ℝ) * (L : ℝ) ^ 4 by ring]
      have hL4 : 0 ≤ (L : ℝ) ^ 4 := pow_nonneg hL_pos.le 4
      linarith
    -- Bound poly ≤ (p.1 + 1)^2 * (p.2 + 1) * L * √L
    have hpoly_le : ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ^ 2 / ((h1 : ℝ) + (h2 : ℝ) + 2) ≤
        (p.1 + 1) ^ 2 * (p.2 + 1) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by
      have hp1_le : ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ^ 2 / ((h1 : ℝ) + (h2 : ℝ) + 2) ≤
          ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have hle : (h2 : ℝ) + 1 ≤ (h1 : ℝ) + (h2 : ℝ) + 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) by positivity)
        linarith [show ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) * ((h2 : ℝ) + 1) = ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ^ 2 by ring]
      have hsq : ((h1 : ℝ) + 1) ^ 2 ≤ ((p.1 + 1) * Real.sqrt (L : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hh1_up 2
      have hp2_le : ((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ≤
          ((p.1 + 1) * Real.sqrt (L : ℝ)) ^ 2 * ((p.2 + 1) * Real.sqrt (L : ℝ)) :=
        mul_le_mul hsq hh2_up (by positivity) (by positivity)
      have hp3_eq : ((p.1 + 1) * Real.sqrt (L : ℝ)) ^ 2 * ((p.2 + 1) * Real.sqrt (L : ℝ)) =
          (p.1 + 1) ^ 2 * (p.2 + 1) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
      linarith
    -- Now bound the binomial ratio by 2 * 10^6 / (L * √L) * exp(-(p.1^2 + p.2^2)/16)
    have hbinom_le :
        (Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2 /
          ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)) ≤
        (2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
      -- Common exponential bound from (h1+1)^2/(2(n1+1)) + (h2+1)^2/(2(n2+1))
      have hn1_leL : (n1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ L)
      have hn2_leL : (n2 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : n2 + 1 ≤ L)
      have hexp_base :
          Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
            ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) ≤
          8 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) := by
        have he1_sq : (L : ℝ) * p.1 ^ 2 / 2 - 1 ≤ ((h1 : ℝ) + 1) ^ 2 := hh1_sq
        have he2_sq : (L : ℝ) * p.2 ^ 2 / 2 - 1 ≤ ((h2 : ℝ) + 1) ^ 2 := hh2_sq
        have hd1 : p.1 ^ 2 / 4 - 1 / (2 * (L : ℝ)) ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) := by
          calc p.1 ^ 2 / 4 - 1 / (2 * (L : ℝ))
              = ((L : ℝ) * p.1 ^ 2 / 2 - 1) / (2 * (L : ℝ)) := by field_simp [hL_pos.ne']; ring
            _ ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * (L : ℝ)) :=
                div_le_div_of_nonneg_right he1_sq (by positivity)
            _ ≤ ((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hd2 : p.2 ^ 2 / 4 - 1 / (2 * (L : ℝ)) ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) := by
          calc p.2 ^ 2 / 4 - 1 / (2 * (L : ℝ))
              = ((L : ℝ) * p.2 ^ 2 / 2 - 1) / (2 * (L : ℝ)) := by field_simp [hL_pos.ne']; ring
            _ ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * (L : ℝ)) :=
                div_le_div_of_nonneg_right he2_sq (by positivity)
            _ ≤ ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hinvL : 1 / (L : ℝ) ≤ 1 := by
          rw [div_le_one hL_pos]; exact_mod_cast (by omega : 1 ≤ L)
        have hexp_le : Real.exp (-(((h1 : ℝ) + 1) ^ 2 / (2 * ((n1 : ℝ) + 1)) +
              ((h2 : ℝ) + 1) ^ 2 / (2 * ((n2 : ℝ) + 1)))) ≤
            Real.exp (1 + -(p.1 ^ 2 + p.2 ^ 2) / 4) := by
          apply Real.exp_le_exp.mpr
          have hsum2 : 1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ)) = 1 / (L : ℝ) := by ring
          linarith
        rw [Real.exp_add] at hexp_le
        have he1 : Real.exp 1 ≤ 8 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2) / 4)]
      by_cases hbulk : 2 * h1 ≤ n1 ∧ 2 * h2 ≤ n2
      · exact binom_ratio_bulk_bound hL rfl rfl hh1_le hh2_le hh1_par hh2_par hbulk hexp_base
      · exact binom_ratio_tail_bound hL rfl rfl hh1_le hh2_le hh1_par hh2_par hbulk hexp_base
    -- Combine hpref_le, hpoly_le, hbinom_le
    have hLsq_ne : (L : ℝ) * Real.sqrt (L : ℝ) ≠ 0 := by positivity
    calc ((L : ℝ) ^ 3 * ((L : ℝ) + 1) / (4 * ((n1 : ℝ) + 1) ^ 2 * ((n2 : ℝ) + 1) ^ 2)) *
            (((h1 : ℝ) + 1) ^ 2 * ((h2 : ℝ) + 1) ^ 2 / ((h1 : ℝ) + (h2 : ℝ) + 2)) *
            ((Nat.choose (n1 + 1) k1 : ℝ) ^ 2 * (Nat.choose (n2 + 1) k2 : ℝ) ^ 2 /
              ((2 : ℝ) ^ L * (Nat.choose (L + 1) (k1 + k2) : ℝ)))
        ≤ (10 * ((p.1 + 1) ^ 2 * (p.2 + 1) * ((L : ℝ) * Real.sqrt (L : ℝ)))) *
            ((2000000 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16)) := by
          apply mul_le_mul
          · exact mul_le_mul hpref_le hpoly_le (by positivity) (by norm_num)
          · exact hbinom_le
          · positivity
          · positivity
      _ = (20000000 : ℝ) * (p.1 + 1) ^ 2 * (p.2 + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 16) := by
          field_simp [hLsq_ne]
          norm_num
  · -- p is not in any cellRect L q, so crystalStepFn L p = 0 ≤ domFn p
    have hzero : crystalStepFn L p = 0 := by
      unfold crystalStepFn
      apply Finset.sum_eq_zero
      intro q hq
      have hnot : p ∉ cellRect L q := fun hp => hex ⟨q, hq, hp⟩
      simp [hnot]
    rw [hzero]
    exact domFn_nonneg p

/-- Local Ballot central limit theorem: if `n L / L → c > 0`, `h L / √L → x > 0`,
and eventually `h L ≤ n L` with `2 ∣ (n L - h L)`, then
`L * ballotMult (n L) (h L) / 2^(n L) → (2 √2 / (c √(π c))) * x * exp(-x² / (2 c))`. -/
private lemma tendsto_ballot_scaled (n h : ℕ → ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x)
    (hn : Tendsto (fun L : ℕ => (n L : ℝ) / (L : ℝ)) atTop (𝓝 c))
    (hh : Tendsto (fun L : ℕ => (h L : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 x))
    (hpar : ∀ᶠ L in atTop, h L ≤ n L ∧ (n L - h L) % 2 = 0) :
    Tendsto (fun L : ℕ => (L : ℝ) * (ballotMult (n L) (h L) : ℝ) / (2 : ℝ) ^ (n L)) atTop
      (𝓝 (Real.sqrt (2 / (Real.pi * c)) * (2 * x / c) * Real.exp (-(x ^ 2) / (2 * c)))) := by
  -- Helper: n L → ∞, k L → ∞, n L + 1 - k L → ∞, and (h L + 1)/(n L + 1) → 0
  have hL_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqL_atTop : Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) atTop atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun y hy => by
      have h1 : max 0 b ≤ Real.sqrt y := by
        rw [Real.le_sqrt (le_max_left _ _) (le_trans (sq_nonneg _) hy)]; exact hy
      exact le_trans (le_max_right _ _) h1⟩).comp hL_atTop
  have hn1_ratio : Tendsto (fun L : ℕ => ((n L + 1 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 c) := by
    have h1 : ∀ᶠ L in atTop, ((n L + 1 : ℕ) : ℝ) / (L : ℝ) = (n L : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with L _
      push_cast; rw [add_div]
    rw [tendsto_congr' h1]
    have h0 : Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_atTop
    simpa using hn.add h0
  have hh1_ratio : Tendsto (fun L : ℕ => ((h L : ℝ) + 1) / Real.sqrt (L : ℝ)) atTop (𝓝 x) := by
    have h1 : ∀ᶠ L in atTop, ((h L : ℝ) + 1) / Real.sqrt (L : ℝ) =
        (h L : ℝ) / Real.sqrt (L : ℝ) + 1 / Real.sqrt (L : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with L _
      rw [add_div]
    rw [tendsto_congr' h1]
    have h0 : Tendsto (fun L : ℕ => (1 : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqL_atTop
    simpa using hh.add h0
  -- t L = (h L + 1) / (n L + 1) → 0
  have ht_zero : Tendsto (fun L : ℕ => ((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hrew : ∀ᶠ L in atTop, ((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ) =
        (((h L : ℝ) + 1) / Real.sqrt (L : ℝ)) / (((n L + 1 : ℕ) : ℝ) / (L : ℝ)) * (1 / Real.sqrt (L : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      have hsqL2 : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
      field_simp [hL_pos.ne', hsqL]
      exact hsqL2
    rw [tendsto_congr' hrew]
    have h0 : Tendsto (fun L : ℕ => (1 : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqL_atTop
    have h1 := (hh1_ratio.div hn1_ratio hc.ne').mul h0
    simpa using h1
  -- (n L + 1) * binKL (t L) → x^2 / (2 c)
  have hkl_lim : Tendsto (fun L : ℕ =>
      ((n L + 1 : ℕ) : ℝ) * binKL (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ))) atTop (𝓝 (x ^ 2 / (2 * c))) := by
    have hquad : Tendsto (fun L : ℕ =>
        ((n L + 1 : ℕ) : ℝ) * ((((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 2 / 2)) atTop
        (𝓝 (x ^ 2 / (2 * c))) := by
      have hrew : ∀ᶠ L in atTop,
          ((n L + 1 : ℕ) : ℝ) * ((((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 2 / 2) =
          (((h L : ℝ) + 1) / Real.sqrt (L : ℝ)) ^ 2 / (2 * (((n L + 1 : ℕ) : ℝ) / (L : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        have hsqL : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
        have hn1_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) := by positivity
        simp_rw [div_pow]
        rw [hsqL]
        field_simp [hL_pos.ne', hn1_pos.ne']
      rw [tendsto_congr' hrew]
      exact (hh1_ratio.pow 2).div (hn1_ratio.const_mul 2) (by positivity)
    have hrem : Tendsto (fun L : ℕ =>
        ((n L + 1 : ℕ) : ℝ) * ((((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 4)) atTop (𝓝 0) := by
      have hrew : ∀ᶠ L in atTop,
          ((n L + 1 : ℕ) : ℝ) * ((((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 4) =
          (((n L + 1 : ℕ) : ℝ) * ((((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 2 / 2)) *
            (2 * (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 2) := by
        filter_upwards with L; ring
      rw [tendsto_congr' hrew]
      have h0 : Tendsto (fun L : ℕ => 2 * (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using (ht_zero.pow 2).const_mul 2
      simpa using hquad.mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hquad (by simpa using hquad.add hrem) ?_ ?_
    · filter_upwards [ht_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L htL
      exact mul_le_mul_of_nonneg_left
        (binKL_ge_half_sq (by positivity) (lt_trans htL (by norm_num))) (by positivity)
    · filter_upwards [ht_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L htL
      have hle := binKL_le_half_sq_add_fourth (by positivity) htL.le
      have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ ((n L + 1 : ℕ) : ℝ) by positivity)
      push_cast at hmul ⊢
      linarith
  -- k L / (n L + 1) → 1/2, and n L + 1, k L, n L + 1 - k L → ∞
  set k : ℕ → ℕ := fun L => (n L - h L) / 2
  have hk_ratio : Tendsto (fun L : ℕ => (k L : ℝ) / ((n L + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hrew : ∀ᶠ L in atTop, (k L : ℝ) / ((n L + 1 : ℕ) : ℝ) =
        (1 - ((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) / 2 := by
      filter_upwards [hpar] with L ⟨hle, hpe⟩
      have hnat : 2 * k L + (h L + 1) = n L + 1 := by dsimp [k]; omega
      have hcast : 2 * (k L : ℝ) + ((h L : ℝ) + 1) = ((n L + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hn1_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) := by positivity
      field_simp [hn1_pos.ne']
      linarith
    rw [tendsto_congr' hrew]
    have hsub : Tendsto (fun L : ℕ => (1 : ℝ) - ((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ht_zero
    simpa using hsub.div_const 2
  have hn1_atTop : Tendsto (fun L : ℕ => n L + 1) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have hrew : ∀ᶠ L in atTop, ((n L + 1 : ℕ) : ℝ) = (((n L + 1 : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      field_simp [hL_pos.ne']
    rw [tendsto_congr' hrew]
    exact Tendsto.pos_mul_atTop hc hn1_ratio hL_atTop
  have hk_atTop : Tendsto k atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have hrew : ∀ᶠ L in atTop, (k L : ℝ) = ((k L : ℝ) / ((n L + 1 : ℕ) : ℝ)) * ((n L + 1 : ℕ) : ℝ) := by
      filter_upwards with L
      have hn1_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) := by positivity
      field_simp [hn1_pos.ne']
    rw [tendsto_congr' hrew]
    exact Tendsto.pos_mul_atTop (by norm_num) hk_ratio (tendsto_natCast_atTop_atTop.comp hn1_atTop)
  have hm_atTop : Tendsto (fun L : ℕ => n L + 1 - k L) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have hrew : ∀ᶠ L in atTop, ((n L + 1 - k L : ℕ) : ℝ) =
        (1 - (k L : ℝ) / ((n L + 1 : ℕ) : ℝ)) * ((n L + 1 : ℕ) : ℝ) := by
      filter_upwards [hpar] with L ⟨hle, _⟩
      have hk_le : k L ≤ n L + 1 := by dsimp [k]; omega
      rw [Nat.cast_sub hk_le]
      have hn1_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) := by positivity
      field_simp [hn1_pos.ne']
    rw [tendsto_congr' hrew]
    exact Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 2)
      (tendsto_const_nhds.sub hk_ratio) (tendsto_natCast_atTop_atTop.comp hn1_atTop)
  -- Stirling ratio → 1 / √π
  have hstirling_lim : Tendsto (fun L : ℕ =>
      Stirling.stirlingSeq (n L + 1) / (Stirling.stirlingSeq (k L) * Stirling.stirlingSeq (n L + 1 - k L)))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hn1_atTop
    have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk_atTop
    have h3 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm_atTop
    have hdiv := h1.div (h2.mul h3) (by positivity)
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) = 1 / Real.sqrt Real.pi := by
      field_simp [hsqpi]
    rwa [hval] at hdiv
  -- √L * √((n L + 1) / (k L * (n L + 1 - k L))) → 2 / √c
  have hsqrt_lim : Tendsto (fun L : ℕ =>
      Real.sqrt (L : ℝ) * Real.sqrt (((n L + 1 : ℕ) : ℝ) / ((k L : ℝ) * ((n L + 1 - k L : ℕ) : ℝ))))
      atTop (𝓝 (2 / Real.sqrt c)) := by
    have hev_k1 : ∀ᶠ (L : ℕ) in atTop, 1 ≤ k L := hk_atTop.eventually (eventually_ge_atTop (1 : ℕ))
    have hrew : ∀ᶠ (L : ℕ) in atTop,
        Real.sqrt (L : ℝ) * Real.sqrt (((n L + 1 : ℕ) : ℝ) / ((k L : ℝ) * ((n L + 1 - k L : ℕ) : ℝ))) =
        Real.sqrt (1 / ((((n L + 1 : ℕ) : ℝ) / (L : ℝ)) *
          ((k L : ℝ) / ((n L + 1 : ℕ) : ℝ)) * (1 - (k L : ℝ) / ((n L + 1 : ℕ) : ℝ)))) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hpar, hev_k1] with L hL ⟨hle, _⟩ hk1
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hn1_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) := by positivity
      have hk_le : k L ≤ n L + 1 := by dsimp [k]; omega
      rw [← Real.sqrt_mul hL_pos.le]
      congr 1
      rw [Nat.cast_sub hk_le]
      have hk_pos : (0 : ℝ) < (k L : ℝ) := by exact_mod_cast hk1
      have hm_pos : (0 : ℝ) < ((n L + 1 : ℕ) : ℝ) - (k L : ℝ) := by
        have : k L < n L + 1 := by dsimp [k]; omega
        have hcast : (k L : ℝ) < ((n L + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      field_simp [hL_pos.ne', hn1_pos.ne', hk_pos.ne', hm_pos.ne']
    rw [tendsto_congr' hrew]
    have hinner : Tendsto (fun L : ℕ =>
        1 / ((((n L + 1 : ℕ) : ℝ) / (L : ℝ)) *
          ((k L : ℝ) / ((n L + 1 : ℕ) : ℝ)) * (1 - (k L : ℝ) / ((n L + 1 : ℕ) : ℝ))))
        atTop (𝓝 (4 / c)) := by
      have hden := (hn1_ratio.mul hk_ratio).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_ratio)
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
      have hval : (1 : ℝ) / (c * (1 / 2) * (1 - 1 / 2)) = 4 / c := by field_simp [hc.ne']; ring
      rwa [hval] at hdiv
    have hsq := (Real.continuous_sqrt.tendsto (4 / c)).comp hinner
    have hval : Real.sqrt (4 / c) = 2 / Real.sqrt c := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rwa [hval] at hsq
  -- Combine all factors into L * ballotMult (n L) (h L) / 2^(n L)
  have hrew_main : ∀ᶠ (L : ℕ) in atTop,
      (L : ℝ) * (ballotMult (n L) (h L) : ℝ) / (2 : ℝ) ^ (n L) =
      2 * ((((h L : ℝ) + 1) / Real.sqrt (L : ℝ)) / (((n L + 1 : ℕ) : ℝ) / (L : ℝ))) *
        (Stirling.stirlingSeq (n L + 1) / (Stirling.stirlingSeq (k L) * Stirling.stirlingSeq (n L + 1 - k L))) *
        (1 / Real.sqrt 2) *
        (Real.sqrt (L : ℝ) * Real.sqrt (((n L + 1 : ℕ) : ℝ) / ((k L : ℝ) * ((n L + 1 - k L : ℕ) : ℝ)))) *
        Real.exp (-(((n L + 1 : ℕ) : ℝ) * binKL (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)))) := by
    have hev_k1 : ∀ᶠ (L : ℕ) in atTop, 1 ≤ k L := hk_atTop.eventually (eventually_ge_atTop (1 : ℕ))
    filter_upwards [eventually_ge_atTop (1 : ℕ), hpar, hev_k1] with L hL ⟨hle, hpe⟩ hk1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hsqL_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hsqL_mul : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
    have hk_lt : k L < n L + 1 := by dsimp [k]; omega
    rw [ballotMult_eq_choose_mul (n L) (h L) hle hpe]
    have hpow2 : (2 : ℝ) ^ (n L + 1) = 2 * (2 : ℝ) ^ (n L) := by rw [pow_succ, mul_comm]
    have hS := choose_div_two_pow_eq_stirling (n L + 1) (k L) hk1 hk_lt
    have ht_eq : (((n L + 1 : ℕ) : ℝ) - 2 * (k L : ℝ)) / ((n L + 1 : ℕ) : ℝ) =
        ((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ) := by
      have hnat : 2 * k L + (h L + 1) = n L + 1 := by dsimp [k]; omega
      have hcast : 2 * (k L : ℝ) + ((h L : ℝ) + 1) = ((n L + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      congr 1; linarith
    rw [ht_eq] at hS
    have h2n_ne : (2 : ℝ) ^ (n L) ≠ 0 := by positivity
    have h2n1_ne : (2 : ℝ) ^ (n L + 1) ≠ 0 := by positivity
    have hn1_ne : ((n L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep1 : (L : ℝ) * (((h L : ℝ) + 1) / ((n L : ℝ) + 1) * (Nat.choose (n L + 1) (k L) : ℝ)) / (2 : ℝ) ^ (n L) =
        2 * (L : ℝ) * (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) *
          ((Nat.choose (n L + 1) (k L) : ℝ) / (2 : ℝ) ^ (n L + 1)) := by
      push_cast; rw [hpow2]; field_simp [h2n_ne, hn1_ne]
    rw [hstep1, hS]
    have hstep2 : 2 * (L : ℝ) * (((h L : ℝ) + 1) / ((n L + 1 : ℕ) : ℝ)) =
        2 * ((((h L : ℝ) + 1) / Real.sqrt (L : ℝ)) / (((n L + 1 : ℕ) : ℝ) / (L : ℝ))) * Real.sqrt (L : ℝ) := by
      have hsqL_sq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
      field_simp [hL_pos.ne', hsqL_ne, hn1_ne]
    rw [hstep2]
    simp only [neg_mul]
    ring
  rw [tendsto_congr' hrew_main]
  have hlim := (((((hh1_ratio.div hn1_ratio hc.ne').const_mul 2).mul hstirling_lim).mul
    (tendsto_const_nhds (x := (1 / Real.sqrt 2 : ℝ)))).mul hsqrt_lim).mul
    ((Real.continuous_exp.tendsto _).comp hkl_lim.neg)
  have hval : 2 * (x / c) * (1 / Real.sqrt Real.pi) * (1 / Real.sqrt 2) * (2 / Real.sqrt c) *
      Real.exp (-(x ^ 2 / (2 * c))) =
      Real.sqrt (2 / (Real.pi * c)) * (2 * x / c) * Real.exp (-(x ^ 2) / (2 * c)) := by
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsq_eq : Real.sqrt (2 / (Real.pi * c)) = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt c) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le]
    rw [hsq_eq]
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hneg : -(x ^ 2) / (2 * c) = -(x ^ 2 / (2 * c)) := by ring
    rw [hneg]
    field_simp [hc.ne', hsq2_ne, hsqpi_ne, hsqc_ne]
    nlinarith [hsq2_sq]
  rwa [hval] at hlim

/-- Pointwise convergence of the step function `crystalStepFn L p → crystalKernel p`. -/
private lemma tendsto_crystalStepFn (p : ℝ × ℝ) :
    Tendsto (fun L : ℕ => crystalStepFn L p) atTop (𝓝 (crystalKernel p)) := by
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · rcases hp with ⟨hp1, hp2⟩
    -- Define the unique parity-matched grid coordinates (h1 L, h2 L) whose cell contains p
    let h1 : ℕ → ℕ := fun L =>
      let m := Nat.ceil (p.1 * Real.sqrt (L : ℝ))
      let r := (L / 2 - 1) % 2
      if (m - 1) % 2 = r then m - 1 else m - 2
    let h2 : ℕ → ℕ := fun L =>
      let m := Nat.ceil (p.2 * Real.sqrt (L : ℝ))
      let r := (L - L / 2) % 2
      if (m - 1) % 2 = r then m - 1 else m - 2
    have hL_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsqL_atTop : Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun y hy => by
        have h1 : max 0 b ≤ Real.sqrt y := by
          rw [Real.le_sqrt (le_max_left _ _) (le_trans (sq_nonneg _) hy)]; exact hy
        exact le_trans (le_max_right _ _) h1⟩).comp hL_atTop
    have hp1_sqL : Tendsto (fun L : ℕ => p.1 * Real.sqrt (L : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hp1 hsqL_atTop
    have hp2_sqL : Tendsto (fun L : ℕ => p.2 * Real.sqrt (L : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hp2 hsqL_atTop
    -- Eventually p ∈ cellRect L (h1 L + 1, h2 L) and (h1 L + 1, h2 L) ∈ validPairs L
    have hev_cell : ∀ᶠ L in atTop,
        (h1 L + 1, h2 L) ∈ validPairs L ∧ p ∈ cellRect L (h1 L + 1, h2 L) := by
      have hev1 : ∀ᶠ (L : ℕ) in atTop, (4 : ℝ) < p.1 * Real.sqrt (L : ℝ) :=
        hp1_sqL.eventually (Ioi_mem_atTop (4 : ℝ))
      have hev2 : ∀ᶠ (L : ℕ) in atTop, (4 : ℝ) < p.2 * Real.sqrt (L : ℝ) :=
        hp2_sqL.eventually (Ioi_mem_atTop (4 : ℝ))
      have hev3 : ∀ᶠ (L : ℕ) in atTop, p.1 * Real.sqrt (L : ℝ) + 4 < (L : ℝ) / 2 := by
        have hrat : Tendsto (fun L : ℕ => (p.1 * Real.sqrt (L : ℝ) + 4) / (L : ℝ)) atTop (𝓝 0) := by
          have hrew : ∀ᶠ (L : ℕ) in atTop, (p.1 * Real.sqrt (L : ℝ) + 4) / (L : ℝ) =
              p.1 / Real.sqrt (L : ℝ) + 4 / (L : ℝ) := by
            filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
            have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
            have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
            have hsqL2 : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
            field_simp [hL_pos.ne', hsqL]
            nlinarith [hsqL2]
          rw [tendsto_congr' hrew]
          have ha : Tendsto (fun L : ℕ => p.1 / Real.sqrt (L : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hsqL_atTop
          have hb : Tendsto (fun L : ℕ => (4 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hL_atTop
          simpa using ha.add hb
        filter_upwards [eventually_ge_atTop (1 : ℕ), hrat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL hlt
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        have := (div_lt_iff₀ hL_pos).mp hlt
        linarith
      have hev4 : ∀ᶠ (L : ℕ) in atTop, p.2 * Real.sqrt (L : ℝ) + 4 < (L : ℝ) / 2 := by
        have hrat : Tendsto (fun L : ℕ => (p.2 * Real.sqrt (L : ℝ) + 4) / (L : ℝ)) atTop (𝓝 0) := by
          have hrew : ∀ᶠ (L : ℕ) in atTop, (p.2 * Real.sqrt (L : ℝ) + 4) / (L : ℝ) =
              p.2 / Real.sqrt (L : ℝ) + 4 / (L : ℝ) := by
            filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
            have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
            have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
            have hsqL2 : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
            field_simp [hL_pos.ne', hsqL]
            nlinarith [hsqL2]
          rw [tendsto_congr' hrew]
          have ha : Tendsto (fun L : ℕ => p.2 / Real.sqrt (L : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hsqL_atTop
          have hb : Tendsto (fun L : ℕ => (4 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hL_atTop
          simpa using ha.add hb
        filter_upwards [eventually_ge_atTop (1 : ℕ), hrat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL hlt
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        have := (div_lt_iff₀ hL_pos).mp hlt
        linarith
      filter_upwards [eventually_ge_atTop (16 : ℕ), hev1, hev2, hev3, hev4] with L hL hm1 hm2 hb1 hb2
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
      set m1 := Nat.ceil (p.1 * Real.sqrt (L : ℝ))
      set m2 := Nat.ceil (p.2 * Real.sqrt (L : ℝ))
      have hm1_ge : 5 ≤ m1 := by
        have hlt : (4 : ℝ) < (m1 : ℝ) := lt_of_lt_of_le hm1 (Nat.le_ceil _)
        have hnat : 4 < m1 := by exact_mod_cast hlt
        omega
      have hm2_ge : 5 ≤ m2 := by
        have hlt : (4 : ℝ) < (m2 : ℝ) := lt_of_lt_of_le hm2 (Nat.le_ceil _)
        have hnat : 4 < m2 := by exact_mod_cast hlt
        omega
      have hm1_lt : (m1 : ℝ) - 1 < p.1 * Real.sqrt (L : ℝ) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ p.1 * Real.sqrt (L : ℝ))
        linarith
      have hm1_le : p.1 * Real.sqrt (L : ℝ) ≤ (m1 : ℝ) := Nat.le_ceil _
      have hm2_lt : (m2 : ℝ) - 1 < p.2 * Real.sqrt (L : ℝ) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ p.2 * Real.sqrt (L : ℝ))
        linarith
      have hm2_le : p.2 * Real.sqrt (L : ℝ) ≤ (m2 : ℝ) := Nat.le_ceil _
      have hh1_le_n1 : h1 L ≤ L / 2 - 1 := by
        have hm1_up : (m1 : ℝ) < (L : ℝ) / 2 - 3 := by linarith
        have hm1_nat : m1 ≤ L / 2 := by
          have : (m1 : ℝ) < ((L / 2 : ℕ) : ℝ) + 1 := by
            have hdiv : (L : ℝ) / 2 ≤ ((L / 2 : ℕ) : ℝ) + 1 := by
              have : L ≤ 2 * (L / 2) + 1 := by omega
              have hcast : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
              linarith
            linarith
          have hlt : m1 < L / 2 + 1 := by exact_mod_cast this
          omega
        dsimp only [h1]; split_ifs <;> omega
      have hh2_le_n2 : h2 L ≤ L - L / 2 := by
        have hm2_up : (m2 : ℝ) < (L : ℝ) / 2 - 3 := by linarith
        have hm2_nat : m2 ≤ L - L / 2 := by
          have hdiv : (L : ℝ) / 2 ≤ ((L - L / 2 : ℕ) : ℝ) := by
            have : L ≤ 2 * (L - L / 2) := by omega
            have hcast : (L : ℝ) ≤ 2 * ((L - L / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hlt : (m2 : ℝ) < ((L - L / 2 : ℕ) : ℝ) := by linarith
          exact le_of_lt (by exact_mod_cast hlt)
        dsimp only [h2]; split_ifs <;> omega
      have hh1_par : h1 L % 2 = (L / 2 - 1) % 2 := by
        dsimp only [h1]; split_ifs with h <;> omega
      have hh2_par : h2 L % 2 = (L - L / 2) % 2 := by
        dsimp only [h2]; split_ifs with h <;> omega
      have hh1_cell : (h1 L : ℝ) < p.1 * Real.sqrt (L : ℝ) ∧ p.1 * Real.sqrt (L : ℝ) ≤ (h1 L : ℝ) + 2 := by
        dsimp only [h1]; split_ifs
        · rw [Nat.cast_sub (by omega : 1 ≤ m1), Nat.cast_one]; constructor <;> linarith
        · rw [Nat.cast_sub (by omega : 2 ≤ m1), Nat.cast_ofNat]; constructor <;> linarith
      have hh2_cell : (h2 L : ℝ) < p.2 * Real.sqrt (L : ℝ) ∧ p.2 * Real.sqrt (L : ℝ) ≤ (h2 L : ℝ) + 2 := by
        dsimp only [h2]; split_ifs
        · rw [Nat.cast_sub (by omega : 1 ≤ m2), Nat.cast_one]; constructor <;> linarith
        · rw [Nat.cast_sub (by omega : 2 ≤ m2), Nat.cast_ofNat]; constructor <;> linarith
      refine ⟨?_, ?_⟩
      · simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range, Nat.add_sub_cancel]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hh1_par, hh2_par⟩
      · simp only [cellRect, Set.mem_prod, Set.mem_Ioc, Nat.add_sub_cancel]
        exact ⟨⟨(div_lt_iff₀ hsqL_pos).mpr hh1_cell.1, (le_div_iff₀ hsqL_pos).mpr hh1_cell.2⟩,
          ⟨(div_lt_iff₀ hsqL_pos).mpr hh2_cell.1, (le_div_iff₀ hsqL_pos).mpr hh2_cell.2⟩⟩
    -- Ratios for tendsto_ballot_scaled
    have hh1_lim : Tendsto (fun L : ℕ => (h1 L : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 p.1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqL_atTop :
          Tendsto (fun L : ℕ => (2 : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 0)))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hev_cell, eventually_ge_atTop 1] with L ⟨_, hp_mem⟩ hL
        have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL)
        simp only [cellRect, Set.mem_prod, Set.mem_Ioc, Nat.add_sub_cancel] at hp_mem
        have hle := hp_mem.1.2
        rw [add_div] at hle
        linarith
      · filter_upwards [hev_cell] with L ⟨_, hp_mem⟩
        simp only [cellRect, Set.mem_prod, Set.mem_Ioc, Nat.add_sub_cancel] at hp_mem
        exact hp_mem.1.1.le
    have hh2_lim : Tendsto (fun L : ℕ => (h2 L : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 p.2) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqL_atTop :
          Tendsto (fun L : ℕ => (2 : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 0)))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hev_cell, eventually_ge_atTop 1] with L ⟨_, hp_mem⟩ hL
        simp only [cellRect, Set.mem_prod, Set.mem_Ioc, Nat.add_sub_cancel] at hp_mem
        have hle := hp_mem.2.2
        rw [add_div] at hle
        linarith
      · filter_upwards [hev_cell] with L ⟨_, hp_mem⟩
        simp only [cellRect, Set.mem_prod, Set.mem_Ioc, Nat.add_sub_cancel] at hp_mem
        exact hp_mem.2.1.le
    have hhL_lim : Tendsto (fun L : ℕ => ((h1 L + h2 L + 1 : ℕ) : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 (p.1 + p.2)) := by
      have hrew : ∀ᶠ L in atTop, ((h1 L + h2 L + 1 : ℕ) : ℝ) / Real.sqrt (L : ℝ) =
          (h1 L : ℝ) / Real.sqrt (L : ℝ) + (h2 L : ℝ) / Real.sqrt (L : ℝ) + 1 / Real.sqrt (L : ℝ) := by
        filter_upwards with L; push_cast; ring
      rw [tendsto_congr' hrew]
      have h0 : Tendsto (fun L : ℕ => (1 : ℝ) / Real.sqrt (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqL_atTop
      simpa using (hh1_lim.add hh2_lim).add h0
    have hn1_lim : Tendsto (fun L : ℕ => ((L / 2 - 1 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_atTop :
          Tendsto (fun L : ℕ => (2 : ℝ) / (L : ℝ)) atTop (𝓝 0)))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (4 : ℕ)] with L hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        have hlhs : (2 : ℝ)⁻¹ - 2 / (L : ℝ) = ((L : ℝ) - 4) / (2 * (L : ℝ)) := by
          field_simp [hL_pos.ne']; ring
        rw [hlhs, div_le_div_iff₀ (by positivity) hL_pos]
        have : L - 4 ≤ 2 * (L / 2 - 1) := by omega
        have hcast : ((L - 4 : ℕ) : ℝ) ≤ 2 * ((L / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega : 4 ≤ L)] at hcast
        push_cast at hcast
        nlinarith
      · filter_upwards [eventually_ge_atTop (2 : ℕ)] with L hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
        have : (L / 2 - 1) * 2 ≤ 1 * L := by omega
        exact_mod_cast this
    have hn2_lim : Tendsto (fun L : ℕ => ((L - L / 2 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hL_atTop :
          Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) atTop (𝓝 0))) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℕ)] with L hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL_pos]
        have : 1 * L ≤ (L - L / 2) * 2 := by omega
        exact_mod_cast this
      · filter_upwards [eventually_ge_atTop (2 : ℕ)] with L hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        have hrhs : (2 : ℝ)⁻¹ + (L : ℝ)⁻¹ = ((L : ℝ) + 2) / (2 * (L : ℝ)) := by
          field_simp [hL_pos.ne']
        rw [hrhs, div_le_div_iff₀ hL_pos (by positivity)]
        have : 2 * (L - L / 2) ≤ L + 2 := by omega
        have hcast : 2 * ((L - L / 2 : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast this
        nlinarith
    have hnL_lim : Tendsto (fun L : ℕ => (L : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      exact (div_self hL_ne).symm
    have hm1_lim := tendsto_ballot_scaled (fun L => L / 2 - 1) h1 (1 / 2) p.1 (by norm_num) hp1
      hn1_lim hh1_lim (by
        filter_upwards [hev_cell] with L ⟨hq, _⟩
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range, Nat.add_sub_cancel] at hq
        exact ⟨by omega, by omega⟩)
    have hm2_lim := tendsto_ballot_scaled (fun L => L - L / 2) h2 (1 / 2) p.2 (by norm_num) hp2
      hn2_lim hh2_lim (by
        filter_upwards [hev_cell] with L ⟨hq, _⟩
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range, Nat.add_sub_cancel] at hq
        exact ⟨by omega, by omega⟩)
    have hmL_lim := tendsto_ballot_scaled (fun L => L) (fun L => h1 L + h2 L + 1) 1 (p.1 + p.2)
      (by norm_num) (by linarith) hnL_lim hhL_lim (by
        filter_upwards [hev_cell, eventually_ge_atTop 2] with L ⟨hq, _⟩ hL
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range, Nat.add_sub_cancel] at hq
        exact ⟨by omega, by omega⟩)
    -- Rewrite crystalStepFn L p as (1/16) * (M1^2 * M2^2 / ML)
    have hrew : ∀ᶠ L in atTop, crystalStepFn L p =
        (1 / 16 : ℝ) *
          (((L : ℝ) * (ballotMult (L / 2 - 1) (h1 L) : ℝ) / (2 : ℝ) ^ (L / 2 - 1)) ^ 2 *
           ((L : ℝ) * (ballotMult (L - L / 2) (h2 L) : ℝ) / (2 : ℝ) ^ (L - L / 2)) ^ 2 /
           ((L : ℝ) * (ballotMult L (h1 L + h2 L + 1) : ℝ) / (2 : ℝ) ^ L)) := by
      filter_upwards [hev_cell, eventually_ge_atTop 2] with L ⟨hq, hp_mem⟩ hL
      rw [crystalStepFn_eq_of_mem (by omega) hq hp_mem]
      unfold cellVal
      simp only [Nat.add_sub_cancel]
      have hsum : h1 L + 1 + h2 L = h1 L + h2 L + 1 := by omega
      rw [hsum, Nat.cast_mul]
      have h2_sum : (2 : ℝ) ^ (L / 2 - 1) * (2 : ℝ) ^ (L - L / 2) * 2 = (2 : ℝ) ^ L := by
        rw [← pow_add, ← pow_succ]
        congr 1; omega
      have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
      have h2a : (2 : ℝ) ^ (L / 2 - 1) ≠ 0 := by positivity
      have h2b : (2 : ℝ) ^ (L - L / 2) ≠ 0 := by positivity
      have hpow4 : ((2 : ℝ) ^ (L / 2 - 1)) ^ 2 * ((2 : ℝ) ^ (L - L / 2)) ^ 2 * 4 = ((2 : ℝ) ^ L) ^ 2 := by
        calc ((2 : ℝ) ^ (L / 2 - 1)) ^ 2 * ((2 : ℝ) ^ (L - L / 2)) ^ 2 * 4
            = ((2 : ℝ) ^ (L / 2 - 1) * (2 : ℝ) ^ (L - L / 2) * 2) ^ 2 := by ring
          _ = ((2 : ℝ) ^ L) ^ 2 := by rw [h2_sum]
      by_cases hb0 : (ballotMult L (h1 L + h2 L + 1) : ℝ) = 0
      · simp [hb0]
      · field_simp [hL_ne, h2L, h2a, h2b, hb0]
        calc (ballotMult (L / 2 - 1) (h1 L) : ℝ) ^ 2 * (ballotMult (L - L / 2) (h2 L) : ℝ) ^ 2 * 16 *
              ((2 : ℝ) ^ (L / 2 - 1)) ^ 2 * ((2 : ℝ) ^ (L - L / 2)) ^ 2
            = (ballotMult (L / 2 - 1) (h1 L) : ℝ) ^ 2 * (ballotMult (L - L / 2) (h2 L) : ℝ) ^ 2 * 4 *
              (((2 : ℝ) ^ (L / 2 - 1)) ^ 2 * ((2 : ℝ) ^ (L - L / 2)) ^ 2 * 4) := by ring
          _ = (ballotMult (L / 2 - 1) (h1 L) : ℝ) ^ 2 * (ballotMult (L - L / 2) (h2 L) : ℝ) ^ 2 * 4 *
              ((2 : ℝ) ^ L) ^ 2 := by rw [hpow4]
          _ = _ := by ring
    rw [tendsto_congr' hrew]
    have hden_pos : 0 < Real.sqrt (2 / (Real.pi * 1)) * (2 * (p.1 + p.2) / 1) *
        Real.exp (-((p.1 + p.2) ^ 2) / (2 * 1)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hsum : 0 < p.1 + p.2 := by linarith
      positivity
    have hlim := (((hm1_lim.pow 2).mul (hm2_lim.pow 2)).div hmL_lim hden_pos.ne').const_mul (1 / 16 : ℝ)
    have hval :
        (1 / 16 : ℝ) *
          ((Real.sqrt (2 / (Real.pi * (1 / 2 : ℝ))) * (2 * p.1 / (1 / 2 : ℝ)) *
              Real.exp (-(p.1 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 *
           (Real.sqrt (2 / (Real.pi * (1 / 2 : ℝ))) * (2 * p.2 / (1 / 2 : ℝ)) *
              Real.exp (-(p.2 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 /
           (Real.sqrt (2 / (Real.pi * 1)) * (2 * (p.1 + p.2) / 1) *
              Real.exp (-((p.1 + p.2) ^ 2) / (2 * 1)))) =
        crystalKernel p := by
      symm
      unfold crystalKernel
      simp only [hp1, hp2, and_self, ite_true]
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsum_ne : p.1 + p.2 ≠ 0 := by linarith
      have hsq_half : Real.sqrt (2 / (Real.pi * (1 / 2 : ℝ))) = 2 / Real.sqrt Real.pi := by
        rw [show (2 : ℝ) / (Real.pi * (1 / 2 : ℝ)) = 4 / Real.pi by ring,
          Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hsq_one : Real.sqrt (2 / (Real.pi * 1)) = Real.sqrt 2 / Real.sqrt Real.pi := by
        rw [mul_one, Real.sqrt_div (by norm_num)]
      rw [hsq_half, hsq_one]
      have hexp_eq :
          (Real.exp (-(p.1 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 *
            (Real.exp (-(p.2 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 /
            Real.exp (-((p.1 + p.2) ^ 2) / (2 * 1)) =
          Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
        congr 1; push_cast; ring
      have hsqpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      calc 128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2) * (p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2)) *
              Real.exp (-2 * p.1 ^ 2 - 2 * p.2 ^ 2 + (p.1 + p.2) ^ 2 / 2)
          = (128 / (Real.pi * Real.sqrt Real.pi * Real.sqrt 2) * (p.1 ^ 2 * p.2 ^ 2 / (p.1 + p.2))) *
              ((Real.exp (-(p.1 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 *
                (Real.exp (-(p.2 ^ 2) / (2 * (1 / 2 : ℝ)))) ^ 2 /
                Real.exp (-((p.1 + p.2) ^ 2) / (2 * 1))) := by rw [hexp_eq]
        _ = _ := by
            field_simp [hsq2_ne, hsqpi_ne, hpi_ne, hsum_ne]
            rw [hsqpi_sq]
            ring
    rwa [hval] at hlim
  · -- Outside (0, ∞)², crystalStepFn L p = 0 = crystalKernel p for all L ≥ 1
    have hrew : ∀ᶠ L in atTop, crystalStepFn L p = 0 := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
      unfold crystalStepFn
      apply Finset.sum_eq_zero
      intro q _
      have hnot : p ∉ cellRect L q := by
        rintro ⟨⟨hp1a, _⟩, ⟨hp2a, _⟩⟩
        exact hp ⟨lt_of_le_of_lt (by positivity) hp1a, lt_of_le_of_lt (by positivity) hp2a⟩
      simp [hnot]
    rw [tendsto_congr' hrew]
    unfold crystalKernel
    simp only [hp, ite_false]
    exact tendsto_const_nhds

end CrystalAsymptotics

/-- Theorem 2 (asymptotic center scaling): `L² B_sec(L, ⌊L/2⌋) → C_sec` as `L → ∞`. -/
public theorem theorem2_crystal_asymptotic_scaling :
    Filter.Tendsto (fun L : ℕ => ((L : ℝ) ^ 2) * B_sec L (L / 2)) Filter.atTop (nhds C_sec) := by
  have hshift : Filter.Tendsto (fun k : ℕ => ∫ p : ℝ × ℝ, crystalStepFn (k + 16) p)
      Filter.atTop (nhds (∫ p : ℝ × ℝ, crystalKernel p)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence domFn
      (fun k => (measurable_crystalStepFn (k + 16)).aestronglyMeasurable)
      integrable_domFn
      (fun k => Filter.Eventually.of_forall (crystalStepFn_le_domFn (k + 16) (by omega)))
      (Filter.Eventually.of_forall fun p =>
        (tendsto_crystalStepFn p).comp (Filter.tendsto_add_atTop_nat 16))
  rw [integral_crystalKernel_eq_C_sec] at hshift
  have hshift_eq : (fun k : ℕ => ∫ p : ℝ × ℝ, crystalStepFn (k + 16) p) =
      fun k : ℕ => (((k + 16 : ℕ) : ℝ) ^ 2) * B_sec (k + 16) ((k + 16) / 2) := by
    funext k
    exact integral_crystalStepFn_eq (k + 16) (by omega)
  rw [hshift_eq] at hshift
  exact (Filter.tendsto_add_atTop_iff_nat 16).mp hshift

end GopalakrishnanVasseur
