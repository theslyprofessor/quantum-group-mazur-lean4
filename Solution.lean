module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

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

end GopalakrishnanVasseur
