module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross, "Linear
   equations and multiplicative polynomial equations in infinitely many variables",
   arXiv:2405.01766, https://arxiv.org/abs/2405.01766, DOI:
   https://doi.org/10.1080/00927872.2024.2438729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.PNat.Interval

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Linear Equations and Multiplicative Polynomials in Infinitely Many Variables: Definitions

This module formalizes the foundational objects and algebraic-analytic identities of Sections 1–3
of Melvyn B. Nathanson and David A. Ross, *Linear equations and multiplicative polynomial equations
in infinitely many variables* (`arxiv-2405.01766`).

## Main declarations

* `ENNReal.IsConjugatePair`, `ENNReal.isConjugatePair_iff`: asymmetric Hölder conjugate exponent
  pairs `(p, q)` in `ℝ≥0∞` (`1 < p, q < ∞` with `p⁻¹ + q⁻¹ = 1`, or `(p, q) = (1, ∞)`, excluding
  `(∞, 1)`).
* `lp.pairing`, `lp.memℓp_mul_one`, `lp.tsum_norm_mul_le`, `lp.norm_pairing_le`: the bilinear
  pairing `(a, x) = ∑' j : ℕ+, a j * x j` between `ℓ^p(ℕ+, 𝕜)` and `ℓ^q(ℕ+, 𝕜)` and its Hölder
  estimates.
* `lp.IsLinearSolution`, `lp.HasApproxLinearSolution`: exact and `ε`-approximate solutions of a
  linear equation `∑' j : ℕ+, a j * x j = b` in `ℓ^q(ℕ+, 𝕜)`.
* `ENNReal.multConjExp`, `ENNReal.multConjExp_top`, `ENNReal.isConjugatePair_multConjExp`: the
  multiplicative conjugate exponent `(q / d).conjExponent`, equal to `q / (q - d)` for `d < q < ∞`
  and `1` at `q = ∞`.
* `lp.pow`, `lp.norm_pow`, `lp.powPairing`, `lp.norm_powPairing_le`: the coordinatewise `d`-th
  power map `x ↦ (x_j^d)_{j ∈ ℕ+}` from `ℓ^q` to `ℓ^{q/d}` and the power pairing `(a, x^d)`.
* `multDegTuples`, `card_multDegTuples`, `sum_card_multDegTuples`: the finite set `𝒟_k` of positive
  degree `k`-tuples `Δ = (d_1, …, d_k) ∈ (ℕ+)^k` with `∑ r, d_r ≤ D`, of cardinality `D.choose k`
  and total cardinality `2 ^ D - 1`.
* `multMonomial`, `MultPolyCoeffs`, `multCoeff`, `multPolyEval`, `multPolyFactored`: monomials
  `x_J^Δ`, multiplicative coefficient families `(a_d)_{d=1}^D` with `a_d ∈ ℓ^{q/(q-d)}`, the
  genuine multi-index infinite series `P(x)` over `J ∈ (ℕ+)^k`, and its factored product form.
* `summable_norm_multPolyTerm`, `tsum_multPolyTerm_eq_prod`, `multPolyEval_eq_multPolyFactored`,
  `multPolyEval_one`: absolute convergence of each multi-index series, Fubini factorization into
  `∏ r, (a_{d_r}, x^{d_r})`, equality of multi-index and factored evaluations, and the degree-`1`
  specialization to linear equations.

## Source correspondence

* Section 1, lines 211–216: `ENNReal.IsConjugatePair`, `ENNReal.not_isConjugatePair_top_left`,
  `ENNReal.isConjugatePair_iff`.
* Section 1, lines 230–263, `\label{MP:LinearEquation}`: `lp.pairing`, `lp.memℓp_mul_one`,
  `lp.tsum_norm_mul_le`, `lp.norm_pairing_le`, `lp.IsLinearSolution`, `lp.HasApproxLinearSolution`.
* Section 2, lines 418–456: `ENNReal.multConjExp`, `ENNReal.multConjExp_top`,
  `ENNReal.toReal_multConjExp_of_ne_top`, `lp.memℓp_pow`, `lp.pow`, `lp.norm_pow`,
  `lp.powPairing`, `lp.tsum_norm_mul_pow_le`, `lp.norm_powPairing_le`.
* Section 2, lines 459–533, `\label{MP:Dk}`, `\label{MP:polynomial}`: `multDegTuples`,
  `card_multDegTuples`, `sum_card_multDegTuples`, `multMonomial`.
* Section 3, lines 538–625: `MultPolyCoeffs`, `multCoeff`, `multPolyEval`, `multPolyFactored`,
  `summable_norm_multPolyTerm`, `tsum_multPolyTerm_eq_prod`, `multPolyEval_eq_multPolyFactored`,
  `multPolyEval_one`.

## Implementation notes

* In `ℝ≥0∞`, the literal expression `q / (q - d)` evaluates at `q = ∞` to `∞ / ∞ = 0` rather than
  `1`. Defining `ENNReal.multConjExp q d := (q / d).conjExponent` yields both `1` at `q = ∞` (for
  `d ≠ 0`) and `q / (q - d)` on finite `q > d ≥ 1` without case-splitting definitions.
* `multPolyEval` evaluates the genuine infinite multi-index sum `∑' J : Fin k → ℕ+, a_{Δ, J} x_J^Δ`
  directly over `(ℕ+)^k`, and `multPolyEval_eq_multPolyFactored` proves its equality with the
  factored evaluation `multPolyFactored` for `1 ≤ D < q`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01766

/-! ### Conjugate exponent pairs and multiplicative conjugate exponents -/

namespace ENNReal

open _root_.ENNReal

/-- An ordered pair `(p, q)` in `ℝ≥0∞` is a conjugate pair in the sense of Nathanson–Ross if
`p⁻¹ + q⁻¹ = 1` (`p.HolderConjugate q`) and `p ≠ ∞`, i.e., either `1 < p, q < ∞` with
`p⁻¹ + q⁻¹ = 1`, or `p = 1` and `q = ∞`. -/
def IsConjugatePair (p q : ℝ≥0∞) : Prop :=
  p.HolderConjugate q ∧ p ≠ ∞

/-- Definitional unfolding of `ENNReal.IsConjugatePair`. -/
theorem isConjugatePair_def (p q : ℝ≥0∞) :
    IsConjugatePair p q ↔ p.HolderConjugate q ∧ p ≠ ∞ := Iff.rfl

@[simp]
theorem not_isConjugatePair_top_left (q : ℝ≥0∞) : ¬ ENNReal.IsConjugatePair ∞ q := fun h ↦ h.2 rfl

@[simp]
theorem isConjugatePair_one_top : ENNReal.IsConjugatePair 1 ∞ := ⟨.one_top, one_ne_top⟩

@[simp]
theorem isConjugatePair_two_two : ENNReal.IsConjugatePair 2 2 := ⟨inferInstance, ofNat_ne_top⟩

/-- A conjugate pair `(p, q)` satisfies `ENNReal.HolderConjugate p q`. -/
theorem IsConjugatePair.holderConjugate {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) :
    p.HolderConjugate q := hpq.1

/-- The left exponent `p` of a conjugate pair `(p, q)` is finite (`p ≠ ∞`). -/
theorem IsConjugatePair.ne_top {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) : p ≠ ∞ := hpq.2

/-- The left exponent `p` of a conjugate pair `(p, q)` satisfies `p < ∞`. -/
theorem IsConjugatePair.lt_top {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) : p < ∞ := hpq.2.lt_top

/-- The left exponent `p` of a conjugate pair `(p, q)` satisfies `1 ≤ p`. -/
theorem IsConjugatePair.one_le_left {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) : 1 ≤ p :=
  have := hpq.holderConjugate
  HolderConjugate.one_le p q

/-- The right exponent `q` of a conjugate pair `(p, q)` satisfies `1 < q`. -/
theorem IsConjugatePair.one_lt_right {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) : 1 < q :=
  have := hpq.holderConjugate
  (HolderConjugate.lt_top_iff_one_lt p q).mp hpq.lt_top

/-- The right exponent `q` of a conjugate pair `(p, q)` satisfies `1 ≤ q`. -/
theorem IsConjugatePair.one_le_right {p q : ℝ≥0∞} (hpq : IsConjugatePair p q) : 1 ≤ q :=
  hpq.one_lt_right.le

/-- Characterization of `ENNReal.IsConjugatePair`: `(p, q)` is a conjugate pair if and only if
either `1 < p < ∞`, `1 < q < ∞`, and `p⁻¹ + q⁻¹ = 1`, or `p = 1` and `q = ∞`. -/
theorem isConjugatePair_iff (p q : ℝ≥0∞) :
    IsConjugatePair p q ↔
      (1 < p ∧ p < ∞ ∧ 1 < q ∧ q < ∞ ∧ p⁻¹ + q⁻¹ = 1) ∨ (p = 1 ∧ q = ∞) := by
  constructor
  · intro hpq
    have hhc : p.HolderConjugate q := hpq.holderConjugate
    obtain rfl | hp_gt := hpq.one_le_left.eq_or_lt
    · exact Or.inr ⟨rfl, (HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl⟩
    · exact Or.inl ⟨hp_gt, hpq.lt_top, hpq.one_lt_right,
        (HolderConjugate.lt_top_iff_one_lt q p).mpr hp_gt,
        HolderConjugate.inv_add_inv_eq_one p q⟩
  · rintro (⟨_, hp_lt, _, _, hinv⟩ | ⟨rfl, rfl⟩)
    · exact ⟨holderConjugate_iff.mpr hinv, hp_lt.ne⟩
    · exact isConjugatePair_one_top

/-- The multiplicative conjugate exponent associated to `q : ℝ≥0∞` and degree `d : ℕ`, defined as
`(q / d).conjExponent`, so that it equals `q / (q - d)` when `d < q < ∞` and `1` when `q = ∞` and
`d ≠ 0`. -/
noncomputable def multConjExp (q : ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  (q / (d : ℝ≥0∞)).conjExponent

/-- Definitional unfolding of `ENNReal.multConjExp`. -/
theorem multConjExp_def (q : ℝ≥0∞) (d : ℕ) :
    ENNReal.multConjExp q d = (q / (d : ℝ≥0∞)).conjExponent := by rfl

@[simp]
theorem multConjExp_two_one : ENNReal.multConjExp 2 1 = 2 := by
  rw [multConjExp_def, Nat.cast_one, div_one, ENNReal.conjExponent]
  have h21 : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
    exact ENNReal.add_sub_cancel_right one_ne_top
  rw [h21, inv_one]
  norm_num

private lemma one_lt_div_natCast {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    1 < q / (d : ℝ≥0∞) := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := natCast_ne_top d
  rwa [ENNReal.lt_div_iff_mul_lt (.inl hd0) (.inl hd_top), one_mul]

/-- For `1 ≤ d` and `d < q`, the multiplicative conjugate exponent `multConjExp q d` is finite. -/
theorem multConjExp_ne_top {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    ENNReal.multConjExp q d ≠ ∞ := by
  have hr : 1 < q / (d : ℝ≥0∞) := one_lt_div_natCast hd hdq
  rw [multConjExp_def, ENNReal.conjExponent]
  exact add_ne_top.mpr ⟨one_ne_top, inv_ne_top.mpr (tsub_pos_of_lt hr).ne'⟩

/-- For `1 ≤ d` and `d < q`, `(multConjExp q d, q / d)` is a conjugate pair in `ℝ≥0∞`. -/
theorem isConjugatePair_multConjExp {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    ENNReal.IsConjugatePair (ENNReal.multConjExp q d) (q / d) := by
  have hr : 1 < q / (d : ℝ≥0∞) := one_lt_div_natCast hd hdq
  exact ⟨(HolderConjugate.conjExponent hr.le).symm, multConjExp_ne_top hd hdq⟩

@[simp]
theorem multConjExp_top {d : ℕ} (hd : d ≠ 0) : ENNReal.multConjExp ∞ d = 1 := by
  have hpair := isConjugatePair_multConjExp (Nat.one_le_iff_ne_zero.mpr hd) (natCast_lt_top d)
  have hhc : (ENNReal.multConjExp ∞ d).HolderConjugate (∞ / (d : ℝ≥0∞)) := hpair.holderConjugate
  have htop : (∞ : ℝ≥0∞) / (d : ℝ≥0∞) = ∞ := top_div_of_ne_top (natCast_ne_top d)
  exact (HolderConjugate.eq_top_iff_eq_one (∞ / (d : ℝ≥0∞)) (ENNReal.multConjExp ∞ d)).mp htop

/-- For `1 ≤ d` and `d < q`, `1 ≤ multConjExp q d`. -/
theorem one_le_multConjExp {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    1 ≤ ENNReal.multConjExp q d :=
  (isConjugatePair_multConjExp hd hdq).one_le_left

/-- For finite `q` satisfying `1 ≤ d` and `d < q`, `(multConjExp q d).toReal` equals
`q.toReal / (q.toReal - d)`. -/
theorem toReal_multConjExp_of_ne_top {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (hq : q ≠ ∞) :
    (ENNReal.multConjExp q d).toReal = q.toReal / (q.toReal - d) := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_real_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpq := isConjugatePair_multConjExp hd hdq
  have hhc : (ENNReal.multConjExp q d).HolderConjugate (q / d) := hpq.holderConjugate
  have hr_ne_top : q / (d : ℝ≥0∞) ≠ ∞ := div_ne_top hq hd0
  have hreal : (ENNReal.multConjExp q d).toReal.HolderConjugate (q / (d : ℝ≥0∞)).toReal :=
    HolderConjugate.toReal_of_ne_top hpq.ne_top hr_ne_top
  rw [hreal.symm.conjugate_eq, toReal_div, toReal_natCast]
  field_simp [hd_real_ne]

/-- For a real number `q > d` with `1 ≤ d`, `(multConjExp (ENNReal.ofReal q) d).toReal` equals
`q / (q - d)`. -/
theorem toReal_multConjExp_ofReal {q : ℝ} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ) < q) :
    (ENNReal.multConjExp (ENNReal.ofReal q) d).toReal = q / (q - d) := by
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq_pos : 0 < q := lt_of_le_of_lt hd_nonneg hdq
  have hdq' : (d : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ofReal_natCast]
    exact (ofReal_lt_ofReal_iff hq_pos).mpr hdq
  rw [toReal_multConjExp_of_ne_top hd hdq' ofReal_ne_top, toReal_ofReal hq_pos.le]

end ENNReal

/-! ### Hölder pairing, linear equations, and coordinatewise powers on `ℓ^q(ℕ+, 𝕜)` -/

namespace lp

section PairingAndPow

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The bilinear series pairing `(a, x) = ∑' j : ℕ+, a j * x j` between `a ∈ ℓ^p(ℕ+, 𝕜)` and
`x ∈ ℓ^q(ℕ+, 𝕜)`. -/
noncomputable def pairing {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) : 𝕜 :=
  ∑' j : ℕ+, a j * x j

/-- Definitional unfolding of `lp.pairing`. -/
theorem pairing_def {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing a x = ∑' j : ℕ+, a j * x j := by rfl

@[simp, grind =]
theorem pairing_zero_left {p q : ℝ≥0∞} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) p) x = 0 := by simp [pairing_def]

@[simp, grind =]
theorem pairing_zero_right {p q : ℝ≥0∞} (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) :
    lp.pairing a (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) q) = 0 := by simp [pairing_def]

@[simp, grind =]
theorem pairing_smul_left {p q : ℝ≥0∞} (c : 𝕜)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (c • a) x = c * lp.pairing a x := by
  simp only [pairing_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

@[simp, grind =]
theorem pairing_smul_right {p q : ℝ≥0∞} (c : 𝕜)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing a (c • x) = c * lp.pairing a x := by
  simp only [pairing_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, tsum_mul_left]

@[simp, grind =]
theorem pairing_neg_left {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (-a) x = -lp.pairing a x := by simp [pairing_def, tsum_neg]

@[simp, grind =]
theorem pairing_neg_right {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing a (-x) = -lp.pairing a x := by simp [pairing_def, tsum_neg]

@[simp, grind =]
theorem pairing_single_left {p q : ℝ≥0∞} (j : ℕ+) (c : 𝕜) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (lp.single p j c) x = c * x j := by
  rw [pairing_def, tsum_eq_single j]
  · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

@[simp, grind =]
theorem pairing_single_right {p q : ℝ≥0∞} (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (j : ℕ+) (c : 𝕜) :
    lp.pairing a (lp.single q j c) = a j * c := by
  rw [pairing_def, tsum_eq_single j]
  · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

/-- Hölder's membership theorem on `ℕ+`: if `(p, q)` is a conjugate pair, `a ∈ ℓ^p`, and
`x ∈ ℓ^q`, then the coordinatewise product `j ↦ a j * x j` belongs to `ℓ^1`. -/
theorem memℓp_mul_one {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Memℓp (fun j : ℕ+ ↦ a j * x j) 1 := by
  have : p.HolderTriple q 1 := hpq.holderConjugate
  exact (lp.memℓp a).holder 1 (lp.memℓp x) (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)

/-- If `(p, q)` is a conjugate pair, `a ∈ ℓ^p`, and `x ∈ ℓ^q`, then `∑' j, ‖a j * x j‖` is
summable. -/
theorem summable_norm_mul {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Summable (fun j : ℕ+ ↦ ‖a j * x j‖) := by
  simpa using (memℓp_mul_one hpq a x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

/-- If `(p, q)` is a conjugate pair, `a ∈ ℓ^p`, and `x ∈ ℓ^q`, then `∑' j, a j * x j` is
summable in `𝕜`. -/
theorem summable_mul_of_isConjugatePair {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Summable (fun j : ℕ+ ↦ a j * x j) :=
  (summable_norm_mul hpq a x).of_norm

/-- Hölder's inequality on `ℕ+`: for a conjugate pair `(p, q)`, `a ∈ ℓ^p`, and `x ∈ ℓ^q`,
`∑' j : ℕ+, ‖a j * x j‖ ≤ ‖a‖ * ‖x‖`. -/
theorem tsum_norm_mul_le {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    (∑' j : ℕ+, ‖a j * x j‖) ≤ ‖a‖ * ‖x‖ := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le_left⟩
  have : Fact (1 ≤ q) := ⟨hpq.one_le_right⟩
  have : p.HolderTriple q 1 := hpq.holderConjugate
  have hB : ∀ _ : ℕ+, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    fun _ ↦ mod_cast ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let prodCLM := lp.holderL (p := p) (q := q) 1 (fun _ : ℕ+ ↦ ContinuousLinearMap.mul 𝕜 𝕜) hB
  have hnorm_eq : ‖prodCLM a x‖ = ∑' j : ℕ+, ‖a j * x j‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp [prodCLM, lp.holderL]
  calc
    (∑' j : ℕ+, ‖a j * x j‖) = ‖prodCLM a x‖ := hnorm_eq.symm
    _ ≤ ‖prodCLM‖ * ‖a‖ * ‖x‖ := (prodCLM a).le_of_opNorm_le (prodCLM.le_opNorm a) x
    _ ≤ (1 : ℝ≥0) * ‖a‖ * ‖x‖ := by
      gcongr
      exact lp.norm_holderL_le 1 _ hB
    _ = ‖a‖ * ‖x‖ := by simp

/-- Norm bound for the Hölder pairing: `‖lp.pairing a x‖ ≤ ‖a‖ * ‖x‖` whenever `(p, q)` is a
conjugate pair. -/
theorem norm_pairing_le {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    ‖lp.pairing a x‖ ≤ ‖a‖ * ‖x‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_mul hpq a x)).trans (tsum_norm_mul_le hpq a x)

@[simp]
theorem pairing_add_left {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a₁ a₂ : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (a₁ + a₂) x = lp.pairing a₁ x + lp.pairing a₂ x := by
  simp only [pairing_def, lp.coeFn_add, Pi.add_apply, add_mul]
  exact (summable_mul_of_isConjugatePair hpq a₁ x).tsum_add
    (summable_mul_of_isConjugatePair hpq a₂ x)

@[simp]
theorem pairing_sub_left {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a₁ a₂ : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (a₁ - a₂) x = lp.pairing a₁ x - lp.pairing a₂ x := by
  rw [sub_eq_add_neg, pairing_add_left hpq, pairing_neg_left, sub_eq_add_neg]

@[simp]
theorem pairing_sum_left {ι : Type*} {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (s : Finset ι) (a : ι → lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing (∑ i ∈ s, a i) x = ∑ i ∈ s, lp.pairing (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, pairing_add_left hpq, ih, Finset.sum_insert hi]

@[simp]
theorem pairing_add_right {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x₁ x₂ : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing a (x₁ + x₂) = lp.pairing a x₁ + lp.pairing a x₂ := by
  simp only [pairing_def, lp.coeFn_add, Pi.add_apply, mul_add]
  exact (summable_mul_of_isConjugatePair hpq a x₁).tsum_add
    (summable_mul_of_isConjugatePair hpq a x₂)

@[simp]
theorem pairing_sub_right {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (x₁ x₂ : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.pairing a (x₁ - x₂) = lp.pairing a x₁ - lp.pairing a x₂ := by
  rw [sub_eq_add_neg, pairing_add_right hpq, pairing_neg_right, sub_eq_add_neg]

/-- `x ∈ ℓ^q(ℕ+, 𝕜)` is an exact solution of the infinite linear equation `(a, x) = b`. -/
def IsLinearSolution {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) : Prop :=
  lp.pairing a x = b

/-- Definitional unfolding of `lp.IsLinearSolution`. -/
theorem isLinearSolution_def {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.IsLinearSolution a b x ↔ lp.pairing a x = b := Iff.rfl

@[simp, grind =]
theorem isLinearSolution_iff {p q : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.IsLinearSolution a b x ↔ lp.pairing a x = b := Iff.rfl

/-- The linear equation `(a, x) = b` admits an approximate solution in `ℓ^q(ℕ+, 𝕜)` if for every
`ε > 0` there exists `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖(a, x) - b‖ < ε`. -/
def HasApproxLinearSolution {p : ℝ≥0∞} (q : ℝ≥0∞)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖lp.pairing a x - b‖ < ε

/-- Definitional unfolding of `lp.HasApproxLinearSolution`. -/
theorem hasApproxLinearSolution_def {p : ℝ≥0∞} (q : ℝ≥0∞)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) :
    lp.HasApproxLinearSolution q a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖lp.pairing a x - b‖ < ε := Iff.rfl

@[simp, grind =]
theorem hasApproxLinearSolution_iff {p : ℝ≥0∞} (q : ℝ≥0∞)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : 𝕜) :
    lp.HasApproxLinearSolution q a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖lp.pairing a x - b‖ < ε := Iff.rfl

/-- Every exact solution of `(a, x) = b` in `ℓ^q` witnesses an approximate solution. -/
theorem IsLinearSolution.hasApproxLinearSolution {p q : ℝ≥0∞}
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} {b : 𝕜} {x : lp (α := ℕ+) (fun _ ↦ 𝕜) q}
    (hx : lp.IsLinearSolution a b x) :
    lp.HasApproxLinearSolution q a b := by
  intro ε hε
  refine ⟨x, ?_⟩
  rw [(isLinearSolution_iff a b x).mp hx, sub_self, _root_.norm_zero]
  exact hε

/-- If `1 ≤ d`, `d < q`, and `x ∈ ℓ^q(ℕ+, 𝕜)`, then the coordinatewise `d`-th power
`j ↦ (x j) ^ d` belongs to `ℓ^{q / d}(ℕ+, 𝕜)`. -/
theorem memℓp_pow {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Memℓp (fun j : ℕ+ ↦ (x j) ^ d) (q / d) := by
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  obtain rfl | hq_ne_top := eq_or_ne q ∞
  · rw [ENNReal.top_div_of_ne_top hd_top]
    refine memℓp_infty ⟨‖x‖ ^ d, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [_root_.norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg (x j)) (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) d
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_one.trans_le (Nat.one_le_cast.mpr hd)).trans hdq).ne' hq_ne_top
    have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    apply memℓp_gen
    have hfun : (fun j : ℕ+ ↦ ‖(x j) ^ d‖ ^ (q / (d : ℝ≥0∞)).toReal) =
        fun j : ℕ+ ↦ ‖x j‖ ^ q.toReal := by
      ext j
      rw [_root_.norm_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg (x j)), mul_div_cancel₀ _ hd_real_pos.ne']
    rw [hfun]
    exact (lp.memℓp x).summable hq_pos

/-- The coordinatewise `d`-th power sequence `(x_j^d)_{j ∈ ℕ+}` in `ℓ^{q / d}(ℕ+, 𝕜)` for
`x ∈ ℓ^q(ℕ+, 𝕜)` with `1 ≤ d` and `d < q`. -/
noncomputable def pow {q : ℝ≥0∞} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (d : ℕ)
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) : lp (α := ℕ+) (fun _ ↦ 𝕜) (q / d) :=
  ⟨fun j ↦ (x j) ^ d, memℓp_pow hd hdq x⟩

/-- Definitional unfolding of `lp.pow`. -/
theorem pow_def {q : ℝ≥0∞} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (d : ℕ)
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    lp.pow x d hd hdq = ⟨fun j ↦ (x j) ^ d, memℓp_pow hd hdq x⟩ := by rfl

@[simp, grind =]
theorem pow_apply {q : ℝ≥0∞} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (d : ℕ)
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) (j : ℕ+) :
    lp.pow x d hd hdq j = (x j) ^ d := by rfl

private lemma isLUB_norm_of_eq_top {r : ℝ≥0∞} (hr : r = ∞) (y : lp (α := ℕ+) (fun _ ↦ 𝕜) r) :
    IsLUB (Set.range fun j : ℕ+ ↦ ‖y j‖) ‖y‖ := by
  subst hr; exact lp.isLUB_norm y

/-- Norm identity for the coordinatewise `d`-th power: `‖lp.pow x d hd hdq‖ = ‖x‖ ^ d`. -/
@[simp]
theorem norm_pow {q : ℝ≥0∞} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (d : ℕ)
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q) :
    ‖lp.pow x d hd hdq‖ = ‖x‖ ^ d := by
  have hd_ne : d ≠ 0 := by omega
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain rfl | hq_ne_top := eq_or_ne q ∞
  · have hr_top : (∞ : ℝ≥0∞) / (d : ℝ≥0∞) = ∞ :=
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top d)
    have hlub := isLUB_norm_of_eq_top hr_top (lp.pow x d hd hdq)
    apply le_antisymm
    · refine hlub.2 ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [pow_apply, _root_.norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg (x j)) (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) d
    · let C := ‖lp.pow x d hd hdq‖
      have hC_nonneg : 0 ≤ C := lp.norm_nonneg' _
      have hx_le : ‖x‖ ≤ C ^ (d : ℝ)⁻¹ := by
        refine (lp.isLUB_norm x).2 ?_
        rintro _ ⟨j, rfl⟩
        have hj : ‖x j‖ ^ (d : ℝ) ≤ C := by
          rw [Real.rpow_natCast, ← _root_.norm_pow, ← pow_apply x d hd hdq j]
          exact lp.norm_apply_le_norm (by simp [hr_top]) (lp.pow x d hd hdq) j
        calc
          ‖x j‖ = (‖x j‖ ^ (d : ℝ)) ^ (d : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (norm_nonneg (x j)), mul_inv_cancel₀ hd_real_pos.ne',
              Real.rpow_one]
          _ ≤ C ^ (d : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hj (by positivity)
      calc
        ‖x‖ ^ d = ‖x‖ ^ (d : ℝ) := (Real.rpow_natCast ‖x‖ d).symm
        _ ≤ (C ^ (d : ℝ)⁻¹) ^ (d : ℝ) :=
          Real.rpow_le_rpow (lp.norm_nonneg' x) hx_le hd_real_pos.le
        _ = C := by
          rw [← Real.rpow_mul hC_nonneg, inv_mul_cancel₀ hd_real_pos.ne', Real.rpow_one]
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_one.trans_le (Nat.one_le_cast.mpr hd)).trans hdq).ne' hq_ne_top
    have hrd_pos : 0 < (q / (d : ℝ≥0∞)).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
      exact div_pos hq_pos hd_real_pos
    rw [lp.norm_eq_tsum_rpow hrd_pos, lp.norm_eq_tsum_rpow hq_pos]
    have hfun : (fun j : ℕ+ ↦ ‖lp.pow x d hd hdq j‖ ^ (q / (d : ℝ≥0∞)).toReal) =
        fun j : ℕ+ ↦ ‖x j‖ ^ q.toReal := by
      ext j
      rw [pow_apply, _root_.norm_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (x j)),
        mul_div_cancel₀ _ hd_real_pos.ne']
    rw [hfun, ENNReal.toReal_div, ENNReal.toReal_natCast, one_div_div, ← Real.rpow_natCast,
      ← Real.rpow_mul (tsum_nonneg fun j ↦ Real.rpow_nonneg (norm_nonneg (x j)) _),
      one_div_mul_eq_div]

/-- The series power pairing `(a, x^d) = ∑' j : ℕ+, a j * (x j) ^ d` for
`a ∈ ℓ^{multConjExp q d}(ℕ+, 𝕜)` and `x ∈ ℓ^q(ℕ+, 𝕜)`. -/
noncomputable def powPairing {q : ℝ≥0∞} {d : ℕ}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) : 𝕜 :=
  ∑' j : ℕ+, a j * (x j) ^ d

/-- Definitional unfolding of `lp.powPairing`. -/
theorem powPairing_def {q : ℝ≥0∞} {d : ℕ}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.powPairing a x = ∑' j : ℕ+, a j * (x j) ^ d := by rfl

@[simp, grind =]
theorem powPairing_zero_left {q : ℝ≥0∞} {d : ℕ} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.powPairing (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d)) x = 0 := by
  simp [powPairing_def]

@[simp, grind =]
theorem powPairing_zero_right {q : ℝ≥0∞} {d : ℕ} (hd : d ≠ 0)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d)) :
    lp.powPairing a (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) q) = 0 := by simp [powPairing_def, zero_pow hd]

@[simp, grind =]
theorem powPairing_single_left {q : ℝ≥0∞} {d : ℕ} (j : ℕ+) (c : 𝕜)
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.powPairing (lp.single (ENNReal.multConjExp q d) j c) x = c * (x j) ^ d := by
  rw [powPairing_def, tsum_eq_single j]
  · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

/-- For `1 ≤ d` and `d < q`, `lp.powPairing a x` coincides with `lp.pairing a (lp.pow x d hd hdq)`.
-/
theorem powPairing_eq_pairing {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.powPairing a x = lp.pairing a (lp.pow x d hd hdq) := by rfl

/-- For `1 ≤ d`, `d < q`, `a ∈ ℓ^{multConjExp q d}`, and `x ∈ ℓ^q`, the sequence
`j ↦ a j * (x j) ^ d` belongs to `ℓ^1`. -/
theorem memℓp_mul_pow_one {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Memℓp (fun j : ℕ+ ↦ a j * (x j) ^ d) 1 :=
  memℓp_mul_one (ENNReal.isConjugatePair_multConjExp hd hdq) a (lp.pow x d hd hdq)

/-- Absolute summability of `∑' j : ℕ+, a j * (x j) ^ d` for `1 ≤ d` and `d < q`. -/
theorem summable_norm_mul_pow {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Summable (fun j : ℕ+ ↦ ‖a j * (x j) ^ d‖) :=
  summable_norm_mul (ENNReal.isConjugatePair_multConjExp hd hdq) a (lp.pow x d hd hdq)

/-- Summability of `∑' j : ℕ+, a j * (x j) ^ d` in `𝕜` for `1 ≤ d` and `d < q`. -/
theorem summable_mul_pow {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    Summable (fun j : ℕ+ ↦ a j * (x j) ^ d) :=
  (summable_norm_mul_pow hd hdq a x).of_norm

/-- Hölder bound for the power series: `∑' j : ℕ+, ‖a j * (x j) ^ d‖ ≤ ‖a‖ * ‖x‖ ^ d`. -/
theorem tsum_norm_mul_pow_le {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    (∑' j : ℕ+, ‖a j * (x j) ^ d‖) ≤ ‖a‖ * ‖x‖ ^ d := by
  simpa [norm_pow] using
    tsum_norm_mul_le (ENNReal.isConjugatePair_multConjExp hd hdq) a (lp.pow x d hd hdq)

/-- Norm bound for `lp.powPairing`: `‖lp.powPairing a x‖ ≤ ‖a‖ * ‖x‖ ^ d` for `1 ≤ d < q`. -/
theorem norm_powPairing_le {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    ‖lp.powPairing a x‖ ≤ ‖a‖ * ‖x‖ ^ d := by
  rw [powPairing_eq_pairing hd hdq, ← norm_pow x d hd hdq]
  exact norm_pairing_le (ENNReal.isConjugatePair_multConjExp hd hdq) a (lp.pow x d hd hdq)

/-- Difference of two power pairings for `1 ≤ d < q`:
`lp.powPairing a y - lp.powPairing a x = ∑' j : ℕ+, a j * ((y j) ^ d - (x j) ^ d)`. -/
theorem powPairing_sub_right {q : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (y x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    lp.powPairing a y - lp.powPairing a x = ∑' j : ℕ+, a j * ((y j) ^ d - (x j) ^ d) := by
  rw [powPairing_eq_pairing hd hdq a y, powPairing_eq_pairing hd hdq a x,
    ← pairing_sub_right (ENNReal.isConjugatePair_multConjExp hd hdq), pairing_def]
  refine tsum_congr fun j ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, pow_apply, mul_sub]

end PairingAndPow

end lp

/-! ### Degree-tuple finsets `𝒟_k` and binomial identities -/

/-- The finite set `𝒟_k` of positive integer `k`-tuples `Δ : Fin k → ℕ+` whose entries have sum at
most `D`. -/
def multDegTuples (D k : ℕ) : Finset (Fin k → ℕ+) :=
  (Fintype.piFinset (α := Fin k) fun _ ↦ (Finset.range D).image Nat.succPNat).filter
    fun Δ ↦ ∑ r : Fin k, (Δ r : ℕ) ≤ D

/-- Definitional unfolding of `multDegTuples`. -/
theorem multDegTuples_def (D k : ℕ) :
    multDegTuples D k =
      (Fintype.piFinset (α := Fin k) fun _ ↦ (Finset.range D).image Nat.succPNat).filter
        fun Δ ↦ ∑ r : Fin k, (Δ r : ℕ) ≤ D := by rfl

@[simp, grind =]
theorem mem_multDegTuples {D k : ℕ} {Δ : Fin k → ℕ+} :
    Δ ∈ multDegTuples D k ↔ ∑ r : Fin k, (Δ r : ℕ) ≤ D := by
  rw [multDegTuples_def, Finset.mem_filter, and_iff_right_iff_imp]
  intro hsum
  rw [Fintype.mem_piFinset]
  intro r
  rw [Finset.mem_image]
  have hr_le : (Δ r : ℕ) ≤ ∑ i : Fin k, (Δ i : ℕ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Δ i : ℕ)) (Finset.mem_univ r)
  have hr_pos : 1 ≤ (Δ r : ℕ) := (Δ r).pos
  have hr_D : (Δ r : ℕ) ≤ D := hr_le.trans hsum
  refine ⟨(Δ r).natPred, Finset.mem_range.mpr ?_, PNat.succPNat_natPred (Δ r)⟩
  rw [PNat.natPred]; omega

/-- Every coordinate `(Δ r : ℕ)` of a tuple `Δ ∈ multDegTuples D k` lies in `Finset.Icc 1 D`. -/
theorem mem_Icc_of_mem_multDegTuples {D k : ℕ} {Δ : Fin k → ℕ+}
    (hΔ : Δ ∈ multDegTuples D k) (r : Fin k) :
    (Δ r : ℕ) ∈ Finset.Icc 1 D := by
  rw [Finset.mem_Icc]
  have hr_le : (Δ r : ℕ) ≤ ∑ i : Fin k, (Δ i : ℕ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Δ i : ℕ)) (Finset.mem_univ r)
  exact ⟨(Δ r).pos, hr_le.trans (mem_multDegTuples.mp hΔ)⟩

@[simp]
theorem multDegTuples_one_one : multDegTuples 1 1 = {fun _ ↦ 1} := by
  ext Δ
  rw [mem_multDegTuples, Finset.mem_singleton, Fin.sum_univ_one]
  constructor
  · intro h
    ext r
    fin_cases r
    exact PNat.eq (le_antisymm h (Δ 0).pos)
  · rintro rfl
    rfl

private lemma multDegTuples_zero_right (D : ℕ) : multDegTuples D 0 = {Fin.elim0} := by
  ext Δ
  simp only [mem_multDegTuples, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
    Finset.mem_singleton, true_iff]
  ext r
  exact r.elim0

private lemma sub_one_pos_of_ne_one {m : ℕ+} (hm : m ≠ 1) : 0 < (m : ℕ) - 1 := by
  have hne : (m : ℕ) ≠ 1 := fun h ↦ hm (PNat.eq (h.trans PNat.one_coe.symm))
  have hpos : 1 ≤ (m : ℕ) := m.pos
  omega

/-- The cardinality of `𝒟_k = multDegTuples D k` is `Nat.choose D k`. -/
theorem card_multDegTuples (D k : ℕ) : (multDegTuples D k).card = Nat.choose D k := by
  induction D generalizing k with
  | zero =>
    cases k with
    | zero => simp [multDegTuples_zero_right]
    | succ k =>
      have hempty : multDegTuples 0 (k + 1) = ∅ := by
        ext Δ
        simp only [mem_multDegTuples, Finset.notMem_empty, iff_false, Fin.sum_univ_succ]
        have h0 : 1 ≤ (Δ 0 : ℕ) := (Δ 0).pos
        omega
      simp [hempty]
  | succ D ih =>
    cases k with
    | zero => simp [multDegTuples_zero_right]
    | succ k =>
      classical
      rw [Nat.choose_succ_succ, ← ih k, ← ih (k + 1),
        ← Finset.card_filter_add_card_filter_not (s := multDegTuples (D + 1) (k + 1))
          (fun Δ : Fin (k + 1) → ℕ+ ↦ Δ 0 = 1)]
      congr 1
      · refine Finset.card_bij (fun Δ _ ↦ fun i : Fin k ↦ Δ i.succ) ?_ ?_ ?_
        · intro Δ hΔ
          rw [Finset.mem_filter, mem_multDegTuples] at hΔ
          rw [mem_multDegTuples]
          have hsum := hΔ.1
          rw [Fin.sum_univ_succ, hΔ.2, PNat.val_ofNat] at hsum
          omega
        · intro Δ₁ hΔ₁ Δ₂ hΔ₂ heq
          rw [Finset.mem_filter] at hΔ₁ hΔ₂
          ext r
          refine Fin.cases ?_ (fun i ↦ congr_fun heq i) r
          rw [hΔ₁.2, hΔ₂.2]
        · intro Δ' hΔ'
          refine ⟨Fin.cons 1 Δ', ?_, by ext i; simp⟩
          rw [Finset.mem_filter, mem_multDegTuples, Fin.sum_univ_succ, Fin.cons_zero]
          refine ⟨?_, rfl⟩
          have hsum' := mem_multDegTuples.mp hΔ'
          simp only [Fin.cons_succ, PNat.val_ofNat]
          omega
      · refine Finset.card_nbij
          (fun Δ ↦ Fin.cons (Nat.toPNat' ((Δ 0 : ℕ) - 1)) (fun i : Fin k ↦ Δ i.succ)) ?_ ?_ ?_
        · intro Δ hΔ
          rw [Finset.mem_coe, Finset.mem_filter, mem_multDegTuples] at hΔ
          dsimp only
          rw [Finset.mem_coe, mem_multDegTuples, Fin.sum_univ_succ, Fin.cons_zero,
            Nat.toPNat'_coe, ite_eq_left (sub_one_pos_of_ne_one hΔ.2)]
          simp only [Fin.cons_succ]
          have hsum := hΔ.1
          have hpos0 := (Δ 0).pos
          rw [Fin.sum_univ_succ] at hsum
          omega
        · intro Δ₁ hΔ₁ Δ₂ hΔ₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hΔ₁ hΔ₂
          ext r
          refine Fin.cases ?_ (fun i ↦ by simpa only [Fin.cons_succ] using congr_fun heq i.succ) r
          have h0 := congr_arg (fun f : Fin (k + 1) → ℕ+ ↦ (f 0 : ℕ)) heq
          simp only [Fin.cons_zero, Nat.toPNat'_coe, ite_eq_left (sub_one_pos_of_ne_one hΔ₁.2),
            ite_eq_left (sub_one_pos_of_ne_one hΔ₂.2)] at h0
          have hpos₁ := (Δ₁ 0).pos
          have hpos₂ := (Δ₂ 0).pos
          exact PNat.eq (by omega)
        · intro Δ' hΔ'
          rw [Finset.mem_coe, mem_multDegTuples] at hΔ'
          refine ⟨Fin.cons (Nat.succPNat (Δ' 0 : ℕ)) (fun i : Fin k ↦ Δ' i.succ), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter, mem_multDegTuples, Fin.sum_univ_succ,
              Fin.cons_zero, Nat.succPNat_coe]
            simp only [Fin.cons_succ]
            rw [Fin.sum_univ_succ] at hΔ'
            refine ⟨by omega, fun h ↦ ?_⟩
            have hc := congr_arg PNat.val h
            simp only [Nat.succPNat_coe, PNat.val_ofNat] at hc
            have hpos := (Δ' 0).pos
            omega
          · ext r
            refine Fin.cases ?_ (fun i ↦ by simp) r
            simp only [Fin.cons_zero]
            exact PNat.eq (by
              rw [Nat.succPNat_coe, Nat.succ_sub_one, Nat.toPNat'_coe, ite_eq_left (Δ' 0).pos])

/-- The sum of `#𝒟_k` over `1 ≤ k ≤ D` equals `2 ^ D - 1`. -/
theorem sum_card_multDegTuples (D : ℕ) :
    ∑ k ∈ Finset.Icc 1 D, (multDegTuples D k).card = 2 ^ D - 1 := by
  simp_rw [card_multDegTuples]
  cases D with
  | zero => simp
  | succ D =>
    have hrange : Finset.range (D + 2) = insert 0 (Finset.Icc 1 (D + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsum := Nat.sum_range_choose (D + 1)
    rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right] at hsum
    omega

/-! ### Multiplicative polynomials and infinite series factorization -/

/-- A `q`-multiplicative polynomial coefficient family of degree at most `D` over `𝕜`: for each
`d ∈ {1, …, D}`, a sequence `a d ∈ ℓ^{multConjExp q d}(ℕ+, 𝕜)`. -/
abbrev MultPolyCoeffs (𝕜 : Type*) [RCLike 𝕜] (D : ℕ) (q : ℝ≥0∞) :=
  (d : Finset.Icc 1 D) → lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d)

section MultPoly

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The monomial `x_J^Δ = ∏ r : Fin k, x (J r) ^ (Δ r : ℕ)` evaluated at a sequence `x : ℕ+ → 𝕜`,
degree tuple `Δ : Fin k → ℕ+`, and variable index tuple `J : Fin k → ℕ+`. -/
def multMonomial {k : ℕ} (x : ℕ+ → 𝕜) (Δ : Fin k → ℕ+) (J : Fin k → ℕ+) : 𝕜 :=
  ∏ r : Fin k, x (J r) ^ (Δ r : ℕ)

/-- Definitional unfolding of `multMonomial`. -/
theorem multMonomial_def {k : ℕ} (x : ℕ+ → 𝕜) (Δ : Fin k → ℕ+) (J : Fin k → ℕ+) :
    multMonomial x Δ J = ∏ r : Fin k, x (J r) ^ (Δ r : ℕ) := by rfl

@[simp, grind =]
theorem multMonomial_zero (x : ℕ+ → 𝕜) (Δ : Fin 0 → ℕ+) (J : Fin 0 → ℕ+) :
    multMonomial x Δ J = 1 := by simp [multMonomial_def]

@[simp, grind =]
theorem multMonomial_one (x : ℕ+ → 𝕜) (Δ : Fin 1 → ℕ+) (J : Fin 1 → ℕ+) :
    multMonomial x Δ J = x (J 0) ^ (Δ 0 : ℕ) := by simp [multMonomial_def]

/-- The multiplicative coefficient `a_{Δ, J} = ∏ r : Fin k, a_{d_r, j_r}` determined by a
coefficient family `a : MultPolyCoeffs 𝕜 D q`, a degree tuple `Δ ∈ 𝒟_k`, and an index tuple
`J : Fin k → ℕ+`. -/
def multCoeff {D k : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) (J : Fin k → ℕ+) : 𝕜 :=
  ∏ r : Fin k, a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩ (J r)

/-- Definitional unfolding of `multCoeff`. -/
theorem multCoeff_def {D k : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) (J : Fin k → ℕ+) :
    multCoeff a Δ hΔ J =
      ∏ r : Fin k, a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩ (J r) := by rfl

@[simp, grind =]
theorem multCoeff_zero {D : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q)
    (Δ : Fin 0 → ℕ+) (hΔ : Δ ∈ multDegTuples D 0) (J : Fin 0 → ℕ+) :
    multCoeff a Δ hΔ J = 1 := by simp [multCoeff_def]

@[simp, grind =]
theorem multCoeff_one {D : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q)
    (Δ : Fin 1 → ℕ+) (hΔ : Δ ∈ multDegTuples D 1) (J : Fin 1 → ℕ+) :
    multCoeff a Δ hΔ J = a ⟨(Δ 0 : ℕ), mem_Icc_of_mem_multDegTuples hΔ 0⟩ (J 0) := by
  simp [multCoeff_def]

/-- Monomial factorization `a_{Δ, J} x_J^Δ = ∏ r : Fin k, a_{d_r, j_r} x_{j_r}^{d_r}`. -/
theorem multCoeff_mul_multMonomial {D k : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q)
    (x : ℕ+ → 𝕜) (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) (J : Fin k → ℕ+) :
    multCoeff a Δ hΔ J * multMonomial x Δ J =
      ∏ r : Fin k, (a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩ (J r) *
        x (J r) ^ (Δ r : ℕ)) := by
  rw [multCoeff_def, multMonomial_def, ← Finset.prod_mul_distrib]

/-- Genuine multi-index infinite-series evaluation of a multiplicative polynomial
`P(x) = ∑_{k=1}^D ∑_{Δ ∈ 𝒟_k} ∑'_{J ∈ (ℕ+)^k} a_{Δ, J} x_J^Δ` at `x ∈ ℓ^q(ℕ+, 𝕜)`. -/
noncomputable def multPolyEval {D : ℕ} {q : ℝ≥0∞}
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) : 𝕜 :=
  ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
    ∑' J : Fin k → ℕ+, multCoeff a Δ.1 Δ.2 J * multMonomial (fun j ↦ x j) Δ.1 J

/-- Definitional unfolding of `multPolyEval`. -/
theorem multPolyEval_def {D : ℕ} {q : ℝ≥0∞}
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    multPolyEval a x =
      ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
        ∑' J : Fin k → ℕ+, multCoeff a Δ.1 Δ.2 J * multMonomial (fun j ↦ x j) Δ.1 J := by rfl

@[simp, grind =]
theorem multPolyEval_zero_right {D : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q) :
    multPolyEval a (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) q) = 0 := by
  rw [multPolyEval_def]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun Δ _ ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hzero : ∀ J : Fin k → ℕ+, multCoeff a Δ.1 Δ.2 J *
      multMonomial (fun j ↦ (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) q) j) Δ.1 J = 0 := fun J ↦ by
    rw [multMonomial_def, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk1⟩ : Fin k)), mul_zero]
    simp [(Δ.1 ⟨0, hk1⟩).ne_zero]
  simp_rw [hzero, tsum_zero]

/-- Factored finite-sum-of-products evaluation of a multiplicative polynomial
`P(x) = ∑_{k=1}^D ∑_{Δ ∈ 𝒟_k} ∏_{r=1}^k (a_{d_r}, x^{d_r})` at `x ∈ ℓ^q(ℕ+, 𝕜)`. -/
noncomputable def multPolyFactored {D : ℕ} {q : ℝ≥0∞}
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) : 𝕜 :=
  ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
    ∏ r : Fin k, lp.powPairing (a ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩) x

/-- Definitional unfolding of `multPolyFactored`. -/
theorem multPolyFactored_def {D : ℕ} {q : ℝ≥0∞}
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    multPolyFactored a x =
      ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
        ∏ r : Fin k, lp.powPairing (a ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩) x := by
  rfl

@[simp, grind =]
theorem multPolyFactored_zero_right {D : ℕ} {q : ℝ≥0∞} (a : MultPolyCoeffs 𝕜 D q) :
    multPolyFactored a (0 : lp (α := ℕ+) (fun _ ↦ 𝕜) q) = 0 := by
  rw [multPolyFactored_def]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun Δ _ ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk1⟩ : Fin k)) ?_
  exact lp.powPairing_zero_right (Δ.1 ⟨0, hk1⟩).ne_zero _

private lemma summable_norm_prod_pi {k : ℕ} (f : Fin k → ℕ+ → 𝕜)
    (hf : ∀ r : Fin k, Summable (fun j : ℕ+ ↦ ‖f r j‖)) :
    Summable (fun J : Fin k → ℕ+ ↦ ‖∏ r : Fin k, f r (J r)‖) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ+)
    rw [← e.summable_iff]
    have hcomp : ((fun J : Fin (k + 1) → ℕ+ ↦ ‖∏ r : Fin (k + 1), f r (J r)‖) ∘ e) =
        fun p : ℕ+ × (Fin k → ℕ+) ↦ ‖f 0 p.1‖ * ‖∏ i : Fin k, f i.succ (p.2 i)‖ := by
      ext ⟨j, J'⟩
      dsimp only [Function.comp_apply, e]
      rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, norm_mul]
      simp_rw [Fin.cons_succ]
    rw [hcomp]
    exact Summable.mul_of_nonneg (hf 0) (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

private lemma tsum_prod_pi {k : ℕ} (f : Fin k → ℕ+ → 𝕜)
    (hf : ∀ r : Fin k, Summable (fun j : ℕ+ ↦ ‖f r j‖)) :
    (∑' J : Fin k → ℕ+, ∏ r : Fin k, f r (J r)) = ∏ r : Fin k, ∑' j : ℕ+, f r j := by
  induction k with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → ℕ+)) = {Fin.elim0} := by
      ext J
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext r
      exact r.elim0
    rw [tsum_fintype, huniq, Finset.sum_singleton, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ+)
    rw [← e.tsum_eq]
    have hcomp : (fun p : ℕ+ × (Fin k → ℕ+) ↦ ∏ r : Fin (k + 1), f r (e p r)) =
        fun p : ℕ+ × (Fin k → ℕ+) ↦ f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := by
      ext ⟨j, J'⟩
      dsimp only [e]
      rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
    have hg_norm : Summable (fun J' : Fin k → ℕ+ ↦ ‖∏ i : Fin k, f i.succ (J' i)‖) :=
      summable_norm_prod_pi (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hprod_norm :
        Summable (fun p : ℕ+ × (Fin k → ℕ+) ↦ ‖f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)‖) := by
      have hmn : (fun p : ℕ+ × (Fin k → ℕ+) ↦ ‖f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)‖) =
          fun p : ℕ+ × (Fin k → ℕ+) ↦ ‖f 0 p.1‖ * ‖∏ i : Fin k, f i.succ (p.2 i)‖ :=
        funext fun _ ↦ norm_mul _ _
      rw [hmn]
      exact Summable.mul_of_nonneg (hf 0) hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [hcomp, ← (hf 0).of_norm.tsum_mul_tsum hg_norm.of_norm hprod_norm.of_norm,
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- For `1 ≤ D < q`, `x ∈ ℓ^q(ℕ+, 𝕜)`, and `Δ ∈ 𝒟_k`, the multi-index monomial series
`∑'_{J ∈ (ℕ+)^k} a_{Δ, J} x_J^Δ` is absolutely summable. -/
theorem summable_norm_multPolyTerm {D k : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    Summable (fun J : Fin k → ℕ+ ↦ ‖multCoeff a Δ hΔ J * multMonomial (fun j ↦ x j) Δ J‖) := by
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hD)
  let f : Fin k → ℕ+ → 𝕜 := fun r j ↦
    a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩ j * (x j) ^ (Δ r : ℕ)
  refine (summable_norm_prod_pi f fun r ↦ ?_).congr fun J ↦ ?_
  · have hr := Finset.mem_Icc.mp (mem_Icc_of_mem_multDegTuples hΔ r)
    have hdr_lt : ((Δ r : ℕ) : ℝ≥0∞) < q := (Nat.cast_le.mpr hr.2).trans_lt hDq
    exact lp.summable_norm_mul_pow hr.1 hdr_lt
      (a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩) x
  · exact (congrArg norm (multCoeff_mul_multMonomial a (fun j ↦ x j) Δ hΔ J)).symm

/-- For `1 ≤ D < q`, `x ∈ ℓ^q(ℕ+, 𝕜)`, and `Δ ∈ 𝒟_k`, the multi-index monomial series
`∑'_{J ∈ (ℕ+)^k} a_{Δ, J} x_J^Δ` is summable in `𝕜`. -/
theorem summable_multPolyTerm {D k : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    Summable (fun J : Fin k → ℕ+ ↦ multCoeff a Δ hΔ J * multMonomial (fun j ↦ x j) Δ J) :=
  (summable_norm_multPolyTerm hD hDq a x Δ hΔ).of_norm

/-- Multi-index Fubini factorization: for `1 ≤ D < q`, `x ∈ ℓ^q(ℕ+, 𝕜)`, and `Δ ∈ 𝒟_k`,
`∑'_{J ∈ (ℕ+)^k} a_{Δ, J} x_J^Δ = ∏_{r=1}^k (a_{d_r}, x^{d_r})`. -/
theorem tsum_multPolyTerm_eq_prod {D k : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q)
    (Δ : Fin k → ℕ+) (hΔ : Δ ∈ multDegTuples D k) :
    (∑' J : Fin k → ℕ+, multCoeff a Δ hΔ J * multMonomial (fun j ↦ x j) Δ J) =
      ∏ r : Fin k, lp.powPairing (a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩) x := by
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hD)
  let f : Fin k → ℕ+ → 𝕜 := fun r j ↦
    a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩ j * (x j) ^ (Δ r : ℕ)
  have hcongr : (∑' J : Fin k → ℕ+, multCoeff a Δ hΔ J * multMonomial (fun j ↦ x j) Δ J) =
      ∑' J : Fin k → ℕ+, ∏ r : Fin k, f r (J r) :=
    tsum_congr fun J ↦ multCoeff_mul_multMonomial a (fun j ↦ x j) Δ hΔ J
  rw [hcongr, tsum_prod_pi f]
  · exact Finset.prod_congr rfl fun r _ ↦ (lp.powPairing_def _ x).symm
  · intro r
    have hr := Finset.mem_Icc.mp (mem_Icc_of_mem_multDegTuples hΔ r)
    have hdr_lt : ((Δ r : ℕ) : ℝ≥0∞) < q := (Nat.cast_le.mpr hr.2).trans_lt hDq
    exact lp.summable_norm_mul_pow hr.1 hdr_lt
      (a ⟨(Δ r : ℕ), mem_Icc_of_mem_multDegTuples hΔ r⟩) x

/-- For `1 ≤ D < q` and `x ∈ ℓ^q(ℕ+, 𝕜)`, the genuine multi-index series evaluation
`multPolyEval a x` equals the factored evaluation `multPolyFactored a x`. -/
theorem multPolyEval_eq_multPolyFactored {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : MultPolyCoeffs 𝕜 D q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    multPolyEval a x = multPolyFactored a x := by
  rw [multPolyEval_def, multPolyFactored_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
  exact tsum_multPolyTerm_eq_prod hD hDq a x Δ.1 Δ.2

/-- At degree `D = 1`, `multPolyFactored a x` specializes to the linear pairing
`∑' j : ℕ+, a ⟨1, _⟩ j * x j`. -/
@[simp]
theorem multPolyFactored_one {q : ℝ≥0∞}
    (a : MultPolyCoeffs 𝕜 1 q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    multPolyFactored a x = ∑' j : ℕ+, a ⟨1, by simp⟩ j * x j := by
  rw [multPolyFactored_def,
    Finset.sum_eq_single 1
      (fun k hk hne ↦ absurd (le_antisymm (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1) hne)
      (fun h1 ↦ absurd (by simp : 1 ∈ Finset.Icc 1 1) h1)]
  have hatt : (multDegTuples 1 1).attach =
      {⟨fun _ : Fin 1 ↦ (1 : ℕ+), by simp⟩} := by
    ext ⟨Δ, hΔ⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa [multDegTuples_one_one] using hΔ
  rw [hatt, Finset.sum_singleton, Fin.prod_univ_one, lp.powPairing_def]
  simp

/-- At degree `D = 1` with `1 < q`, `multPolyEval a x` specializes to the linear series
`∑' j : ℕ+, a ⟨1, _⟩ j * x j`. -/
theorem multPolyEval_one {q : ℝ≥0∞} (hq : 1 < q)
    (a : MultPolyCoeffs 𝕜 1 q) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) :
    multPolyEval a x = ∑' j : ℕ+, a ⟨1, by simp⟩ j * x j := by
  rw [multPolyEval_eq_multPolyFactored le_rfl (by simpa using hq) a x, multPolyFactored_one]

end MultPoly

end Papers.arxiv_2405_01766
