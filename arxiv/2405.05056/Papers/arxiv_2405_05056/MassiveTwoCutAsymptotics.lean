module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.MassiveSpectralEstimators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Two-Cut Massive Rescaled Fredholm Equation and Asymptotics

Formalization of the two-cut (`sqrtSTwoCut a b`) rescaled Fredholm integral equation
`eq:equation_for_phi` and its large-mass (`m → ∞`) and small-mass (`m → 0+`) limits in Section 4.2
(`subsec:estimators_non_zero_mass`, `main.tex:1116–1146`) of Khalkhali, Pagliaroli, and Verhoeven,
*Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard Lean
axioms.

## Main declarations

* `sqrtSPlusTwoCut`, `sqrtSPlusTwoCut_neg`, `abs_sqrtSPlusTwoCut`: signed upper boundary value
  `(1 / i) lim_{ε → 0+} √s(y + i ε)` on `[-a, -b] ∪ [b, a]`.
* `twoCutFredholmSystem_phi_eq_pos`, `twoCutFredholmSystem_phi_eq_neg`,
  `twoCutFredholmSystem_phi_eq_signed`, `TwoCutFredholmSystemRepaired`,
  `twoCutFredholmSystemRepaired_phi_eq`, `erratum_twoCutFredholmSystem_phi_eq`: positive-cut,
  negative-cut, signed, and Case-1 repaired reductions of `TwoCutFredholmSystem` to
  `eq:equation_for_phi`, plus a genuine-carrier counterexample showing that literal
  `subeq:two_cut_problem_rho` omits `sgn(x)` in front of the `β₂ / β` integral on `(-a, -b)`.
* `abs_kernelKTilde_twoCut_le`, `twoCut_phi_tendstoUniformlyOn_p_atTop`: uniform `O(m⁻²)` bound
  and `φ_m → p` convergence as `m → ∞` on `[-a, -b] ∪ [b, a]`.
* `tendsto_integral_kernelKTilde_twoCut_nhdsGT`, `twoCut_phi_eq_of_tendstoUniformlyOn_nhdsGT`:
  two-cut nascent-delta limit and Poisson limit `(1 + β₂ / β) φ₀ x = p x` as `m → 0+`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Section 1: Two-Cut Boundary Root `sqrtSPlusTwoCut` and `eq:equation_for_phi` -/

section TwoCutRescaledFredholm

/-- Upper boundary value `(1 / i) lim_{ε → 0+} √s(y + i ε)` for the two-cut square root
`sqrtSTwoCut a b` on `[-a, -b] ∪ [b, a]`. -/
def sqrtSPlusTwoCut (a b y : ℝ) : ℝ :=
  if 0 ≤ y then Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))
  else -Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))

theorem sqrtSPlusTwoCut_def : sqrtSPlusTwoCut = fun a b y : ℝ ↦
    if 0 ≤ y then Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))
    else -Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) := by rfl

@[simp] theorem sqrtSPlusTwoCut_apply (a b y : ℝ) :
    sqrtSPlusTwoCut a b y =
      if 0 ≤ y then Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))
      else -Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) := by rfl

theorem sqrtSPlusTwoCut_neg (a b y : ℝ) :
    sqrtSPlusTwoCut a b (-y) = -sqrtSPlusTwoCut a b y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [sqrtSPlusTwoCut_apply, sqrtSPlusTwoCut_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 0 ≤ -y) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy)), neg_sq, neg_neg]
  · simp only [sqrtSPlusTwoCut_apply, neg_zero, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, zero_sub]
    rw [show a ^ 2 * -b ^ 2 = -(a * b) ^ 2 by ring,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)), neg_zero]
  · rw [sqrtSPlusTwoCut_apply, sqrtSPlusTwoCut_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h), neg_sq]

theorem abs_sqrtSPlusTwoCut (a b y : ℝ) :
    |sqrtSPlusTwoCut a b y| = Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) := by
  rw [sqrtSPlusTwoCut_apply]; split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg _)
  · rw [abs_neg]; exact abs_of_nonneg (Real.sqrt_nonneg _)

private theorem sq_mem_Icc_of_mem_twoCut {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Icc (-a) (-b) ∪ Icc b a) : b ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ a ^ 2 := by
  rcases hy with hy | hy <;>
    exact ⟨by nlinarith [hb, hy.1, hy.2], by nlinarith [hb, hy.1, hy.2]⟩

private theorem sq_mem_Ioo_of_mem_twoCut {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Ioo (-a) (-b) ∪ Ioo b a) : b ^ 2 < y ^ 2 ∧ y ^ 2 < a ^ 2 := by
  rcases hy with hy | hy <;>
    exact ⟨by nlinarith [hb, hy.1, hy.2], by nlinarith [hb, hy.1, hy.2]⟩

private theorem sqrtSPlusTwoCut_ne_zero {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Ioo (-a) (-b) ∪ Ioo b a) : sqrtSPlusTwoCut a b y ≠ 0 := by
  obtain ⟨h1, h2⟩ := sq_mem_Ioo_of_mem_twoCut hb hy
  have hpos : 0 < Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  rw [sqrtSPlusTwoCut_apply]; split_ifs <;> linarith

private theorem ae_mem_Ioo_of_Icc (c d : ℝ) : ∀ᵐ y ∂(volume.restrict (Icc c d)), y ∈ Ioo c d := by
  rw [ae_iff, show {y | y ∉ Ioo c d} = (Ioo c d)ᶜ from rfl,
    Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (fun y ⟨h1, h2⟩ ↦ ?_)
    ((Set.toFinite ({c, d} : Set ℝ)).measure_zero volume)
  simp only [mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff] at h1 h2 ⊢
  by_contra h; push Not at h
  exact h1 ⟨lt_of_le_of_ne h2.1 (Ne.symm h.1), lt_of_le_of_ne h2.2 h.2⟩

private theorem ae_mem_Ioo_twoCut (a b : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Icc (-a) (-b) ∪ Icc b a)), y ∈ Ioo (-a) (-b) ∪ Ioo b a := by
  rw [ae_iff, show {y | y ∉ Ioo (-a) (-b) ∪ Ioo b a} = (Ioo (-a) (-b) ∪ Ioo b a)ᶜ from rfl,
    Measure.restrict_apply (measurableSet_Ioo.union measurableSet_Ioo).compl]
  refine measure_mono_null (fun y ⟨h1, h2⟩ ↦ ?_)
    ((Set.toFinite ({-a, -b, b, a} : Set ℝ)).measure_zero volume)
  simp only [mem_compl_iff, mem_union, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff,
    not_or, not_and_or, not_lt] at h1 h2 ⊢
  rcases h2 with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
  · rcases h1.1 with h | h
    · exact Or.inl (le_antisymm h h2a)
    · exact Or.inr (Or.inl (le_antisymm h2b h))
  · rcases h1.2 with h | h
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h h2b)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm h2a h)))

private theorem integral_kernelKTilde_twoCut_mul_phi {β β2 a b m x : ℝ} (hb : 0 ≤ b)
    (ρ : ℝ → ℝ) :
    (∫ y in Icc (-a) (-b) ∪ Icc b a,
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y *
        (ρ y / sqrtSPlusTwoCut a b y)) =
      (β2 / (Real.pi * β)) * ∫ y in Icc (-a) (-b) ∪ Icc b a,
        kernelKSigma (sqrtSTwoCut a b) m x y * ρ y := by
  have hcongr : (fun y ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y *
      (ρ y / sqrtSPlusTwoCut a b y)) =ᵐ[volume.restrict (Icc (-a) (-b) ∪ Icc b a)]
      fun y ↦ (β2 / (Real.pi * β)) * (kernelKSigma (sqrtSTwoCut a b) m x y * ρ y) := by
    filter_upwards [ae_mem_Ioo_twoCut a b] with y hy
    rw [kernelKTilde_eq_mul_kernelKSigma, mul_assoc, mul_assoc]
    congr 1; rw [mul_left_comm, mul_div_cancel₀ _ (sqrtSPlusTwoCut_ne_zero hb hy)]
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- Positive-cut reduction of `TwoCutFredholmSystem` to `eq:equation_for_phi` (`x ∈ (b, a)`). -/
theorem twoCutFredholmSystem_phi_eq_pos {β β2 g4 g2' a b μ₂ m : ℝ} (hb : 0 < b) (_hba : b < a)
    (hβ : β ≠ 0) {ρ : ℝ → ℝ} (hsys : TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ) :
    let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
    let φ : ℝ → ℝ := fun x ↦ ρ x / sqrtSPlusTwoCut a b x
    let p : ℝ → ℝ := fun x ↦ (16 * g4 / (Real.pi * β)) * x
    ∀ x ∈ Ioo b a,
      φ x = p x + ∫ y in S₂,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y := by
  intro S₂ φ p x hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hpos : 0 < Real.sqrt ((a ^ 2 - x ^ 2) * (x ^ 2 - b ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2]))
  have hρx := (twoCutFredholmSystem_iff β β2 g4 g2' a b μ₂ m ρ).mp hsys |>.1 x
    (Or.inr ⟨hx.1.le, hx.2.le⟩)
  rw [integral_kernelKTilde_twoCut_mul_phi hb.le ρ]; dsimp only [φ, p]
  rw [sqrtSPlusTwoCut_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), hρx, abs_of_nonneg hx0,
    show (x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2) = (a ^ 2 - x ^ 2) * (x ^ 2 - b ^ 2) by ring]
  field_simp [hpos.ne', hβ, Real.pi_ne_zero]; ring

/-- Negative-cut reduction of `TwoCutFredholmSystem` (`subeq:two_cut_problem_rho`): on
`x ∈ (-a, -b)`, `sqrtSPlusTwoCut a b x < 0` flips the sign of the `β₂ / β` integral term. -/
theorem twoCutFredholmSystem_phi_eq_neg {β β2 g4 g2' a b μ₂ m : ℝ} (hb : 0 < b) (_hba : b < a)
    (hβ : β ≠ 0) {ρ : ℝ → ℝ} (hsys : TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ) :
    let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
    let φ : ℝ → ℝ := fun x ↦ ρ x / sqrtSPlusTwoCut a b x
    let p : ℝ → ℝ := fun x ↦ (16 * g4 / (Real.pi * β)) * x
    ∀ x ∈ Ioo (-a) (-b),
      φ x = p x - ∫ y in S₂,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y := by
  intro S₂ φ p x hx
  have hx_neg : x < 0 := by linarith [hx.2]
  have hpos : 0 < Real.sqrt ((a ^ 2 - x ^ 2) * (x ^ 2 - b ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2]))
  have hρx := (twoCutFredholmSystem_iff β β2 g4 g2' a b μ₂ m ρ).mp hsys |>.1 x
    (Or.inl ⟨hx.1.le, hx.2.le⟩)
  rw [integral_kernelKTilde_twoCut_mul_phi hb.le ρ]; dsimp only [φ, p]
  rw [sqrtSPlusTwoCut_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx_neg)), hρx,
    abs_of_neg hx_neg, show (x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2) =
      (a ^ 2 - x ^ 2) * (x ^ 2 - b ^ 2) by ring]
  field_simp [hpos.ne', hβ, Real.pi_ne_zero]; ring

/-- Signed reduction of `TwoCutFredholmSystem` across both cuts `(-a, -b) ∪ (b, a)`. -/
theorem twoCutFredholmSystem_phi_eq_signed {β β2 g4 g2' a b μ₂ m : ℝ} (hb : 0 < b)
    (hba : b < a) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hsys : TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ) :
    let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
    let φ : ℝ → ℝ := fun x ↦ ρ x / sqrtSPlusTwoCut a b x
    let p : ℝ → ℝ := fun x ↦ (16 * g4 / (Real.pi * β)) * x
    ∀ x ∈ Ioo (-a) (-b) ∪ Ioo b a,
      φ x = p x + (if 0 ≤ x then (1 : ℝ) else -1) * ∫ y in S₂,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y := by
  intro S₂ φ p x hx
  rcases hx with hx | hx
  · have hx_neg : ¬(0 ≤ x) := not_le.mpr (by linarith [hx.2])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_neg), neg_one_mul, ← sub_eq_add_neg]
    exact twoCutFredholmSystem_phi_eq_neg hb hba hβ hsys x hx
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), one_mul]
    exact twoCutFredholmSystem_phi_eq_pos hb hba hβ hsys x hx

/-- Case-1 sharp repair of `TwoCutFredholmSystem` (`subeq:two_cut_problem_rho`), replacing
`√((x^2 - b^2)(a^2 - x^2))` and `8 g_4 |x|` with `sqrtSPlusTwoCut a b x` and `8 g_4 x`. -/
def TwoCutFredholmSystemRepaired (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-a) (-b) ∪ Icc b a, ρ x = (sqrtSPlusTwoCut a b x / Real.pi) *
    ((2 / β) * (8 * g4 * x) + (β2 / β) * ∫ y in Icc (-a) (-b) ∪ Icc b a,
      kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
  0 = β2 * (∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
    8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
  β + β2 * (1 - ∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y * ρ y) =
    2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
      (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
  μ₂ = ∫ x in Icc (-a) (-b) ∪ Icc b a, x ^ 2 * ρ x

theorem twoCutFredholmSystemRepaired_def : TwoCutFredholmSystemRepaired =
    fun (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) ↦
      (∀ x ∈ Icc (-a) (-b) ∪ Icc b a, ρ x = (sqrtSPlusTwoCut a b x / Real.pi) *
        ((2 / β) * (8 * g4 * x) + (β2 / β) * ∫ y in Icc (-a) (-b) ∪ Icc b a,
          kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
      0 = β2 * (∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
        8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
      β + β2 * (1 - ∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y * ρ y) =
        2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
          (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
      μ₂ = ∫ x in Icc (-a) (-b) ∪ Icc b a, x ^ 2 * ρ x := by rfl

@[simp] theorem twoCutFredholmSystemRepaired_iff (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) :
    TwoCutFredholmSystemRepaired β β2 g4 g2' a b μ₂ m ρ ↔
      (∀ x ∈ Icc (-a) (-b) ∪ Icc b a, ρ x = (sqrtSPlusTwoCut a b x / Real.pi) *
        ((2 / β) * (8 * g4 * x) + (β2 / β) * ∫ y in Icc (-a) (-b) ∪ Icc b a,
          kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
      0 = β2 * (∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
        8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
      β + β2 * (1 - ∫ y in Icc (-a) (-b) ∪ Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y * ρ y) =
        2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
          (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
      μ₂ = ∫ x in Icc (-a) (-b) ∪ Icc b a, x ^ 2 * ρ x := by rfl

/-- Exact reduction of `TwoCutFredholmSystemRepaired` to `eq:equation_for_phi` across both cuts
`(-a, -b) ∪ (b, a)`. -/
theorem twoCutFredholmSystemRepaired_phi_eq {β β2 g4 g2' a b μ₂ m : ℝ} (_hb : 0 < b)
    (_hba : b < a) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hsys : TwoCutFredholmSystemRepaired β β2 g4 g2' a b μ₂ m ρ) :
    let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
    let φ : ℝ → ℝ := fun x ↦ ρ x / sqrtSPlusTwoCut a b x
    let p : ℝ → ℝ := fun x ↦ (16 * g4 / (Real.pi * β)) * x
    ∀ x ∈ Ioo (-a) (-b) ∪ Ioo b a,
      φ x = p x + ∫ y in S₂,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y := by
  intro S₂ φ p x hx
  have hx_mem : x ∈ S₂ := by
    rcases hx with hx | hx <;> [exact Or.inl ⟨hx.1.le, hx.2.le⟩; exact Or.inr ⟨hx.1.le, hx.2.le⟩]
  have hρx := (twoCutFredholmSystemRepaired_iff β β2 g4 g2' a b μ₂ m ρ).mp hsys |>.1 x hx_mem
  have hne := sqrtSPlusTwoCut_ne_zero _hb.le hx
  rw [integral_kernelKTilde_twoCut_mul_phi _hb.le ρ]; dsimp only [φ, p]; rw [hρx]
  field_simp; ring

end TwoCutRescaledFredholm

/-! ## Section 2: Uniform `O(m⁻²)` Kernel Bound and `m → ∞` Asymptotics -/

section LargeMassAsymptotics

private theorem norm_sq_sub_ofReal_sq (c y m : ℝ) :
    ‖((y : ℂ) + m * Complex.I) ^ 2 - (c : ℂ) ^ 2‖ ^ 2 =
        (c ^ 2 - y ^ 2 + m ^ 2) ^ 2 + 4 * m ^ 2 * y ^ 2 ∧
      ‖((y : ℂ) + m * Complex.I) ^ 2 - (c : ℂ) ^ 2‖ ^ 2 =
        (m ^ 2 + y ^ 2 - c ^ 2) ^ 2 + 4 * m ^ 2 * c ^ 2 := by
  have hre : (((y : ℂ) + m * Complex.I) ^ 2 - (c : ℂ) ^ 2).re = y ^ 2 - m ^ 2 - c ^ 2 := by
    simp [sq]
  have him : (((y : ℂ) + m * Complex.I) ^ 2 - (c : ℂ) ^ 2).im = 2 * m * y := by simp [sq]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]; constructor <;> ring

private theorem sqrtSTwoCut_sq_of_im_ne_zero (a b y : ℝ) {m : ℝ} (hm : m ≠ 0) :
    (sqrtSTwoCut a b (y + m * Complex.I)) ^ 2 =
      (((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2) *
        (((y : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2) := by
  refine sqrtSTwoCut_sq a b fun h ↦ ?_
  rw [sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h | h <;> have him := congrArg Complex.im h <;>
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero, Complex.neg_im,
      neg_zero] at him <;>
    exact hm him

private theorem norm_sub_ofReal_sq_ge (c y m : ℝ) :
    2 * |c| * |m| ≤ ‖((y : ℂ) + m * Complex.I) ^ 2 - (c : ℂ) ^ 2‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [(norm_sq_sub_ofReal_sq c y m).2, mul_pow, mul_pow, sq_abs, sq_abs]
  nlinarith [sq_nonneg (m ^ 2 + y ^ 2 - c ^ 2)]

/-- Lower bound `‖sqrtSTwoCut a b (y + i m)‖ ≥ 2 √(a b) |m|` for `0 < b < a`. -/
theorem sqrtSTwoCut_norm_ge {a b : ℝ} (hb : 0 < b) (hba : b < a) (y m : ℝ) :
    2 * Real.sqrt (a * b) * |m| ≤ ‖sqrtSTwoCut a b (y + m * Complex.I)‖ := by
  by_cases hm : m = 0
  · subst hm; simp only [abs_zero, mul_zero, norm_nonneg]
  · have ha : 0 < a := lt_trans hb hba
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have hsq : ‖sqrtSTwoCut a b (y + m * Complex.I)‖ ^ 2 =
        ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ *
          ‖((y : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2‖ := by
      rw [← norm_pow, sqrtSTwoCut_sq_of_im_ne_zero a b y hm, norm_mul]
    rw [hsq, show (2 * Real.sqrt (a * b) * |m|) ^ 2 = (2 * |a| * |m|) * (2 * |b| * |m|) by
      rw [abs_of_pos ha, abs_of_pos hb, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg ha.le hb.le)]; ring]
    exact mul_le_mul (norm_sub_ofReal_sq_ge a y m) (norm_sub_ofReal_sq_ge b y m)
      (by positivity) (norm_nonneg _)

/-- Uniform `O(m⁻²)` bound for `kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b)` on
`[-a, -b] ∪ [b, a]` for `m > 0`. -/
theorem abs_kernelKTilde_twoCut_le {a b : ℝ} (hb : 0 < b) (hba : b < a) (β β2 : ℝ)
    {m x y : ℝ} (hm : 0 < m) (_hx : x ∈ Icc (-a) (-b) ∪ Icc b a)
    (hy : y ∈ Icc (-a) (-b) ∪ Icc b a) :
    |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y| ≤
      |β2 / (Real.pi * β)| * a ^ 2 / (2 * Real.sqrt (a * b) * m ^ 2) := by
  have ha : 0 < a := lt_trans hb hba
  obtain ⟨hy1, hy2⟩ := sq_mem_Icc_of_mem_twoCut hb.le hy
  have hnum : |sqrtSPlusTwoCut a b y| ≤ a ^ 2 := by
    calc |sqrtSPlusTwoCut a b y| = Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) :=
          abs_sqrtSPlusTwoCut a b y
      _ ≤ Real.sqrt ((a ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg b])
      _ = a ^ 2 := Real.sqrt_sq (sq_nonneg a)
  have hs_ge : 2 * Real.sqrt (a * b) * m ≤ ‖sqrtSTwoCut a b (y + m * Complex.I)‖ := by
    simpa [abs_of_pos hm] using sqrtSTwoCut_norm_ge hb hba y m
  have hd_ge : m ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
    simpa [abs_of_pos hm] using Complex.abs_im_le_norm ((y : ℂ) - x + m * Complex.I)
  have hs0 : 0 < 2 * Real.sqrt (a * b) * m :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos ha hb))) hm
  rw [kernelKTilde_apply, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
  rw [norm_div, norm_div, div_div, Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.sqrt (a * b) * m ^ 2 = (2 * Real.sqrt (a * b) * m) * m by ring]
  exact div_le_div₀ (sq_nonneg a) hnum (mul_pos hs0 hm)
    (mul_le_mul hs_ge hd_ge hm.le (norm_nonneg _))

private theorem continuousOn_sqrtSPlusTwoCut {a b : ℝ} (hb : 0 < b) :
    ContinuousOn (sqrtSPlusTwoCut a b) (Icc (-a) (-b) ∪ Icc b a) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (by fun_prop : Continuous fun y : ℝ ↦
        -Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))).continuousOn.congr fun y hy ↦ ?_
    rw [sqrtSPlusTwoCut_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith [hy.2]))]
  · refine (by fun_prop : Continuous fun y : ℝ ↦
        Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))).continuousOn.congr fun y hy ↦ ?_
    rw [sqrtSPlusTwoCut_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [hy.1] : 0 ≤ y) h)]

private theorem continuousOn_kernelKTilde_twoCut {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (β β2 x : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun y : ℝ ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y)
      (Icc (-a) (-b) ∪ Icc b a) := by
  rw [kernelKTilde_def]
  refine ContinuousOn.mul continuousOn_const (Complex.continuous_re.comp_continuousOn
    (ContinuousOn.div (ContinuousOn.div
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_sqrtSPlusTwoCut hb))
      ((continuousOn_sqrtSTwoCut_upperHalfPlane (by nlinarith)).comp
        (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + m * Complex.I).continuousOn
        fun _ _ ↦ by simp [hm])
      fun _ _ ↦ sqrtSTwoCut_ne_zero_of_im_pos a b (by simp [hm]))
      (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) - x + m * Complex.I).continuousOn
      fun _ _ h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith))

/-- Uniform `O(m⁻²)` convergence `φ_m → p` on `[-a, -b] ∪ [b, a]` as `m → ∞` for solutions of
the two-cut rescaled Fredholm equation `eq:equation_for_phi` with uniformly `L¹`-bounded `φ m`. -/
theorem twoCut_phi_tendstoUniformlyOn_p_atTop {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (β β2 : ℝ) {p : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hbound : ∃ C : ℝ, ∀ᶠ m in atTop, ∫ y in Icc (-a) (-b) ∪ Icc b a, ‖φ m y‖ ≤ C)
    (hsol : ∀ᶠ m in atTop,
      IntegrableOn (φ m) (Icc (-a) (-b) ∪ Icc b a) ∧
      ∀ x ∈ Icc (-a) (-b) ∪ Icc b a,
        φ m x = p x + ∫ y in Icc (-a) (-b) ∪ Icc b a,
          kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y) :
    TendstoUniformlyOn φ p atTop (Icc (-a) (-b) ∪ Icc b a) := by
  let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
  have hmS₂ : MeasurableSet S₂ := measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C, hC⟩ := hbound
  have ha : 0 < a := lt_trans hb hba
  let K₀ : ℝ := |β2 / (Real.pi * β)| * a ^ 2 / (2 * Real.sqrt (a * b))
  have hK₀ : 0 ≤ K₀ := by positivity
  let M : ℝ := K₀ * max C 0
  have hM : 0 ≤ M := mul_nonneg hK₀ (le_max_right C 0)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hC, hsol, eventually_gt_atTop (max 1 (Real.sqrt (M / ε)))]
    with m hCm ⟨hφint, heq⟩ hm x hx
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hm.le)
  have hmc : M / ε < m ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) ((le_max_right 1 _).trans_lt hm)
    rwa [← sq, ← sq, Real.sq_sqrt (div_nonneg hM hε.le)] at this
  have hMlt : M < ε * m ^ 2 := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hmc
  have hKeq : |β2 / (Real.pi * β)| * a ^ 2 / (2 * Real.sqrt (a * b) * m ^ 2) = K₀ / m ^ 2 := by
    dsimp [K₀]; ring
  have hint_prod : IntegrableOn
      (fun y ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y) S₂ := by
    refine (hφint.norm.const_mul (K₀ / m ^ 2)).mono'
      ((continuousOn_kernelKTilde_twoCut hb hba β β2 x hmpos).aestronglyMeasurable hmS₂ |>.mul
        hφint.aestronglyMeasurable) ((ae_restrict_mem hmS₂).mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_kernelKTilde_twoCut_le hb hba β β2 hmpos hx hy).trans_eq hKeq) (abs_nonneg _)
  have hint_le : |∫ y in S₂,
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y| ≤
      (K₀ / m ^ 2) * ∫ y in S₂, ‖φ m y‖ := by
    refine (abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_prod.norm
      (hφint.norm.const_mul (K₀ / m ^ 2)) hmS₂ fun y hy ↦ ?_)).trans_eq
      (integral_const_mul (K₀ / m ^ 2) _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_kernelKTilde_twoCut_le hb hba β β2 hmpos hx hy).trans_eq hKeq) (abs_nonneg _)
  rw [dist_comm, Real.dist_eq, heq x hx, add_sub_cancel_left]
  calc |∫ y in S₂, kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y|
      ≤ (K₀ / m ^ 2) * ∫ y in S₂, ‖φ m y‖ := hint_le
    _ ≤ (K₀ / m ^ 2) * max C 0 :=
        mul_le_mul_of_nonneg_left (hCm.trans (le_max_left C 0)) (by positivity)
    _ = M / m ^ 2 := by dsimp [M]; ring
    _ < ε := (div_lt_iff₀ (sq_pos_of_pos hmpos)).mpr hMlt

end LargeMassAsymptotics

/-! ## Section 3: Two-Cut Nascent-Delta Limit and `m → 0+` Asymptotics -/

section SmallMassAsymptotics

private theorem complex_sqrt_star {w : ℂ} (hw : w.im ≠ 0) :
    Complex.sqrt (starRingEnd ℂ w) = starRingEnd ℂ (Complex.sqrt w) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite, Complex.conj_im, Complex.conj_re,
    Complex.norm_conj]
  rcases lt_or_gt_of_ne hw with h | h
  · simp [not_le.mpr h, (by linarith : 0 ≤ -w.im)]
  · simp [h.le, not_le.mpr (by linarith : -w.im < 0)]

/-- Parity `K̃(-x, -y) = K̃(x, y)` of the two-cut rescaled Fredholm kernel for `0 < b < a`,
`m > 0`, and `y ≠ 0`. -/
theorem kernelKTilde_twoCut_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) (β β2 : ℝ)
    {m : ℝ} (hm : 0 < m) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m (-x) (-y) =
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y := by
  let z : ℂ := (y : ℂ) + m * Complex.I
  have hznz : ((-y : ℝ) : ℂ) + m * Complex.I = -(starRingEnd ℂ z) := by
    apply Complex.ext <;> simp [z]
  have hsq_star : ((((-y : ℝ) : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2) /
      ((((-y : ℝ) : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2) =
      starRingEnd ℂ ((z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2)) := by
    rw [hznz, neg_sq]
    simp only [map_div₀, map_sub, map_pow, Complex.conj_ofReal]
  have hwim : ((z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2)).im ≠ 0 := by
    have hzb : z ^ 2 - (b : ℂ) ^ 2 ≠ 0 := fun h ↦ by
      rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at h
      rcases h with h | h <;> have him := congrArg Complex.im h <;>
        simp only [z, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, Complex.neg_im] at him <;>
        linarith
    rw [Complex.div_im, ← sub_div, show ((z ^ 2 - (a : ℂ) ^ 2).im * (z ^ 2 - (b : ℂ) ^ 2).re -
        (z ^ 2 - (a : ℂ) ^ 2).re * (z ^ 2 - (b : ℂ) ^ 2).im) =
        (a ^ 2 - b ^ 2) * (2 * y * m) by simp [z, sq]; ring]
    exact div_ne_zero (mul_ne_zero (by nlinarith) (mul_ne_zero (mul_ne_zero two_ne_zero hy) hm.ne'))
      (Complex.normSq_pos.mpr hzb).ne'
  have hs_star : sqrtSTwoCut a b (((-y : ℝ) : ℂ) + m * Complex.I) =
      starRingEnd ℂ (sqrtSTwoCut a b z) := by
    rw [sqrtSTwoCut_apply, sqrtSTwoCut_apply, hsq_star, complex_sqrt_star hwim, hznz, neg_sq]
    simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal]
  have hd_star : (((-y : ℝ) : ℂ) - ((-x : ℝ) : ℂ) + m * Complex.I) =
      -(starRingEnd ℂ ((y : ℂ) - x + m * Complex.I)) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.neg_re,
        Complex.conj_re]; ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero,
        Complex.neg_im, Complex.conj_im]; ring
  rw [kernelKTilde_apply, kernelKTilde_apply]
  congr 1
  rw [show (sqrtSPlusTwoCut a b (-y) : ℂ) = -(sqrtSPlusTwoCut a b y : ℂ) by
      rw [sqrtSPlusTwoCut_neg]; push_cast; rfl,
    show (y : ℂ) + m * Complex.I = z from rfl, hs_star, hd_star,
    neg_div, div_neg, neg_div, neg_neg]
  conv_lhs =>
    rw [← Complex.conj_ofReal (sqrtSPlusTwoCut a b y), ← map_div₀, ← map_div₀, Complex.conj_re]

private theorem integral_twoCut_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-a) (-b) ∪ Icc b a)) :
    (∫ y in Icc (-a) (-b) ∪ Icc b a, f (-y)) = ∫ y in Icc (-a) (-b) ∪ Icc b a, f y := by
  have hdisj : Disjoint (Icc (-a) (-b)) (Icc b a) :=
    Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have hf_neg : ContinuousOn (fun y ↦ f (-y)) (Icc (-a) (-b) ∪ Icc b a) :=
    hf.comp continuous_neg.continuousOn fun y hy ↦ by
      rcases hy with hy | hy <;> [exact Or.inr ⟨by linarith [hy.2], by linarith [hy.1]⟩;
        exact Or.inl ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  have h1 : (∫ y in Icc (-a) (-b), f (-y)) = ∫ y in Icc b a, f y := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_neg, neg_neg, neg_neg, intervalIntegral.integral_of_le hba.le]
  have h2 : (∫ y in Icc b a, f (-y)) = ∫ y in Icc (-a) (-b), f y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hba.le,
      intervalIntegral.integral_comp_neg, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_union hdisj measurableSet_Icc (hf_neg.mono subset_union_left).integrableOn_Icc
      (hf_neg.mono subset_union_right).integrableOn_Icc,
    setIntegral_union hdisj measurableSet_Icc (hf.mono subset_union_left).integrableOn_Icc
      (hf.mono subset_union_right).integrableOn_Icc, h1, h2, add_comm]

private theorem norm_sqrtSPlusTwoCut_div_sqrtSTwoCut_le {a b y m : ℝ} (hb : 0 < b)
    (hy : y ∈ Icc (-a) (-b) ∪ Icc b a) (hm : m ≠ 0) :
    ‖(sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I)‖ ≤ 1 := by
  obtain ⟨hy1, hy2⟩ := sq_mem_Icc_of_mem_twoCut hb.le hy
  have hs0 : sqrtSTwoCut a b (y + m * Complex.I) ≠ 0 := by
    intro h0; have hsq := congrArg (· ^ 2) h0
    rw [sqrtSTwoCut_sq_of_im_ne_zero a b y hm, zero_pow two_ne_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hsq
    rcases hsq with h | h <;> rw [sq_eq_sq_iff_eq_or_eq_neg] at h <;>
      rcases h with h | h <;> have him := congrArg Complex.im h <;>
        simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero, Complex.neg_im,
          neg_zero] at him <;>
        exact hm him
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_one (norm_pos_iff.mpr hs0)]
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _) ?_
  have hna : (a ^ 2 - y ^ 2) ^ 2 ≤ ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ ^ 2 := by
    rw [(norm_sq_sub_ofReal_sq a y m).1]
    nlinarith [sq_nonneg m, mul_nonneg (by linarith : 0 ≤ a ^ 2 - y ^ 2) (sq_nonneg m)]
  have hnb : (y ^ 2 - b ^ 2) ^ 2 ≤ ‖((y : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2‖ ^ 2 := by
    rw [(norm_sq_sub_ofReal_sq b y m).1]
    nlinarith [sq_nonneg m, mul_nonneg (by positivity : 0 ≤ y ^ 2 + b ^ 2) (sq_nonneg m)]
  have hsp4 : |sqrtSPlusTwoCut a b y| ^ 4 = (a ^ 2 - y ^ 2) ^ 2 * (y ^ 2 - b ^ 2) ^ 2 := by
    rw [abs_sqrtSPlusTwoCut, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)), mul_pow]
  have hs4 : ‖sqrtSTwoCut a b (y + m * Complex.I)‖ ^ 4 =
      ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ ^ 2 *
        ‖((y : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2‖ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← norm_pow, sqrtSTwoCut_sq_of_im_ne_zero a b y hm,
      norm_mul, mul_pow]
  rw [hsp4, hs4]; exact mul_le_mul hna hnb (sq_nonneg _) (sq_nonneg _)

private theorem tendsto_sqrtSPlus_div_sqrtS_twoCut {a b y : ℝ} (hb : 0 < b)
    (hy : y ∈ Ioo (-a) (-b) ∪ Ioo b a) :
    Tendsto (fun m : ℝ ↦ (sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I))
      (𝓝[>] 0) (𝓝 Complex.I⁻¹) := by
  obtain ⟨h1, h2⟩ := sq_mem_Ioo_of_mem_twoCut hb.le hy
  let R : ℝ := Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2))
  have hpos : 0 < R := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  rcases hy with hy | hy
  · have hyneg : ¬(0 ≤ y) := not_le.mpr (by linarith [hy.2])
    have hsp : (sqrtSPlusTwoCut a b y : ℂ) = -(R : ℂ) := by
      rw [sqrtSPlusTwoCut_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hyneg)]; push_cast; rfl
    have hlim := (tendsto_const_nhds (x := -(R : ℂ))).div
      (tendsto_sqrtSTwoCut_nhdsGT_neg hb.le hy)
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hpos.ne'))
    rw [neg_mul Complex.I, neg_div_neg_eq, mul_comm Complex.I,
      div_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')] at hlim
    exact hlim.congr fun m ↦ by dsimp only [Pi.div_apply]; rw [hsp]
  · have hy0 : 0 ≤ y := by linarith [hy.1]
    have hsp : (sqrtSPlusTwoCut a b y : ℂ) = (R : ℂ) := by
      rw [sqrtSPlusTwoCut_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h)]
    have hlim := (tendsto_const_nhds (x := (R : ℂ))).div
      (tendsto_sqrtSTwoCut_nhdsGT_pos hb.le hy)
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'))
    rw [mul_comm Complex.I, div_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')] at hlim
    exact hlim.congr fun m ↦ by dsimp only [Pi.div_apply]; rw [hsp]

private theorem abs_kernelKTilde_twoCut_neg_cut_le {a b x m y : ℝ} (hb : 0 < b)
    (hx : x ∈ Ioo b a) (β β2 : ℝ) (hm : 0 < m) (hy : y ∈ Icc (-a) (-b)) :
    |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y| ≤
      |β2 / (Real.pi * β)| / (x + b) := by
  have hxb : 0 < x + b := by linarith [hx.1]
  rw [kernelKTilde_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
  rw [norm_div]
  have hd : x + b ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
    calc x + b ≤ |y - x| := by rw [abs_of_neg (by linarith [hy.2, hx.1])]; linarith [hy.2]
      _ = |((y : ℂ) - x + m * Complex.I).re| := by simp
      _ ≤ ‖(y : ℂ) - x + m * Complex.I‖ := Complex.abs_re_le_norm _
  exact (div_le_div₀ zero_le_one (norm_sqrtSPlusTwoCut_div_sqrtSTwoCut_le hb (Or.inl hy) hm.ne')
    hxb hd).trans_eq (one_div _)

private theorem tendsto_integral_Icc_neg_kernelKTilde_twoCut_nhdsGT {a b x : ℝ} (hb : 0 < b)
    (hba : b < a) (hx : x ∈ Ioo b a) (β β2 : ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-a) (-b) ∪ Icc b a)) :
    Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) (-b),
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 0) := by
  let B : ℝ := |β2 / (Real.pi * β)| / (x + b)
  have hφ_neg : ContinuousOn φ (Icc (-a) (-b)) := hφ.mono subset_union_left
  have h0 : Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) (-b),
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 (∫ _ in Icc (-a) (-b), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ B * ‖φ y‖)
      (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦
        (((continuousOn_kernelKTilde_twoCut hb hba β β2 x hm).mono subset_union_left).mul
          hφ_neg).aestronglyMeasurable measurableSet_Icc)
      ?_ (hφ_neg.integrableOn_Icc.norm.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (φ y)]
      exact mul_le_mul_of_nonneg_right (abs_kernelKTilde_twoCut_neg_cut_le hb hx β β2 hm hy)
        (norm_nonneg _)
    · filter_upwards [ae_mem_Ioo_of_Icc (-a) (-b)] with y hy
      have hnz : ((y : ℂ) - x) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by
        simpa using show (y : ℂ) - x ≠ 0 from by
          exact_mod_cast sub_ne_zero.mpr (by linarith [hy.2, hx.1])
      have ht := (tendsto_sqrtSPlus_div_sqrtS_twoCut hb (Or.inl hy)).div
        (((tendsto_const_nhds (x := (y : ℂ))).sub (tendsto_const_nhds (x := (x : ℂ)))).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
              (tendsto_const_nhds (x := Complex.I)))) hnz
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at ht
      have hre : (Complex.I⁻¹ / ((y : ℂ) - x)).re = 0 := by
        rw [Complex.inv_I, div_eq_mul_inv, Complex.inv_def, mul_left_comm, Complex.mul_re]; simp
      have hlim := ((Complex.continuous_re.continuousAt.tendsto.comp ht).const_mul
        (β2 / (Real.pi * β))).mul_const (φ y)
      rw [hre, mul_zero, zero_mul] at hlim
      exact hlim.congr fun m ↦ by simp [kernelKTilde_apply]
  simpa only [integral_zero] using h0

private theorem tendsto_integral_Icc_pos_poissonKernel_nhdsGT {a b x : ℝ} (hba : b < a)
    (hx : x ∈ Ioo b a) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-a) (-b) ∪ Icc b a)) :
    Tendsto (fun m : ℝ ↦ ∫ y in Icc b a, (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  let c : ℝ := (b + a) / 2
  let R : ℝ := (a - b) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hxc : x - c ∈ Ioo (-R) R :=
    ⟨by dsimp [c, R]; linarith [hx.1], by dsimp [c, R]; linarith [hx.2]⟩
  have hψ : ContinuousOn (fun u : ℝ ↦ φ (u + c)) (Icc (-R) R) :=
    (hφ.mono subset_union_right).comp (by fun_prop : Continuous fun u : ℝ ↦ u + c).continuousOn
      fun u hu ↦
        ⟨by dsimp [c, R] at hu ⊢; linarith [hu.1], by dsimp [c, R] at hu ⊢; linarith [hu.2]⟩
  have hlim := tendsto_integral_poissonKernel_nhdsGT hR hxc hψ
  rw [sub_add_cancel] at hlim
  refine hlim.congr fun m ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_of_le hba.le,
    intervalIntegral.integral_congr fun u _ ↦ by rw [show u - (x - c) = (u + c) - x by ring],
    intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) * φ y) c,
    show -R + c = b by dsimp [c, R]; ring, show R + c = a by dsimp [c, R]; ring]

private theorem sqrtSTwoCut_im_pos_of_sq_gt {a b y m : ℝ} (hb : 0 < b) (hba : b < a)
    (hy0 : 0 < y) (hm : 0 < m) (hsq : b ^ 2 + m ^ 2 < y ^ 2) :
    0 < (sqrtSTwoCut a b (y + m * Complex.I)).im := by
  let z : ℂ := (y : ℂ) + m * Complex.I
  let w : ℂ := (z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2)
  have hzb : z ^ 2 - (b : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with h | h <;> have him := congrArg Complex.im h <;>
      simp only [z, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero, Complex.neg_im,
        neg_zero] at him <;> linarith
  have hwim : 0 < w.im := by
    rw [Complex.div_im, ← sub_div, show ((z ^ 2 - (a : ℂ) ^ 2).im * (z ^ 2 - (b : ℂ) ^ 2).re -
        (z ^ 2 - (a : ℂ) ^ 2).re * (z ^ 2 - (b : ℂ) ^ 2).im) =
        (a ^ 2 - b ^ 2) * (2 * y * m) by simp [z, sq]; ring]
    exact div_pos (mul_pos (by nlinarith) (mul_pos (mul_pos two_pos hy0) hm))
      (Complex.normSq_pos.mpr hzb)
  have hwre : |w.re| < ‖w‖ := lt_of_pow_lt_pow_left₀ (2 : ℕ) (norm_nonneg _) (by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, ← sq, ← sq]
    nlinarith [sq_pos_of_ne_zero hwim.ne'])
  have hq : Complex.sqrt w = ↑(Real.sqrt ((‖w‖ + w.re) / 2)) +
      ↑(Real.sqrt ((‖w‖ - w.re) / 2)) * Complex.I := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hwim.le h)]; ring
  rw [sqrtSTwoCut_apply]; change 0 < ((z ^ 2 - (b : ℂ) ^ 2) * Complex.sqrt w).im
  rw [Complex.mul_im, hq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, zero_add]
  have hzre : (z ^ 2 - (b : ℂ) ^ 2).re = y ^ 2 - m ^ 2 - b ^ 2 := by simp [z, sq]
  have hzim : (z ^ 2 - (b : ℂ) ^ 2).im = 2 * y * m := by simp [z, sq]; ring
  exact add_pos
    (mul_pos (by rw [hzre]; linarith) (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hwre).2])))
    (mul_pos (by rw [hzim]; positivity) (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hwre).1])))

private theorem kernelKTilde_twoCut_remainder_bound {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo b a) :
    ∃ B m₀ : ℝ, 0 ≤ B ∧ 0 < m₀ ∧ ∀ {m y : ℝ}, 0 < m → m ≤ m₀ → y ∈ Icc b a →
      ‖((sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I)‖ ≤ B := by
  have ha : 0 < a := lt_trans hb hba
  let δ : ℝ := min (x - b) (a - x) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2])) two_pos
  let r₁ : ℝ := x - δ
  let r₂ : ℝ := x + δ
  have hbr1 : b < r₁ := by dsimp [r₁, δ]; linarith [hx.1, min_le_left (x - b) (a - x)]
  have hr2a : r₂ < a := by dsimp [r₂, δ]; linarith [hx.2, min_le_right (x - b) (a - x)]
  let c₁ : ℝ := r₁ ^ 2 - b ^ 2
  let c₂ : ℝ := a ^ 2 - r₂ ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; nlinarith [hb, hbr1]
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]; nlinarith [hb, hbr1, show r₁ < r₂ by dsimp [r₁, r₂]; linarith, hr2a]
  let m₀ : ℝ := min 1 (Real.sqrt (c₁ / 2))
  have hm₀ : 0 < m₀ := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hc₁ two_pos))
  let B₁ : ℝ := ((2 * a + 1) * ((a + 1) ^ 2 + 3 * a ^ 2)) / (c₂ * c₁)
  refine ⟨max B₁ (2 / δ), m₀, le_trans (div_nonneg zero_le_two hδ.le) (le_max_right _ _),
    hm₀, fun {m y} hm hmm₀ hy ↦ ?_⟩
  let s : ℂ := sqrtSTwoCut a b (y + m * Complex.I)
  let p : ℝ := sqrtSPlusTwoCut a b y
  have hs0 : s ≠ 0 := sqrtSTwoCut_ne_zero_of_im_pos a b (by simp [hm])
  by_cases hy_close : y ∈ Icc r₁ r₂
  · have hy_pos : 0 ≤ y := by linarith [hb, hbr1, hy_close.1]
    have hp_eq : p = Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) := by
      dsimp [p]; rw [sqrtSPlusTwoCut_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hy_pos h)]
    have hc1y : c₁ ≤ y ^ 2 - b ^ 2 := by dsimp [c₁]; nlinarith [hb, hbr1, hy_close.1]
    have hc2y : c₂ ≤ a ^ 2 - y ^ 2 := by
      dsimp [c₂]; nlinarith [hb, hbr1, hy_close.1, hy_close.2, hr2a]
    have hp_ge : Real.sqrt (c₂ * c₁) ≤ p := by
      rw [hp_eq]; exact Real.sqrt_le_sqrt (mul_le_mul hc2y hc1y hc₁.le (by linarith))
    have hs_ge : Real.sqrt (c₂ * c₁) ≤ ‖s‖ := by
      refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _) ?_
      have hna : c₂ ^ 2 ≤ ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ ^ 2 := by
        rw [(norm_sq_sub_ofReal_sq a y m).1]
        nlinarith [sq_nonneg m, mul_nonneg (by linarith : 0 ≤ a ^ 2 - y ^ 2) (sq_nonneg m),
          mul_le_mul_of_nonneg_left hc2y hc₂.le, sq_nonneg (a ^ 2 - y ^ 2 - c₂)]
      have hnb : c₁ ^ 2 ≤ ‖((y : ℂ) + m * Complex.I) ^ 2 - (b : ℂ) ^ 2‖ ^ 2 := by
        rw [(norm_sq_sub_ofReal_sq b y m).1]
        nlinarith [sq_nonneg m, mul_nonneg (by positivity : 0 ≤ y ^ 2 + b ^ 2) (sq_nonneg m),
          mul_le_mul_of_nonneg_left hc1y hc₁.le, sq_nonneg (y ^ 2 - b ^ 2 - c₁)]
      have hs4 : ‖s‖ ^ 4 = (‖s ^ 2‖) ^ 2 := by rw [norm_pow]; ring
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt (mul_nonneg hc₂.le hc₁.le),
        mul_pow, show (‖s‖ ^ 2) ^ 2 = ‖s‖ ^ 4 by ring, hs4,
        sqrtSTwoCut_sq_of_im_ne_zero a b y hm.ne', norm_mul, mul_pow]
      exact mul_le_mul hna hnb (sq_nonneg _) (sq_nonneg _)
    have hsim : 0 < s.im := by
      have hm2 : m ^ 2 ≤ c₁ / 2 := by
        have := pow_le_pow_left₀ hm.le (hmm₀.trans (min_le_right 1 _)) 2
        rwa [Real.sq_sqrt (div_pos hc₁ two_pos).le] at this
      exact sqrtSTwoCut_im_pos_of_sq_gt hb hba (by linarith [hb, hbr1, hy_close.1]) hm
        (by linarith)
    have hsip : Real.sqrt (c₂ * c₁) ≤ ‖s + Complex.I * (p : ℂ)‖ := calc
      Real.sqrt (c₂ * c₁) ≤ s.im + p := by linarith
      _ = |(s + Complex.I * (p : ℂ)).im| := by
          rw [show (s + Complex.I * (p : ℂ)).im = s.im + p by simp,
            abs_of_pos (by linarith [Real.sqrt_pos.mpr (mul_pos hc₂ hc₁)])]
      _ ≤ ‖s + Complex.I * (p : ℂ)‖ := Complex.abs_im_le_norm _
    have hsip0 : s + Complex.I * (p : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; rw [norm_zero] at this
      linarith [Real.sqrt_pos.mpr (mul_pos hc₂ hc₁)]
    have hsq : s ^ 2 - (Complex.I * (p : ℂ)) ^ 2 = (m : ℂ) * (2 * (y : ℂ) * Complex.I - m) *
        (((y : ℂ) + m * Complex.I) ^ 2 + (y : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
      have hdiff : 0 ≤ (a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2) := mul_nonneg (by linarith) (by linarith)
      dsimp [s]; rw [hp_eq, sqrtSTwoCut_sq_of_im_ne_zero a b y hm.ne', mul_pow,
        ← Complex.ofReal_pow (Real.sqrt _), Real.sq_sqrt hdiff]
      apply Complex.ext <;> simp [sq] <;> ring
    have hfact : (p : ℂ) / s - Complex.I⁻¹ =
        Complex.I * m * (2 * (y : ℂ) * Complex.I - m) *
          (((y : ℂ) + m * Complex.I) ^ 2 + (y : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2) /
          (s * (s + Complex.I * p)) := by
      have hid : (p : ℂ) / s - Complex.I⁻¹ = Complex.I * (s - Complex.I * p) / s := by
        field_simp [hs0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hmul : Complex.I * (s - Complex.I * p) * (s + Complex.I * p) =
          Complex.I * (s ^ 2 - (Complex.I * p) ^ 2) := by ring
      rw [hid, ← mul_div_mul_right _ _ hsip0, hmul, hsq]; ring
    have hm1 : m ≤ 1 := hmm₀.trans (min_le_left 1 _)
    have hnum1 : ‖2 * (y : ℂ) * Complex.I - m‖ ≤ 2 * a + 1 := (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hy_pos, Real.norm_of_nonneg hm.le]; linarith [hy.2])
    have hz_le : ‖(y : ℂ) + m * Complex.I‖ ≤ a + 1 := (norm_add_le _ _).trans (by
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hy_pos, Real.norm_of_nonneg hm.le]; linarith [hy.2])
    have hnum2 : ‖((y : ℂ) + m * Complex.I) ^ 2 + (y : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2‖ ≤
        (a + 1) ^ 2 + 3 * a ^ 2 := by
      have h1 : ‖((y : ℂ) + m * Complex.I) ^ 2 + (y : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2‖ ≤
          ‖((y : ℂ) + m * Complex.I) ^ 2‖ + ‖(y : ℂ) ^ 2‖ + ‖(a : ℂ) ^ 2‖ + ‖(b : ℂ) ^ 2‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      rw [norm_pow, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hy_pos, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le] at h1
      linarith [pow_le_pow_left₀ (norm_nonneg _) hz_le 2, pow_le_pow_left₀ hy_pos hy.2 2,
        pow_le_pow_left₀ hb.le hba.le 2]
    have hd_ge : m ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
      simpa [abs_of_pos hm] using Complex.abs_im_le_norm ((y : ℂ) - x + m * Complex.I)
    calc ‖((p : ℂ) / s - Complex.I⁻¹) / (y - x + m * Complex.I)‖
        = (m / ‖(y : ℂ) - x + m * Complex.I‖) *
            ((‖2 * (y : ℂ) * Complex.I - m‖ *
              ‖((y : ℂ) + m * Complex.I) ^ 2 + (y : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2‖) /
            (‖s‖ * ‖s + Complex.I * p‖)) := by
          rw [hfact, norm_div, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hm.le, norm_mul]; ring
      _ ≤ 1 * (((2 * a + 1) * ((a + 1) ^ 2 + 3 * a ^ 2)) /
            (Real.sqrt (c₂ * c₁) * Real.sqrt (c₂ * c₁))) :=
          mul_le_mul ((div_le_one (lt_of_lt_of_le hm hd_ge)).mpr hd_ge)
            (div_le_div₀ (mul_nonneg (by linarith) (by positivity))
              (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by linarith))
              (mul_pos (Real.sqrt_pos.mpr (mul_pos hc₂ hc₁)) (Real.sqrt_pos.mpr (mul_pos hc₂ hc₁)))
              (mul_le_mul hs_ge hsip (Real.sqrt_nonneg _) (norm_nonneg _)))
            (by positivity) zero_le_one
      _ = B₁ := by rw [one_mul, Real.mul_self_sqrt (mul_nonneg hc₂.le hc₁.le)]
      _ ≤ max B₁ (2 / δ) := le_max_left _ _
  · have hy_far : δ ≤ |y - x| := by
      by_contra hlt; rw [not_le, abs_lt] at hlt; exact hy_close ⟨by linarith, by linarith⟩
    have hfar : δ ≤ ‖(y : ℂ) - x + m * Complex.I‖ :=
      hy_far.trans (by simpa using Complex.abs_re_le_norm ((y : ℂ) - x + m * Complex.I))
    rw [norm_div]
    refine (div_le_div₀ zero_le_two ((norm_sub_le _ _).trans ?_) hδ hfar).trans (le_max_right _ _)
    rw [norm_inv, Complex.norm_I, inv_one]
    linarith [norm_sqrtSPlusTwoCut_div_sqrtSTwoCut_le hb (Or.inr hy) hm.ne']

private theorem kernelKTilde_twoCut_split_re (a b β β2 m x y : ℝ) :
    kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y =
      (β2 / (Real.pi * β)) * (-(m / ((y - x) ^ 2 + m ^ 2)) +
        (((sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I)).re) := by
  have hre : (Complex.I⁻¹ / ((y : ℂ) - x + m * Complex.I)).re = -(m / ((y - x) ^ 2 + m ^ 2)) := by
    let z : ℂ := ((y - x : ℝ) : ℂ) + m * Complex.I
    rw [show (y : ℂ) - x + m * Complex.I = z by dsimp [z]; push_cast; rfl, Complex.inv_I,
      div_eq_mul_inv, Complex.inv_def, mul_left_comm, Complex.mul_re]
    simp [z, Complex.normSq_apply]; ring
  have hsplit : (sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) /
      (y - x + m * Complex.I) = Complex.I⁻¹ / (y - x + m * Complex.I) +
        ((sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I) := by rw [← add_div, add_sub_cancel]
  rw [kernelKTilde_apply, hsplit, Complex.add_re, hre]

private theorem continuousOn_kernelKTilde_twoCut_rem {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (x : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun y : ℝ ↦
      (((sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) - Complex.I⁻¹) /
        (y - x + m * Complex.I)).re) (Icc b a) :=
  Complex.continuous_re.comp_continuousOn (ContinuousOn.div (ContinuousOn.sub (ContinuousOn.div
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_sqrtSPlusTwoCut hb).mono
      subset_union_right))
    ((continuousOn_sqrtSTwoCut_upperHalfPlane (by nlinarith)).comp
      (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + m * Complex.I).continuousOn
      fun _ _ ↦ by simp [hm])
    fun _ _ ↦ sqrtSTwoCut_ne_zero_of_im_pos a b (by simp [hm])) continuousOn_const)
    (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) - x + m * Complex.I).continuousOn
    fun _ _ h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith)

private theorem tendsto_integral_kernelKTilde_twoCut_nhdsGT_pos {a b x : ℝ} (hb : 0 < b)
    (hba : b < a) (hx : x ∈ Ioo b a) (β β2 : ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-a) (-b) ∪ Icc b a)) :
    Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) (-b) ∪ Icc b a,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ x)) := by
  obtain ⟨B, m₀, _, hm₀, hrem⟩ := kernelKTilde_twoCut_remainder_bound hb hba hx
  have hφ_pos : ContinuousOn φ (Icc b a) := hφ.mono subset_union_right
  let rem : ℝ → ℝ → ℝ := fun m y ↦
    (((sqrtSPlusTwoCut a b y : ℂ) / sqrtSTwoCut a b (y + m * Complex.I) - Complex.I⁻¹) /
      (y - x + m * Complex.I)).re * φ y
  have hrem_tend : Tendsto (fun m : ℝ ↦ ∫ y in Icc b a, rem m y) (𝓝[>] 0) (𝓝 0) := by
    have hrem0 : Tendsto (fun m : ℝ ↦ ∫ y in Icc b a, rem m y) (𝓝[>] 0)
        (𝓝 (∫ _ in Icc b a, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ B * ‖φ y‖)
        (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦
          ((continuousOn_kernelKTilde_twoCut_rem hb hba x hm).mul hφ_pos).aestronglyMeasurable
            measurableSet_Icc)
        ?_ (hφ_pos.integrableOn_Icc.norm.const_mul B) ?_
      · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hm₀] with m (hm : 0 < m) hmm₀
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (φ y)]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm _).trans (hrem hm hmm₀.2.le hy)) (norm_nonneg _)
      · have hne : ∀ᵐ y ∂(volume.restrict (Icc b a)), y ≠ x :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [(ae_mem_Ioo_of_Icc b a).and hne] with y ⟨hy_ioo, hyx⟩
        have hnz : ((y : ℂ) - x) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by
          simpa using show (y : ℂ) - x ≠ 0 from by exact_mod_cast sub_ne_zero.mpr hyx
        have ht := ((tendsto_sqrtSPlus_div_sqrtS_twoCut hb (Or.inr hy_ioo)).sub
          (tendsto_const_nhds (x := Complex.I⁻¹))).div
          (((tendsto_const_nhds (x := (y : ℂ))).sub (tendsto_const_nhds (x := (x : ℂ)))).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
                (tendsto_const_nhds (x := Complex.I)))) hnz
        rw [sub_self, zero_div] at ht
        simpa [rem] using ((Complex.continuous_re.continuousAt.tendsto.comp ht).mul_const (φ y))
    simpa only [integral_zero] using hrem0
  have hpos_tend : Tendsto (fun m : ℝ ↦
      ∫ y in Icc b a, kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ x)) := by
    have hcomb := ((tendsto_integral_Icc_pos_poissonKernel_nhdsGT hba hx hφ).const_mul
      (-(β2 / β))).add (hrem_tend.const_mul (β2 / (Real.pi * β)))
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦ ?_)
    have hP_cont : ContinuousOn (fun y : ℝ ↦ (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) * φ y)
        (Icc b a) :=
      (Continuous.div continuous_const (continuous_const.mul ((continuous_sub_right x).pow 2 |>.add
        continuous_const)) fun y ↦
          mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_pos hm)).ne').continuousOn.mul hφ_pos
    have hrem_int : IntegrableOn (rem m) (Icc b a) :=
      ((continuousOn_kernelKTilde_twoCut_rem hb hba x hm).mul hφ_pos).integrableOn_Icc
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hP_cont.integrableOn_Icc.const_mul _) (hrem_int.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    dsimp [rem]; rw [kernelKTilde_twoCut_split_re]; field_simp [Real.pi_ne_zero]
  have htot := (tendsto_integral_Icc_neg_kernelKTilde_twoCut_nhdsGT hb hba hx β β2 hφ).add hpos_tend
  rw [zero_add] at htot
  refine htot.congr' (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦ ?_)
  have hKc := continuousOn_kernelKTilde_twoCut hb hba β β2 x hm
  have hdisj : Disjoint (Icc (-a) (-b)) (Icc b a) :=
    Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  exact (setIntegral_union hdisj measurableSet_Icc
    ((hKc.mono subset_union_left).mul (hφ.mono subset_union_left)).integrableOn_Icc
    ((hKc.mono subset_union_right).mul hφ_pos).integrableOn_Icc).symm

/-- Small-mass limit `m → 0+`: `∫_{Σ₂} K̃(x, y) φ(y) dy → -(β₂ / β) φ(x)` for
`x ∈ (-a, -b) ∪ (b, a)`. -/
theorem tendsto_integral_kernelKTilde_twoCut_nhdsGT {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo (-a) (-b) ∪ Ioo b a) (β β2 : ℝ)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-a) (-b) ∪ Icc b a)) :
    Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) (-b) ∪ Icc b a,
        kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ x)) := by
  rcases hx with hx | hx
  · have hnx : -x ∈ Ioo b a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hψ : ContinuousOn (fun y : ℝ ↦ φ (-y)) (Icc (-a) (-b) ∪ Icc b a) :=
      hφ.comp continuous_neg.continuousOn fun y hy ↦ by
        rcases hy with hy | hy <;> [exact Or.inr ⟨by linarith [hy.2], by linarith [hy.1]⟩;
          exact Or.inl ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    have hlim := tendsto_integral_kernelKTilde_twoCut_nhdsGT_pos hb hba hnx β β2 hψ
    rw [neg_neg] at hlim
    refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦ ?_)
    have hprod : ContinuousOn
        (fun y ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ y)
        (Icc (-a) (-b) ∪ Icc b a) :=
      (continuousOn_kernelKTilde_twoCut hb hba β β2 x hm).mul hφ
    dsimp only
    rw [← integral_twoCut_neg hb hba hprod]
    refine setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) fun y hy ↦ ?_
    have hy0 : y ≠ 0 := by rcases hy with hy | hy <;> linarith [hy.1, hy.2]
    rw [← kernelKTilde_twoCut_neg hb hba β β2 hm (-x) hy0, neg_neg]
  · exact tendsto_integral_kernelKTilde_twoCut_nhdsGT_pos hb hba hx β β2 hφ

private theorem integral_abs_kernelKTilde_twoCut_bdd_nhdsGT {a b x : ℝ} (hb : 0 < b)
    (hba : b < a) (hx : x ∈ Ioo (-a) (-b) ∪ Ioo b a) (β β2 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝[>] 0,
      ∫ y in Icc (-a) (-b) ∪ Icc b a,
        |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y| ≤ C := by
  have hpos_case : ∀ {u : ℝ}, u ∈ Ioo b a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝[>] 0,
      ∫ y in Icc (-a) (-b) ∪ Icc b a,
        |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m u y| ≤ C := fun {u} hu ↦ by
    obtain ⟨B, m₀, hB, hm₀, hrem⟩ := kernelKTilde_twoCut_remainder_bound hb hba hu
    have hub : 0 < u + b := by linarith [hu.1]
    refine ⟨|β2 / (Real.pi * β)| * ((a - b) / (u + b) + (Real.pi + (a - b) * B)),
      by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hm₀] with m (hm : 0 < m) hmm₀
    have hKc := continuousOn_kernelKTilde_twoCut hb hba β β2 u hm
    have hdisj : Disjoint (Icc (-a) (-b)) (Icc b a) :=
      Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    have hneg_le : ∫ y in Icc (-a) (-b),
        |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m u y| ≤
        |β2 / (Real.pi * β)| * ((a - b) / (u + b)) := by
      have hvol : ∫ _ in Icc (-a) (-b), |β2 / (Real.pi * β)| / (u + b) =
          |β2 / (Real.pi * β)| * ((a - b) / (u + b)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
      rw [← hvol]
      exact setIntegral_mono_on (hKc.mono subset_union_left).abs.integrableOn_Icc
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
        fun y hy ↦ abs_kernelKTilde_twoCut_neg_cut_le hb hu β β2 hm hy
    have hP_cont : Continuous fun y : ℝ ↦ m / ((y - u) ^ 2 + m ^ 2) :=
      continuous_const.div ((continuous_sub_right u).pow 2 |>.add continuous_const)
        fun _ ↦ by positivity
    have hP_le : ∫ y in Icc b a, m / ((y - u) ^ 2 + m ^ 2) ≤ Real.pi := by
      have heq : ∫ y in Icc b a, m / ((y - u) ^ 2 + m ^ 2) =
          Real.pi * ∫ y in Icc b a, m / (Real.pi * ((y - u) ^ 2 + m ^ 2)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by field_simp [Real.pi_ne_zero]
      rw [heq, integral_Icc_poissonKernel hba.le hm, mul_div_cancel₀ _ Real.pi_ne_zero]
      linarith [Real.arctan_lt_pi_div_two ((a - u) / m),
        Real.neg_pi_div_two_lt_arctan ((b - u) / m)]
    have hpos_le : ∫ y in Icc b a,
        |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m u y| ≤
        |β2 / (Real.pi * β)| * (Real.pi + (a - b) * B) := by
      calc ∫ y in Icc b a, |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m u y|
          ≤ ∫ y in Icc b a, |β2 / (Real.pi * β)| * (m / ((y - u) ^ 2 + m ^ 2) + B) := by
            refine setIntegral_mono_on (hKc.mono subset_union_right).abs.integrableOn_Icc
              ((hP_cont.add continuous_const).const_mul _).continuousOn.integrableOn_Icc
              measurableSet_Icc fun y hy ↦ ?_
            rw [kernelKTilde_twoCut_split_re, abs_mul]
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
              ((Complex.abs_re_le_norm _).trans (hrem hm hmm₀.2.le hy)))) (abs_nonneg _)
            rw [abs_neg, abs_of_nonneg (by positivity)]
        _ = |β2 / (Real.pi * β)| * ((∫ y in Icc b a, m / ((y - u) ^ 2 + m ^ 2)) + (a - b) * B) := by
            rw [integral_const_mul, integral_add hP_cont.continuousOn.integrableOn_Icc
              (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)), setIntegral_const,
              smul_eq_mul, Real.volume_real_Icc_of_le hba.le]
        _ ≤ |β2 / (Real.pi * β)| * (Real.pi + (a - b) * B) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [setIntegral_union hdisj measurableSet_Icc
      (hKc.mono subset_union_left).abs.integrableOn_Icc
      (hKc.mono subset_union_right).abs.integrableOn_Icc]
    linarith
  rcases hx with hx | hx
  · obtain ⟨C, hC, hbdd⟩ := hpos_case (⟨by linarith [hx.2], by linarith [hx.1]⟩ : -x ∈ Ioo b a)
    refine ⟨C, hC, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbdd] with m (hm : 0 < m) hmC
    have hKabs : ContinuousOn
        (fun y ↦ |kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y|)
        (Icc (-a) (-b) ∪ Icc b a) :=
      (continuousOn_kernelKTilde_twoCut hb hba β β2 x hm).abs
    rw [← integral_twoCut_neg hb hba hKabs]
    refine hmC.trans_eq' (setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc)
      fun y hy ↦ ?_)
    have hy0 : y ≠ 0 := by rcases hy with hy | hy <;> linarith [hy.1, hy.2]
    rw [← kernelKTilde_twoCut_neg hb hba β β2 hm (-x) hy0, neg_neg]
  · exact hpos_case hx

/-- Small-mass limit `m → 0+` of solutions to the two-cut `eq:equation_for_phi`: if `φ_m → φ₀`
uniformly on `[-a, -b] ∪ [b, a]` and `φ₀` is continuous on `[-a, -b] ∪ [b, a]`, then
`(1 + β₂ / β) * φ₀ x = p x` on `(-a, -b) ∪ (b, a)`. -/
theorem twoCut_phi_eq_of_tendstoUniformlyOn_nhdsGT {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (β β2 : ℝ) {p φ₀ : ℝ → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Icc (-a) (-b) ∪ Icc b a))
    {φ : ℝ → ℝ → ℝ}
    (hunif : TendstoUniformlyOn φ φ₀ (𝓝[>] 0) (Icc (-a) (-b) ∪ Icc b a))
    (hsol : ∀ᶠ m in 𝓝[>] 0,
      IntegrableOn (φ m) (Icc (-a) (-b) ∪ Icc b a) ∧
      ∀ x ∈ Ioo (-a) (-b) ∪ Ioo b a,
        φ m x = p x + ∫ y in Icc (-a) (-b) ∪ Icc b a,
          kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y) :
    ∀ x ∈ Ioo (-a) (-b) ∪ Ioo b a, (1 + β2 / β) * φ₀ x = p x := by
  intro x hx
  let S₂ : Set ℝ := Icc (-a) (-b) ∪ Icc b a
  have hmS₂ : MeasurableSet S₂ := measurableSet_Icc.union measurableSet_Icc
  have hcS₂ : IsCompact S₂ := isCompact_Icc.union isCompact_Icc
  have hx_mem : x ∈ S₂ := by
    rcases hx with hx | hx <;> [exact Or.inl ⟨hx.1.le, hx.2.le⟩; exact Or.inr ⟨hx.1.le, hx.2.le⟩]
  have hφm_x := hunif.tendsto_at hx_mem
  obtain ⟨C, _, hCbdd⟩ := integral_abs_kernelKTilde_twoCut_bdd_nhdsGT hb hba hx β β2
  have hint_mul : ∀ {m : ℝ} {g : ℝ → ℝ}, 0 < m → IntegrableOn g S₂ →
      IntegrableOn (fun y ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * g y)
        S₂ := fun {m g} hm hg ↦ by
    have hKc := continuousOn_kernelKTilde_twoCut hb hba β β2 x hm
    obtain ⟨M, hM⟩ := hcS₂.exists_bound_of_continuousOn hKc
    exact (hg.norm.const_mul (max M 0)).mono'
      ((hKc.aestronglyMeasurable hmS₂).mul hg.aestronglyMeasurable)
      ((ae_restrict_mem hmS₂).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (abs_nonneg _))
  have hdiff_tend : Tendsto (fun m ↦ ∫ y in S₂,
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * (φ m y - φ₀ y))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin, hCbdd, hsol,
      (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (C + 1)) (by positivity)]
      with m (hm : 0 < m) hCm ⟨hφint, _⟩ hclose
    let K : ℝ → ℝ := fun y ↦ kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y
    have hKc := continuousOn_kernelKTilde_twoCut hb hba β β2 x hm
    have hprod_int := hint_mul hm (hφint.sub (hφ₀.integrableOn_compact hcS₂))
    rw [dist_zero_right, Real.norm_eq_abs]
    calc |∫ y in S₂, K y * (φ m y - φ₀ y)|
        ≤ ∫ y in S₂, |K y| * (ε / (C + 1)) :=
          abs_integral_le_integral_abs.trans (setIntegral_mono_on hprod_int.norm
            ((hKc.abs.integrableOn_compact hcS₂).mul_const _) hmS₂ fun y hy ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left
                (by rw [← Real.dist_eq, dist_comm]; exact (hclose y hy).le) (abs_nonneg _))
      _ = (∫ y in S₂, |K y|) * (ε / (C + 1)) := integral_mul_const _ _
      _ < ε := (mul_le_mul_of_nonneg_right hCm (by positivity)).trans_lt
          (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith)
  have hKφm : Tendsto (fun m ↦ ∫ y in S₂,
      kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y * φ m y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ₀ x)) := by
    have hsum := hdiff_tend.add (tendsto_integral_kernelKTilde_twoCut_nhdsGT hb hba hx β β2 hφ₀)
    rw [zero_add] at hsum
    refine hsum.congr'
      (Eventually.mono (Eventually.and self_mem_nhdsWithin hsol) fun m ⟨(hm : 0 < m), hφint,
        _⟩ ↦ ?_)
    have hφ₀int : IntegrableOn φ₀ S₂ := hφ₀.integrableOn_compact hcS₂
    exact (integral_add (hint_mul hm (hφint.sub hφ₀int)) (hint_mul hm hφ₀int)).symm.trans
      (setIntegral_congr_fun hmS₂ fun y _ ↦ by dsimp only [Pi.sub_apply]; ring)
  linarith [tendsto_nhds_unique hφm_x (((tendsto_const_nhds (x := p x)).add hKφm).congr'
    (hsol.mono fun m hm ↦ (hm.2 x hx).symm))]

end SmallMassAsymptotics

/-! ## Section 4: Counterexample for Literal `subeq:two_cut_problem_rho` on `(-a, -b)` -/

section TwoCutSignCounterexample

private theorem abs_setIntegral_twoCut_mul_le {f g : ℝ → ℝ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf)
    (hf_int : IntegrableOn (fun y ↦ |f y * g y|) (Icc (-2 : ℝ) (-1) ∪ Icc 1 2))
    (hf : ∀ y ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2, |f y| ≤ Mf)
    (hg : ∀ y ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2, |g y| ≤ Mg) :
    |∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, f y * g y| ≤ 2 * Mf * Mg := by
  let S₂ : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hvolS₂ : volume.real S₂ = 2 := by
    rw [measureReal_union (Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1])
      measurableSet_Icc isCompact_Icc.measure_lt_top.ne isCompact_Icc.measure_lt_top.ne,
      Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  rw [← show ∫ _ in S₂, Mf * Mg = 2 * Mf * Mg by rw [setIntegral_const, smul_eq_mul, hvolS₂]; ring]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hf_int
    (integrableOn_const (hs := (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne))
    (measurableSet_Icc.union measurableSet_Icc) fun y hy ↦ ?_)
  rw [abs_mul]; exact mul_le_mul (hf y hy) (hg y hy) (abs_nonneg _) hMf

private def twoCutExR (x : ℝ) : ℝ := Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2))

private theorem twoCutExR_apply (x : ℝ) : twoCutExR x = Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2)) := rfl

private def twoCutExSigma0 (x : ℝ) : ℝ := (16 / Real.pi) * |x| * twoCutExR x

private theorem twoCutExSigma0_apply (x : ℝ) :
    twoCutExSigma0 x = (16 / Real.pi) * |x| * twoCutExR x := rfl

private theorem twoCutExR_nonneg (x : ℝ) : 0 ≤ twoCutExR x := Real.sqrt_nonneg _

private theorem twoCutExR_le (x : ℝ) : twoCutExR x ≤ 2 := by
  rw [twoCutExR_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by
    have h : (x ^ 2 - 1) * (4 - x ^ 2) = 4 - (x ^ 2 - 5 / 2) ^ 2 - 7 / 4 := by ring
    rw [h]; linarith [sq_nonneg (x ^ 2 - 5 / 2)])

private theorem twoCutEx_abs_sigma0_le (x : ℝ) : |twoCutExSigma0 x| ≤ 22 := by
  have hxr : |x| * twoCutExR x ≤ 4 := by
    rcases le_or_gt (x ^ 2) 4 with hx4 | hx4
    · exact (mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (twoCutExR_le x)
        (twoCutExR_nonneg x) two_pos.le).trans_eq (by norm_num)
    · rw [twoCutExR_apply, Real.sqrt_eq_zero_of_nonpos (by nlinarith), mul_zero]; norm_num
  rw [twoCutExSigma0_apply, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 16 / Real.pi),
    abs_abs, abs_of_nonneg (twoCutExR_nonneg x), mul_assoc]
  calc (16 / Real.pi) * (|x| * twoCutExR x) ≤ (16 / 3) * 4 :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (le_of_lt Real.pi_gt_three)) hxr (mul_nonneg (abs_nonneg x) (twoCutExR_nonneg x))
          (by positivity)
    _ ≤ 22 := by norm_num

private theorem twoCutEx_continuous_R : Continuous twoCutExR := by
  unfold twoCutExR; fun_prop

private theorem twoCutEx_continuous_sigma0 : Continuous twoCutExSigma0 := by
  unfold twoCutExSigma0; exact (continuous_const.mul continuous_abs).mul twoCutEx_continuous_R

private theorem twoCutEx_K_le {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    |kernelKSigma (sqrtSTwoCut 2 1) m x y| ≤ 1 / (2 * Real.sqrt 2 * m ^ 2) := by
  have hs := sqrtSTwoCut_norm_ge one_pos one_lt_two y m
  rw [show (2 : ℝ) * 1 = 2 by ring, abs_of_pos hm] at hs
  have hd : m ≤ ‖(y : ℂ) + m * Complex.I - x‖ := by
    simpa [abs_of_pos hm] using Complex.abs_im_le_norm ((y : ℂ) + m * Complex.I - x)
  rw [kernelKSigma_apply]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_inv, norm_mul, one_div,
    show 2 * Real.sqrt 2 * m ^ 2 = (2 * Real.sqrt 2 * m) * m by ring]
  exact inv_anti₀ (by positivity) (mul_le_mul hs hd hm.le (norm_nonneg _))

private theorem twoCutEx_K_cont {m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ kernelKSigma (sqrtSTwoCut 2 1) m p.1 p.2) := by
  simp_rw [kernelKSigma_apply]
  refine Complex.continuous_re.comp (Continuous.inv₀ (Continuous.mul ?_ ?_) fun p h0 ↦ ?_)
  · exact (continuousOn_sqrtSTwoCut_upperHalfPlane (by norm_num)).comp_continuous
      ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
      fun _ ↦ by simp [hm]
  · exact ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).sub
      (Complex.continuous_ofReal.comp continuous_fst)
  · rcases mul_eq_zero.mp h0 with h | h
    · exact sqrtSTwoCut_ne_zero_of_im_pos 2 1 (by simp [hm]) h
    · have := congrArg Complex.im h; simp at this; linarith

private theorem twoCutEx_K_cont_left {m : ℝ} (hm : 0 < m) (x : ℝ) :
    Continuous (kernelKSigma (sqrtSTwoCut 2 1) m x) :=
  (twoCutEx_K_cont hm).comp
    (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x) continuous_id)

private theorem twoCutEx_exists_m :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧
      12 ≤ ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2,
        kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * twoCutExSigma0 y := by
  let S₂ : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hx_mem : (-3 / 2 : ℝ) ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2 := Or.inl ⟨by norm_num, by norm_num⟩
  have htend := (tendsto_integral_kernelKTilde_twoCut_nhdsGT one_pos one_lt_two hx_mem 1 1
    (φ := fun y : ℝ ↦ (16 / Real.pi) * y) (by fun_prop)).const_mul Real.pi
  rw [show Real.pi * (-(1 / (1 : ℝ)) * ((16 / Real.pi) * (-3 / 2 : ℝ))) = 24 by
    field_simp [Real.pi_ne_zero]; ring] at htend
  have htend_K : Tendsto (fun m : ℝ ↦
      ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * twoCutExSigma0 y)
      (𝓝[>] 0) (𝓝 24) := by
    refine htend.congr' (Eventually.mono self_mem_nhdsWithin fun m _ ↦ ?_)
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) fun y _ ↦ ?_
    rw [kernelKTilde_eq_mul_kernelKSigma]
    have hsgn : sqrtSPlusTwoCut 2 1 y * y = |y| * twoCutExR y := by
      rw [twoCutExR_apply, sqrtSPlusTwoCut_apply]; split_ifs with hy
      · rw [abs_of_nonneg hy,
          show (2 ^ 2 - y ^ 2) * (y ^ 2 - 1 ^ 2) = (y ^ 2 - 1) * (4 - y ^ 2) by ring, mul_comm]
      · rw [abs_of_neg (not_le.mp hy),
          show (2 ^ 2 - y ^ 2) * (y ^ 2 - 1 ^ 2) = (y ^ 2 - 1) * (4 - y ^ 2) by ring]; ring
    rw [show Real.pi * ((1 / (Real.pi * 1)) * sqrtSPlusTwoCut 2 1 y *
        kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * ((16 / Real.pi) * y)) =
        kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y *
          ((16 / Real.pi) * (sqrtSPlusTwoCut 2 1 y * y)) by field_simp [Real.pi_ne_zero],
      hsgn, twoCutExSigma0_apply, mul_assoc]
  obtain ⟨m, hJ0, hm_pos, hm_lt⟩ := (Eventually.and
    (htend_K.eventually (le_mem_nhds (by norm_num : (12 : ℝ) < 24)))
    (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨m, hm_pos, hm_lt, hJ0⟩

private theorem continuous_mul_fun {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) :=
  (hf.mul hg).congr fun x ↦ (Pi.mul_apply f g x).symm

private theorem continuous_sub_fun {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x - g x) :=
  (hf.sub hg).congr fun x ↦ (Pi.sub_apply f g x).symm

private theorem integrableOn_twoCut {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc)

private theorem twoCutEx_exists_sigma {m ε Kmax : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (hKmax : Kmax = 1 / (2 * Real.sqrt 2 * m ^ 2)) (hεK : ε * Kmax ≤ 1 / 100) :
    ∃ σ : BoundedContinuousFunction ℝ ℝ, ‖σ‖ ≤ 23 ∧
      (∀ x : ℝ, σ x = twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
        ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, kernelKSigma (sqrtSTwoCut 2 1) m x y * σ y) ∧
      (∀ x : ℝ, |σ x - twoCutExSigma0 x| ≤ 2 * (ε * Kmax) * 23) := by
  let S₂ : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hmS₂ : MeasurableSet S₂ := measurableSet_Icc.union measurableSet_Icc
  have hKmax_nonneg : 0 ≤ Kmax := by rw [hKmax]; positivity
  have hK_le : ∀ x y : ℝ, |kernelKSigma (sqrtSTwoCut 2 1) m x y| ≤ Kmax := fun x y ↦
    (twoCutEx_K_le hm x y).trans_eq hKmax.symm
  have hK_cont := twoCutEx_K_cont hm
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hΦ_cont : ∀ f : BoundedContinuousFunction ℝ ℝ, Continuous fun x : ℝ ↦
      twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
        ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y := fun f ↦ by
    have hint_cont : Continuous fun x : ℝ ↦
        ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y := by
      have hdisj : Disjoint (Icc (-2 : ℝ) (-1)) (Icc 1 2) :=
        Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
      have hKf : Continuous (fun p : ℝ × ℝ ↦
          kernelKSigma (sqrtSTwoCut 2 1) m p.1 p.2 * f p.2) :=
        continuous_mul_fun hK_cont (f.continuous.comp continuous_snd)
      have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x y : ℝ ↦ kernelKSigma (sqrtSTwoCut 2 1) m x y * f y)
        hKf (-2) (-1)
      have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x y : ℝ ↦ kernelKSigma (sqrtSTwoCut 2 1) m x y * f y)
        hKf 1 2
      refine (h1.add h2).congr fun x ↦ ?_; dsimp only [Pi.add_apply]
      have hcx := continuous_mul_fun (twoCutEx_K_cont_left hm x) f.continuous
      rw [setIntegral_union hdisj measurableSet_Icc hcx.continuousOn.integrableOn_Icc
          hcx.continuousOn.integrableOn_Icc,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ -1),
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact twoCutEx_continuous_sigma0.add
      ((continuous_const.mul (twoCutEx_continuous_R.div_const _)).mul hint_cont)
  have hΦ_lip : ∀ (f g : BoundedContinuousFunction ℝ ℝ) (x : ℝ),
      |(twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
          ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y) -
       (twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
          ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * g y)| ≤
        (1 / 50 : ℝ) * dist f g := by
    intro f g x
    have hint_eq : (∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y) -
        (∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * g y) =
        ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * (f y - g y) := by
      rw [← integral_sub
        (integrableOn_twoCut (continuous_mul_fun (twoCutEx_K_cont_left hm x) f.continuous))
        (integrableOn_twoCut (continuous_mul_fun (twoCutEx_K_cont_left hm x) g.continuous))]
      exact setIntegral_congr_fun hmS₂ fun y _ ↦ by ring
    rw [show (twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
          ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y) -
        (twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
          ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * g y) =
        ε * (twoCutExR x / Real.pi) *
          ((∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * f y) -
            ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * g y) by ring, hint_eq,
      abs_mul, abs_of_nonneg (mul_nonneg hε.le (div_nonneg (twoCutExR_nonneg x) Real.pi_pos.le))]
    have hint_bd := abs_setIntegral_twoCut_mul_le hKmax_nonneg
      (integrableOn_twoCut (continuous_mul_fun (twoCutEx_K_cont_left hm x)
        (continuous_sub_fun f.continuous g.continuous)).abs)
      (fun y _ ↦ hK_le x y)
      (fun y _ ↦ by rw [← Real.dist_eq]; exact f.dist_coe_le_dist y)
    calc ε * (twoCutExR x / Real.pi) *
          |∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * (f y - g y)|
        ≤ ε * (2 / 3) * (2 * Kmax * dist f g) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (div_le_div₀ zero_le_two (twoCutExR_le x) (by norm_num) hpi3.le) hε.le)
            hint_bd (abs_nonneg _) (by positivity)
      _ = (4 / 3) * (ε * Kmax) * dist f g := by ring
      _ ≤ (1 / 50 : ℝ) * dist f g := by nlinarith [dist_nonneg (x := f) (y := g)]
  have hΦ_pt : ∀ (f : BoundedContinuousFunction ℝ ℝ) (x : ℝ),
      |twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
          ∫ z in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x z * f z| ≤ 22 + (1 / 50 : ℝ) * ‖f‖ :=
    fun f x ↦ by
      have hsub := hΦ_lip f 0 x
      simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, integral_zero, add_zero,
        dist_zero_right] at hsub
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hsub, twoCutEx_abs_sigma0_le x]
  let Φ : BoundedContinuousFunction ℝ ℝ → BoundedContinuousFunction ℝ ℝ := fun f ↦
    BoundedContinuousFunction.mkOfBound ⟨_, hΦ_cont f⟩ (2 * (22 + (1 / 50 : ℝ) * ‖f‖))
      fun x y ↦ (dist_triangle _ 0 _).trans (by
        rw [dist_zero_right, dist_zero_left, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (add_le_add (hΦ_pt f x) (hΦ_pt f y)).trans_eq (by ring))
  have hΦ_contract : ContractingWith (Real.toNNReal (1 / 50)) Φ :=
    ⟨by norm_num, LipschitzWith.of_dist_le' fun f g ↦
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ by
        rw [Real.dist_eq]; exact hΦ_lip f g x⟩
  let σ : BoundedContinuousFunction ℝ ℝ := hΦ_contract.fixedPoint Φ
  have hσ_eq : ∀ x : ℝ, σ x = twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
      ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * σ y :=
    fun x ↦ (congrArg (fun f : BoundedContinuousFunction ℝ ℝ ↦ f x)
      hΦ_contract.fixedPoint_isFixedPt).symm
  have hσ_norm : ‖σ‖ ≤ 23 := by
    have h1 : ‖σ‖ ≤ 22 + (1 / 50 : ℝ) * ‖σ‖ :=
      (BoundedContinuousFunction.dist_le (by positivity)).mpr (fun x ↦ by
        rw [FunLike.coe_zero, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, hσ_eq x]
        exact hΦ_pt σ x) |>.trans_eq' (dist_zero_right σ).symm
    linarith
  refine ⟨σ, hσ_norm, hσ_eq, fun x ↦ ?_⟩
  have hint_σ := abs_setIntegral_twoCut_mul_le hKmax_nonneg
    (integrableOn_twoCut (continuous_mul_fun (twoCutEx_K_cont_left hm x) σ.continuous).abs)
    (fun y _ ↦ hK_le x y)
    (fun y _ ↦ by rw [← Real.norm_eq_abs]; exact (σ.norm_coe_le_norm y).trans hσ_norm)
  rw [hσ_eq x, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hε,
    abs_of_nonneg (div_nonneg (twoCutExR_nonneg x) Real.pi_pos.le)]
  calc ε * (twoCutExR x / Real.pi) *
        |∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m x y * σ y|
      ≤ ε * (2 / 3) * (2 * Kmax * 23) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (div_le_div₀ zero_le_two (twoCutExR_le x) (by norm_num) hpi3.le) hε.le)
          hint_σ (abs_nonneg _) (by positivity)
    _ ≤ 2 * (ε * Kmax) * 23 := by nlinarith [mul_nonneg hε.le hKmax_nonneg]

private theorem twoCutEx_res_diff_le {m Rmax : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hRmax : Rmax = 1 / (2 * Real.sqrt 2 * m)) (σ : BoundedContinuousFunction ℝ ℝ)
    (hσ : ‖σ‖ ≤ 23) :
    |(∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, resRSigma (sqrtSTwoCut 2 1) m 2 y * σ y) -
      (5 / 2 : ℝ) * ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2,
        resRSigma (sqrtSTwoCut 2 1) m 0 y * σ y| ≤ 368 * Rmax := by
  let S₂ : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hmS₂ : MeasurableSet S₂ := measurableSet_Icc.union measurableSet_Icc
  have hRmax_nonneg : 0 ≤ Rmax := by rw [hRmax]; positivity
  have hs_ge : ∀ y : ℝ, 2 * Real.sqrt 2 * m ≤ ‖sqrtSTwoCut 2 1 (y + m * Complex.I)‖ := fun y ↦ by
    simpa [show (2 : ℝ) * 1 = 2 by ring, abs_of_pos hm] using
      sqrtSTwoCut_norm_ge one_pos one_lt_two y m
  have hres_cont : ∀ n : ℕ, Continuous fun y : ℝ ↦ resRSigma (sqrtSTwoCut 2 1) m n y := fun n ↦ by
    simp_rw [resRSigma_apply]
    have hg : Continuous fun y : ℝ ↦ (y : ℂ) + m * Complex.I := by fun_prop
    have hgim : ∀ y : ℝ, 0 < ((y : ℂ) + m * Complex.I).im := fun y ↦ by simp [hm]
    exact Complex.continuous_re.comp (Continuous.div ((continuous_pow n).comp hg)
      ((continuousOn_sqrtSTwoCut_upperHalfPlane (by norm_num)).comp_continuous hg hgim)
      fun y ↦ sqrtSTwoCut_ne_zero_of_im_pos 2 1 (hgim y))
  have hcomb_eq : (∫ y in S₂, resRSigma (sqrtSTwoCut 2 1) m 2 y * σ y) -
      (5 / 2 : ℝ) * (∫ y in S₂, resRSigma (sqrtSTwoCut 2 1) m 0 y * σ y) =
      ∫ y in S₂, (resRSigma (sqrtSTwoCut 2 1) m 2 y -
        (5 / 2 : ℝ) * resRSigma (sqrtSTwoCut 2 1) m 0 y) * σ y := by
    rw [← integral_const_mul, ← integral_sub
      (integrableOn_twoCut (continuous_mul_fun (hres_cont 2) σ.continuous))
      ((integrableOn_twoCut (continuous_mul_fun (hres_cont 0) σ.continuous)).const_mul _)]
    exact setIntegral_congr_fun hmS₂ fun y _ ↦ by ring
  have hbd := abs_setIntegral_twoCut_mul_le (by positivity : 0 ≤ 8 * Rmax)
    (integrableOn_twoCut (continuous_mul_fun (continuous_sub_fun (hres_cont 2)
      ((hres_cont 0).const_mul _)) σ.continuous).abs)
    (fun y hy ↦ by
      have h0 : |resRSigma (sqrtSTwoCut 2 1) m 0 y| ≤ Rmax := by
        rw [resRSigma_apply, pow_zero]
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_div, norm_one, hRmax, one_div, one_div]
          exact inv_anti₀ (by positivity) (hs_ge y))
      have h2 : |resRSigma (sqrtSTwoCut 2 1) m 2 y| ≤ 5 * Rmax := by
        rw [resRSigma_apply]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div, norm_pow, hRmax, mul_one_div]
        have hz2 : ‖(y : ℂ) + m * Complex.I‖ ^ 2 ≤ 5 := by
          have hy2 : y ^ 2 ≤ 4 := by rcases hy with hy | hy <;> nlinarith [hy.1, hy.2]
          have hm2 : m ^ 2 ≤ 1 := by nlinarith
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; linarith
        exact div_le_div₀ (by positivity) hz2 (by positivity) (hs_ge y)
      calc |resRSigma (sqrtSTwoCut 2 1) m 2 y - (5 / 2 : ℝ) * resRSigma (sqrtSTwoCut 2 1) m 0 y|
          ≤ |resRSigma (sqrtSTwoCut 2 1) m 2 y| +
              (5 / 2 : ℝ) * |resRSigma (sqrtSTwoCut 2 1) m 0 y| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)])
        _ ≤ 8 * Rmax := by linarith)
    (fun y _ ↦ by rw [← Real.norm_eq_abs]; exact (σ.norm_coe_le_norm y).trans hσ)
  rw [hcomb_eq]; exact hbd.trans_eq (by ring)

private theorem twoCutEx_exists_eps {m : ℝ} (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ε * (1 / (2 * Real.sqrt 2 * m ^ 2)) ≤ 1 / 100 ∧
      ε * (1 / (2 * Real.sqrt 2 * m ^ 2)) ^ 2 ≤ 1 / 100 ∧
      ε * (1 / (2 * Real.sqrt 2 * m)) ≤ 1 / 1000 := by
  obtain ⟨Kmax, hK⟩ : ∃ Kmax : ℝ, Kmax = 1 / (2 * Real.sqrt 2 * m ^ 2) := ⟨_, rfl⟩
  obtain ⟨Rmax, hR⟩ : ∃ Rmax : ℝ, Rmax = 1 / (2 * Real.sqrt 2 * m) := ⟨_, rfl⟩
  have hK0 : 0 ≤ Kmax := by rw [hK]; positivity
  have hR0 : 0 ≤ Rmax := by rw [hR]; positivity
  have hC0 : 0 < 1000 * (1 + Kmax + Kmax ^ 2 + Rmax) := by positivity
  refine ⟨1 / (1000 * (1 + Kmax + Kmax ^ 2 + Rmax)), by positivity, ?_, ?_, ?_⟩
  · rw [← hK, one_div_mul_eq_div, div_le_div_iff₀ hC0 (by positivity)]; nlinarith [sq_nonneg Kmax]
  · rw [← hK, one_div_mul_eq_div, div_le_div_iff₀ hC0 (by positivity)]; nlinarith
  · rw [← hR, one_div_mul_eq_div, div_le_div_iff₀ hC0 (by positivity)]; nlinarith [sq_nonneg Kmax]

private theorem twoCutEx_sys {β ε I₀ I₂ μ₂ g2' m : ℝ} (σ : BoundedContinuousFunction ℝ ℝ)
    (hβ : β ≠ 0) (h1ε : 1 + ε ≠ 0)
    (hσ_eq : ∀ x : ℝ, σ x = twoCutExSigma0 x + ε * (twoCutExR x / Real.pi) *
      ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, kernelKSigma (sqrtSTwoCut 2 1) m x y * σ y)
    (hI₀ : I₀ = ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, resRSigma (sqrtSTwoCut 2 1) m 0 y * σ y)
    (hI₂ : I₂ = ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, resRSigma (sqrtSTwoCut 2 1) m 2 y * σ y)
    (hβ_eq : β = (18 + ε * (I₂ - (5 / 2 : ℝ) * I₀)) / (1 + ε))
    (hμ₂ : μ₂ = ∫ x in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, x ^ 2 * (β⁻¹ * σ x))
    (hg2' : g2' = -(ε * I₀ + 40 + 48 * μ₂) / 8) :
    TwoCutFredholmSystem β (ε * β) 1 g2' 2 1 μ₂ m (fun x ↦ β⁻¹ * σ x) := by
  have hmS₂ : MeasurableSet (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) :=
    measurableSet_Icc.union measurableSet_Icc
  have hscale : ∀ g : ℝ → ℝ, (∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, g y * (β⁻¹ * σ y)) =
      β⁻¹ * ∫ y in Icc (-2 : ℝ) (-1) ∪ Icc 1 2, g y * σ y := fun g ↦ by
    rw [← integral_const_mul]; exact setIntegral_congr_fun hmS₂ fun y _ ↦ by ring
  rw [twoCutFredholmSystem_iff]
  refine ⟨fun x _ ↦ ?_, ?_, ?_, hμ₂⟩
  · rw [hσ_eq x, hscale (kernelKSigma (sqrtSTwoCut 2 1) m x), twoCutExSigma0_apply,
      twoCutExR_apply, show (x ^ 2 - 1 ^ 2) * (2 ^ 2 - x ^ 2) = (x ^ 2 - 1) * (4 - x ^ 2) by ring]
    field_simp; ring
  · rw [hscale (resRSigma (sqrtSTwoCut 2 1) m 0), ← hI₀, hg2']; field_simp; ring
  · rw [hscale (resRSigma (sqrtSTwoCut 2 1) m 2), ← hI₂, hg2']
    have hβm : β * (1 + ε) = 18 + ε * (I₂ - (5 / 2 : ℝ) * I₀) := by
      rw [hβ_eq, div_mul_cancel₀ _ h1ε]
    calc β + ε * β * (1 - β⁻¹ * I₂)
        = β * (1 + ε) - ε * (β * β⁻¹) * I₂ := by ring
      _ = (18 + ε * (I₂ - (5 / 2 : ℝ) * I₀)) - ε * 1 * I₂ := by rw [hβm, mul_inv_cancel₀ hβ]
      _ = 2 * 1 * (3 * 2 ^ 4 + 2 * 2 ^ 2 * 1 ^ 2 + 3 * 1 ^ 4) +
            (24 * 1 * μ₂ + 4 * (-(ε * I₀ + 40 + 48 * μ₂) / 8)) * (2 ^ 2 + 1 ^ 2) := by ring

/-- Case-1 sign counterexample for `subeq:two_cut_problem_rho` (`main.tex:785`): there exist
`0 < b < a`, `β > 0`, `β₂ > 0`, `g₄ > 0`, `m > 0`, and a continuous solution `ρ` of
`TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ` whose rescaled `φ = ρ / sqrtSPlusTwoCut a b` fails
`φ x = p x + ∫_{Σ₂} K̃(x, y) φ(y) dy` at `x = -3 / 2 ∈ (-a, -b)`. -/
theorem erratum_twoCutFredholmSystem_phi_eq :
    ∃ (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ),
      0 < b ∧ b < a ∧ β ≠ 0 ∧ 0 < β2 ∧ 0 < g4 ∧ 0 < m ∧
      ContinuousOn ρ (Icc (-a) (-b) ∪ Icc b a) ∧
      TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ ∧
      ∃ x ∈ Ioo (-a) (-b) ∪ Ioo b a,
        ρ x / sqrtSPlusTwoCut a b x ≠
          (16 * g4 / (Real.pi * β)) * x +
            ∫ y in Icc (-a) (-b) ∪ Icc b a,
              kernelKTilde (sqrtSTwoCut a b) (sqrtSPlusTwoCut a b) β β2 m x y *
                (ρ y / sqrtSPlusTwoCut a b y) := by
  let S₂ : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hmS₂ : MeasurableSet S₂ := measurableSet_Icc.union measurableSet_Icc
  obtain ⟨m, hm_pos, hm_lt, hJ0⟩ := twoCutEx_exists_m
  obtain ⟨ε, hε_pos, hε_K, hε_K2, hε_R⟩ := twoCutEx_exists_eps hm_pos
  obtain ⟨σ, hσ_norm, hσ_eq, hσ_close⟩ := twoCutEx_exists_sigma hm_pos hε_pos rfl hε_K
  have hKcont := twoCutEx_K_cont_left hm_pos (-3 / 2)
  have hJ_pos : 11 ≤ ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * σ y := by
    have hbd := abs_setIntegral_twoCut_mul_le (by positivity : 0 ≤ 1 / (2 * Real.sqrt 2 * m ^ 2))
      (integrableOn_twoCut (continuous_mul_fun hKcont
        (continuous_sub_fun σ.continuous twoCutEx_continuous_sigma0)).abs)
      (fun y _ ↦ twoCutEx_K_le hm_pos (-3 / 2) y) (fun y _ ↦ hσ_close y)
    have hsub : (∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * σ y) -
        (∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * twoCutExSigma0 y) =
        ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * (σ y - twoCutExSigma0 y) := by
      rw [← integral_sub (integrableOn_twoCut (continuous_mul_fun hKcont σ.continuous))
        (integrableOn_twoCut (continuous_mul_fun hKcont twoCutEx_continuous_sigma0))]
      exact setIntegral_congr_fun hmS₂ fun y _ ↦ by ring
    linarith [(abs_le.mp (by linarith :
      |∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * (σ y - twoCutExSigma0 y)| ≤ 1)).1,
      hsub, hJ0]
  obtain ⟨I₀, hI₀_eq⟩ : ∃ I₀ : ℝ, I₀ = ∫ y in S₂, resRSigma (sqrtSTwoCut 2 1) m 0 y * σ y :=
    ⟨_, rfl⟩
  obtain ⟨I₂, hI₂_eq⟩ : ∃ I₂ : ℝ, I₂ = ∫ y in S₂, resRSigma (sqrtSTwoCut 2 1) m 2 y * σ y :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ_eq⟩ : ∃ β : ℝ, β = (18 + ε * (I₂ - (5 / 2 : ℝ) * I₀)) / (1 + ε) := ⟨_, rfl⟩
  have hβ_pos : 0 < β := by
    have hres := twoCutEx_res_diff_le hm_pos hm_lt.le rfl σ hσ_norm
    rw [← hI₀_eq, ← hI₂_eq] at hres
    have habs : |ε * (I₂ - (5 / 2 : ℝ) * I₀)| < 1 := by
      rw [abs_mul, abs_of_pos hε_pos]; nlinarith [mul_le_mul_of_nonneg_left hres hε_pos.le]
    rw [hβ_eq]; exact div_pos (by linarith [(abs_lt.mp habs).1]) (by linarith)
  obtain ⟨μ₂, hμ₂_eq⟩ : ∃ μ₂ : ℝ, μ₂ = ∫ x in S₂, x ^ 2 * (β⁻¹ * σ x) := ⟨_, rfl⟩
  obtain ⟨g2', hg2'_eq⟩ : ∃ g2' : ℝ, g2' = -(ε * I₀ + 40 + 48 * μ₂) / 8 := ⟨_, rfl⟩
  have hsys := twoCutEx_sys σ hβ_pos.ne' (by linarith) hσ_eq hI₀_eq hI₂_eq hβ_eq hμ₂_eq hg2'_eq
  refine ⟨β, ε * β, 1, g2', 2, 1, μ₂, m, (fun x ↦ β⁻¹ * σ x), one_pos, one_lt_two, hβ_pos.ne',
    mul_pos hε_pos hβ_pos, one_pos, hm_pos, (continuous_const.mul σ.continuous).continuousOn,
    hsys, -3 / 2, Or.inl ⟨by norm_num, by norm_num⟩, fun heq ↦ ?_⟩
  have hneg_eq := twoCutFredholmSystem_phi_eq_neg one_pos one_lt_two hβ_pos.ne' hsys (-3 / 2)
    ⟨by norm_num, by norm_num⟩
  have hJ_zero : ∫ y in S₂,
      kernelKTilde (sqrtSTwoCut 2 1) (sqrtSPlusTwoCut 2 1) β (ε * β) m (-3 / 2) y *
        ((β⁻¹ * σ y) / sqrtSPlusTwoCut 2 1 y) = 0 := by linarith
  rw [integral_kernelKTilde_twoCut_mul_phi one_pos.le (fun x ↦ β⁻¹ * σ x),
    show (∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * (β⁻¹ * σ y)) =
      β⁻¹ * ∫ y in S₂, kernelKSigma (sqrtSTwoCut 2 1) m (-3 / 2) y * σ y from by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hmS₂ fun y _ ↦ by ring] at hJ_zero
  exact (mul_pos (div_pos (mul_pos hε_pos hβ_pos) (mul_pos Real.pi_pos hβ_pos))
    (mul_pos (inv_pos.mpr hβ_pos) (by linarith))).ne' hJ_zero

end TwoCutSignCounterexample

end Papers.arxiv_2405_05056
