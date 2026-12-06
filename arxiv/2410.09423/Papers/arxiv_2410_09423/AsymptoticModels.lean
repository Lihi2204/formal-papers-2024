module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Levin,
"Behaviour Preserving Extensions of Univariate and Bivariate Functions",
arXiv:2410.09423v1, https://arxiv.org/abs/2410.09423 (published in Advances in Quantum
Chemistry, Vol. 68, Academic Press, 2014, pp. 19-42).
Original paper copyright (c) 2014, 2024 David Levin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.LevinSidi
public import Papers.arxiv_2410_09423.UnivariateModels

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Bessel
import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Oscillatory
import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# Behaviour Preserving Extensions: Levin–Sidi $B^{(m)}$ Models (`arXiv:2410.09423`, Section 3.3)

Formalization of Section 3.3 (lines 412–498) of David Levin,
*"Behaviour Preserving Extensions of Univariate and Bivariate Functions"*
(`extension8.tex`, `arXiv:2410.09423v1`), connecting Levin–Sidi
recurrence classes $B^{(m)}$ with Poincaré inverse-power asymptotic coefficients to the paper's
equidistant function samples, algebraic closure rules, Bessel evaluations, and benchmark function
$f_2$.

## Main declarations (`namespace Papers.arxiv_2410_09423`)

- **Equidistant samples and $B^{(m)}$ models (Eq. (13), Eq. (14))**:
  `levinSampleSeq`, `levinSampleSeq_def`, `levinSampleSeq_apply`, `powerExpSeq`,
  `powerExpSeq_def`, `powerExpSeq_apply`.
- **Power-exponential recurrence (Eq. (15), lines 433–442)**:
  `powerExpSeq_ratio_recurrence`, `powerExpSeq_literal_b1_discrepancy`,
  `powerExpSeq_mem_convergentB1`, `powerExpSeq_mem_B1`.
- **Algebraic closure and sharpness (Eq. (16), lines 444–451)**:
  `levinSidi_add_closure`, `levinSidi_mul_closure`, `levinSidi_not_add_closed_unrestricted`.
- **Special functions and benchmark $f_2$ (Eq. (17) & Remark 1, lines 452–493)**:
  `besselJ_sample_mem_B2`, `levinTestFun2`, `levinTestFun2_def`, `levinTestFun2_apply`,
  `levinTestFun2_sample_mem_convergentB4`, `levinTestFun2_sample_mem_B4_of_pos`,
  `levinTestFun2_sample_mem_B4`, `levinTestFun2_sample_not_eventually_const_recurrence`,
  `levinTestFun2_unitStep_not_const_recurrence`, `levinTestFun2_not_satisfiesConstStrideModel`,
  `levinTestFun2_not_satisfiesVaryingModel_constVariation`,
  `levinTestFun2_not_continuous_const_model`.

## Source correspondence (`extension8.tex`)

- **Section 3.3 (lines 421–442)**: `AsymptoticRecurrence.IsLevinSidiSeq` (Eq. (13)),
  `AsymptoticRecurrence.IsAsymptoticInvPow` (Eq. (14)),
  `powerExpSeq_ratio_recurrence` (Eq. (15)), `powerExpSeq_mem_B1`.
- **Section 3.3 (Eq. (16), lines 444–451)**: `levinSidi_add_closure`,
  `levinSidi_mul_closure`, `levinSidi_not_add_closed_unrestricted`.
- **Section 3.3 (lines 452–455)**: `besselJ_sample_mem_B2` ($J_\nu(kd) \in B^{(2)}$).
- **Section 3.3 (Eq. (17) & Remark 1, lines 465–493)**: `levinTestFun2`,
  `levinTestFun2_sample_mem_convergentB4`, `levinTestFun2_sample_mem_B4_of_pos`,
  `levinTestFun2_sample_mem_B4` ($f_2 \in B^{(4)}$), and
  `levinTestFun2_sample_not_eventually_const_recurrence`,
  `levinTestFun2_not_satisfiesConstStrideModel`,
  `levinTestFun2_not_satisfiesVaryingModel_constVariation`,
  `levinTestFun2_not_continuous_const_model` ($f_2$ satisfies no constant-coefficient linear model).

## Formalization Notes

- **Power-exponential recurrence exponent sign (Section 3.3, Eq. (15), line 436)**: Eq. (15)
  writes exponent `+\alpha` instead of `-\alpha` in `a_{k+1} = e^c (1 - 1/(k+1))^{-\alpha} a_k`
  for `a_k = k^\alpha e^{ck}` (`powerExpSeq_literal_b1_discrepancy`).
- **Convergent subclass for algebraic closure (Section 3.3, Eq. (16), lines 444–451)**:
  `levinSidi_add_closure` and `levinSidi_mul_closure` are proved for `IsConvergentLevinSidiSeq`
  (convergent inverse-power coefficients at `∞`), while `levinSidi_not_add_closed_unrestricted`
  shows that unrestricted `IsLevinSidiSeq` fails additive closure.
-/

public section

namespace Papers.arxiv_2410_09423

open AsymptoticRecurrence Filter Asymptotics
open scoped Polynomial Topology

/-! ### 1. Equidistant Sample Sequences and Power-Exponential Models (Eq. (15)) -/

/-- Equidistant sample sequence `k ↦ f (a + k * d)` of a univariate function `f : ℝ → ℝ`. -/
@[expose] def levinSampleSeq (f : ℝ → ℝ) (a d : ℝ) (k : ℕ) : ℝ :=
  f (a + (k : ℝ) * d)

/-- Definitional formula for `levinSampleSeq`. -/
theorem levinSampleSeq_def (f : ℝ → ℝ) (a d : ℝ) :
    levinSampleSeq f a d = fun k : ℕ ↦ f (a + (k : ℝ) * d) := rfl

/-- Pointwise evaluation of `levinSampleSeq`. -/
@[simp, grind =] theorem levinSampleSeq_apply (f : ℝ → ℝ) (a d : ℝ) (k : ℕ) :
    levinSampleSeq f a d k = f (a + (k : ℝ) * d) := rfl

/-- Power-exponential sequence `a_k = k ^ α * exp (c * k)` (`extension8.tex` line 433). -/
@[expose] noncomputable def powerExpSeq (α c : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ α * Real.exp (c * (k : ℝ))

/-- Definitional formula for `powerExpSeq`. -/
theorem powerExpSeq_def (α c : ℝ) :
    powerExpSeq α c = fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (c * (k : ℝ)) := rfl

/-- Pointwise evaluation of `powerExpSeq`. -/
@[simp, grind =] theorem powerExpSeq_apply (α c : ℝ) (k : ℕ) :
    powerExpSeq α c k = (k : ℝ) ^ α * Real.exp (c * (k : ℝ)) := rfl

/-- Exact order-1 varying-coefficient recurrence
`a_{k+1} = exp c * (1 - 1 / (k + 1)) ^ (-α) * a_k` for `k ≥ 1`
(repaired exponent `-α` in `extension8.tex`, Eq. (15), line 436). -/
theorem powerExpSeq_ratio_recurrence (α c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    powerExpSeq α c (k + 1) =
      Real.exp c * (1 - 1 / ((k : ℝ) + 1)) ^ (-α) * powerExpSeq α c k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsub : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp [hk1pos.ne']; ring
  simp only [powerExpSeq_apply, Nat.cast_add, Nat.cast_one]
  rw [hsub, Real.rpow_neg (div_nonneg hkpos.le hk1pos.le), Real.div_rpow hkpos.le hk1pos.le,
    inv_div, show c * ((k : ℝ) + 1) = c + c * (k : ℝ) by ring, Real.exp_add]
  have hne : (k : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hkpos α).ne'
  field_simp [hne]

/-- Statement discrepancy witness (`extension8.tex`, Eq. (15), line 436): for `α = 1, c = 0, k = 1`,
`a_k = k ^ α * exp (c * k)` satisfies `a_2 = 2`, whereas `exp 0 * (1 - 1 / 2) ^ 1 * a_1 = 1 / 2`. -/
theorem powerExpSeq_literal_b1_discrepancy :
    powerExpSeq 1 0 2 ≠
      Real.exp 0 * (1 - 1 / ((1 : ℝ) + 1)) ^ (1 : ℝ) * powerExpSeq 1 0 1 := by
  simp only [powerExpSeq_apply, Nat.cast_ofNat, Nat.cast_one, Real.rpow_one, zero_mul,
    Real.exp_zero]
  norm_num

/-- Every power-exponential sequence `k ↦ k ^ α * exp (c * k)` belongs to `B^{(1)}_{conv}`. -/
theorem powerExpSeq_mem_convergentB1 (α c : ℝ) :
    IsConvergentLevinSidiSeq 1 (powerExpSeq α c) :=
  powerExp_mem_convergentLevinSidiSeq α c

/-- Every power-exponential sequence `k ↦ k ^ α * exp (c * k)` belongs to the Levin–Sidi class
`B^{(1)}` (`extension8.tex`, line 440). -/
theorem powerExpSeq_mem_B1 (α c : ℝ) :
    IsLevinSidiSeq 1 (powerExpSeq α c) :=
  (powerExpSeq_mem_convergentB1 α c).isLevinSidiSeq

/-! ### 2. Algebraic Closure Rules (Eq. (16)) and Sharpness -/

/-- Additive closure of convergent Levin–Sidi classes: `a ∈ B^{(m₁)}_{conv}` and
`b ∈ B^{(m₂)}_{conv}` imply `a + b ∈ B^{(m₁ + m₂)}_{conv}` (`extension8.tex`, Eq. (16),
line 449). -/
theorem levinSidi_add_closure {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ + m₂) (a + b) :=
  ha.add hb

/-- Multiplicative closure of convergent Levin–Sidi classes: `a ∈ B^{(m₁)}_{conv}` and
`b ∈ B^{(m₂)}_{conv}` imply `a * b ∈ B^{(m₁ * m₂)}_{conv}` (`extension8.tex`, Eq. (16),
line 449). -/
theorem levinSidi_mul_closure {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ * m₂) (a * b) :=
  ha.mul hb

/-- Sharpness of the subfield/analyticity hypothesis in Eq. (16): without requiring
coefficients to lie in a shift-invariant germ subfield, for every order `m` there exist sequences
`a, b ∈ B^{(1)}` with `a k > 0`, `b k ≠ 0`, and `(a + b) k > 0` whose sum `a + b` lies outside
`B^{(m)}`. -/
theorem levinSidi_not_add_closed_unrestricted (m : ℕ) :
    ∃ a b : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b k ≠ 0) ∧ (∀ k, 0 < (a + b) k) ∧
      IsLevinSidiSeq 1 a ∧ IsLevinSidiSeq 1 b ∧ ¬ IsLevinSidiSeq m (a + b) :=
  exists_isLevinSidiSeq_one_add_not_mem m

/-! ### 3. Bessel Evaluations and Benchmark Function `f_2` (Eq. (17) & Remark 1) -/

/-- For every order `ν : ℝ` and mesh step `d : ℝ`, the equidistant Bessel sequence
`k ↦ J_ν(k * d)` belongs to `B^{(2)}` (`extension8.tex`, lines 452–455). -/
theorem besselJ_sample_mem_B2 (ν d : ℝ) :
    IsLevinSidiSeq 2 (levinSampleSeq (Real.besselJ ν) 0 d) := by
  convert isLevinSidiSeq_besselJ ν d using 1
  ext k
  simp [levinSampleSeq]

/-- Levin's test function `f_2(x) = 5 * cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2) * sin x`
(`extension8.tex`, Eq. (17), line 466). -/
@[expose] noncomputable def levinTestFun2 (x : ℝ) : ℝ :=
  5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x

/-- Definitional formula for `levinTestFun2`. -/
theorem levinTestFun2_def (x : ℝ) :
    levinTestFun2 x = 5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x := rfl

/-- Pointwise evaluation of `levinTestFun2`. -/
@[simp, grind =] theorem levinTestFun2_apply (x : ℝ) :
    levinTestFun2 x = 5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x := rfl

private lemma isConvergentLevinSidiSeq_congr {m : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m a) (hab : a =ᶠ[Filter.atTop] b) :
    IsConvergentLevinSidiSeq m b := by
  rcases ha with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have hshift : ∀ j : ℕ,
      (Filter.Germ.ofFun (fun k ↦ a (k + j)) : Filter.Germ Filter.atTop ℝ) =
        Filter.Germ.ofFun (fun k ↦ b (k + j)) := fun j ↦
    Filter.Germ.coe_eq.mpr (hab.comp_tendsto (Filter.tendsto_add_atTop_nat j))
  simpa only [IsConvergentLevinSidiSeq, IsGermRecurrent, hshift] using hp

private lemma isConvergentLevinSidiSeq_one_of_mem {a : ℕ → ℝ}
    (ha : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) ∈ meromorphicAtInfSubring) :
    IsConvergentLevinSidiSeq 1 a := by
  classical
  by_cases ha0 : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) = 0
  · refine ⟨0, ?_⟩
    simp only [Fin.sum_univ_one, Pi.zero_apply, ZeroMemClass.coe_zero, zero_mul]
    rw [← germShift_coe, ha0, map_zero]
  · obtain ⟨y, hy⟩ := instIsShiftInvariantSubfieldMeromorphicAtInfSubring.isField.mul_inv_cancel
      (show (⟨_, ha⟩ : meromorphicAtInfSubring) ≠ 0 from fun h ↦ ha0 (congrArg Subtype.val h))
    refine ⟨fun _ ↦ ⟨germShift (Filter.Germ.ofFun a),
      instIsShiftInvariantSubfieldMeromorphicAtInfSubring.shift_mem ha⟩ * y, ?_⟩
    have hy' : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) * y.1 = 1 :=
      congrArg Subtype.val hy
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, Subring.coe_mul]
    change germShift (Filter.Germ.ofFun a) =
      germShift (Filter.Germ.ofFun a) * y.1 * Filter.Germ.ofFun a
    rw [mul_assoc, mul_comm y.1, hy', mul_one]

/-- Equidistant samples `{f_2(a + k * d)}_{k ≥ 0}` of Levin's benchmark function `f_2` belong to
`B^{(4)}_{conv}` for every basepoint `a : ℝ` and positive step `d > 0`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_sample_mem_convergentB4 (a : ℝ) {d : ℝ} (hd : 0 < d) :
    IsConvergentLevinSidiSeq 4 (levinSampleSeq levinTestFun2 a d) := by
  let P₁ : ℝ[X] := Polynomial.C 5
  let Q₁ : ℝ[X] := (Polynomial.C d * Polynomial.X + Polynomial.C a) ^ 2 + 1
  have hQ₁ : Q₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h
    simp only [Q₁, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
      Polynomial.eval_zero] at h0
    linarith [sq_nonneg a]
  have hterm1 : IsConvergentLevinSidiSeq 2
      ((fun k : ℕ ↦ P₁.eval (k : ℝ) / Q₁.eval (k : ℝ)) *
        (fun k : ℕ ↦ Real.cos ((2 * d) * (k : ℝ) + (2 * a)))) :=
    (rational_mem_convergentLevinSidiSeq P₁ Q₁ hQ₁).mul
      (cos_mem_convergentLevinSidiSeq (2 * d) (2 * a))
  let f : ℝ → ℝ := fun u ↦ d ^ (3 / 2 : ℝ) * (1 + (a / d) * u) ^ (3 / 2 : ℝ)
  let δ : ℝ := 1 / (2 * (|a / d| + 1))
  have hδ : 0 < δ := by positivity
  have hf_eq : f =ᶠ[𝓝 0]
      fun u : ℝ ↦ d ^ (3 / 2 : ℝ) * Real.exp (Real.log (1 + (a / d) * u) * (3 / 2 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hmul : |a / d * u| < 1 / 2 := by
      rw [abs_mul]
      calc |a / d| * |u| < (|a / d| + 1) * (1 / (2 * (|a / d| + 1))) := by
            gcongr; linarith
        _ = 1 / 2 := by field_simp
    have hpos : 0 < 1 + (a / d) * u := by linarith [(abs_lt.mp hmul).1]
    simp only [f, Real.rpow_def_of_pos hpos]
  have hf_an : AnalyticAt ℝ f 0 :=
    (analyticAt_const.mul
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).log (by norm_num)).mul
        analyticAt_const).rexp').congr hf_eq.symm
  have hf_mem : (Filter.Germ.ofFun (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) :
      Filter.Germ Filter.atTop ℝ) ∈ meromorphicAtInfSubring := by
    rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt]
    exact ⟨0, f, hf_an, Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
  have hterm2 : IsConvergentLevinSidiSeq 2
      (((fun k : ℕ ↦ f ((k : ℝ)⁻¹)) *
          (fun k : ℕ ↦ (k : ℝ) ^ (3 / 2 : ℝ) * Real.exp (0 * (k : ℝ)))) *
        (fun k : ℕ ↦ Real.sin (d * (k : ℝ) + a))) :=
    ((isConvergentLevinSidiSeq_one_of_mem hf_mem).mul
      (powerExp_mem_convergentLevinSidiSeq (3 / 2) 0)).mul
      (sin_mem_convergentLevinSidiSeq d a)
  refine isConvergentLevinSidiSeq_congr (hterm1.add hterm2) ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hev_lin : ∀ᶠ k : ℕ in Filter.atTop, 0 < 1 + (a / d) * (k : ℝ)⁻¹ :=
    (hinv.const_mul (a / d)).const_add 1 |>.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 1, hev_lin] with k hk hlin
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
  have hkdpos : 0 < (k : ℝ) * d := mul_pos hkpos hd
  have hsplit : a + (k : ℝ) * d = ((k : ℝ) * d) * (1 + (a / d) * (k : ℝ)⁻¹) := by
    field_simp [hd.ne', hk0]; ring
  have hrpow : (a + (k : ℝ) * d) ^ (3 / 2 : ℝ) =
      d ^ (3 / 2 : ℝ) * (1 + (a / d) * (k : ℝ)⁻¹) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hsplit, Real.mul_rpow hkdpos.le hlin.le, Real.mul_rpow hkpos.le hd.le]
    ring
  simp only [Pi.add_apply, Pi.mul_apply, P₁, Q₁, f, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, zero_mul,
    Real.exp_zero, mul_one, levinSampleSeq_apply, levinTestFun2_apply]
  rw [hrpow, show 2 * (a + (k : ℝ) * d) = 2 * d * (k : ℝ) + 2 * a by ring,
    show a + (k : ℝ) * d = d * (k : ℝ) + a by ring, show d * (k : ℝ) + a = (k : ℝ) * d + a by ring]
  ring_nf

/-- Equidistant samples `{f_2(a + k * d)}_{k ≥ 0}` of Levin's benchmark function `f_2` belong to
`B^{(4)}` for every basepoint `a : ℝ` and positive step `d > 0`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_sample_mem_B4_of_pos (a : ℝ) {d : ℝ} (hd : 0 < d) :
    IsLevinSidiSeq 4 (levinSampleSeq levinTestFun2 a d) :=
  (levinTestFun2_sample_mem_convergentB4 a hd).isLevinSidiSeq

/-- Unit-step samples `{f_2(k)}_{k ≥ 0}` of Levin's benchmark function `f_2` belong to `B^{(4)}`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_sample_mem_B4 :
    IsLevinSidiSeq 4 (levinSampleSeq levinTestFun2 0 1) :=
  levinTestFun2_sample_mem_B4_of_pos 0 one_pos

/-! #### Non-existence of a constant-coefficient linear model for `f_2` (Remark 1) -/

private lemma eventually_const_recurrence_eq_expPoly {u : ℕ → ℝ} {m : ℕ} {p : Fin m → ℝ}
    (hu : ∀ᶠ k in Filter.atTop, u (k + m) = ∑ i : Fin m, p i * u (k + i.1)) :
    ∃ (K : ℕ) (s : Finset ℂ) (P : ℂ → ℂ[X]),
      (∀ θ ∈ s, θ ≠ 0) ∧ (∀ θ ∈ s, P θ ≠ 0) ∧
      ∀ n : ℕ, (u (n + K) : ℂ) = ∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hu
  let E : LinearRecurrence ℂ := ⟨m, fun i ↦ (p i : ℂ)⟩
  let uℂ : ℕ → ℂ := fun k ↦ (u (k + K₀) : ℂ)
  have huℂ : E.IsSolution uℂ := by
    intro k
    have hk := congrArg (fun x : ℝ ↦ (x : ℂ)) (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    simpa only [uℂ, E, Nat.add_right_comm, Complex.ofReal_sum, Complex.ofReal_mul] using hk
  let d₀ : ℕ := E.charPoly.rootMultiplicity 0
  obtain ⟨Q, hEQ⟩ := Polynomial.pow_rootMultiplicity_dvd E.charPoly 0
  simp only [Polynomial.C_0, sub_zero] at hEQ
  have hEne : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro hQ0
    obtain ⟨Q', hQQ'⟩ := Polynomial.X_dvd_iff.mpr hQ0
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ (d₀ + 1) ∣ E.charPoly := by
      refine ⟨Q', ?_⟩
      simp only [Polynomial.C_0, sub_zero]
      rw [hEQ, hQQ', pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hEne).mpr hdvd
    omega
  have hQmonic : Q.Monic := by
    have hX : (Polynomial.X ^ d₀ : ℂ[X]).Monic := Polynomial.monic_X_pow d₀
    have hmul : (Polynomial.X ^ d₀ * Q).Monic := by rw [← hEQ]; exact E.charPoly_monic
    exact hX.of_mul_monic_left hmul
  let m' : ℕ := Q.natDegree
  let E' : LinearRecurrence ℂ := ⟨m', fun i ↦ -Q.coeff i.1⟩
  have hE'char : E'.charPoly = Q := by
    ext n
    have hsum_coeff : ∀ (t : Finset (Fin m')) (f : Fin m' → ℂ[X]),
        (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := fun t f ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Polynomial.coeff_add, Finset.sum_insert ha, ih]
    rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, hsum_coeff]
    have hcoeff_lead : (Polynomial.monomial E'.order (1 : ℂ)).coeff n =
        if m' = n then 1 else 0 := by
      dsimp only [E']; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    have hcoeff_sum : (∑ i : Fin m', (Polynomial.monomial (i : ℕ) (E'.coeffs i)).coeff n) =
        ∑ i : Fin m', if (i : ℕ) = n then -Q.coeff i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [E']; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hcoeff_lead, hcoeff_sum]
    rcases lt_trichotomy n m' with hlt | rfl | hgt
    · have hsum : (∑ i : Fin m', if (i : ℕ) = n then -Q.coeff i.1 else 0) = -Q.coeff n := by
        rw [Finset.sum_eq_single ⟨n, hlt⟩]
        · simp
        · intro b _ hb
          have hne : (b : ℕ) ≠ n := fun h ↦ hb (Fin.ext h)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [ite_eq_right (fun h ↦ hlt.ne h.symm), hsum]; ring
    · have hsum : (∑ i : Fin m', if (i : ℕ) = m' then -Q.coeff i.1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne]
      rw [ite_eq_left rfl, hsum, sub_zero]
      exact hQmonic.coeff_natDegree.symm
    · have hsum : (∑ i : Fin m', if (i : ℕ) = n then -Q.coeff i.1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have : (i : ℕ) ≠ n := by omega
          simp [this]
      rw [ite_eq_right hgt.ne, hsum, sub_self]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
  have hS_pow : ∀ r : ℕ, ∀ v : ℕ → ℂ,
      ((LinearMap.funLeft ℂ ℂ Nat.succ ^ r) v) = fun k ↦ v (k + r) := by
    intro r
    induction r with
    | zero => intro v; rfl
    | succ r ih =>
        intro v
        ext k
        rw [pow_succ', mul_apply_eq_comp, ih]
        simp only [LinearMap.funLeft_apply]
        congr 1; omega
  have hE'sol : E'.IsSolution (fun k ↦ uℂ (k + d₀)) := by
    rw [LinearRecurrence.isSolution_iff_aeval_charPoly_apply, hE'char]
    have hEsol := (LinearRecurrence.isSolution_iff_aeval_charPoly_apply (E := E) (u := uℂ)).mp huℂ
    rw [hEQ, mul_comm, map_mul, mul_apply_eq_comp, map_pow, Polynomial.aeval_X, hS_pow] at hEsol
    exact hEsol
  have hQ0' : E'.charPoly.coeff 0 ≠ 0 := by rw [hE'char]; exact hQ0
  obtain ⟨P, _, hP⟩ := E'.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits _) hQ0' hE'sol
  let s : Finset ℂ := E'.charPoly.roots.toFinset.filter fun θ ↦ P θ ≠ 0
  refine ⟨K₀ + d₀, s, P, ?_, ?_, ?_⟩
  · intro θ hθ hθ0
    have hmem : θ ∈ E'.charPoly.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hθ).1
    subst hθ0
    have hroot : E'.charPoly.IsRoot 0 := (Polynomial.mem_roots E'.charPoly_monic.ne_zero).mp hmem
    rw [Polynomial.coeff_zero_eq_eval_zero] at hQ0'
    exact hQ0' hroot.eq_zero
  · intro θ hθ
    exact (Finset.mem_filter.mp hθ).2
  · intro n
    have hn := hP n
    have heq : (u (n + (K₀ + d₀)) : ℂ) = uℂ (n + d₀) := by
      simp only [uℂ, Nat.add_assoc, Nat.add_comm d₀ K₀]
    rw [heq, hn]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro θ _ hns
    have hP0 : P θ = 0 := by
      by_contra hne
      exact hns (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [hP0]

private lemma expSum_unitCircle_not_tendsto_zero {s : Finset ℂ} (hs : s.Nonempty)
    (hnorm : ∀ z ∈ s, ‖z‖ = 1) {c : ℂ → ℂ} (hc : ∀ z ∈ s, c z ≠ 0) :
    ∃ δ > 0, ∀ K : ℕ, ∃ k ≥ K, δ ≤ ‖∑ z ∈ s, c z * z ^ k‖ := by
  obtain ⟨z₀, hz₀⟩ := hs
  let Q : ℂ[X] := ∏ z ∈ s.erase z₀, (Polynomial.X - Polynomial.C z)
  have hQz₀ : Q.eval z₀ ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun z hz ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
  have hQz : ∀ z ∈ s, z ≠ z₀ → Q.eval z = 0 := fun z hz hne ↦ by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hz⟩) (sub_self z)
  let δ₀ : ℝ := ‖c z₀ * Q.eval z₀‖
  have hδ₀ : 0 < δ₀ := norm_pos_iff.mpr (mul_ne_zero (hc z₀ hz₀) hQz₀)
  let M : ℝ := ∑ a ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff a‖
  have hMpos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hQcoeff : ∀ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a = 0 := fun a ha ↦
      norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hM0 a ha)
    have hQz0_zero : Q.eval z₀ = 0 := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_eq_zero fun a ha ↦ by rw [hQcoeff a ha, zero_mul]
    exact hQz₀ hQz0_zero
  refine ⟨δ₀ / M, div_pos hδ₀ hMpos, fun K ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hid : ∑ a ∈ Finset.range (Q.natDegree + 1),
      Q.coeff a * (∑ z ∈ s, c z * z ^ (K + a)) = c z₀ * z₀ ^ K * Q.eval z₀ := by
    have h1 : ∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * (∑ z ∈ s, c z * z ^ (K + a)) =
        ∑ z ∈ s, c z * z ^ K * ∑ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a * z ^ a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [pow_add]; ring
    rw [h1]
    have h2 : ∑ z ∈ s, c z * z ^ K * ∑ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a * z ^ a =
        ∑ z ∈ s, c z * z ^ K * Q.eval z :=
      Finset.sum_congr rfl fun z _ ↦ by rw [← Polynomial.eval_eq_sum_range]
    rw [h2]
    exact Finset.sum_eq_single z₀ (fun z hz hne ↦ by rw [hQz z hz hne, mul_zero])
      (fun h ↦ False.elim (h hz₀))
  have hnorm_id : ‖∑ a ∈ Finset.range (Q.natDegree + 1),
      Q.coeff a * (∑ z ∈ s, c z * z ^ (K + a))‖ = δ₀ := by
    rw [hid, show c z₀ * z₀ ^ K * Q.eval z₀ = (c z₀ * Q.eval z₀) * z₀ ^ K by ring,
      norm_mul, norm_pow, hnorm z₀ hz₀, one_pow, mul_one]
  have htri : δ₀ ≤ ∑ a ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff a‖ * ‖∑ z ∈ s, c z * z ^ (K + a)‖ := by
    rw [← hnorm_id]
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun a _ ↦ (norm_mul _ _).le
  have hstrict : ∑ a ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff a‖ * ‖∑ z ∈ s, c z * z ^ (K + a)‖ <
      ∑ a ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff a‖ * (δ₀ / M) := by
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hlt (K + a) (Nat.le_add_right K a)).le (norm_nonneg _)
    · obtain ⟨a, ha, ha_pos⟩ : ∃ a ∈ Finset.range (Q.natDegree + 1), 0 < ‖Q.coeff a‖ := by
        by_contra hnone
        push Not at hnone
        have hM0 : M ≤ 0 := Finset.sum_nonpos fun a ha ↦ hnone a ha
        linarith
      exact ⟨a, ha, mul_lt_mul_of_pos_left (hlt (K + a) (Nat.le_add_right K a)) ha_pos⟩
  have hrhs : ∑ a ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff a‖ * (δ₀ / M) = δ₀ := by
    rw [← Finset.sum_mul]
    change M * (δ₀ / M) = δ₀
    field_simp [hMpos.ne']
  linarith

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℕ → E) (l : ι → E)
    (hf : ∀ i ∈ s, Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rpow_mul_geom_zero (s : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ s * r ^ k) Filter.atTop (𝓝 0) := by
  by_cases hr : r = 0
  · subst hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [show k ≠ 0 by omega]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hb : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hrpos hr1)
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-Real.log r) hb).comp
      tendsto_natCast_atTop_atTop
    refine hlim.congr ?_
    intro k
    simp only [Function.comp_apply, neg_neg]
    rw [← Real.rpow_def_of_pos hrpos, Real.rpow_natCast]

private lemma norm_eval_natCast_le (P : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) :
    ‖P.eval (k : ℂ)‖ ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖) * (k : ℝ) ^ P.natDegree := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

private lemma tendsto_eval_div_pow_natDegree (P : ℂ[X]) :
    Tendsto (fun k : ℕ ↦ P.eval (k : ℂ) / (k : ℂ) ^ P.natDegree) Filter.atTop
      (𝓝 P.leadingCoeff) := by
  have hev : (fun k : ℕ ↦ P.eval (k : ℂ) / (k : ℂ) ^ P.natDegree) =ᶠ[Filter.atTop]
      fun k : ℕ ↦ P.leadingCoeff +
        ∑ j ∈ Finset.range P.natDegree, P.coeff j * ((k : ℂ)⁻¹) ^ (P.natDegree - j) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
      add_comm, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hk0)]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < P.natDegree := Finset.mem_range.mp hj
    rw [mul_div_assoc, inv_pow, ← div_eq_mul_inv]
    congr 1
    have hpow : (k : ℂ) ^ P.natDegree = (k : ℂ) ^ j * (k : ℂ) ^ (P.natDegree - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjlt.le]
    rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hk0), one_div]
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℂ)⁻¹)) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      have hreal : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [norm_inv, Complex.norm_natCast] using hreal
  have hsum : Tendsto (fun k : ℕ ↦
      ∑ j ∈ Finset.range P.natDegree, P.coeff j * ((k : ℂ)⁻¹) ^ (P.natDegree - j))
      Filter.atTop (𝓝 0) := by
    have h0 : (∑ _j ∈ Finset.range P.natDegree, (0 : ℂ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_sum_finset _ _ _ fun j hj ↦ ?_
    have hpos : 0 < P.natDegree - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    simpa [hpos.ne'] using tendsto_const_nhds.mul (hinv.pow (P.natDegree - j))
  simpa using tendsto_const_nhds.add hsum

private lemma tendsto_norm_eval_mul_pow_div_zero {P : ℂ[X]} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (D : ℕ) :
    Tendsto (fun k : ℕ ↦ ‖P.eval (k : ℂ)‖ * r ^ k / (k : ℝ) ^ D) Filter.atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ, 1 ≤ k →
      ‖P.eval (k : ℂ)‖ * r ^ k / (k : ℝ) ^ D ≤
        (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖) *
          ((k : ℝ) ^ (P.natDegree : ℝ) * r ^ k) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hP := norm_eval_natCast_le P hk
    have hden : 1 ≤ (k : ℝ) ^ D := one_le_pow₀ hk1
    calc ‖P.eval (k : ℂ)‖ * r ^ k / (k : ℝ) ^ D
        ≤ ‖P.eval (k : ℂ)‖ * r ^ k :=
            div_le_self (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k)) hden
      _ ≤ (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖) * (k : ℝ) ^ P.natDegree * r ^ k :=
          mul_le_mul_of_nonneg_right hP (pow_nonneg hr0 k)
      _ = _ := by rw [Real.rpow_natCast]; ring
  have hlim : Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖) * ((k : ℝ) ^ (P.natDegree : ℝ) * r ^ k))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_mul_geom_zero P.natDegree hr0 hr1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun k ↦ div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
      (pow_nonneg (Nat.cast_nonneg k) D)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact hbound k hk

private lemma expPoly_lower_of_nonempty {s : Finset ℂ} (hs : s.Nonempty)
    (hs0 : ∀ θ ∈ s, θ ≠ 0) {P : ℂ → ℂ[X]} (hP : ∀ θ ∈ s, P θ ≠ 0) :
    let R := s.sup' hs fun θ ↦ ‖θ‖
    let sR := s.filter fun θ ↦ ‖θ‖ = R
    let D := sR.sup' (by
      obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun θ ↦ ‖θ‖)
      exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩) fun θ ↦ (P θ).natDegree
    0 < R ∧ ∃ δ > 0, ∀ K : ℕ, ∃ k ≥ K,
      δ * R ^ k * (k : ℝ) ^ D ≤ ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖ := by
  intro R sR D
  have hsR : sR.Nonempty := by
    obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun θ ↦ ‖θ‖)
    exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩
  have hR : 0 < R := by
    obtain ⟨θ, hθ⟩ := hs
    exact lt_of_lt_of_le (norm_pos_iff.mpr (hs0 θ hθ)) (Finset.le_sup' (fun θ ↦ ‖θ‖) hθ)
  let sRD : Finset ℂ := sR.filter fun θ ↦ (P θ).natDegree = D
  have hsRD : sRD.Nonempty := by
    obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hsR (fun θ ↦ (P θ).natDegree)
    exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩
  let zSet : Finset ℂ := sRD.image fun θ ↦ θ / (R : ℂ)
  have hzSet : zSet.Nonempty := hsRD.image _
  have hzNorm : ∀ z ∈ zSet, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hz
    have hθR : ‖θ‖ = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1).2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, hθR, div_self hR.ne']
  let c : ℂ → ℂ := fun z ↦ (P (z * (R : ℂ))).leadingCoeff
  have hc : ∀ z ∈ zSet, c z ≠ 0 := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hz
    have hθs : θ ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1).1
    have hmul : θ / (R : ℂ) * (R : ℂ) = θ := div_mul_cancel₀ θ (Complex.ofReal_ne_zero.mpr hR.ne')
    simp only [c, hmul]
    exact Polynomial.leadingCoeff_ne_zero.mpr (hP θ hθs)
  obtain ⟨δ₀, hδ₀, hT⟩ := expSum_unitCircle_not_tendsto_zero hzSet hzNorm hc
  let T : ℕ → ℂ := fun k ↦ ∑ θ ∈ sRD, (P θ).leadingCoeff * (θ / (R : ℂ)) ^ k
  have hT_eq : ∀ k : ℕ, T k = ∑ z ∈ zSet, c z * z ^ k := by
    intro k
    symm
    refine Finset.sum_image (fun θ₁ _ θ₂ _ heq ↦ ?_) |>.trans ?_
    · have h := congrArg (· * (R : ℂ)) heq
      simpa [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')] using h
    · refine Finset.sum_congr rfl fun θ _ ↦ ?_
      simp [c, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
  have hlim : Tendsto (fun k : ℕ ↦
      (∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k) / ((R : ℂ) ^ k * (k : ℂ) ^ D) - T k)
      Filter.atTop (𝓝 0) := by
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        (∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k) / ((R : ℂ) ^ k * (k : ℂ) ^ D) - T k =
        ∑ θ ∈ s,
          ((P θ).eval (k : ℂ) * θ ^ k / ((R : ℂ) ^ k * (k : ℂ) ^ D) -
            if θ ∈ sRD then (P θ).leadingCoeff * (θ / (R : ℂ)) ^ k else 0) := by
      intro k _
      rw [Finset.sum_div, Finset.sum_sub_distrib]
      congr 1
      dsimp only [T]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))]
    have h0 : (∑ _θ ∈ s, (0 : ℂ)) = 0 := Finset.sum_const_zero
    refine Tendsto.congr'
      (by filter_upwards [eventually_ge_atTop 1] with k hk; exact (hsplit k hk).symm) ?_
    conv_rhs => rw [← h0]
    refine tendsto_sum_finset _ _ _ fun θ hθ ↦ ?_
    by_cases hθRD : θ ∈ sRD
    · simp only [hθRD, ↓reduceIte]
      have hdeg : (P θ).natDegree = D := (Finset.mem_filter.mp hθRD).2
      have hθR : ‖θ‖ = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hθRD).1).2
      have hnorm_unit : ‖θ / (R : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, hθR, div_self hR.ne']
      have hterm : (fun k : ℕ ↦
          (P θ).eval (k : ℂ) * θ ^ k / ((R : ℂ) ^ k * (k : ℂ) ^ D) -
            (P θ).leadingCoeff * (θ / (R : ℂ)) ^ k) =
          fun k : ℕ ↦ ((P θ).eval (k : ℂ) / (k : ℂ) ^ (P θ).natDegree - (P θ).leadingCoeff) *
            (θ / (R : ℂ)) ^ k := by
        ext k
        rw [hdeg, div_pow]
        ring
      rw [hterm]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsub : Tendsto (fun k : ℕ ↦
          (P θ).eval (k : ℂ) / (k : ℂ) ^ (P θ).natDegree - (P θ).leadingCoeff)
          Filter.atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_eval_div_pow_natDegree (P θ)).sub
            (tendsto_const_nhds (x := (P θ).leadingCoeff))
      have hnorm_sub : Tendsto (fun k : ℕ ↦
          ‖(P θ).eval (k : ℂ) / (k : ℂ) ^ (P θ).natDegree - (P θ).leadingCoeff‖)
          Filter.atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hsub
      simpa only [norm_mul, norm_pow, hnorm_unit, one_pow, mul_one] using hnorm_sub
    · simp only [hθRD, ↓reduceIte, sub_zero]
      by_cases hθR : θ ∈ sR
      · have hdeg : (P θ).natDegree < D :=
          lt_of_le_of_ne (Finset.le_sup' (fun θ ↦ (P θ).natDegree) hθR)
            (fun h ↦ hθRD (Finset.mem_filter.mpr ⟨hθR, h⟩))
        have hnormR : ‖θ‖ = R := (Finset.mem_filter.mp hθR).2
        have hnorm_unit : ‖θ / (R : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, hnormR, div_self hR.ne']
        have hdiv : Tendsto (fun k : ℕ ↦ (P θ).eval (k : ℂ) / (k : ℂ) ^ D) Filter.atTop (𝓝 0) := by
          have heq : (fun k : ℕ ↦ (P θ).eval (k : ℂ) / (k : ℂ) ^ D) =ᶠ[Filter.atTop]
              fun k : ℕ ↦ ((P θ).eval (k : ℂ) / (k : ℂ) ^ (P θ).natDegree) *
                ((k : ℂ)⁻¹) ^ (D - (P θ).natDegree) := by
            filter_upwards [eventually_ge_atTop 1] with k _
            rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le hdeg.le]
          refine Tendsto.congr' heq.symm ?_
          have hinv : Tendsto (fun k : ℕ ↦ ((k : ℂ)⁻¹)) Filter.atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr <| by
              have hreal : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
              simpa only [norm_inv, Complex.norm_natCast] using hreal
          have hpos : 0 < D - (P θ).natDegree := Nat.sub_pos_of_lt hdeg
          simpa [hpos.ne'] using
            (tendsto_eval_div_pow_natDegree (P θ)).mul (hinv.pow (D - (P θ).natDegree))
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hnorm_div : Tendsto (fun k : ℕ ↦ ‖(P θ).eval (k : ℂ) / (k : ℂ) ^ D‖)
            Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hdiv
        have hnorm_eq : (fun k : ℕ ↦ ‖(P θ).eval (k : ℂ) * θ ^ k / ((R : ℂ) ^ k * (k : ℂ) ^ D)‖) =
            fun k : ℕ ↦ ‖(P θ).eval (k : ℂ) / (k : ℂ) ^ D‖ := by
          ext k
          rw [show (P θ).eval (k : ℂ) * θ ^ k / ((R : ℂ) ^ k * (k : ℂ) ^ D) =
            ((P θ).eval (k : ℂ) / (k : ℂ) ^ D) * (θ / (R : ℂ)) ^ k by rw [div_pow]; ring,
            norm_mul, norm_pow, hnorm_unit, one_pow, mul_one]
        simpa only [hnorm_eq] using hnorm_div
      · have hltR : ‖θ‖ < R :=
          lt_of_le_of_ne (Finset.le_sup' (fun θ ↦ ‖θ‖) hθ)
            (fun h ↦ hθR (Finset.mem_filter.mpr ⟨hθ, h⟩))
        have hr0 : 0 ≤ ‖θ‖ / R := div_nonneg (norm_nonneg _) hR.le
        have hr1 : ‖θ‖ / R < 1 := (div_lt_one hR).mpr hltR
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hnorm_eq : (fun k : ℕ ↦ ‖(P θ).eval (k : ℂ) * θ ^ k / ((R : ℂ) ^ k * (k : ℂ) ^ D)‖) =
            fun k : ℕ ↦ ‖(P θ).eval (k : ℂ)‖ * (‖θ‖ / R) ^ k / (k : ℝ) ^ D := by
          ext k
          rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hR.le, Complex.norm_natCast, div_pow]
          ring
        rw [hnorm_eq]
        exact tendsto_norm_eval_mul_pow_div_zero hr0 hr1 D
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hlim |>.eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 2)))
  refine ⟨hR, δ₀ / 2, by positivity, fun K ↦ ?_⟩
  obtain ⟨k, hk, hkT⟩ := hT (max K (max K₁ 1))
  have hkK : K ≤ k := (le_max_left K _).trans hk
  have hkK₁ : K₁ ≤ k := ((le_max_left K₁ 1).trans (le_max_right K _)).trans hk
  have hk1 : 1 ≤ k := ((le_max_right K₁ 1).trans (le_max_right K _)).trans hk
  rw [← hT_eq k] at hkT
  have hdiff := hK₁ k hkK₁
  have hdiv_ge : δ₀ / 2 ≤
      ‖(∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k) / ((R : ℂ) ^ k * (k : ℂ) ^ D)‖ := by
    have htri := norm_le_norm_sub_add (T k)
      ((∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k) / ((R : ℂ) ^ k * (k : ℂ) ^ D))
    rw [norm_sub_rev] at htri
    linarith
  have hden_norm : ‖(R : ℂ) ^ k * (k : ℂ) ^ D‖ = R ^ k * (k : ℝ) ^ D := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_natCast]
  have hden_pos : 0 < R ^ k * (k : ℝ) ^ D :=
    mul_pos (pow_pos hR k) (pow_pos (Nat.cast_pos.mpr hk1) D)
  rw [norm_div, hden_norm, le_div_iff₀ hden_pos] at hdiv_ge
  exact ⟨k, hkK, by linarith⟩

private lemma expPoly_upper_linear {s : Finset ℂ} (hs : s.Nonempty)
    (P : ℂ → ℂ[X])
    (hR1 : s.sup' hs (fun θ ↦ ‖θ‖) ≤ 1)
    (hD1 : s.sup' hs (fun θ ↦ ‖θ‖) = 1 →
      ∀ θ ∈ s, ‖θ‖ = 1 → (P θ).natDegree ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖ ≤ C * (k : ℝ) := by
  have hterm : ∀ θ : s, ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ k : ℕ, 1 ≤ k →
      ‖(P θ.1).eval (k : ℂ) * θ.1 ^ k‖ ≤ Cθ * (k : ℝ) := by
    intro ⟨θ, hθ⟩
    have hθle : ‖θ‖ ≤ 1 := (Finset.le_sup' (fun θ ↦ ‖θ‖) hθ).trans hR1
    by_cases hθ1 : ‖θ‖ = 1
    · have hR_eq : s.sup' hs (fun θ ↦ ‖θ‖) = 1 := le_antisymm hR1 (by
        rw [← hθ1]; exact Finset.le_sup' (fun θ ↦ ‖θ‖) hθ)
      have hdeg : (P θ).natDegree ≤ 1 := hD1 hR_eq θ hθ hθ1
      refine ⟨‖(P θ).coeff 0‖ + ‖(P θ).coeff 1‖, by positivity, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [norm_mul, norm_pow, hθ1, one_pow, mul_one, Polynomial.eval_eq_sum_range]
      have hsum_le : ‖∑ j ∈ Finset.range ((P θ).natDegree + 1), (P θ).coeff j * (k : ℂ) ^ j‖ ≤
          ∑ j ∈ Finset.range 2, ‖(P θ).coeff j‖ * (k : ℝ) ^ j := by
        refine (norm_sum_le _ _).trans ?_
        have hsub : Finset.range ((P θ).natDegree + 1) ⊆ Finset.range 2 :=
          Finset.range_mono (by omega)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : ∑ j ∈ Finset.range 2, ‖(P θ).coeff j‖ * (k : ℝ) ^ j =
          ‖(P θ).coeff 0‖ * (k : ℝ) ^ 0 + ‖(P θ).coeff 1‖ * (k : ℝ) ^ 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
      calc ‖∑ j ∈ Finset.range ((P θ).natDegree + 1), (P θ).coeff j * (k : ℂ) ^ j‖
          ≤ ‖(P θ).coeff 0‖ * (k : ℝ) ^ 0 + ‖(P θ).coeff 1‖ * (k : ℝ) ^ 1 := hsum_le.trans h2.le
        _ ≤ ‖(P θ).coeff 0‖ * (k : ℝ) + ‖(P θ).coeff 1‖ * (k : ℝ) := by
            simp only [pow_zero, mul_one, pow_one]
            nlinarith [norm_nonneg ((P θ).coeff 0)]
        _ = (‖(P θ).coeff 0‖ + ‖(P θ).coeff 1‖) * (k : ℝ) := by ring
    · have hθlt : ‖θ‖ < 1 := lt_of_le_of_ne hθle hθ1
      have hlim : Tendsto (fun k : ℕ ↦ ‖(P θ).eval (k : ℂ) * θ ^ k‖) Filter.atTop (𝓝 0) := by
        have hbound : ∀ k : ℕ, 1 ≤ k → ‖(P θ).eval (k : ℂ) * θ ^ k‖ ≤
            (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
              ((k : ℝ) ^ ((P θ).natDegree : ℝ) * ‖θ‖ ^ k) := by
          intro k hk
          rw [norm_mul, norm_pow]
          have hP := norm_eval_natCast_le (P θ) hk
          calc ‖(P θ).eval (k : ℂ)‖ * ‖θ‖ ^ k
              ≤ ((∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
                  (k : ℝ) ^ (P θ).natDegree) * ‖θ‖ ^ k :=
                mul_le_mul_of_nonneg_right hP (pow_nonneg (norm_nonneg _) k)
            _ = _ := by rw [Real.rpow_natCast]; ring
        have hlim0 : Tendsto (fun k : ℕ ↦
            (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
              ((k : ℝ) ^ ((P θ).natDegree : ℝ) * ‖θ‖ ^ k)) Filter.atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_rpow_mul_geom_zero (P θ).natDegree (norm_nonneg _) hθlt)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact hbound k hk
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))
      let M₀ : ℝ := 1 + ∑ k ∈ Finset.range K, ‖(P θ).eval (k : ℂ) * θ ^ k‖
      refine ⟨M₀, by positivity, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hleM₀ : ‖(P θ).eval (k : ℂ) * θ ^ k‖ ≤ M₀ := by
        by_cases hkK : k < K
        · have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hkK
          have hle : ‖(P θ).eval (k : ℂ) * θ ^ k‖ ≤
              ∑ j ∈ Finset.range K, ‖(P θ).eval (j : ℂ) * θ ^ j‖ :=
            Finset.single_le_sum (f := fun j : ℕ ↦ ‖(P θ).eval (j : ℂ) * θ ^ j‖)
              (fun _ _ ↦ norm_nonneg _) hmem
          linarith
        · have hkge : K ≤ k := not_lt.mp hkK
          have h1 : ‖(P θ).eval (k : ℂ) * θ ^ k‖ < 1 := hK k hkge
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, ‖(P θ).eval (j : ℂ) * θ ^ j‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith
      calc ‖(P θ).eval (k : ℂ) * θ ^ k‖ ≤ M₀ := hleM₀
        _ ≤ M₀ * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
  choose Cfun hCnn hCbound using hterm
  refine ⟨∑ θ ∈ s.attach, Cfun θ, Finset.sum_nonneg fun θ _ ↦ hCnn θ, fun k hk ↦ ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach s (fun θ ↦ ‖(P θ).eval (k : ℂ) * θ ^ k‖)]
  exact Finset.sum_le_sum fun θ _ ↦ hCbound θ k hk

private lemma expPoly_sq_mul_tendsto_zero {s : Finset ℂ} (hs : s.Nonempty)
    (P : ℂ → ℂ[X]) (hRlt : s.sup' hs (fun θ ↦ ‖θ‖) < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖)
      Filter.atTop (𝓝 0) := by
  have hterm : ∀ θ ∈ s, Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ 2 * ‖(P θ).eval (k : ℂ) * θ ^ k‖) Filter.atTop (𝓝 0) := by
    intro θ hθ
    have hθlt : ‖θ‖ < 1 := lt_of_le_of_lt (Finset.le_sup' (fun θ ↦ ‖θ‖) hθ) hRlt
    have hbound : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ 2 * ‖(P θ).eval (k : ℂ) * θ ^ k‖ ≤
        (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
          ((k : ℝ) ^ (((P θ).natDegree + 2 : ℕ) : ℝ) * ‖θ‖ ^ k) := by
      intro k hk
      rw [norm_mul, norm_pow]
      have hP := norm_eval_natCast_le (P θ) hk
      calc (k : ℝ) ^ 2 * (‖(P θ).eval (k : ℂ)‖ * ‖θ‖ ^ k)
          ≤ (k : ℝ) ^ 2 *
              (((∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
                (k : ℝ) ^ (P θ).natDegree) * ‖θ‖ ^ k) := by
            gcongr
        _ = (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
              ((k : ℝ) ^ (((P θ).natDegree + 2 : ℕ) : ℝ) * ‖θ‖ ^ k) := by
            rw [Real.rpow_natCast, pow_add]; ring
    have hlim0 : Tendsto (fun k : ℕ ↦
        (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖) *
          ((k : ℝ) ^ (((P θ).natDegree + 2 : ℕ) : ℝ) * ‖θ‖ ^ k)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_rpow_mul_geom_zero ((P θ).natDegree + 2) (norm_nonneg _) hθlt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hbound k hk
  have hsum : Tendsto (fun k : ℕ ↦
      ∑ θ ∈ s, (k : ℝ) ^ 2 * ‖(P θ).eval (k : ℂ) * θ ^ k‖) Filter.atTop (𝓝 0) := by
    have h0 : (∑ _θ ∈ s, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    exact tendsto_sum_finset _ _ _ hterm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)) ?_
  refine Eventually.of_forall fun k ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)

private lemma expPoly_R_le_one_of_rpow_bound {s : Finset ℂ} (hs : s.Nonempty)
    (hs0 : ∀ θ ∈ s, θ ≠ 0) {P : ℂ → ℂ[X]} (hP : ∀ θ ∈ s, P θ ≠ 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₀_bound : ∀ n : ℕ, 1 ≤ n →
      ‖∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n‖ ≤ C₀ * (n : ℝ) ^ (3 / 2 : ℝ)) :
    s.sup' hs (fun θ ↦ ‖θ‖) ≤ 1 := by
  obtain ⟨hRpos, δ, hδ, hlow⟩ := expPoly_lower_of_nonempty hs hs0 hP
  let R : ℝ := s.sup' hs fun θ ↦ ‖θ‖
  let sR := s.filter fun θ ↦ ‖θ‖ = R
  have hsR : sR.Nonempty := by
    obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun θ ↦ ‖θ‖)
    exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩
  let D : ℕ := sR.sup' hsR fun θ ↦ (P θ).natDegree
  by_contra hRgt
  have hRgt1 : 1 < R := not_le.mp hRgt
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / R ^ n) Filter.atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / R ^ n) =
        fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (R⁻¹) ^ n := by
      ext n; rw [div_eq_mul_inv, inv_pow]
    rw [heq]
    exact tendsto_rpow_mul_geom_zero (3 / 2 : ℝ) (inv_nonneg.mpr hRpos.le)
      (inv_lt_one_of_one_lt₀ hRgt1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (div_pos hδ (add_pos_of_nonneg_of_pos hC₀ one_pos))))
  obtain ⟨k, hk, hk_low⟩ := hlow (max K₀ 1)
  have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
  have hkK₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk
  have hlt := hK₀ k hkK₀
  have hk_up := hC₀_bound k hk1
  have hkD : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk1)
  have hRpow : 0 < R ^ k := pow_pos hRpos k
  have hstep1 : δ * R ^ k ≤ C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := by
    calc δ * R ^ k ≤ δ * R ^ k * (k : ℝ) ^ D :=
          le_mul_of_one_le_right (mul_nonneg hδ.le hRpow.le) hkD
      _ ≤ ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖ := hk_low
      _ ≤ C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := hk_up
  have hstep2 : δ ≤ C₀ * ((k : ℝ) ^ (3 / 2 : ℝ) / R ^ k) := by
    rw [mul_div_assoc', le_div_iff₀ hRpow]; linarith
  have hstep3 : C₀ * ((k : ℝ) ^ (3 / 2 : ℝ) / R ^ k) < δ := by
    calc C₀ * ((k : ℝ) ^ (3 / 2 : ℝ) / R ^ k)
        ≤ C₀ * (δ / (C₀ + 1)) := by
          gcongr
      _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos hC₀ one_pos)]
          nlinarith
  linarith

private lemma sin_seq_not_tendsto_zero_of_ne (a d : ℝ)
    (hne : ∃ k : ℕ, Real.sin (a + (k : ℝ) * d) ≠ 0) :
    ∃ c > 0, ∀ K : ℕ, ∃ k ≥ K, c ≤ |Real.sin (a + (k : ℝ) * d)| := by
  by_contra hnot
  push Not at hnot
  have hlim : Tendsto (fun k : ℕ ↦ Real.sin (a + (k : ℝ) * d)) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := hnot ε hε
      exact ⟨K, fun k hk ↦ by
        simpa only [Real.norm_eq_abs, Real.dist_eq, sub_zero, abs_abs] using hK k hk⟩
  by_cases hsd : Real.sin d = 0
  · have hcosd : |Real.cos d| = 1 := by
      have hsq : Real.cos d ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq d
        rw [hsd] at h
        linarith
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    have hconst : ∀ k : ℕ, |Real.sin (a + (k : ℝ) * d)| = |Real.sin a| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add, hsd,
            mul_zero, add_zero, abs_mul, hcosd, mul_one, ih]
    obtain ⟨k₀, hk₀⟩ := hne
    have hpos : 0 < |Real.sin a| := by
      rw [← hconst k₀]
      exact abs_pos.mpr hk₀
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (|Real.sin a| / 2) (by positivity)
    have hlt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, hconst K] at hlt
    linarith
  · have hlim_succ : Tendsto (fun k : ℕ ↦ Real.sin (a + ((k + 1 : ℕ) : ℝ) * d))
        Filter.atTop (𝓝 0) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hcos_lim : Tendsto (fun k : ℕ ↦ Real.cos (a + (k : ℝ) * d)) Filter.atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ Real.cos (a + (k : ℝ) * d)) =
          fun k : ℕ ↦ (Real.sin (a + ((k + 1 : ℕ) : ℝ) * d) -
            Real.cos d * Real.sin (a + (k : ℝ) * d)) / Real.sin d := by
        ext k
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add]
        field_simp [hsd]; ring
      rw [heq]
      simpa using ((hlim_succ.sub (tendsto_const_nhds.mul hlim)).div_const (Real.sin d))
    have h1 := (hlim.pow 2).add (hcos_lim.pow 2)
    simp only [Real.sin_sq_add_cos_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Levin's benchmark function `f_2` cannot satisfy a linear recurrence with constant coefficients
on any positive-step arithmetic progression `{a + k * d}_{k ≥ 0}` (`d > 0`), even eventually
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_sample_not_eventually_const_recurrence (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ¬ ∃ (m : ℕ) (p : Fin m → ℝ),
      ∀ᶠ k in Filter.atTop,
        levinSampleSeq levinTestFun2 a d (k + m) =
          ∑ i : Fin m, p i * levinSampleSeq levinTestFun2 a d (k + i.1) := by
  rintro ⟨m, p, hrec⟩
  obtain ⟨K, s, P, hs0, hP, hE⟩ := eventually_const_recurrence_eq_expPoly hrec
  let a' : ℝ := a + (K : ℝ) * d
  have hfE : ∀ n : ℕ, (levinTestFun2 (a' + (n : ℝ) * d) : ℂ) =
      ∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n := fun n ↦ by
    have hn := hE n
    have harg : a + ((n + K : ℕ) : ℝ) * d = a' + (n : ℝ) * d := by
      simp only [a', Nat.cast_add]; ring
    simpa only [levinSampleSeq_apply, harg] using hn
  have hnorm_eq : ∀ n : ℕ, |levinTestFun2 (a' + (n : ℝ) * d)| =
      ‖∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n‖ := fun n ↦ by
    rw [← hfE n, Complex.norm_real, Real.norm_eq_abs]
  have hupper_f2 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      |levinTestFun2 (a' + (n : ℝ) * d)| ≤ C₀ * (n : ℝ) ^ (3 / 2 : ℝ) := by
    let K₀ : ℕ := Nat.ceil (max 1 ((1 - a') / d))
    have hpos_of_ge : ∀ n : ℕ, K₀ ≤ n → 0 ≤ a' + (n : ℝ) * d := by
      intro n hn
      have h1 : (1 - a') / d ≤ (n : ℝ) :=
        (le_max_right 1 ((1 - a') / d)).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
      have h2 := (div_le_iff₀ hd).mp h1
      linarith
    have hmax_tail : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ n : ℕ, 1 ≤ n → n < K₀ →
        |levinTestFun2 (a' + (n : ℝ) * d)| ≤ M₀ := by
      refine ⟨∑ n ∈ Finset.range K₀, |levinTestFun2 (a' + (n : ℝ) * d)|,
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n _ hnK ↦ ?_⟩
      exact Finset.single_le_sum (f := fun j : ℕ ↦ |levinTestFun2 (a' + (j : ℝ) * d)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hnK)
    obtain ⟨M₀, hM₀, hM₀_bound⟩ := hmax_tail
    let C₀ : ℝ := max M₀ (5 + (|a'| + d) ^ (3 / 2 : ℝ))
    refine ⟨C₀, le_trans hM₀ (le_max_left _ _), fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hnK : n < K₀
    · calc |levinTestFun2 (a' + (n : ℝ) * d)| ≤ M₀ := hM₀_bound n hn hnK
        _ ≤ C₀ := le_max_left _ _
        _ ≤ C₀ * (n : ℝ) ^ (3 / 2 : ℝ) :=
            le_mul_of_one_le_right (le_trans hM₀ (le_max_left _ _))
              (Real.one_le_rpow hn1 (by norm_num))
    · have hnn : 0 ≤ a' + (n : ℝ) * d := hpos_of_ge n (not_lt.mp hnK)
      have hle : a' + (n : ℝ) * d ≤ (|a'| + d) * (n : ℝ) := by
        calc a' + (n : ℝ) * d ≤ |a'| + (n : ℝ) * d := add_le_add_left (le_abs_self a') _
          _ ≤ |a'| * (n : ℝ) + d * (n : ℝ) := by
              nlinarith [abs_nonneg a', hn1]
          _ = (|a'| + d) * (n : ℝ) := by ring
      have hterm1 : |5 * Real.cos (2 * (a' + (n : ℝ) * d)) / ((a' + (n : ℝ) * d) ^ 2 + 1)| ≤ 5 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5),
          abs_of_pos (by positivity : 0 < (a' + (n : ℝ) * d) ^ 2 + 1)]
        calc 5 * |Real.cos (2 * (a' + (n : ℝ) * d))| / ((a' + (n : ℝ) * d) ^ 2 + 1)
            ≤ 5 * 1 / 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · linarith [sq_nonneg (a' + (n : ℝ) * d)]
          _ = 5 := by norm_num
      have hterm2 : |(a' + (n : ℝ) * d) ^ (3 / 2 : ℝ) * Real.sin (a' + (n : ℝ) * d)| ≤
          (|a'| + d) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _)]
        calc (a' + (n : ℝ) * d) ^ (3 / 2 : ℝ) * |Real.sin (a' + (n : ℝ) * d)|
            ≤ (a' + (n : ℝ) * d) ^ (3 / 2 : ℝ) * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ ≤ ((|a'| + d) * (n : ℝ)) ^ (3 / 2 : ℝ) := by
              rw [mul_one]
              exact Real.rpow_le_rpow hnn hle (by norm_num)
          _ = (|a'| + d) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
      calc |levinTestFun2 (a' + (n : ℝ) * d)|
          ≤ |5 * Real.cos (2 * (a' + (n : ℝ) * d)) / ((a' + (n : ℝ) * d) ^ 2 + 1)| +
              |(a' + (n : ℝ) * d) ^ (3 / 2 : ℝ) * Real.sin (a' + (n : ℝ) * d)| := by
            rw [levinTestFun2_apply]; exact abs_add_le _ _
        _ ≤ 5 + (|a'| + d) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := add_le_add hterm1 hterm2
        _ ≤ 5 * (n : ℝ) ^ (3 / 2 : ℝ) + (|a'| + d) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
            gcongr
            exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hn1 (by norm_num))
        _ = (5 + (|a'| + d) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) := by ring
        _ ≤ C₀ * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr; exact le_max_right _ _
  have hE_linear : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n‖ ≤ C₁ * (n : ℝ) := by
    by_cases hs : s.Nonempty
    · obtain ⟨C₀, hC₀, hC₀_bound⟩ := hupper_f2
      obtain ⟨hRpos, δ, hδ, hlow⟩ := expPoly_lower_of_nonempty hs hs0 hP
      let R : ℝ := s.sup' hs fun θ ↦ ‖θ‖
      let sR := s.filter fun θ ↦ ‖θ‖ = R
      have hsR : sR.Nonempty := by
        obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun θ ↦ ‖θ‖)
        exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩
      let D : ℕ := sR.sup' hsR fun θ ↦ (P θ).natDegree
      have hR1 : R ≤ 1 := expPoly_R_le_one_of_rpow_bound hs hs0 hP hC₀
        (fun n hn ↦ by rw [← hnorm_eq n]; exact hC₀_bound n hn)
      have hD1 : R = 1 → ∀ θ ∈ s, ‖θ‖ = 1 → (P θ).natDegree ≤ 1 := by
        intro hReq θ hθ hθ1
        by_contra hDgt
        have hθsR : θ ∈ sR := Finset.mem_filter.mpr ⟨hθ, hθ1.trans hReq.symm⟩
        have hDge2 : 2 ≤ D := le_trans (by omega : 2 ≤ (P θ).natDegree)
          (Finset.le_sup' (fun θ ↦ (P θ).natDegree) hθsR)
        obtain ⟨k, hk, hk_low⟩ := hlow (max 1 (Nat.ceil ((C₀ + 1) / δ) ^ 2 + 1))
        have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
        have hk_up := hC₀_bound k hk1
        rw [hnorm_eq k] at hk_up
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hpow_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ D :=
          pow_le_pow_right₀ (by exact_mod_cast hk1) hDge2
        have hR1_pow : R ^ k = 1 := by rw [hReq, one_pow]
        have hkrpow : (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hkpos]
          norm_num
        have hstep1 : δ * (k : ℝ) ^ 2 ≤ C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := by
          calc δ * (k : ℝ) ^ 2 ≤ δ * R ^ k * (k : ℝ) ^ D := by
                rw [hR1_pow, mul_one]; exact mul_le_mul_of_nonneg_left hpow_ge hδ.le
            _ ≤ ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖ := hk_low
            _ ≤ C₀ * (k : ℝ) ^ (3 / 2 : ℝ) := hk_up
        have hsqrt : (C₀ + 1) / δ < Real.sqrt (k : ℝ) := by
          have hbig : ((C₀ + 1) / δ) ^ 2 < (k : ℝ) := by
            have hceil : (Nat.ceil ((C₀ + 1) / δ) : ℝ) ^ 2 < (k : ℝ) := by
              have hle : Nat.ceil ((C₀ + 1) / δ) ^ 2 + 1 ≤ k :=
                (le_max_right _ _).trans hk
              exact_mod_cast Nat.lt_of_succ_le hle
            have hle_ceil : (C₀ + 1) / δ ≤ Nat.ceil ((C₀ + 1) / δ) := Nat.le_ceil _
            have hsq_le : ((C₀ + 1) / δ) ^ 2 ≤ (Nat.ceil ((C₀ + 1) / δ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle_ceil 2
            linarith
          exact (Real.lt_sqrt (by positivity)).mpr hbig
        have hk32 : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hkpos _
        have hstep2 : (C₀ + 1) * (k : ℝ) ^ (3 / 2 : ℝ) < δ * (k : ℝ) ^ 2 := by
          rw [← hkrpow]
          calc (C₀ + 1) * (k : ℝ) ^ (3 / 2 : ℝ) =
                δ * ((C₀ + 1) / δ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
                field_simp [hδ.ne']
            _ < δ * Real.sqrt (k : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
                gcongr
            _ = δ * ((k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (k : ℝ)) := by ring
        linarith
      exact expPoly_upper_linear hs P hR1 hD1
    · refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  by_cases hsin : ∃ k : ℕ, Real.sin (a' + (k : ℝ) * d) ≠ 0
  · obtain ⟨c, hc, hsin_inf⟩ := sin_seq_not_tendsto_zero_of_ne a' d hsin
    obtain ⟨C₁, hC₁, hE_up⟩ := hE_linear
    let X₀ : ℝ := max 1 ((10 / c) ^ (2 / 3 : ℝ))
    let B : ℝ := max (max ((X₀ - a') / d) (2 * |a'| / d))
      ((2 * (C₁ + 1) / (c * (d / 2) ^ (3 / 2 : ℝ))) ^ 2)
    obtain ⟨k, hk, hsink⟩ := hsin_inf (max 1 (Nat.ceil B + 1))
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkB : B < (k : ℝ) := by
      have hceil : B ≤ Nat.ceil B := Nat.le_ceil B
      have hsucc : Nat.ceil B + 1 ≤ k := (le_max_right _ _).trans hk
      have hlt : (Nat.ceil B : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hsucc
      linarith
    have harg_geX₀ : X₀ ≤ a' + (k : ℝ) * d := by
      have h1 : (X₀ - a') / d < (k : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hkB
      have h2 := (div_lt_iff₀ hd).mp h1
      linarith
    have harg_ge1 : 1 ≤ a' + (k : ℝ) * d := le_trans (le_max_left _ _) harg_geX₀
    have harg_gt0 : 0 < a' + (k : ℝ) * d := by linarith
    have harg_half : (d / 2) * (k : ℝ) ≤ a' + (k : ℝ) * d := by
      have h1 : 2 * |a'| / d < (k : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hkB
      have h2 := (div_lt_iff₀ hd).mp h1
      linarith [neg_abs_le a']
    have htail_le : |5 * Real.cos (2 * (a' + (k : ℝ) * d)) / ((a' + (k : ℝ) * d) ^ 2 + 1)| ≤ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5),
        abs_of_pos (by positivity : 0 < (a' + (k : ℝ) * d) ^ 2 + 1)]
      calc 5 * |Real.cos (2 * (a' + (k : ℝ) * d))| / ((a' + (k : ℝ) * d) ^ 2 + 1)
          ≤ 5 * 1 / 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · linarith [sq_nonneg (a' + (k : ℝ) * d)]
        _ = 5 := by norm_num
    have hmain_ge : c * (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) ≤
        |(a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) * Real.sin (a' + (k : ℝ) * d)| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg harg_gt0.le _)]
      nlinarith [Real.rpow_pos_of_pos harg_gt0 (3 / 2 : ℝ)]
    have h5_le : 5 ≤ (c / 2) * (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) := by
      have h10c : 0 < 10 / c := by positivity
      have hle_10 : (10 / c) ^ (2 / 3 : ℝ) ≤ a' + (k : ℝ) * d :=
        le_trans (le_max_right _ _) harg_geX₀
      have hrpow : 10 / c ≤ (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) := by
        calc 10 / c = (10 / c) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by norm_num
          _ = ((10 / c) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_mul h10c.le _ _
          _ ≤ (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle_10 (by norm_num)
      have hmul : (c / 2) * (10 / c) = 5 := by field_simp [hc.ne']; norm_num
      nlinarith
    have hf2_low :
        (c / 2) * (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) ≤ |levinTestFun2 (a' + (k : ℝ) * d)| := by
      rw [levinTestFun2_apply]
      rw [add_comm (5 * Real.cos (2 * (a' + (k : ℝ) * d)) / ((a' + (k : ℝ) * d) ^ 2 + 1))]
      have htri := abs_sub_abs_le_abs_sub
        ((a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) * Real.sin (a' + (k : ℝ) * d))
        (-(5 * Real.cos (2 * (a' + (k : ℝ) * d)) / ((a' + (k : ℝ) * d) ^ 2 + 1)))
      rw [sub_neg_eq_add, abs_neg] at htri
      linarith
    have hsqrt : 2 * (C₁ + 1) / (c * (d / 2) ^ (3 / 2 : ℝ)) < Real.sqrt (k : ℝ) := by
      have hbig : (2 * (C₁ + 1) / (c * (d / 2) ^ (3 / 2 : ℝ))) ^ 2 < (k : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hkB
      exact (Real.lt_sqrt (by positivity)).mpr hbig
    have hk_rpow : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num]
      rw [Real.rpow_add hkpos, Real.rpow_one]
    have hpow_half : (d / 2) ^ (3 / 2 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) := by
      rw [← hk_rpow, ← Real.mul_rpow (by positivity) hkpos.le]
      exact Real.rpow_le_rpow (by positivity) harg_half (by norm_num)
    have hgt_C1 : C₁ * (k : ℝ) < (c / 2) * (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) := by
      have hd32 : 0 < c * (d / 2) ^ (3 / 2 : ℝ) := by positivity
      have h1 : (C₁ + 1) * (k : ℝ) <
          (c / 2) * ((d / 2) ^ (3 / 2 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))) := by
        have h2 : 2 * (C₁ + 1) < c * (d / 2) ^ (3 / 2 : ℝ) * Real.sqrt (k : ℝ) := by
          rw [mul_comm (c * (d / 2) ^ (3 / 2 : ℝ)) (Real.sqrt (k : ℝ))]
          exact (div_lt_iff₀ hd32).mp hsqrt
        nlinarith [hkpos]
      have h3 : (c / 2) * ((d / 2) ^ (3 / 2 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))) ≤
          (c / 2) * (a' + (k : ℝ) * d) ^ (3 / 2 : ℝ) := by gcongr
      nlinarith [hkpos]
    have hk_up := hE_up k hk1
    rw [← hnorm_eq k] at hk_up
    linarith
  · push Not at hsin
    have hf2_eq : ∀ n : ℕ, levinTestFun2 (a' + (n : ℝ) * d) = 5 / ((a' + (n : ℝ) * d) ^ 2 + 1) := by
      intro n
      have hcos : Real.cos (2 * (a' + (n : ℝ) * d)) = 1 := by
        have hsq : Real.cos (a' + (n : ℝ) * d) ^ 2 = 1 := by
          have h := Real.sin_sq_add_cos_sq (a' + (n : ℝ) * d)
          rw [hsin n] at h
          linarith
        simp [Real.cos_two_mul', hsq, hsin n]
      simp [levinTestFun2_apply, hsin n, hcos]
    by_cases hs : s.Nonempty
    · obtain ⟨hRpos, δ, hδ, hlow⟩ := expPoly_lower_of_nonempty hs hs0 hP
      let R : ℝ := s.sup' hs fun θ ↦ ‖θ‖
      by_cases hR1 : R = 1
      · have hlim :
            Tendsto (fun n : ℕ ↦ 5 / ((a' + (n : ℝ) * d) ^ 2 + 1)) Filter.atTop (𝓝 0) := by
          have hinf :
              Tendsto (fun n : ℕ ↦ (a' + (n : ℝ) * d) ^ 2 + 1) Filter.atTop Filter.atTop := by
            have hlin : Tendsto (fun n : ℕ ↦ a' + (n : ℝ) * d) Filter.atTop Filter.atTop :=
              tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
            exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hlin).atTop_add
              tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hinf
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          (hlim.eventually (Iio_mem_nhds (by positivity : 0 < δ)))
        obtain ⟨k, hk, hk_low⟩ := hlow (max K₀ 1)
        have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
        have hkK₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk
        let sR := s.filter fun θ ↦ ‖θ‖ = R
        have hsR : sR.Nonempty := by
          obtain ⟨θ, hθ, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun θ ↦ ‖θ‖)
          exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hmax.symm⟩⟩
        let D : ℕ := sR.sup' hsR fun θ ↦ (P θ).natDegree
        have hkD : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk1)
        have hRpow : R ^ k = 1 := by rw [hR1, one_pow]
        have hlow' : δ ≤ ‖∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k‖ := by
          calc δ = δ * 1 * 1 := by ring
            _ ≤ δ * R ^ k * (k : ℝ) ^ D := by
                simp only [hRpow, mul_one]; exact le_mul_of_one_le_right hδ.le hkD
            _ ≤ _ := hk_low
        rw [← hnorm_eq k, hf2_eq k, abs_of_pos (by positivity)] at hlow'
        linarith [hK₀ k hkK₀]
      · obtain ⟨C₀, hC₀, hC₀_bound⟩ := hupper_f2
        have hRle : R ≤ 1 := expPoly_R_le_one_of_rpow_bound hs hs0 hP hC₀
          (fun n hn ↦ by rw [← hnorm_eq n]; exact hC₀_bound n hn)
        have hRlt : R < 1 := lt_of_le_of_ne hRle hR1
        have hlimE := expPoly_sq_mul_tendsto_zero hs P hRlt
        have hlimF : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |levinTestFun2 (a' + (n : ℝ) * d)|)
            Filter.atTop (𝓝 (5 / d ^ 2)) := by
          have heq : (fun n : ℕ ↦ (n : ℝ) ^ 2 * |levinTestFun2 (a' + (n : ℝ) * d)|) =ᶠ[Filter.atTop]
              fun n : ℕ ↦ 5 / ((a' * (n : ℝ)⁻¹ + d) ^ 2 + ((n : ℝ)⁻¹) ^ 2) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hf2_eq n, abs_of_pos (by positivity)]
            field_simp [hn0]
          refine Tendsto.congr' heq.symm ?_
          have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hden : Tendsto (fun n : ℕ ↦ (a' * (n : ℝ)⁻¹ + d) ^ 2 + ((n : ℝ)⁻¹) ^ 2)
              Filter.atTop (𝓝 (d ^ 2)) := by
            simpa using (((tendsto_const_nhds.mul hinv).add tendsto_const_nhds).pow 2).add
              (hinv.pow 2)
          exact tendsto_const_nhds.div hden (pow_ne_zero 2 hd.ne')
        have heq_seq : (fun n : ℕ ↦ (n : ℝ) ^ 2 * |levinTestFun2 (a' + (n : ℝ) * d)|) =
            fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖∑ θ ∈ s, (P θ).eval (n : ℂ) * θ ^ n‖ := by
          ext n; rw [hnorm_eq n]
        rw [heq_seq] at hlimF
        have h5d : (0 : ℝ) = 5 / d ^ 2 := tendsto_nhds_unique hlimE hlimF
        exact (div_pos (by norm_num) (sq_pos_of_pos hd)).ne h5d
    · have hs0_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have h0 := hnorm_eq 0
      simp only [hs0_eq, Finset.sum_empty, norm_zero, hf2_eq 0] at h0
      have hpos : 0 < |5 / ((a' + (0 : ℕ) * d) ^ 2 + 1)| := abs_pos.mpr (by positivity)
      linarith

/-- Unit-step specialization (`a = 0, d = 1`) of
`levinTestFun2_sample_not_eventually_const_recurrence`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_unitStep_not_const_recurrence :
    ¬ ∃ (m : ℕ) (p : Fin m → ℝ),
      ∀ᶠ k in Filter.atTop,
        levinSampleSeq levinTestFun2 0 1 (k + m) =
          ∑ i : Fin m, p i * levinSampleSeq levinTestFun2 0 1 (k + i.1) :=
  levinTestFun2_sample_not_eventually_const_recurrence 0 one_pos

/-- Levin's benchmark function `f_2` satisfies no stride-`n` constant-coefficient prediction model
`SatisfiesConstStrideModel` on `{a + i * d}_{i ∈ ℤ}` for any `0 < n` and `0 < d`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_not_satisfiesConstStrideModel (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ¬ ∃ (m n : ℕ) (_ : 0 < n) (p : Fin m → ℝ),
      SatisfiesConstStrideModel m n p (fun i : ℤ ↦ levinTestFun2 (a + (i : ℝ) * d)) := by
  rintro ⟨m, n, hn, p, hp⟩
  refine levinTestFun2_sample_not_eventually_const_recurrence a
    (mul_pos (Nat.cast_pos.mpr hn) hd) ⟨m, p, Eventually.of_forall fun k ↦ ?_⟩
  have hrec := hp (((k + m : ℕ) : ℤ) * (n : ℤ))
  have harg_lhs : a + ((((k + m : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ) * d =
      a + ((k + m : ℕ) : ℝ) * ((n : ℝ) * d) := by
    push_cast; ring
  have harg_rhs : ∀ i : Fin m,
      a + ((((k + m : ℕ) : ℤ) * (n : ℤ) - ((m - i.val : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ) * d =
        a + ((k + i.val : ℕ) : ℝ) * ((n : ℝ) * d) := fun i ↦ by
    have hi : i.val ≤ m := i.isLt.le
    have hnat : ((k + m : ℕ) : ℤ) - ((m - i.val : ℕ) : ℤ) = ((k + i.val : ℕ) : ℤ) := by omega
    have hmul : (((k + m : ℕ) : ℤ) * (n : ℤ) - ((m - i.val : ℕ) : ℤ) * (n : ℤ)) =
        ((k + i.val : ℕ) : ℤ) * (n : ℤ) := by
      calc (((k + m : ℕ) : ℤ) * (n : ℤ) - ((m - i.val : ℕ) : ℤ) * (n : ℤ))
          = ((((k + m : ℕ) : ℤ) - ((m - i.val : ℕ) : ℤ))) * (n : ℤ) := by ring
        _ = ((k + i.val : ℕ) : ℤ) * (n : ℤ) := by rw [hnat]
    rw [hmul]; push_cast; ring
  simp only [levinSampleSeq_apply]
  dsimp only at hrec
  rw [← harg_lhs, hrec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [harg_rhs i]

/-- Levin's benchmark function `f_2` satisfies no `SatisfiesVaryingModel` with constant
coefficients (`constVariation`) on `gridPoint a h` for any `0 < n` and `0 < h`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_not_satisfiesVaryingModel_constVariation (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ ∃ (m n : ℕ) (_ : 0 < n) (p q : Fin m → ℝ) (qLead : ℝ),
      SatisfiesVaryingModel a h constVariation m n p q qLead
        (fun i : ℤ ↦ levinTestFun2 (gridPoint a h i)) := by
  rintro ⟨m, n, hn, p, q, qLead, hp⟩
  rw [satisfiesVaryingModel_constVariation_iff_constStride] at hp
  exact levinTestFun2_not_satisfiesConstStrideModel a hh ⟨m, n, hn, p, hp⟩

/-- Levin's benchmark function `f_2` cannot satisfy a continuous constant-coefficient linear
difference relation on `[0, ∞)` for any positive step `d > 0`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_not_continuous_const_model :
    ¬ ∃ (m : ℕ) (d : ℝ) (_ : 0 < d) (p : Fin m → ℝ),
      ∀ x : ℝ, 0 ≤ x →
        levinTestFun2 (x + (m : ℝ) * d) =
          ∑ i : Fin m, p i * levinTestFun2 (x + (i.1 : ℝ) * d) := by
  rintro ⟨m, d, hd, p, hp⟩
  refine levinTestFun2_sample_not_eventually_const_recurrence 0 hd
    ⟨m, p, Eventually.of_forall fun k ↦ ?_⟩
  have h := hp ((k : ℝ) * d) (mul_nonneg (Nat.cast_nonneg k) hd.le)
  simpa only [levinSampleSeq_apply, zero_add, Nat.cast_add, add_mul] using h

end Papers.arxiv_2410_09423
