module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.DirichletExamples
public import Papers.arxiv_2411_11425.ProductForm
public import TauCeti.Probability.Distributions.OrderStatistic.Joint
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Order Statistic Spatial Markov Examples and Source-Gap Counterexamples

Formalization of Examples 2.3, 4.8, and 4.9, canonical `TauCeti.Probability` order-statistic
laws, and source-gap counterexamples from Sections 2 and 4 of Frank Redig and Berend van Tol,
*"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.uniformOrderStatFamily`: uniform order-statistics $n$-site density
  family, its marginals, conditional densities, two-sided Markov property, symmetry, and recursion
  factors (`dirichletFactorF_one`, `dirichletFactorG_one`, `dirichletFactorH_one`).
* `Papers.arxiv_2411_11425.map_orderStatistics_pi_uniformMeasure_Ioo`,
  `Papers.arxiv_2411_11425.hasLaw_orderStatistics_iid_uniformMeasure_Ioo`: canonical
  `TauCeti.Probability` law bridges identifying sorted i.i.d. `uniformMeasure a b` samples with
  `siteMeasure uniformOrderStatFamily n a b` for `a < b`.
* `Papers.arxiv_2411_11425.gappedOrderStatFamily`: gapped order-statistics $n$-site density
  family with integer gap `s ≥ 1`, identified with `orderedDirichletFamily (s : ℝ)`.
* `Papers.arxiv_2411_11425.map_gappedOrderStatistics_pi_uniformMeasure_Ioo`,
  `Papers.arxiv_2411_11425.hasLaw_gappedOrderStatistics_iid_uniformMeasure_Ioo`: canonical
  `TauCeti.Probability` law bridges identifying `s`-gapped uniform order statistics with
  `siteMeasure (gappedOrderStatFamily s) n a b` for `a < b`.
* `Papers.arxiv_2411_11425.puncturedUniformOrderStatFamily`: punctured uniform order-statistics
  family satisfying `HasTwoSidedMarkovEq`, `HasEndMarkovEq`, and `HasProductForm` while refuting
  `IsTwoSidedMarkov`.
* `Papers.arxiv_2411_11425.literal_gappedJoint_integral_eq_four`,
  `Papers.arxiv_2411_11425.literal_dirichletJoint_integral_eq_four`,
  `Papers.arxiv_2411_11425.literal_gappedFirstMarginal_integral_eq_two`: explicit integrals
  confirming non-unit normalization of the literal paper typo expressions.

## Source correspondence

* Section 2, Example 2.3 (`\label{ex:order_stat_twosidedmarkov}`, `main.tex`, lines 235–279):
  `Papers.arxiv_2411_11425.uniformOrderStatFamily`,
  `Papers.arxiv_2411_11425.siteMarginal_uniformOrderStatFamily`,
  `Papers.arxiv_2411_11425.condDensity_uniformOrderStatFamily`,
  `Papers.arxiv_2411_11425.map_orderStatistics_pi_uniformMeasure_Ioo`,
  `Papers.arxiv_2411_11425.hasLaw_orderStatistics_iid_uniformMeasure_Ioo`.
* Section 4, Example 4.8 (`\label{ex:recursion_order_stat}`, `main.tex`, lines 1059–1090):
  `Papers.arxiv_2411_11425.siteMarginal_zero_uniformOrderStatFamily`,
  `Papers.arxiv_2411_11425.dirichletFactorF_one`,
  `Papers.arxiv_2411_11425.dirichletFactorG_one`,
  `Papers.arxiv_2411_11425.dirichletFactorH_one`,
  `Papers.arxiv_2411_11425.setIntegral_uIoo_abs_sub_pow_div_factorial`.
* Section 4, Example 4.9 (`main.tex`, lines 1092–1116):
  `Papers.arxiv_2411_11425.gappedOrderStatFamily`,
  `Papers.arxiv_2411_11425.gappedOrderStatFamily_eq_orderedDirichletFamily`,
  `Papers.arxiv_2411_11425.siteMarginal_zero_gappedOrderStatFamily`,
  `Papers.arxiv_2411_11425.map_gappedOrderStatistics_pi_uniformMeasure_Ioo`,
  `Papers.arxiv_2411_11425.hasLaw_gappedOrderStatistics_iid_uniformMeasure_Ioo`.

## Source notes

* Proposition 2.4 (`\label{prop:characterization_prod}`, `arXiv:2411.11425v1`, lines 290–315):
  `Papers.arxiv_2411_11425.puncturedUniformOrderStatFamily` satisfies
  `HasTwoSidedMarkovEq`, `HasEndMarkovEq`, and `HasProductForm`, yet fails `IsTwoSidedMarkov`.
* Examples 4.9 and 4.10 (`arXiv:2411.11425v1`, lines 1098, 1104, 1130): literal normalization
  typos integrate to `4` and `2` rather than `1` (`literal_gappedJoint_integral_eq_four`,
  `literal_dirichletJoint_integral_eq_four`, `literal_gappedFirstMarginal_integral_eq_two`).
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory
open scoped ENNReal

private lemma gamma_natCast_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
  rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hm).symm,
    Real.Gamma_nat_eq_factorial]

private lemma rpow_nat_sub_one (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    x ^ ((m : ℝ) - 1) = x ^ (m - 1) := by
  rw [← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]

private lemma rpow_neg_nat_sub_one {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (-((m : ℝ) - 1)) = (x ^ (m - 1))⁻¹ := by
  rw [Real.rpow_neg hx, rpow_nat_sub_one x hm]

/-! ### Uniform order statistics (Examples 2.3 and 4.8) -/

/-- The symmetric uniform order-statistics $n$-site density family on `orderedSimplex n a b`. -/
noncomputable def uniformOrderStatFamily (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  if n = 0 then 1
  else (orderedSimplex n a b).indicator (fun _ ↦ (n.factorial : ℝ) * |b - a|⁻¹ ^ n) θ

theorem uniformOrderStatFamily_def (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    uniformOrderStatFamily n a b θ = if n = 0 then 1
      else (orderedSimplex n a b).indicator (fun _ ↦ (n.factorial : ℝ) * |b - a|⁻¹ ^ n) θ := by
  rfl

@[simp, grind =] theorem uniformOrderStatFamily_zero (a b : ℝ) (θ : Fin 0 → ℝ) :
    uniformOrderStatFamily 0 a b θ = 1 := by simp [uniformOrderStatFamily]

/-- Evaluation of `uniformOrderStatFamily` inside `orderedSimplex n a b` for `1 ≤ n`. -/
theorem uniformOrderStatFamily_of_mem {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {θ : Fin n → ℝ}
    (hθ : θ ∈ orderedSimplex n a b) :
    uniformOrderStatFamily n a b θ = (n.factorial : ℝ) * |b - a|⁻¹ ^ n := by
  simp [uniformOrderStatFamily, Nat.ne_of_gt hn, hθ]

/-- Vanishing of `uniformOrderStatFamily` outside `orderedSimplex n a b` for `1 ≤ n`. -/
theorem uniformOrderStatFamily_of_notMem {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {θ : Fin n → ℝ}
    (hθ : θ ∉ orderedSimplex n a b) : uniformOrderStatFamily n a b θ = 0 := by
  simp [uniformOrderStatFamily, Nat.ne_of_gt hn, hθ]

/-- Identification of `uniformOrderStatFamily` with `orderedDirichletFamily 1`. -/
theorem uniformOrderStatFamily_eq_orderedDirichletFamily_one :
    uniformOrderStatFamily = orderedDirichletFamily 1 := by
  ext n a b θ; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hθ : θ ∈ orderedSimplex n a b
  · rw [orderedDirichletFamily_of_mem hn hθ, uniformOrderStatFamily_of_mem hn hθ]
    simp only [one_mul, Real.Gamma_one, one_pow, div_one, add_sub_cancel_right, sub_self,
      Real.rpow_zero, Finset.prod_const_one, mul_one, Real.Gamma_nat_eq_factorial]
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, inv_pow]
  · rw [orderedDirichletFamily_of_notMem hn hθ, uniformOrderStatFamily_of_notMem hn hθ]

/-- `uniformOrderStatFamily` is a two-sided spatial Markov family. -/
theorem isTwoSidedMarkov_uniformOrderStatFamily : IsTwoSidedMarkov uniformOrderStatFamily :=
  uniformOrderStatFamily_eq_orderedDirichletFamily_one ▸
    isTwoSidedMarkov_orderedDirichletFamily zero_lt_one

/-- `uniformOrderStatFamily` is symmetric under boundary reversal. -/
theorem isSymmetricFamily_uniformOrderStatFamily : IsSymmetricFamily uniformOrderStatFamily :=
  uniformOrderStatFamily_eq_orderedDirichletFamily_one ▸ isSymmetricFamily_orderedDirichletFamily 1

/-- Exact $i$-th marginal formula for `uniformOrderStatFamily` when `a ≠ b`. -/
theorem siteMarginal_uniformOrderStatFamily {n : ℕ} (i : Fin n) {a b : ℝ} (hab : a ≠ b) (θ : ℝ) :
    siteMarginal uniformOrderStatFamily n i a b θ = (Set.uIoo a b).indicator (fun t ↦
      (n.factorial : ℝ) / ((i.val.factorial : ℝ) * ((n - 1 - i.val).factorial : ℝ)) *
        |b - a|⁻¹ ^ n * |b - t| ^ (n - 1 - i.val) * |t - a| ^ i.val) θ := by
  rw [uniformOrderStatFamily_eq_orderedDirichletFamily_one,
    siteMarginal_orderedDirichletFamily zero_lt_one i hab θ]
  by_cases hθ : θ ∈ Set.uIoo a b
  · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
    have hn_sub : (n : ℝ) - (i.val : ℝ) = ((n - 1 - i.val : ℕ) : ℝ) + 1 := by
      have h1 : n - 1 - i.val + 1 + i.val = n := by have := i.isLt; omega
      linarith [show ((n - 1 - i.val : ℕ) : ℝ) + 1 + (i.val : ℝ) = (n : ℝ) by exact_mod_cast h1]
    simp only [one_mul, hn_sub, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
      Real.rpow_natCast]
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, inv_pow]
  · simp [Set.indicator_of_notMem hθ]

private lemma uniformOrderStatFamily_eq_one_of_zero {m : ℕ} (hm : m = 0) (a b : ℝ)
    (θ : Fin m → ℝ) : uniformOrderStatFamily m a b θ = 1 := by
  subst hm; exact uniformOrderStatFamily_zero a b θ

private lemma mem_orderedSimplex_of_zero {m : ℕ} (hm : m = 0) {a b : ℝ} (hab : a ≠ b)
    (θ : Fin m → ℝ) : θ ∈ orderedSimplex m a b := by
  subst hm; exact mem_orderedSimplex.mpr ⟨fun k ↦ k.elim0,
    (lt_or_gt_of_ne hab).imp (fun h ↦ ⟨h, fun k ↦ k.elim0⟩) (fun h ↦ ⟨h, fun k ↦ k.elim0⟩)⟩

/-- Product of prefix and suffix uniform order-statistics densities at `θ i ∈ Set.uIoo a b`. -/
theorem prefixTuple_mul_suffixTuple_uniformOrderStatFamily {n : ℕ} (i : Fin n) {a b : ℝ}
    {θ : Fin n → ℝ} (hθi : θ i ∈ Set.uIoo a b) :
    uniformOrderStatFamily i.val a (θ i) (prefixTuple i θ) *
        uniformOrderStatFamily (n - 1 - i.val) (θ i) b (suffixTuple i θ) =
      (orderedSimplex n a b).indicator (fun φ ↦
        ((i.val.factorial : ℝ) * ((n - 1 - i.val).factorial : ℝ)) /
          (|b - φ i| ^ (n - 1 - i.val) * |φ i - a| ^ i.val)) θ := by
  have ha : a ≠ θ i := fun h ↦ Set.left_notMem_uIoo (h ▸ hθi)
  have hb : θ i ≠ b := fun h ↦ Set.right_notMem_uIoo (h ▸ hθi)
  have hpre0 : (prefixTuple i θ ∈ orderedSimplex i.val a (θ i) →
      uniformOrderStatFamily i.val a (θ i) (prefixTuple i θ) =
        (i.val.factorial : ℝ) * |θ i - a|⁻¹ ^ i.val) ∧
      (prefixTuple i θ ∉ orderedSimplex i.val a (θ i) →
        uniformOrderStatFamily i.val a (θ i) (prefixTuple i θ) = 0) := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hip
    · refine ⟨fun _ ↦ ?_, fun hm ↦ absurd (mem_orderedSimplex_of_zero hi0 ha _) hm⟩
      rw [uniformOrderStatFamily_eq_one_of_zero hi0, hi0]; simp
    · exact ⟨uniformOrderStatFamily_of_mem hip, uniformOrderStatFamily_of_notMem hip⟩
  have hsuf0 : (suffixTuple i θ ∈ orderedSimplex (n - 1 - i.val) (θ i) b →
      uniformOrderStatFamily (n - 1 - i.val) (θ i) b (suffixTuple i θ) =
        ((n - 1 - i.val).factorial : ℝ) * |b - θ i|⁻¹ ^ (n - 1 - i.val)) ∧
      (suffixTuple i θ ∉ orderedSimplex (n - 1 - i.val) (θ i) b →
        uniformOrderStatFamily (n - 1 - i.val) (θ i) b (suffixTuple i θ) = 0) := by
    rcases Nat.eq_zero_or_pos (n - 1 - i.val) with hs0 | hsp
    · refine ⟨fun _ ↦ ?_, fun hm ↦ absurd (mem_orderedSimplex_of_zero hs0 hb _) hm⟩
      rw [uniformOrderStatFamily_eq_one_of_zero hs0, hs0]; simp
    · exact ⟨uniformOrderStatFamily_of_mem hsp, uniformOrderStatFamily_of_notMem hsp⟩
  by_cases hθ : θ ∈ orderedSimplex n a b
  · obtain ⟨_, hp, hs⟩ := (mem_orderedSimplex_iff_prefix_suffix i).mp hθ
    rw [Set.indicator_of_mem hθ, hpre0.1 hp, hsuf0.1 hs, inv_pow, inv_pow]; ring
  · rw [Set.indicator_of_notMem hθ]
    by_cases hp : prefixTuple i θ ∈ orderedSimplex i.val a (θ i)
    · have hs : suffixTuple i θ ∉ orderedSimplex (n - 1 - i.val) (θ i) b :=
        fun hs ↦ hθ ((mem_orderedSimplex_iff_prefix_suffix i).mpr ⟨hθi, hp, hs⟩)
      rw [hsuf0.2 hs, mul_zero]
    · rw [hpre0.2 hp, zero_mul]

/-- Exact $i$-th conditional density of `uniformOrderStatFamily`. -/
theorem condDensity_uniformOrderStatFamily {n : ℕ} (i : Fin n) (a b : ℝ) (θ : Fin n → ℝ) :
    condDensity uniformOrderStatFamily n i a b θ = (orderedSimplex n a b).indicator (fun φ ↦
      ((i.val.factorial : ℝ) * ((n - 1 - i.val).factorial : ℝ)) /
        (|b - φ i| ^ (n - 1 - i.val) * |φ i - a| ^ i.val)) θ := by
  have hn1 : 1 ≤ n := i.pos; rw [condDensity_def]; by_cases hθ : θ ∈ orderedSimplex n a b
  · have hθi : θ i ∈ Set.uIoo a b := (mem_orderedSimplex.mp hθ).1 i
    have hab : a ≠ b := by rintro rfl; simp at hθi
    have hba := inv_ne_zero (abs_sub_pos.mpr hab.symm).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hif : (i.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsf : ((n - 1 - i.val).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbx := (abs_sub_pos.mpr (show b ≠ θ i from fun h ↦ Set.right_notMem_uIoo (h ▸ hθi))).ne'
    have hxa := (abs_sub_pos.mpr (show θ i ≠ a from fun h ↦
      Set.left_notMem_uIoo (h.symm ▸ hθi))).ne'
    rw [uniformOrderStatFamily_of_mem hn1 hθ, siteMarginal_uniformOrderStatFamily i hab (θ i),
      Set.indicator_of_mem hθi, Set.indicator_of_mem hθ]
    field_simp [hba, hnf, hif, hsf, hbx, hxa]
  · rw [uniformOrderStatFamily_of_notMem hn1 hθ, zero_div, Set.indicator_of_notMem hθ]

/-- First-site marginal density of `uniformOrderStatFamily` for `n ≥ 1` and `a ≠ b`. -/
theorem siteMarginal_zero_uniformOrderStatFamily {n : ℕ} [NeZero n] {a b : ℝ} (hab : a ≠ b)
    (x : ℝ) : siteMarginal uniformOrderStatFamily n 0 a b x =
      (Set.uIoo a b).indicator (fun t ↦ (n : ℝ) * |b - a|⁻¹ ^ n * |b - t| ^ (n - 1)) x := by
  rw [siteMarginal_uniformOrderStatFamily 0 hab x]; by_cases hx : x ∈ Set.uIoo a b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simp [Nat.factorial_succ, mul_div_cancel_right₀ _ hk]
  · simp [Set.indicator_of_notMem hx]

/-- Specialization of `dirichletFactorF` at `s = 1`. -/
theorem dirichletFactorF_one (n : ℕ) (a b : ℝ) :
    dirichletFactorF 1 n a b = (n.factorial : ℝ) * |b - a|⁻¹ ^ n := by
  simp [dirichletFactorF_def, Real.Gamma_nat_eq_factorial, div_eq_mul_inv, inv_pow]

/-- Specialization of `dirichletFactorG` at `s = 1` for `n ≥ 1`. -/
theorem dirichletFactorG_one {n : ℕ} (hn : 1 ≤ n) (b x : ℝ) :
    dirichletFactorG 1 n b x = |b - x| ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [dirichletFactorG_def, add_comm 1 k, Real.Gamma_nat_eq_factorial]

/-- Specialization of `dirichletFactorH` at `s = 1`. -/
@[simp] theorem dirichletFactorH_one (x a : ℝ) : dirichletFactorH 1 x a = 1 := by
  simp [dirichletFactorH_def]

/-- Elementary factorial Beta identity `∫ x in Set.uIoo a b, |b - x|^n / n! = |b - a|^{n+1} /
(n+1)!`. -/
theorem setIntegral_uIoo_abs_sub_pow_div_factorial (n : ℕ) {a b : ℝ} (hab : a ≠ b) :
    ∫ x in Set.uIoo a b, |b - x| ^ n / (n.factorial : ℝ) =
      |b - a| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have h := congrArg Inv.inv (dirichletFactorF_succ zero_lt_one n hab)
  rw [inv_inv, dirichletFactorF_one] at h
  simpa [dirichletFactorF_one, dirichletFactorH_one, inv_pow, div_eq_mul_inv, mul_comm,
    abs_sub_comm] using h

/-! ### Canonical `TauCeti.Probability` order-statistics bridge (Example 2.3) -/

/-- Sorting `n` independent `uniformMeasure a b` coordinates (`a < b`) produces the measure
`siteMeasure uniformOrderStatFamily n a b`. -/
theorem map_orderStatistics_pi_uniformMeasure_Ioo (n : ℕ) {a b : ℝ} (hab : a < b) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure a b).map
        (fun x i ↦ TauCeti.orderStatistic i x) =
      siteMeasure uniformOrderStatFamily n a b := by
  classical
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : TauCeti.Probability.uniformMeasure a b =
      (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, restrict_Ioo_eq_restrict_Ioc]
  have hpi : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure a b) =
      ((ENNReal.ofReal (b - a))⁻¹ ^ n) •
        volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Ioo a b) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    simp_rw [hu, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  rw [TauCeti.Probability.map_orderStatistics_pi, hpi]
  have hsets : {x : Fin n → ℝ | StrictMono x} ∩ (Set.univ.pi fun _ : Fin n ↦ Set.Ioo a b) =
      orderedSimplex n a b := by ext x; simp [mem_orderedSimplex_of_lt hab, and_comm]
  rw [Measure.restrict_smul, Measure.restrict_restrict'
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), hsets,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, siteMeasure_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : orderedSimplex 0 a b = Set.univ := by
      ext x; exact iff_of_true (mem_orderedSimplex_of_zero rfl hab.ne x) trivial
    simp [huniv, volume_pi, withDensity_const]
  · have hdens : (fun θ : Fin n → ℝ ↦ ENNReal.ofReal (uniformOrderStatFamily n a b θ)) =
        (orderedSimplex n a b).indicator
          (fun _ ↦ (n.factorial : ℝ≥0∞) * (ENNReal.ofReal (b - a))⁻¹ ^ n) := by
      ext θ; by_cases hθ : θ ∈ orderedSimplex n a b
      · rw [Set.indicator_of_mem hθ, uniformOrderStatFamily_of_mem hn hθ, abs_of_pos hba,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (inv_nonneg.mpr hba.le), ENNReal.ofReal_inv_of_pos hba]
      · simp [uniformOrderStatFamily_of_notMem hn hθ, Set.indicator_of_notMem hθ]
    rw [hdens, withDensity_indicator (measurableSet_orderedSimplex n a b), withDensity_const]

/-- The sorted tuple of `n` i.i.d. `uniformMeasure a b` random variables (`a < b`) has law
`siteMeasure uniformOrderStatFamily n a b`. -/
theorem hasLaw_orderStatistics_iid_uniformMeasure_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {a b : ℝ} (hab : a < b) {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (TauCeti.Probability.uniformMeasure a b) P) :
    ProbabilityTheory.HasLaw (fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ X j ω))
      (siteMeasure uniformOrderStatFamily n a b) P := by
  rw [← map_orderStatistics_pi_uniformMeasure_Ioo n hab]
  have hs : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) := by fun_prop
  exact (ProbabilityTheory.hasLaw_map hs.aemeasurable).comp (hindep.hasLaw_pi hlaw)

/-! ### Gapped order statistics (Example 4.9) -/

/-- The gapped uniform order-statistics $n$-site density family with integer gap size `s`. -/
noncomputable def gappedOrderStatFamily (s : ℕ) (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  if n = 0 then 1
  else (orderedSimplex n a b).indicator (fun φ ↦
    (((s * (n + 1) - 1).factorial : ℝ) /
        (((s - 1).factorial : ℝ) ^ (n + 1) * |b - a| ^ (s * (n + 1) - 1))) *
      ∏ i : Fin (n + 1), |boundaryCoord a b φ i.succ - boundaryCoord a b φ i.castSucc| ^ (s - 1)) θ

theorem gappedOrderStatFamily_def (s : ℕ) (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    gappedOrderStatFamily s n a b θ = if n = 0 then 1
      else (orderedSimplex n a b).indicator (fun φ ↦
        (((s * (n + 1) - 1).factorial : ℝ) /
            (((s - 1).factorial : ℝ) ^ (n + 1) * |b - a| ^ (s * (n + 1) - 1))) *
          ∏ i : Fin (n + 1),
            |boundaryCoord a b φ i.succ - boundaryCoord a b φ i.castSucc| ^ (s - 1)) θ := by rfl

@[simp, grind =] theorem gappedOrderStatFamily_zero (s : ℕ) (a b : ℝ) (θ : Fin 0 → ℝ) :
    gappedOrderStatFamily s 0 a b θ = 1 := by simp [gappedOrderStatFamily]

/-- For integer gap size `s ≥ 1`, `gappedOrderStatFamily s = orderedDirichletFamily (s : ℝ)`. -/
theorem gappedOrderStatFamily_eq_orderedDirichletFamily {s : ℕ} (hs : 1 ≤ s) :
    gappedOrderStatFamily s = orderedDirichletFamily (s : ℝ) := by
  ext n a b θ; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hθ : θ ∈ orderedSimplex n a b
  · have hpos : 1 ≤ s * (n + 1) := Nat.mul_pos hs n.succ_pos
    rw [orderedDirichletFamily_of_mem hn hθ]
    simp only [gappedOrderStatFamily, hn.ne', Set.indicator_of_mem hθ, ↓reduceIte]
    rw [show (s : ℝ) * ((n : ℝ) + 1) = ((s * (n + 1) : ℕ) : ℝ) by push_cast; rfl,
      gamma_natCast_eq hpos, gamma_natCast_eq hs, rpow_neg_nat_sub_one (abs_nonneg _) hpos]
    simp_rw [rpow_nat_sub_one _ hs]; ring
  · simp [gappedOrderStatFamily, hn.ne', Set.indicator_of_notMem hθ,
      orderedDirichletFamily_of_notMem hn hθ]

/-- For `1 ≤ s`, `gappedOrderStatFamily s` is a two-sided spatial Markov family. -/
theorem isTwoSidedMarkov_gappedOrderStatFamily {s : ℕ} (hs : 1 ≤ s) :
    IsTwoSidedMarkov (gappedOrderStatFamily s) :=
  gappedOrderStatFamily_eq_orderedDirichletFamily hs ▸
    isTwoSidedMarkov_orderedDirichletFamily (Nat.cast_pos.mpr hs)

/-- For `1 ≤ s`, `gappedOrderStatFamily s` is symmetric under boundary reversal. -/
theorem isSymmetricFamily_gappedOrderStatFamily {s : ℕ} (hs : 1 ≤ s) :
    IsSymmetricFamily (gappedOrderStatFamily s) :=
  gappedOrderStatFamily_eq_orderedDirichletFamily hs ▸ isSymmetricFamily_orderedDirichletFamily s

/-- First-site marginal density of `gappedOrderStatFamily s` when `1 ≤ s`, `n ≥ 1`, and `a ≠ b`. -/
theorem siteMarginal_zero_gappedOrderStatFamily {s : ℕ} (hs : 1 ≤ s) {n : ℕ} [NeZero n]
    {a b : ℝ} (hab : a ≠ b) (θ : ℝ) : siteMarginal (gappedOrderStatFamily s) n 0 a b θ =
      (Set.uIoo a b).indicator (fun t ↦
        (((s * (n + 1) - 1).factorial : ℝ) /
            (((s - 1).factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
          (1 / |b - a| ^ (s * (n + 1) - 1)) * |b - t| ^ (s * n - 1) * |t - a| ^ (s - 1)) θ := by
  rw [gappedOrderStatFamily_eq_orderedDirichletFamily hs,
    siteMarginal_orderedDirichletFamily (Nat.cast_pos.mpr hs) 0 hab θ]
  by_cases hθ : θ ∈ Set.uIoo a b
  · have hpos : 1 ≤ s * (n + 1) := Nat.mul_pos hs n.succ_pos
    have hsn : 1 ≤ s * n := Nat.mul_pos hs (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, sub_zero, mul_one]
    rw [show (s : ℝ) * ((n : ℝ) + 1) = ((s * (n + 1) : ℕ) : ℝ) by push_cast; rfl,
      show (s : ℝ) * (n : ℝ) = ((s * n : ℕ) : ℝ) by push_cast; rfl,
      gamma_natCast_eq hpos, gamma_natCast_eq hs, gamma_natCast_eq hsn,
      rpow_neg_nat_sub_one (abs_nonneg _) hpos, rpow_nat_sub_one _ hsn, rpow_nat_sub_one _ hs,
      one_div]
  · simp [Set.indicator_of_notMem hθ]

/-- Factorial form of `dirichletFactorF` at integer shape `s ≥ 1`. -/
theorem dirichletFactorF_natCast {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (a b : ℝ) :
    dirichletFactorF (s : ℝ) n a b =
      ((s * (n + 1) - 1).factorial : ℝ) / |b - a| ^ (s * (n + 1) - 1) := by
  have hpos : 1 ≤ s * (n + 1) := Nat.mul_pos hs n.succ_pos
  rw [dirichletFactorF_def,
    show (s : ℝ) * ((n : ℝ) + 1) = ((s * (n + 1) : ℕ) : ℝ) by push_cast; rfl,
    gamma_natCast_eq hpos, rpow_nat_sub_one _ hpos]

/-- Factorial form of `dirichletFactorG` at integer shape `s ≥ 1` and `n ≥ 1`. -/
theorem dirichletFactorG_natCast {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (b θ : ℝ) :
    dirichletFactorG (s : ℝ) n b θ = |b - θ| ^ (s * n - 1) / ((s * n - 1).factorial : ℝ) := by
  have hsn : 1 ≤ s * n := Nat.mul_pos hs hn
  rw [dirichletFactorG_def, show (s : ℝ) * (n : ℝ) = ((s * n : ℕ) : ℝ) by push_cast; rfl,
    gamma_natCast_eq hsn, rpow_nat_sub_one _ hsn]

/-- Factorial form of `dirichletFactorH` at integer shape `s ≥ 1`. -/
theorem dirichletFactorH_natCast {s : ℕ} (hs : 1 ≤ s) (θ a : ℝ) :
    dirichletFactorH (s : ℝ) θ a = |θ - a| ^ (s - 1) / ((s - 1).factorial : ℝ) := by
  rw [dirichletFactorH_def, gamma_natCast_eq hs, rpow_nat_sub_one _ hs]

private lemma volume_orderedSimplex_of_lt (m : ℕ) {u v : ℝ} (huv : u < v) :
    volume (orderedSimplex m u v) = ENNReal.ofReal ((v - u) ^ m / (m.factorial : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : orderedSimplex 0 u v = Set.univ := by
      ext x; exact iff_of_true (mem_orderedSimplex_of_zero rfl huv.ne x) trivial
    simp [huniv, volume_pi, Measure.pi_empty_univ]
  · let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure u v) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure huv
    have h1 : siteMeasure uniformOrderStatFamily m u v Set.univ = 1 := by
      rw [← map_orderStatistics_pi_uniformMeasure_Ioo m huv,
        Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hdens : (fun θ : Fin m → ℝ ↦ ENNReal.ofReal (uniformOrderStatFamily m u v θ)) =
        (orderedSimplex m u v).indicator
          (fun _ ↦ ENNReal.ofReal ((m.factorial : ℝ) * (v - u)⁻¹ ^ m)) := by
      ext θ; by_cases hθ : θ ∈ orderedSimplex m u v
      · rw [Set.indicator_of_mem hθ, uniformOrderStatFamily_of_mem hm hθ,
          abs_of_pos (sub_pos.mpr huv)]
      · simp [uniformOrderStatFamily_of_notMem hm hθ, Set.indicator_of_notMem hθ]
    rw [siteMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hdens,
      lintegral_indicator_const (measurableSet_orderedSimplex m u v)] at h1
    set c : ℝ≥0∞ := ENNReal.ofReal ((m.factorial : ℝ) * (v - u)⁻¹ ^ m)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul : volume (orderedSimplex m u v) = c⁻¹ := by
      rw [← one_mul (volume (orderedSimplex m u v)),
        ← ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, mul_assoc, h1, mul_one]
    rw [hmul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; rw [inv_pow, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

private def gapSplitEquiv (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    Fin n ⊕ (Fin (n + 1) × Fin (s - 1)) ≃ Fin (s * (n + 1) - 1) where
  toFun
    | Sum.inl i => ⟨s * (i.val + 1) - 1,
        Nat.sub_lt_sub_right (by nlinarith) (by have := i.isLt; nlinarith)⟩
    | Sum.inr (b, j) => ⟨s * b.val + j.val,
        Nat.lt_sub_of_add_lt (by
          have := b.isLt; have := j.isLt; have : j.val + 2 ≤ s := by omega
          nlinarith)⟩
  invFun k :=
    have hdiv : s * (k.val / s) + k.val % s = k.val := Nat.div_add_mod k.val s
    have hmod : k.val % s < s := Nat.mod_lt _ hs
    have hk : k.val + 1 < s * (n + 1) := lt_of_lt_of_le (Nat.add_lt_add_right k.isLt 1)
      (by rw [Nat.sub_add_cancel (by nlinarith)])
    if h : k.val % s = s - 1 then Sum.inl ⟨k.val / s, by
      have : s * (k.val / s + 1) = k.val + 1 := by rw [mul_add, mul_one]; omega
      nlinarith⟩
    else Sum.inr (⟨k.val / s, Nat.lt_of_mul_lt_mul_left (a := s) (by omega)⟩,
      ⟨k.val % s, by omega⟩)
  left_inv
    | Sum.inl i => by
      have hsub : s * (i.val + 1) - 1 = s - 1 + s * i.val := by
        have : s * (i.val + 1) = s + s * i.val := by ring
        omega
      have hdiv : (s * (i.val + 1) - 1) / s = i.val := by
        rw [hsub, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (s * (i.val + 1) - 1) % s = s - 1 := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [hdiv, hmod]
    | Sum.inr (b, j) => by
      have hj := j.isLt
      have hdiv : (s * b.val + j.val) / s = b.val := by
        rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (s * b.val + j.val) % s = j.val := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [hdiv, hmod, show j.val ≠ s - 1 by omega]
  right_inv k := by
    have hdiv := Nat.div_add_mod k.val s
    by_cases h : k.val % s = s - 1
    · simp only [h, ↓reduceDIte, Fin.ext_iff, mul_add, mul_one]; omega
    · simp only [h, ↓reduceDIte, Fin.ext_iff]; omega

private lemma gapSplitEquiv_inl (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (i : Fin n) :
    (gapSplitEquiv s hs n (Sum.inl i)).val = s * (i.val + 1) - 1 := rfl

private lemma gapSplitEquiv_inr (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (r : Fin (n + 1)) (j : Fin (s - 1)) :
    (gapSplitEquiv s hs n (Sum.inr (r, j))).val = s * r.val + j.val := rfl

private lemma strictMono_boundaryCoord {n : ℕ} {a b : ℝ} (hab : a < b) {φ : Fin n → ℝ}
    (hφ : φ ∈ orderedSimplex n a b) : StrictMono (boundaryCoord a b φ) := by
  rcases (mem_orderedSimplex_of_lt hab).mp hφ with ⟨hIoo, hmono⟩
  intro u v huv; have hlt : u.val < v.val := huv; have hv := v.isLt
  by_cases hu0 : u.val = 0
  · rw [show u = 0 from Fin.ext hu0, boundaryCoord_zero]
    by_cases hvn : v.val = n + 1
    · rw [show v = Fin.last (n + 1) from Fin.ext hvn, boundaryCoord_last]; exact hab
    · let v' : Fin n := ⟨v.val - 1, by omega⟩
      rw [show v = v'.castSucc.succ from Fin.ext (by simp [v']; omega),
        boundaryCoord_succ_castSucc]
      exact (hIoo v').1
  · let u' : Fin n := ⟨u.val - 1, by omega⟩
    rw [show u = u'.castSucc.succ from Fin.ext (by simp [u']; omega),
      boundaryCoord_succ_castSucc]
    by_cases hvn : v.val = n + 1
    · rw [show v = Fin.last (n + 1) from Fin.ext hvn, boundaryCoord_last]; exact (hIoo u').2
    · let v' : Fin n := ⟨v.val - 1, by omega⟩
      rw [show v = v'.castSucc.succ from Fin.ext (by simp [v']; omega),
        boundaryCoord_succ_castSucc]
      exact hmono (Fin.mk_lt_mk.mpr (by omega))

private lemma mem_orderedSimplex_gapSplit_iff {s : ℕ} (hs : 1 ≤ s) {n : ℕ} {a b : ℝ}
    (hab : a < b) (y : Fin (s * (n + 1) - 1) → ℝ) :
    y ∈ orderedSimplex (s * (n + 1) - 1) a b ↔
      (fun i : Fin n ↦ y (gapSplitEquiv s hs n (Sum.inl i))) ∈ orderedSimplex n a b ∧
        ∀ r : Fin (n + 1), (fun j : Fin (s - 1) ↦ y (gapSplitEquiv s hs n (Sum.inr (r, j)))) ∈
          orderedSimplex (s - 1)
            (boundaryCoord a b (fun i : Fin n ↦ y (gapSplitEquiv s hs n (Sum.inl i))) r.castSucc)
            (boundaryCoord a b (fun i : Fin n ↦ y (gapSplitEquiv s hs n (Sum.inl i))) r.succ) := by
  let e := gapSplitEquiv s hs n
  let φ : Fin n → ℝ := fun i ↦ y (e (Sum.inl i))
  let blk : Fin (n + 1) → Fin (s - 1) → ℝ := fun r j ↦ y (e (Sum.inr (r, j)))
  change y ∈ orderedSimplex _ a b ↔ φ ∈ orderedSimplex n a b ∧ ∀ r, blk r ∈ orderedSimplex _ _ _
  constructor
  · intro hy; rw [mem_orderedSimplex_of_lt hab] at hy
    have hφ : φ ∈ orderedSimplex n a b := (mem_orderedSimplex_of_lt hab).mpr ⟨fun i ↦ hy.1 _,
      fun i₁ i₂ hi ↦ hy.2 (Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right (by nlinarith)
        (by have : i₁.val < i₂.val := hi; nlinarith)))⟩
    have hB := strictMono_boundaryCoord hab hφ; refine ⟨hφ, fun r ↦ ?_⟩
    rw [mem_orderedSimplex_of_lt (hB (Fin.castSucc_lt_succ (i := r)))]
    refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j₁ j₂ hj ↦ hy.2 (Fin.mk_lt_mk.mpr (by
      have : j₁.val < j₂.val := hj; change s * r.val + j₁.val < s * r.val + j₂.val; omega))⟩
    · by_cases hr0 : r.val = 0
      · rw [show r.castSucc = 0 from Fin.ext hr0, boundaryCoord_zero]; exact (hy.1 _).1
      · let r' : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
        rw [show r.castSucc = r'.castSucc.succ from Fin.ext (by simp [r']; omega),
          boundaryCoord_succ_castSucc]
        refine hy.2 (Fin.mk_lt_mk.mpr ?_)
        have hsr : 1 ≤ s * r.val := Nat.mul_pos hs (by omega)
        have hsr' : s * (r'.val + 1) = s * r.val := by
          dsimp [r']; rw [Nat.sub_add_cancel (by omega)]
        change s * (r'.val + 1) - 1 < s * r.val + j.val; rw [hsr']; omega
    · by_cases hrn : r.val = n
      · rw [show r.succ = Fin.last (n + 1) from Fin.ext (by simp [hrn]), boundaryCoord_last]
        exact (hy.1 _).2
      · let r' : Fin n := ⟨r.val, by have := r.isLt; omega⟩
        rw [show r.succ = r'.castSucc.succ from Fin.ext rfl, boundaryCoord_succ_castSucc]
        refine hy.2 (Fin.mk_lt_mk.mpr ?_); have := j.isLt
        have : s * (r'.val + 1) = s * r.val + s := by dsimp [r']; ring
        change s * r.val + j.val < s * (r'.val + 1) - 1; omega
  · rintro ⟨hφ, hblk⟩; have hB := strictMono_boundaryCoord hab hφ
    rw [mem_orderedSimplex_of_lt hab]
    have hIoo_l : ∀ i : Fin n, φ i ∈ Set.Ioo a b := ((mem_orderedSimplex_of_lt hab).mp hφ).1
    have hIoo_r (r : Fin (n + 1)) (j : Fin (s - 1)) :
        blk r j ∈ Set.Ioo (boundaryCoord a b φ r.castSucc) (boundaryCoord a b φ r.succ) :=
      ((mem_orderedSimplex_of_lt (hB (Fin.castSucc_lt_succ (i := r)))).mp (hblk r)).1 j
    have hlex {a b x y : ℕ} (hx : x < s) (hxy : s * a + x < s * b + y) (hy : y < s) : a ≤ b := by
      by_contra! h; have : s * (b + 1) ≤ s * a := Nat.mul_le_mul_left s h
      rw [mul_add, mul_one] at this; omega
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hlt ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := e.surjective k; rcases u with i | ⟨r, j⟩
      · exact hIoo_l i
      · exact ⟨lt_of_le_of_lt (by simpa [boundaryCoord_zero] using hB.monotone (Fin.zero_le _))
            (hIoo_r r j).1,
          lt_of_lt_of_le (hIoo_r r j).2
            (by simpa [boundaryCoord_last] using hB.monotone (Fin.le_last _))⟩
    · obtain ⟨u₁, rfl⟩ := e.surjective k₁; obtain ⟨u₂, rfl⟩ := e.surjective k₂
      have hlt' : (e u₁).val < (e u₂).val := hlt
      rcases u₁ with i₁ | ⟨r₁, j₁⟩ <;> rcases u₂ with i₂ | ⟨r₂, j₂⟩
      · have : s * i₁.val + (s - 1) < s * i₂.val + (s - 1) := by
          have := gapSplitEquiv_inl s hs n i₁; have := gapSplitEquiv_inl s hs n i₂
          have : s * (i₁.val + 1) = s * i₁.val + s := by ring
          have : s * (i₂.val + 1) = s * i₂.val + s := by ring
          dsimp [e] at hlt'; omega
        have hle := hlex (by omega) this (by omega)
        exact ((mem_orderedSimplex_of_lt hab).mp hφ).2
          (Fin.mk_lt_mk.mpr (lt_of_le_of_ne hle (fun heq ↦ by rw [heq] at this; omega)))
      · have hj2 := j₂.isLt
        have : s * i₁.val + (s - 1) < s * r₂.val + j₂.val := by
          have := gapSplitEquiv_inl s hs n i₁; have := gapSplitEquiv_inr s hs n r₂ j₂
          have : s * (i₁.val + 1) = s * i₁.val + s := by ring
          dsimp [e] at hlt'; omega
        have hle := hlex (by omega) this (by omega)
        have hlt2 : i₁.val + 1 ≤ r₂.val := lt_of_le_of_ne hle (fun heq ↦ by rw [heq] at this; omega)
        change φ i₁ < blk r₂ j₂; rw [← boundaryCoord_succ_castSucc a b φ i₁]
        exact lt_of_le_of_lt (hB.monotone (Fin.mk_le_mk.mpr hlt2)) (hIoo_r r₂ j₂).1
      · have hj1 := j₁.isLt
        have : s * r₁.val + j₁.val < s * i₂.val + (s - 1) := by
          have := gapSplitEquiv_inr s hs n r₁ j₁; have := gapSplitEquiv_inl s hs n i₂
          have : s * (i₂.val + 1) = s * i₂.val + s := by ring
          dsimp [e] at hlt'; omega
        have hle := hlex (by omega) this (by omega)
        change blk r₁ j₁ < φ i₂; rw [← boundaryCoord_succ_castSucc a b φ i₂]
        exact lt_of_lt_of_le (hIoo_r r₁ j₁).2 (hB.monotone (Fin.mk_le_mk.mpr (by omega)))
      · have hj1 := j₁.isLt; have hj2 := j₂.isLt
        have : s * r₁.val + j₁.val < s * r₂.val + j₂.val := by
          have := gapSplitEquiv_inr s hs n r₁ j₁; have := gapSplitEquiv_inr s hs n r₂ j₂
          dsimp [e] at hlt'; omega
        rcases lt_or_eq_of_le (hlex (by omega) this (by omega)) with hr | hr
        · exact lt_trans (hIoo_r r₁ j₁).2
            (lt_of_le_of_lt (hB.monotone (Fin.mk_le_mk.mpr hr)) (hIoo_r r₂ j₂).1)
        · obtain rfl : r₁ = r₂ := Fin.ext hr
          exact ((mem_orderedSimplex_of_lt (hB (Fin.castSucc_lt_succ (i := r₁)))).mp
            (hblk r₁)).2 (Fin.mk_lt_mk.mpr (by rw [mul_comm s] at this; omega))

private lemma volume_preserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun S _ ↦ ?_).symm
  have hpre : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' (Set.univ.pi S) =
      Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ S (i, j) := by
    ext f; simp [Set.mem_pi, Prod.forall]
  rw [MeasurableEquiv.map_apply, hpre, volume_pi_pi]
  simp_rw [volume_pi_pi, Fintype.prod_prod_type]

/-- For `1 ≤ s`, extracting every `s`-th coordinate `X_{s:N}, X_{2s:N}, ..., X_{ns:N}` from
`N = s * (n + 1) - 1` i.i.d. `uniformMeasure a b` variables (`a < b`) produces the gapped
order-statistics measure `siteMeasure (gappedOrderStatFamily s) n a b`. -/
theorem map_gappedOrderStatistics_pi_uniformMeasure_Ioo (s : ℕ) (hs : 1 ≤ s) (n : ℕ)
    {a b : ℝ} (hab : a < b) :
    (Measure.pi fun _ : Fin (s * (n + 1) - 1) ↦ TauCeti.Probability.uniformMeasure a b).map
        (fun x (i : Fin n) ↦ TauCeti.orderStatistic
          ⟨s * (i.val + 1) - 1, Nat.sub_lt_sub_right (by nlinarith) (by have := i.isLt; nlinarith)⟩
          x) =
      siteMeasure (gappedOrderStatFamily s) n a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
    refine Measure.ext fun A _ ↦ ?_
    rcases Set.eq_empty_or_nonempty A with rfl | hne
    · simp
    · have hA : A = Set.univ := Set.eq_univ_of_forall fun x ↦
        hne.elim fun y hy ↦ Subsingleton.elim x y ▸ hy
      rw [hA, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ,
        siteMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp [gappedOrderStatFamily_zero, volume_pi, Measure.pi_empty_univ]
  · set N := s * (n + 1) - 1
    have hN : 1 ≤ N := Nat.le_sub_of_add_le (by nlinarith)
    let proj : (Fin N → ℝ) → (Fin n → ℝ) := fun y i ↦ y (gapSplitEquiv s hs n (Sum.inl i))
    have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hsort : Measurable (fun x : Fin N → ℝ ↦ fun j ↦ TauCeti.orderStatistic j x) := by
      fun_prop
    rw [show (fun x (i : Fin n) ↦ TauCeti.orderStatistic ⟨s * (i.val + 1) - 1, _⟩ x) =
        proj ∘ (fun x j ↦ TauCeti.orderStatistic j x) from rfl,
      ← Measure.map_map hproj hsort, map_orderStatistics_pi_uniformMeasure_Ioo N hab]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hproj hA, siteMeasure_def, withDensity_apply _ (hA.preimage hproj),
      ← lintegral_indicator (hA.preimage hproj), siteMeasure_def, withDensity_apply _ hA,
      ← lintegral_indicator hA]
    let e : (Fin N → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin (n + 1) → Fin (s - 1) → ℝ) :=
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) (gapSplitEquiv s hs n)).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi _)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
          (MeasurableEquiv.curry (Fin (n + 1)) (Fin (s - 1)) ℝ))
    have hmp : MeasurePreserving e volume (volume.prod volume) := by
      have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ)
        (gapSplitEquiv s hs n)).symm
      have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin n ⊕ (Fin (n + 1) × Fin (s - 1)) ↦ ℝ)) volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact volume_measurePreserving_sumPiEquivProdPi _
      exact ((MeasurePreserving.id volume).prod (volume_preserving_curry _ _)).comp (h2.comp h1)
    set C : ℝ≥0∞ := ENNReal.ofReal ((N.factorial : ℝ) * |b - a|⁻¹ ^ N)
    have hL : (proj ⁻¹' A).indicator (fun y ↦ ENNReal.ofReal (uniformOrderStatFamily N a b y)) =
        fun y ↦ C * (proj ⁻¹' A ∩ orderedSimplex N a b).indicator 1 y := by
      ext y; by_cases hyA : proj y ∈ A <;> by_cases hyS : y ∈ orderedSimplex N a b
      · simp [hyA, hyS, C, uniformOrderStatFamily_of_mem hN hyS]
      · simp [hyA, hyS, C, uniformOrderStatFamily_of_notMem hN hyS]
      · simp [hyA]
      · simp [hyA]
    have hFmeas : Measurable
        (fun y : Fin N → ℝ ↦ C * (proj ⁻¹' A ∩ orderedSimplex N a b).indicator 1 y) :=
      measurable_const.mul ((measurable_const.indicator
        ((hA.preimage hproj).inter (measurableSet_orderedSimplex N a b))))
    have he_inl (p : (Fin n → ℝ) × (Fin (n + 1) → Fin (s - 1) → ℝ)) :
        proj (e.symm p) = p.1 := by
      ext i; exact Equiv.piCongrLeft_sumInl (fun _ ↦ ℝ) (gapSplitEquiv s hs n) p.1 _ i
    have he_inr (p : (Fin n → ℝ) × (Fin (n + 1) → Fin (s - 1) → ℝ)) (r : Fin (n + 1)) :
        (fun j ↦ e.symm p (gapSplitEquiv s hs n (Sum.inr (r, j)))) = p.2 r := by
      ext j; exact Equiv.piCongrLeft_sumInr (fun _ ↦ ℝ) (gapSplitEquiv s hs n) p.1 _ (r, j)
    rw [hL, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
      lintegral_prod (fun p ↦ C * (proj ⁻¹' A ∩ orderedSimplex N a b).indicator 1 (e.symm p))
        (hFmeas.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun φ ↦ ?_
    let S (r : Fin (n + 1)) := orderedSimplex (s - 1)
      (boundaryCoord a b φ r.castSucc) (boundaryCoord a b φ r.succ)
    have hsplit : (fun g : Fin (n + 1) → Fin (s - 1) → ℝ ↦
        C * (proj ⁻¹' A ∩ orderedSimplex N a b).indicator 1 (e.symm (φ, g))) =
        fun g ↦ (C * (A ∩ orderedSimplex n a b).indicator 1 φ) *
          (Set.univ.pi S).indicator 1 g := by
      ext g
      have hmem : e.symm (φ, g) ∈ proj ⁻¹' A ∩ orderedSimplex N a b ↔
          φ ∈ A ∩ orderedSimplex n a b ∧ g ∈ Set.univ.pi S := by
        have h1 : (fun i ↦ e.symm (φ, g) (gapSplitEquiv s hs n (Sum.inl i))) = φ :=
          he_inl (φ, g)
        rw [Set.mem_inter_iff, Set.mem_preimage, he_inl, mem_orderedSimplex_gapSplit_iff hs hab]
        simp only [h1, he_inr (φ, g), Set.mem_univ_pi, Set.mem_inter_iff, S, and_assoc]
      by_cases h1 : φ ∈ A ∩ orderedSimplex n a b <;> by_cases h2 : g ∈ Set.univ.pi S <;>
        simp [hmem, h1, h2]
    have hS : MeasurableSet (Set.univ.pi S) :=
      MeasurableSet.univ_pi fun r ↦ measurableSet_orderedSimplex _ _ _
    rw [hsplit, lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS,
      volume_pi_pi]
    by_cases hφA : φ ∈ A
    · by_cases hφS : φ ∈ orderedSimplex n a b
      · have hB := strictMono_boundaryCoord hab hφS
        have hφAS : φ ∈ A ∩ orderedSimplex n a b := ⟨hφA, hφS⟩
        have hvol_r (r : Fin (n + 1)) : volume (S r) = ENNReal.ofReal
            ((boundaryCoord a b φ r.succ - boundaryCoord a b φ r.castSucc) ^ (s - 1) /
              ((s - 1).factorial : ℝ)) :=
          volume_orderedSimplex_of_lt (s - 1) (hB (Fin.castSucc_lt_succ (i := r)))
        rw [Set.indicator_of_mem hφAS, Pi.one_apply, mul_one, Set.indicator_of_mem hφA]
        simp only [gappedOrderStatFamily_def, hn.ne', ↓reduceIte]
        rw [Set.indicator_of_mem hφS]
        simp_rw [hvol_r]
        have hnn_r (r : Fin (n + 1)) : 0 ≤ (boundaryCoord a b φ r.succ -
            boundaryCoord a b φ r.castSucc) ^ (s - 1) / ((s - 1).factorial : ℝ) :=
          div_nonneg (pow_nonneg (sub_pos.mpr (hB (Fin.castSucc_lt_succ (i := r)))).le _)
            (Nat.cast_nonneg _)
        rw [← ENNReal.ofReal_prod_of_nonneg fun r _ ↦ hnn_r r]
        dsimp only [C]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp_rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
        have hpos (r : Fin (n + 1)) : 0 < boundaryCoord a b φ r.succ -
            boundaryCoord a b φ r.castSucc := sub_pos.mpr (hB (Fin.castSucc_lt_succ (i := r)))
        have hprod_abs : (∏ r : Fin (n + 1),
            (boundaryCoord a b φ r.succ - boundaryCoord a b φ r.castSucc) ^ (s - 1)) =
            ∏ r : Fin (n + 1),
              |boundaryCoord a b φ r.succ - boundaryCoord a b φ r.castSucc| ^ (s - 1) :=
          Finset.prod_congr rfl fun r _ ↦ by rw [abs_of_pos (hpos r)]
        rw [hprod_abs, inv_pow]; ring
      · have hφnAS : φ ∉ A ∩ orderedSimplex n a b := fun h ↦ hφS h.2
        rw [Set.indicator_of_notMem hφnAS, mul_zero, zero_mul, Set.indicator_of_mem hφA]
        simp only [gappedOrderStatFamily_def, hn.ne', ↓reduceIte]
        rw [Set.indicator_of_notMem hφS, ENNReal.ofReal_zero]
    · simp [hφA]

/-- The `s`-gapped order statistics `(X_{s:N}, ..., X_{ns:N})` of `N = s * (n + 1) - 1` i.i.d.
`uniformMeasure a b` random variables (`a < b`) have law `siteMeasure (gappedOrderStatFamily s)
n a b`. -/
theorem hasLaw_gappedOrderStatistics_iid_uniformMeasure_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 1 ≤ s) (n : ℕ) {a b : ℝ} (hab : a < b)
    {X : Fin (s * (n + 1) - 1) → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (TauCeti.Probability.uniformMeasure a b) P) :
    ProbabilityTheory.HasLaw
      (fun ω (i : Fin n) ↦ TauCeti.orderStatistic
        ⟨s * (i.val + 1) - 1, Nat.sub_lt_sub_right (by nlinarith) (by have := i.isLt; nlinarith)⟩
        (fun j ↦ X j ω))
      (siteMeasure (gappedOrderStatFamily s) n a b) P := by
  rw [← map_gappedOrderStatistics_pi_uniformMeasure_Ioo s hs n hab]
  have hm : Measurable (fun (x : Fin (s * (n + 1) - 1) → ℝ) (i : Fin n) ↦ TauCeti.orderStatistic
      ⟨s * (i.val + 1) - 1, Nat.sub_lt_sub_right (by nlinarith) (by have := i.isLt; nlinarith)⟩
      x) := by fun_prop
  exact (ProbabilityTheory.hasLaw_map hm.aemeasurable).comp (hindep.hasLaw_pi hlaw)

/-! ### Punctured uniform order statistics and literal normalization counterexamples -/

/-- Uniform order-statistics density punctured along `⋃ i, {θ | θ i = 1}`. -/
noncomputable def puncturedUniformOrderStatFamily (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  if n = 0 then 1
  else {φ : Fin n → ℝ | φ ∈ orderedSimplex n a b ∧ ∀ i, φ i ≠ 1}.indicator
    (fun _ ↦ (n.factorial : ℝ) * |b - a|⁻¹ ^ n) θ

theorem puncturedUniformOrderStatFamily_def (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    puncturedUniformOrderStatFamily n a b θ = if n = 0 then 1
      else {φ : Fin n → ℝ | φ ∈ orderedSimplex n a b ∧ ∀ i, φ i ≠ 1}.indicator
        (fun _ ↦ (n.factorial : ℝ) * |b - a|⁻¹ ^ n) θ := by rfl

@[simp, grind =] theorem puncturedUniformOrderStatFamily_zero (a b : ℝ) (θ : Fin 0 → ℝ) :
    puncturedUniformOrderStatFamily 0 a b θ = 1 := by simp [puncturedUniformOrderStatFamily]

private lemma punctured_eq_mul_indicator (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    puncturedUniformOrderStatFamily n a b θ =
      {φ : Fin n → ℝ | ∀ i, φ i ≠ 1}.indicator (fun _ ↦ (1 : ℝ)) θ *
        uniformOrderStatFamily n a b θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : θ ∈ {φ : Fin 0 → ℝ | ∀ i, φ i ≠ 1} := fun i ↦ i.elim0
    rw [puncturedUniformOrderStatFamily_zero, uniformOrderStatFamily_zero,
      Set.indicator_of_mem hm, mul_one]
  · simp only [puncturedUniformOrderStatFamily, uniformOrderStatFamily, hn.ne', ↓reduceIte]
    by_cases h1 : ∀ i, θ i ≠ 1
    · have hm1 : θ ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := h1; rw [Set.indicator_of_mem hm1, one_mul]
      by_cases h2 : θ ∈ orderedSimplex n a b
      · have hm : θ ∈ {φ : Fin n → ℝ | φ ∈ orderedSimplex n a b ∧ ∀ i, φ i ≠ 1} := ⟨h2, h1⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem h2]
      · have hm : θ ∉ {φ : Fin n → ℝ | φ ∈ orderedSimplex n a b ∧ ∀ i, φ i ≠ 1} := fun h ↦ h2 h.1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h2]
    · have hm : θ ∉ {φ : Fin n → ℝ | φ ∈ orderedSimplex n a b ∧ ∀ i, φ i ≠ 1} := fun h ↦ h1 h.2
      have hm1 : θ ∉ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := h1
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm1, zero_mul]

private lemma ae_forall_coord_ne {ι : Type*} [Fintype ι] (c : ℝ) :
    ∀ᵐ f : ι → ℝ ∂volume, ∀ k, f k ≠ c := by
  classical
  rw [Filter.eventually_all]; intro k; rw [ae_iff]; push Not
  have h : {f : ι → ℝ | f k = c} = Set.univ.pi (fun i ↦ if i = k then {c} else Set.univ) := by
    ext f; simp [Set.mem_pi]
  rw [h, volume_pi, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma puncturedUniformOrderStatFamily_ae_eq (n : ℕ) (a b : ℝ) :
    puncturedUniformOrderStatFamily n a b =ᵐ[volume] uniformOrderStatFamily n a b := by
  filter_upwards [ae_forall_coord_ne (ι := Fin n) 1] with θ hθ
  have hm : θ ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := hθ
  simp [punctured_eq_mul_indicator, Set.indicator_of_mem hm]

/-- Exact $j$-th site marginal of `puncturedUniformOrderStatFamily`. -/
theorem siteMarginal_puncturedUniformOrderStatFamily {n : ℕ} (j : Fin n) (a b x : ℝ) :
    siteMarginal puncturedUniformOrderStatFamily n j a b x =
      if x = 1 then 0 else siteMarginal uniformOrderStatFamily n j a b x := by
  by_cases hx : x = 1
  · subst hx; simp only [↓reduceIte, siteMarginal_def]
    have hzero (rest : {k : Fin n // k ≠ j} → ℝ) :
        puncturedUniformOrderStatFamily n a b (updateCoord j 1 rest) = 0 := by
      have hn : ¬ ∀ i : Fin n, updateCoord j 1 rest i ≠ 1 := fun h ↦ h j (by simp)
      rw [punctured_eq_mul_indicator, Set.indicator_of_notMem hn, zero_mul]
    simp [hzero]
  · simp only [hx, ↓reduceIte, siteMarginal_def]; refine integral_congr_ae ?_
    filter_upwards [ae_forall_coord_ne (ι := {k : Fin n // k ≠ j}) 1] with rest hrest
    have hall : updateCoord j x rest ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hx
      · simpa [hij] using hrest ⟨i, hij⟩
    simp [punctured_eq_mul_indicator, Set.indicator_of_mem hall]

/-- `puncturedUniformOrderStatFamily` is a valid site density family. -/
theorem isSiteDensityFamily_puncturedUniformOrderStatFamily :
    IsSiteDensityFamily puncturedUniformOrderStatFamily := by
  have hu := isTwoSidedMarkov_uniformOrderStatFamily.isSiteDensityFamily
  rw [isSiteDensityFamily_iff]
  refine ⟨puncturedUniformOrderStatFamily_zero, fun n ↦ ?_, fun n hn a b ha hb hab ↦ ?_⟩
  · have heq : (fun p : ℝ × ℝ × (Fin n → ℝ) ↦
        puncturedUniformOrderStatFamily n p.1 p.2.1 p.2.2) =
        {p : ℝ × ℝ × (Fin n → ℝ) | ∀ i, p.2.2 i ≠ 1}.indicator (fun _ ↦ (1 : ℝ)) *
          fun p ↦ uniformOrderStatFamily n p.1 p.2.1 p.2.2 := by
      ext p; simp only [Pi.mul_apply, punctured_eq_mul_indicator]
      by_cases hp : ∀ i, p.2.2 i ≠ 1
      · have hp1 : p.2.2 ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := hp
        have hp2 : p ∈ {q : ℝ × ℝ × (Fin n → ℝ) | ∀ i, q.2.2 i ≠ 1} := hp
        rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
      · have hp1 : p.2.2 ∉ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := hp
        have hp2 : p ∉ {q : ℝ × ℝ × (Fin n → ℝ) | ∀ i, q.2.2 i ≠ 1} := hp
        rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2]
    rw [heq]; refine (Measurable.indicator measurable_const ?_).mul (hu.measurable n)
    have hset : {p : ℝ × ℝ × (Fin n → ℝ) | ∀ i, p.2.2 i ≠ 1} = ⋂ i : Fin n, {p | p.2.2 i ≠ 1} := by
      ext p; simp
    rw [hset]; exact (isOpen_iInter_of_finite fun i ↦
      isOpen_ne.preimage ((continuous_apply i).comp continuous_snd.snd)).measurableSet
  · have hae := puncturedUniformOrderStatFamily_ae_eq n a b
    refine ⟨fun θ ↦ ?_, fun θ hθ ↦ ?_, (hu.integrable ha hb hab).congr hae.symm,
      (integral_congr_ae hae).trans (hu.integral_eq_one hn ha hb hab)⟩
    · rw [punctured_eq_mul_indicator]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (hu.apply_nonneg ha hb hab θ)
    · rw [punctured_eq_mul_indicator, hu.apply_eq_zero_of_notMem_uIoo ha hb hab hθ, mul_zero]

/-- `puncturedUniformOrderStatFamily` satisfies `HasTwoSidedMarkovEq`. -/
theorem hasTwoSidedMarkovEq_puncturedUniformOrderStatFamily :
    HasTwoSidedMarkovEq puncturedUniformOrderStatFamily := by
  rw [hasTwoSidedMarkovEq_iff]; intro n j a b ha hb hab θ hθ
  have hsplit : (∀ i : Fin n, θ i ≠ 1) ↔
      θ j ≠ 1 ∧ (∀ k, prefixTuple j θ k ≠ 1) ∧ (∀ k, suffixTuple j θ k ≠ 1) := by
    refine ⟨fun h ↦ ⟨h j, fun k ↦ by rw [prefixTuple_apply]; exact h _,
      fun k ↦ by rw [suffixTuple_apply]; exact h _⟩, fun ⟨hj, hp, hs⟩ i ↦ ?_⟩
    rcases lt_trichotomy i.val j.val with hi | hij | hi
    · simpa [prefixTuple_apply] using hp ⟨i.val, hi⟩
    · exact Fin.ext hij ▸ hj
    · simpa [suffixTuple_apply, show (⟨j.val + 1 + (i.val - (j.val + 1)), _⟩ : Fin n) = i
        by ext; dsimp; omega] using hs ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩
  have hite : {φ : Fin n → ℝ | ∀ i, φ i ≠ 1}.indicator (fun _ ↦ (1 : ℝ)) θ =
      (if θ j ≠ 1 then (1 : ℝ) else 0) *
        {φ : Fin j.val → ℝ | ∀ k, φ k ≠ 1}.indicator (fun _ ↦ (1 : ℝ)) (prefixTuple j θ) *
        {φ : Fin (n - 1 - j.val) → ℝ | ∀ k, φ k ≠ 1}.indicator (fun _ ↦ (1 : ℝ))
          (suffixTuple j θ) := by
    by_cases hj : θ j ≠ 1 <;> by_cases hp : ∀ k, prefixTuple j θ k ≠ 1 <;>
      by_cases hs : ∀ k, suffixTuple j θ k ≠ 1
    · have ha' : θ ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := hsplit.mpr ⟨hj, hp, hs⟩
      have hp' : prefixTuple j θ ∈ {φ : Fin j.val → ℝ | ∀ k, φ k ≠ 1} := hp
      have hs' : suffixTuple j θ ∈ {φ : Fin (n - 1 - j.val) → ℝ | ∀ k, φ k ≠ 1} := hs
      simp [Set.indicator_of_mem ha', Set.indicator_of_mem hp', Set.indicator_of_mem hs', hj]
    all_goals
      have ha' : θ ∉ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1} := fun h ↦ by
        obtain ⟨hj0, hp0, hs0⟩ := hsplit.mp h
        first | exact hj hj0 | exact hp hp0 | exact hs hs0
      rw [Set.indicator_of_notMem ha']
      first
      | (rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; ring)
      | (have hp' : prefixTuple j θ ∉ {φ : Fin j.val → ℝ | ∀ k, φ k ≠ 1} := hp
         rw [Set.indicator_of_notMem hp']; ring)
      | (have hs' : suffixTuple j θ ∉ {φ : Fin (n - 1 - j.val) → ℝ | ∀ k, φ k ≠ 1} := hs
         rw [Set.indicator_of_notMem hs']; ring)
  have hm : siteMarginal puncturedUniformOrderStatFamily n j a b (θ j) =
      (if θ j ≠ 1 then 1 else 0) * siteMarginal uniformOrderStatFamily n j a b (θ j) := by
    rw [siteMarginal_puncturedUniformOrderStatFamily]; by_cases h1 : θ j = 1 <;> simp [h1]
  rw [punctured_eq_mul_indicator, punctured_eq_mul_indicator, punctured_eq_mul_indicator, hite, hm,
    isTwoSidedMarkov_uniformOrderStatFamily.hasTwoSidedMarkovEq.apply j ha hb hab hθ]; ring

/-- `puncturedUniformOrderStatFamily` satisfies `HasEndMarkovEq` (Proposition 2.4 item 2). -/
theorem hasEndMarkovEq_puncturedUniformOrderStatFamily :
    HasEndMarkovEq puncturedUniformOrderStatFamily :=
  hasTwoSidedMarkovEq_puncturedUniformOrderStatFamily.hasEndMarkovEq
    isSiteDensityFamily_puncturedUniformOrderStatFamily

/-- `puncturedUniformOrderStatFamily` satisfies `HasProductForm` (Proposition 2.4 item 3). -/
theorem hasProductForm_puncturedUniformOrderStatFamily :
    HasProductForm puncturedUniformOrderStatFamily :=
  isSiteDensityFamily_puncturedUniformOrderStatFamily.hasProductForm_of_hasEndMarkovEq
    hasEndMarkovEq_puncturedUniformOrderStatFamily

/-- `puncturedUniformOrderStatFamily` is symmetric under boundary reversal. -/
theorem isSymmetricFamily_puncturedUniformOrderStatFamily :
    IsSymmetricFamily puncturedUniformOrderStatFamily := by
  rw [isSymmetricFamily_iff]; intro n hn a b ha hb hab θ hθ
  have hrev : (θ ∘ Fin.rev ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1}) ↔
      (θ ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1}) :=
    ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩
  rw [punctured_eq_mul_indicator, punctured_eq_mul_indicator,
    isSymmetricFamily_uniformOrderStatFamily.apply hn ha hb hab hθ]
  by_cases h1 : θ ∈ {φ : Fin n → ℝ | ∀ i, φ i ≠ 1}
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hrev.mpr h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h ↦ h1 (hrev.mp h))]

/-- `puncturedUniformOrderStatFamily` refutes `IsTwoSidedMarkov` at `1 ∈ Set.uIoo (1 / 2) 2`. -/
theorem not_isTwoSidedMarkov_puncturedUniformOrderStatFamily :
    ¬ IsTwoSidedMarkov puncturedUniformOrderStatFamily := fun hM ↦ by
  have hsupp := hM.support_one_eq_uIoo
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 / 2 : ℝ) ≠ 2)
  have hmem : (1 : ℝ) ∈ Set.uIoo (1 / 2 : ℝ) 2 := by
    rw [Set.uIoo_of_lt (by norm_num : (1 / 2 : ℝ) < 2)]; norm_num
  rw [← hsupp, Function.mem_support] at hmem
  have hzero : puncturedUniformOrderStatFamily 1 (1 / 2) 2 (fun _ ↦ 1) = 0 := by
    have hn : (fun _ : Fin 1 ↦ (1 : ℝ)) ∉ {φ : Fin 1 → ℝ | ∀ i, φ i ≠ 1} := fun h ↦ h 0 rfl
    rw [punctured_eq_mul_indicator, Set.indicator_of_notMem hn, zero_mul]
  exact hmem hzero

/-- On `(1, 3)` at `s = 2, n = 1`, the literal Example 4.9 formula integrates to `4 ≠ 1`. -/
theorem literal_gappedJoint_integral_eq_four :
    (∫ x in Set.Ioo (1 : ℝ) 3, (((2 * (1 + 1) - 1).factorial : ℝ) / (((2 - 1).factorial : ℝ) ^ 1)) *
      (1 / |(3 : ℝ) - 1| ^ 1) * ∏ i : Fin (1 + 1),
        (boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) i.succ -
          boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) i.castSucc) ^ (2 - 1)) = 4 := by
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun x ↦
      3 * (|3 - x| ^ ((2 : ℝ) - 1) * |x - 1| ^ ((2 : ℝ) - 1))) fun x hx ↦ ?_).trans ?_
  · dsimp only; rw [Fin.prod_univ_two]
    change _ * _ * ((boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) ((0 : Fin 1).castSucc.succ) -
      boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) 0) ^ 1 *
      (boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) (Fin.last 2) -
      boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) ((0 : Fin 1).castSucc.succ)) ^ 1) = _
    rw [boundaryCoord_succ_castSucc, boundaryCoord_zero, boundaryCoord_last,
      abs_of_pos (sub_pos.mpr hx.2), abs_of_pos (sub_pos.mpr hx.1)]; norm_num; ring
  · rw [integral_const_mul, ← Set.uIoo_of_lt (by norm_num : (1 : ℝ) < 3),
      setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow (by norm_num) (by norm_num) (by norm_num),
      show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num,
      gamma_natCast_eq (by decide), gamma_natCast_eq (by decide)]; norm_num [Nat.factorial]

/-- On `(1, 3)` at `s = 2, n = 1`, the literal Example 4.10 formula integrates to `4 ≠ 1`. -/
theorem literal_dirichletJoint_integral_eq_four :
    (∫ x in Set.Ioo (1 : ℝ) 3, (Real.Gamma ((2 : ℝ) * ((1 : ℕ) + 1)) / (Real.Gamma (2 : ℝ)) ^ 1) *
      (1 / |(3 : ℝ) - 1| ^ 1) * ∏ i : Fin (1 + 1),
        (boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) i.succ -
          boundaryCoord 1 3 (fun _ : Fin 1 ↦ x) i.castSucc) ^ ((2 : ℝ) - 1)) = 4 := by
  rw [← literal_gappedJoint_integral_eq_four]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two, show (2 : ℝ) * ((1 : ℕ) + 1) = (4 : ℕ) by norm_num,
    gamma_natCast_eq (by decide : 1 ≤ 4),
    show Real.Gamma (2 : ℝ) = ((2 - 1).factorial : ℝ) from gamma_natCast_eq (by decide)]
  norm_num [Nat.factorial]

/-- On `(1, 5)` at `s = 2, n = 1`, the literal Example 4.9 first marginal integrates to `2 ≠ 1`. -/
theorem literal_gappedFirstMarginal_integral_eq_two :
    (∫ θ in Set.Ioo (1 : ℝ) 5, (((2 * (1 + 1) - 1).factorial : ℝ) /
      (((2 - 1).factorial : ℝ) * ((2 * 1 - 1).factorial : ℝ))) *
      (1 / |(5 : ℝ) - 1| ^ (2 * (1 + 1) - 1)) *
      |5 - θ| ^ (2 * 1 - 1) * |5 - θ| ^ (2 - 1) * |θ - 1| ^ (2 - 1)) = 2 := by
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun θ ↦
      (3 / 32 : ℝ) * (|5 - θ| ^ ((3 : ℝ) - 1) * |θ - 1| ^ ((2 : ℝ) - 1))) fun θ hθ ↦ ?_).trans ?_
  · dsimp only; rw [abs_of_pos (sub_pos.mpr hθ.2), abs_of_pos (sub_pos.mpr hθ.1),
      show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num,
      show ((2 : ℝ) - 1) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      abs_of_pos (by norm_num : (0 : ℝ) < 5 - 1)]; norm_num [Nat.factorial]; ring
  · rw [integral_const_mul, ← Set.uIoo_of_lt (by norm_num : (1 : ℝ) < 5),
      setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow (by norm_num) (by norm_num) (by norm_num),
      show (2 : ℝ) + 3 = (5 : ℕ) by norm_num, show (3 : ℝ) = (3 : ℕ) by norm_num,
      show (2 : ℝ) = (2 : ℕ) by norm_num, gamma_natCast_eq (by decide),
      gamma_natCast_eq (by decide), gamma_natCast_eq (by decide)]; norm_num [Nat.factorial]

end Papers.arxiv_2411_11425

end
