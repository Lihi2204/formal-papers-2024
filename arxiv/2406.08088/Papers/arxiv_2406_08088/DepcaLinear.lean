module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_08088.DiscreteDichotomy
public import Papers.arxiv_2406_08088.ZAlmostAutomorphic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Differential Equations with Piecewise Constant Argument (DEPCA)

This module formalizes the first half of Section 4.3 of Chávez and Quiñones Huatangari (2025,
`arXiv:2406.08088`) on complex Banach spaces `E` (specializing in particular to
`EuclideanSpace ℂ (Fin p)`) under standard Lean axioms:

1. **DEPCA solution predicates (`GenDEPCA`)**:
   `IsDEPCASolutionOn` on an arbitrary set `I ⊆ ℝ` and `IsDEPCASolution` on `ℝ`, capturing
   global continuity, one-sided lateral differentiability at integer points `ℤ`, satisfaction of
   `y'(t) = g(t, y(t), y(⌊t⌋))` on every open interval `(n, n + 1)`, and right-derivative
   satisfaction at every integer `n : ℤ`.
2. **Uniform continuity of bounded linear DEPCA solutions (`propUC`)**:
   `lipschitzWith_of_isDEPCASolution_linear` and `uniformContinuous_of_isDEPCASolution_linear`,
   proving via the Mean Value Theorem that every bounded solution of
   `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` with bounded coefficients `A, B, f` is globally
   Lipschitz and hence uniformly continuous.
3. **Variation of constants and discrete equivalence**:
   `depcaDiscreteCoeff` (`C(n)`), `depcaDiscreteForcing` (`h(n)`), `depcaPiecewiseMap`, forward
   variation-of-constants representation (`eq_depcaPiecewiseMap_of_isDEPCASolution_linear`,
   `depca_recurrence_of_isDEPCASolution_linear`), and backward reconstruction
   (`isDEPCASolution_depcaPiecewiseMap`, `isDEPCASolution_linear_iff`).
4. **Almost automorphy and the Linear DEPCA Theorem**:
   `isDiscreteAlmostAutomorphic_depcaDiscreteForcing`,
   `isBoundedZAlmostAutomorphic_depcaPiecewiseMap`, existence and uniqueness of a compact almost
   automorphic solution `existsUnique_compactAlmostAutomorphic_sol_linearDEPCA`, and the explicit
   supremum-norm bound `norm_le_of_isCompactAlmostAutomorphic_sol_linearDEPCA`.

## Source correspondence

* `main.tex` lines 1208–1322: Equations `\ref{DEPCA}`,
  `\ref{DEPCALin}`, `\ref{GenDEPCA}`, Proposition `\ref{propUC}`, Equations `\ref{2222Int}` and
  `\ref{Coeffn}`, and the linear DEPCA theorem.
-/

public section

open Filter MeasureTheory Set Topology AlmostAutomorphic
open scoped Interval NNReal

namespace Papers.arxiv_2406_08088

/-! ### 1. DEPCA Solution Predicates and Linear Right-Hand Side -/

section DEPCAPredicates

/-- A function `y : ℝ → E` is a **solution of the DEPCA** `y'(t) = g(t, y(t), y(⌊t⌋))` on
`I ⊆ ℝ` if `y` is continuous on `I`, satisfies the differential equation within `I` at every
non-integer point `t ∈ I`, satisfies the equation via its right-hand derivative at every
integer `n ∈ I`, and admits a left-hand derivative within `I` at every integer `n ∈ I`. -/
def IsDEPCASolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E → E) (I : Set ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y I ∧
    (∀ t ∈ I, t ∉ Set.range ((↑) : ℤ → ℝ) →
      HasDerivWithinAt y (g t (y t) (y (⌊t⌋ : ℝ))) I t) ∧
    (∀ n : ℤ, (n : ℝ) ∈ I →
      HasDerivWithinAt y (g (n : ℝ) (y n) (y n)) (I ∩ Set.Ici (n : ℝ)) (n : ℝ) ∧
      DifferentiableWithinAt ℝ y (I ∩ Set.Iic (n : ℝ)) (n : ℝ))

/-- Definitional unfolding of `IsDEPCASolutionOn`. -/
theorem isDEPCASolutionOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E → E) (I : Set ℝ) (y : ℝ → E) :
    IsDEPCASolutionOn g I y =
      (ContinuousOn y I ∧
        (∀ t ∈ I, t ∉ Set.range ((↑) : ℤ → ℝ) →
          HasDerivWithinAt y (g t (y t) (y (⌊t⌋ : ℝ))) I t) ∧
        (∀ n : ℤ, (n : ℝ) ∈ I →
          HasDerivWithinAt y (g (n : ℝ) (y n) (y n)) (I ∩ Set.Ici (n : ℝ)) (n : ℝ) ∧
          DifferentiableWithinAt ℝ y (I ∩ Set.Iic (n : ℝ)) (n : ℝ))) := by rfl

/-- Characterization of `IsDEPCASolutionOn`. -/
@[simp, grind =]
theorem isDEPCASolutionOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E → E} {I : Set ℝ} {y : ℝ → E} :
    IsDEPCASolutionOn g I y ↔
      ContinuousOn y I ∧
        (∀ t ∈ I, t ∉ Set.range ((↑) : ℤ → ℝ) →
          HasDerivWithinAt y (g t (y t) (y (⌊t⌋ : ℝ))) I t) ∧
        (∀ n : ℤ, (n : ℝ) ∈ I →
          HasDerivWithinAt y (g (n : ℝ) (y n) (y n)) (I ∩ Set.Ici (n : ℝ)) (n : ℝ) ∧
          DifferentiableWithinAt ℝ y (I ∩ Set.Iic (n : ℝ)) (n : ℝ)) := by rfl

/-- Whole-line solution of the DEPCA `y'(t) = g(t, y(t), y(⌊t⌋))`. -/
def IsDEPCASolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E → E) (y : ℝ → E) : Prop :=
  IsDEPCASolutionOn g Set.univ y

/-- Definitional unfolding of `IsDEPCASolution`. -/
theorem isDEPCASolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E → E) (y : ℝ → E) :
    IsDEPCASolution g y = IsDEPCASolutionOn g Set.univ y := by rfl

/-- Whole-line characterization of `IsDEPCASolution`. -/
@[simp, grind =]
theorem isDEPCASolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E → E} {y : ℝ → E} :
    IsDEPCASolution g y ↔
      Continuous y ∧
        (∀ t : ℝ, t ∉ Set.range ((↑) : ℤ → ℝ) →
          HasDerivAt y (g t (y t) (y (⌊t⌋ : ℝ))) t) ∧
        (∀ n : ℤ,
          HasDerivWithinAt y (g (n : ℝ) (y n) (y n)) (Set.Ici (n : ℝ)) (n : ℝ) ∧
          DifferentiableWithinAt ℝ y (Set.Iic (n : ℝ)) (n : ℝ)) := by
  simp only [IsDEPCASolution, isDEPCASolutionOn_iff, continuousOn_univ, mem_univ,
    true_implies, hasDerivWithinAt_univ, univ_inter]

private lemma notMem_range_intCast_of_mem_Ioo {n : ℤ} {t : ℝ}
    (ht : t ∈ Ioo (n : ℝ) ((n : ℝ) + 1)) : t ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨m, rfl⟩
  have hm1 : n < m := Int.cast_lt.mp ht.1
  have hm2 : m < n + 1 := by exact_mod_cast ht.2
  omega

/-- Open-interval characterization of whole-line DEPCA solutions on `(n, n + 1)`. -/
theorem isDEPCASolution_iff_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E → E} {y : ℝ → E} :
    IsDEPCASolution g y ↔
      Continuous y ∧
        (∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt y (g t (y t) (y n)) t) ∧
        (∀ n : ℤ,
          HasDerivWithinAt y (g (n : ℝ) (y n) (y n)) (Set.Ici (n : ℝ)) (n : ℝ) ∧
          DifferentiableWithinAt ℝ y (Set.Iic (n : ℝ)) (n : ℝ)) := by
  rw [isDEPCASolution_iff]
  refine ⟨fun ⟨hc, hne, hlat⟩ ↦ ⟨hc, fun n t ht ↦ ?_, hlat⟩,
    fun ⟨hc, hioo, hlat⟩ ↦ ⟨hc, fun t ht ↦ ?_, hlat⟩⟩
  · simpa [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩] using hne t (notMem_range_intCast_of_mem_Ioo ht)
  · exact hioo ⌊t⌋ t ⟨lt_of_le_of_ne (Int.floor_le t) fun h ↦ ht ⟨⌊t⌋, h⟩, Int.lt_floor_add_one t⟩

/-- Right-hand side `g(t, u, v) = A(t) u + B(t) v + f(t)` of the linear DEPCA `(\ref{DEPCALin})`. -/
def linearDEPCARhs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (t : ℝ) (u v : E) : E :=
  A t u + B t v + f t

/-- Definitional unfolding of `linearDEPCARhs`. -/
theorem linearDEPCARhs_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (t : ℝ) (u v : E) :
    linearDEPCARhs A B f t u v = A t u + B t v + f t := by rfl

@[simp, grind =]
theorem linearDEPCARhs_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (t : ℝ) (u v : E) :
    linearDEPCARhs A B f t u v = A t u + B t v + f t := by rfl

/-- Linearity of `IsDEPCASolution` under subtraction of two linear DEPCA solutions. -/
theorem IsDEPCASolution.sub_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : ℝ → (E →L[ℂ] E)} {f₁ f₂ y₁ y₂ : ℝ → E}
    (hy₁ : IsDEPCASolution (linearDEPCARhs A B f₁) y₁)
    (hy₂ : IsDEPCASolution (linearDEPCARhs A B f₂) y₂) :
    IsDEPCASolution (linearDEPCARhs A B (f₁ - f₂)) (y₁ - y₂) := by
  rw [isDEPCASolution_iff] at hy₁ hy₂ ⊢
  refine ⟨hy₁.1.sub hy₂.1, fun t ht ↦ ((hy₁.2.1 t ht).sub (hy₂.2.1 t ht)).congr_deriv ?_,
    fun n ↦ ⟨((hy₁.2.2 n).1.sub (hy₂.2.2 n).1).congr_deriv ?_,
      (hy₁.2.2 n).2.sub (hy₂.2.2 n).2⟩⟩ <;>
  · simp only [linearDEPCARhs_apply, Pi.sub_apply, map_sub]; abel

end DEPCAPredicates

/-! ### 2. Uniform Continuity of Bounded Linear DEPCA Solutions (`propUC`) -/

section PropositionUC

private lemma norm_sub_le_of_isDEPCASolution_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E → E → E} {y : ℝ → E} (hy : IsDEPCASolution g y) {M : ℝ}
    (hM : ∀ t : ℝ, t ∉ Set.range ((↑) : ℤ → ℝ) → ‖g t (y t) (y (⌊t⌋ : ℝ))‖ ≤ M)
    (k : ℤ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1))
    (ht₂ : t₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hle : t₁ ≤ t₂) :
    ‖y t₂ - y t₁‖ ≤ M * (t₂ - t₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hy' := isDEPCASolution_iff.mp hy
  have hz : Tendsto (fun n : ℕ ↦ (t₂ - t₁) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let a : ℕ → ℝ := fun n ↦ t₁ + (t₂ - t₁) / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ t₂ - (t₂ - t₁) / ((n : ℝ) + 3)
  have hterm : ∀ n : ℕ, ‖y (b n) - y (a n)‖ ≤ M * (b n - a n) := fun n ↦ by
    have hd_pos : 0 < (t₂ - t₁) / ((n : ℝ) + 3) := by positivity
    have hd_half : (t₂ - t₁) / ((n : ℝ) + 3) < (t₂ - t₁) / 2 := by gcongr; linarith
    have ha0 : (k : ℝ) < a n := by change (k : ℝ) < t₁ + _; linarith [ht₁.1]
    have hb0 : b n < (k : ℝ) + 1 := by change t₂ - _ < (k : ℝ) + 1; linarith [ht₂.2]
    have hab : a n ≤ b n := by change t₁ + _ ≤ t₂ - _; linarith
    have hsub : Icc (a n) (b n) ⊆ Ioo (k : ℝ) ((k : ℝ) + 1) := fun _ ht ↦
      ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb0⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      (convex_Icc (a n) (b n)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hy'.2.1 t (notMem_range_intCast_of_mem_Ioo (hsub ht))).hasDerivWithinAt)
        (fun t ht ↦ hM t (notMem_range_intCast_of_mem_Ioo (hsub ht))) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have ha_lim : Tendsto a atTop (𝓝 t₁) := by simpa [a] using tendsto_const_nhds.add hz
  have hb_lim : Tendsto b atTop (𝓝 t₂) := by simpa [b] using tendsto_const_nhds.sub hz
  exact le_of_tendsto_of_tendsto'
    (((hy'.1.continuousAt.tendsto.comp hb_lim).sub (hy'.1.continuousAt.tendsto.comp ha_lim)).norm)
    (tendsto_const_nhds.mul (hb_lim.sub ha_lim)) hterm

private lemma norm_sub_le_of_isDEPCASolution_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E → E → E} {y : ℝ → E} (hy : IsDEPCASolution g y) {M : ℝ}
    (hM : ∀ t : ℝ, t ∉ Set.range ((↑) : ℤ → ℝ) → ‖g t (y t) (y (⌊t⌋ : ℝ))‖ ≤ M)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) : ‖y t₂ - y t₁‖ ≤ M * (t₂ - t₁) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (Int.floor_mono hle))
  induction m generalizing t₁ with
  | zero =>
    refine norm_sub_le_of_isDEPCASolution_Icc hy hM ⌊t₁⌋
      ⟨Int.floor_le t₁, (Int.lt_floor_add_one t₁).le⟩ ?_ hle
    rw [show ⌊t₁⌋ = ⌊t₂⌋ by omega]; exact ⟨Int.floor_le t₂, (Int.lt_floor_add_one t₂).le⟩
  | succ m ih =>
    let k₁ : ℤ := ⌊t₁⌋ + 1
    have ht₁_k₁ : t₁ ≤ (k₁ : ℝ) := by push_cast [k₁]; exact (Int.lt_floor_add_one t₁).le
    have hk₁_t₂ : (k₁ : ℝ) ≤ t₂ := (Int.cast_le.mpr (by omega : k₁ ≤ ⌊t₂⌋)).trans (Int.floor_le t₂)
    have h1 := norm_sub_le_of_isDEPCASolution_Icc hy hM ⌊t₁⌋
      ⟨Int.floor_le t₁, (Int.lt_floor_add_one t₁).le⟩
      (by push_cast [k₁]; exact ⟨by linarith, le_rfl⟩) ht₁_k₁
    have h2 := ih hk₁_t₂ (by rw [Int.floor_intCast]; omega)
    calc ‖y t₂ - y t₁‖ = ‖(y t₂ - y (k₁ : ℝ)) + (y (k₁ : ℝ) - y t₁)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y t₂ - y (k₁ : ℝ)‖ + ‖y (k₁ : ℝ) - y t₁‖ := norm_add_le _ _
      _ ≤ M * (t₂ - (k₁ : ℝ)) + M * ((k₁ : ℝ) - t₁) := add_le_add h2 h1
      _ = M * (t₂ - t₁) := by ring

/-- Every DEPCA solution whose right-hand side is uniformly bounded on `ℝ \ ℤ` is globally
Lipschitz on `ℝ`. -/
theorem lipschitzWith_of_isDEPCASolution_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E → E → E} {y : ℝ → E} (hy : IsDEPCASolution g y) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, t ∉ Set.range ((↑) : ℤ → ℝ) → ‖g t (y t) (y (⌊t⌋ : ℝ))‖ ≤ M) :
    LipschitzWith M.toNNReal y := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal M hM0]
  rcases le_total t₁ t₂ with hle | hle
  · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_sub_le_of_isDEPCASolution_le hy hM hle
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_sub_le_of_isDEPCASolution_le hy hM hle

/-- Every bounded solution of the linear DEPCA `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` with
bounded `A, B, f` is globally Lipschitz on `ℝ`. -/
theorem lipschitzWith_of_isDEPCASolution_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : ℝ → (E →L[ℂ] E)} {f y : ℝ → E}
    (hA : Bornology.IsBounded (Set.range A)) (hB : Bornology.IsBounded (Set.range B))
    (hf : Bornology.IsBounded (Set.range f)) (hy_bdd : Bornology.IsBounded (Set.range y))
    (hy_sol : IsDEPCASolution (linearDEPCARhs A B f) y) :
    ∃ M : ℝ≥0, LipschitzWith M y := by
  obtain ⟨Ma, hMa⟩ := isBounded_iff_forall_norm_le.mp hA
  obtain ⟨Mb, hMb⟩ := isBounded_iff_forall_norm_le.mp hB
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf
  obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  let M : ℝ := max Ma 0 * max My 0 + max Mb 0 * max My 0 + max Mf 0
  refine ⟨M.toNNReal,
    lipschitzWith_of_isDEPCASolution_of_norm_le hy_sol (by positivity) fun t _ ↦ ?_⟩
  rw [linearDEPCARhs_apply]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (((A t).le_opNorm _).trans (mul_le_mul ((hMa _ ⟨t, rfl⟩).trans (le_max_left _ _))
      ((hMy _ ⟨t, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)))
    (((B t).le_opNorm _).trans (mul_le_mul ((hMb _ ⟨t, rfl⟩).trans (le_max_left _ _))
      ((hMy _ ⟨(⌊t⌋ : ℝ), rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)))))
    ((hMf _ ⟨t, rfl⟩).trans (le_max_left _ _)))

/-- **Proposition `propUC`**: every bounded solution of the linear DEPCA
`y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` with bounded coefficients `A, B, f` is uniformly
continuous on `ℝ`. -/
theorem uniformContinuous_of_isDEPCASolution_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : ℝ → (E →L[ℂ] E)} {f y : ℝ → E}
    (hA : Bornology.IsBounded (Set.range A)) (hB : Bornology.IsBounded (Set.range B))
    (hf : Bornology.IsBounded (Set.range f)) (hy_bdd : Bornology.IsBounded (Set.range y))
    (hy_sol : IsDEPCASolution (linearDEPCARhs A B f) y) :
    UniformContinuous y :=
  let ⟨_, hL⟩ := lipschitzWith_of_isDEPCASolution_linear hA hB hf hy_bdd hy_sol
  hL.uniformContinuous

end PropositionUC

/-! ### 3. Variation of Constants and Reduction to the Difference Equation -/

section VariationOfConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Discrete homogeneous coefficient operator `C(n)` in `(\ref{Coeffn})`:
`C(n) = Φ(n + 1, n) + ∫ u in n..n + 1, Φ(n + 1, u) ∘ B(u)`. -/
noncomputable def depcaDiscreteCoeff (A B : ℝ → (E →L[ℂ] E)) (n : ℤ) : E →L[ℂ] E :=
  propagator A ((n : ℝ) + 1) (n : ℝ) +
    ∫ u in (n : ℝ)..((n : ℝ) + 1), (propagator A ((n : ℝ) + 1) u).comp (B u)

/-- Definitional unfolding of `depcaDiscreteCoeff`. -/
theorem depcaDiscreteCoeff_def (A B : ℝ → (E →L[ℂ] E)) (n : ℤ) :
    depcaDiscreteCoeff A B n =
      propagator A ((n : ℝ) + 1) (n : ℝ) +
        ∫ u in (n : ℝ)..((n : ℝ) + 1), (propagator A ((n : ℝ) + 1) u).comp (B u) := by rfl

/-- Discrete forcing term `h(n)` in `(\ref{Coeffn})`:
`h(n) = ∫ u in n..n + 1, Φ(n + 1, u) f(u)`. -/
noncomputable def depcaDiscreteForcing (A : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (n : ℤ) : E :=
  ∫ u in (n : ℝ)..((n : ℝ) + 1), propagator A ((n : ℝ) + 1) u (f u)

/-- Definitional unfolding of `depcaDiscreteForcing`. -/
theorem depcaDiscreteForcing_def (A : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (n : ℤ) :
    depcaDiscreteForcing A f n =
      ∫ u in (n : ℝ)..((n : ℝ) + 1), propagator A ((n : ℝ) + 1) u (f u) := by rfl

/-- Piecewise variation-of-constants extension `(\ref{2222Int})` constructed from a discrete
sequence `yseq : ℤ → E` on each unit interval `[n, n + 1)`. -/
noncomputable def depcaPiecewiseMap (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E)
    (yseq : ℤ → E) (t : ℝ) : E :=
  (propagator A t (⌊t⌋ : ℝ) +
      ∫ u in (⌊t⌋ : ℝ)..t, (propagator A t u).comp (B u)) (yseq ⌊t⌋) +
    ∫ u in (⌊t⌋ : ℝ)..t, propagator A t u (f u)

/-- Definitional unfolding of `depcaPiecewiseMap`. -/
theorem depcaPiecewiseMap_def (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (yseq : ℤ → E) (t : ℝ) :
    depcaPiecewiseMap A B f yseq t =
      (propagator A t (⌊t⌋ : ℝ) +
          ∫ u in (⌊t⌋ : ℝ)..t, (propagator A t u).comp (B u)) (yseq ⌊t⌋) +
        ∫ u in (⌊t⌋ : ℝ)..t, propagator A t u (f u) := by rfl

@[simp, grind =]
theorem depcaPiecewiseMap_int {A : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (yseq : ℤ → E) (n : ℤ) :
    depcaPiecewiseMap A B f yseq (n : ℝ) = yseq n := by
  simp [depcaPiecewiseMap_def, propagator_self hA]

/-- Explicit formula for `depcaPiecewiseMap A B f yseq t` on `[n, n + 1)`. -/
theorem depcaPiecewiseMap_eq_of_mem_Ico (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E) (yseq : ℤ → E)
    {n : ℤ} {t : ℝ} (ht : t ∈ Ico (n : ℝ) ((n : ℝ) + 1)) :
    depcaPiecewiseMap A B f yseq t =
      (propagator A t (n : ℝ) +
          ∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) (yseq n) +
        ∫ u in (n : ℝ)..t, propagator A t u (f u) := by
  rw [depcaPiecewiseMap_def, Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩]

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma eqOn_uIoo_piecewiseExtension {f : ℝ → E} (n : ℤ) {a b : ℝ}
    (ha : a ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hb : b ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    (uIoo a b).EqOn (piecewiseExtension f n) f := fun _ hu ↦
  piecewiseExtension_apply_of_ne (hu.2.trans_le (max_le ha.2 hb.2)).ne

private lemma integral_propagator_B_add_f {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (n : ℤ) (v : E)
    {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    (∫ u in (n : ℝ)..t, propagator A t u (B u v + f u)) =
      (∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) v +
        ∫ u in (n : ℝ)..t, propagator A t u (f u) := by
  have hΦ : Continuous (fun u ↦ (propagator A t u).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp
      ((continuous_propagator hA).comp (continuous_const.prodMk continuous_id))
  have h1 : IntervalIntegrable (fun u ↦ propagator A t u (B u v)) volume (n : ℝ) t :=
    (hΦ.clm_apply (hB.clm_apply continuous_const)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u ↦ propagator A t u (f u)) volume (n : ℝ) t := by
    have hcont : ContinuousOn (fun u ↦ propagator A t u (piecewiseExtension f n u))
        (Icc (n : ℝ) ((n : ℝ) + 1)) := fun u hu ↦
      hΦ.continuousWithinAt.clm_apply (continuousOn_piecewiseExtension hf n u hu)
    exact ((hcont.mono (uIcc_subset_Icc (left_mem_Icc.mpr (by linarith)) ht)).intervalIntegrable
      ).congr_uIoo fun u hu ↦ by
      dsimp only
      rw [eqOn_uIoo_piecewiseExtension n (left_mem_Icc.mpr (by linarith)) ht hu]
  have hcomp_int : IntervalIntegrable (fun u ↦ (propagator A t u).comp (B u)) volume (n : ℝ) t :=
    ((ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
      (((continuous_propagator hA).comp (continuous_const.prodMk continuous_id)).prodMk
        hB)).intervalIntegrable _ _
  have hcomm : (∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) v =
      ∫ u in (n : ℝ)..t, propagator A t u (B u v) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ) hcomp_int).symm
  simp_rw [map_add]
  rw [intervalIntegral.integral_add h1 h2, hcomm]

private lemma eq_depca_on_Icc_of_isDEPCASolution_linear {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) {y : ℝ → E}
    (hy : IsDEPCASolution (linearDEPCARhs A B f) y) (n : ℤ) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    y t = (propagator A t (n : ℝ) + ∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) (y n) +
      ∫ u in (n : ℝ)..t, propagator A t u (f u) := by
  have hy' := isDEPCASolution_iff_Ioo.mp hy
  have hf_int : IntervalIntegrable (fun u ↦ B u (y n) + f u) volume (n : ℝ) ((n : ℝ) + 1) :=
    ((hB.clm_apply continuous_const).intervalIntegrable _ _).add
      ((((continuousOn_piecewiseExtension hf n).mono
        (uIcc_of_le (by linarith)).subset).intervalIntegrable).congr_uIoo
        (eqOn_uIoo_piecewiseExtension n (left_mem_Icc.mpr (by linarith))
          (right_mem_Icc.mpr (by linarith))))
  have hvoc := eq_propagator_add_integral_unit hA hy'.1.continuousOn
    (fun τ hτ ↦ (hy'.2.1 n τ hτ).congr_deriv (by simp [linearDEPCARhs_apply, add_assoc]))
    hf_int ht
  rw [hvoc, integral_propagator_B_add_f hA hB hf n (y n) ht]
  simp [add_assoc]

/-- **Forward variation-of-constants identity (`\ref{2222Int}`)**: every solution `y` of the
linear DEPCA `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` with continuous `A, B` and
`f ∈ PC_ℤ(ℝ; E)` satisfies `y t = depcaPiecewiseMap A B f (fun k ↦ y k) t` for all `t : ℝ`. -/
theorem eq_depcaPiecewiseMap_of_isDEPCASolution_linear {A B : ℝ → (E →L[ℂ] E)}
    (hA : Continuous A) (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    {y : ℝ → E} (hy : IsDEPCASolution (linearDEPCARhs A B f) y) (t : ℝ) :
    y t = depcaPiecewiseMap A B f (fun k ↦ y k) t := by
  have ht_Ico : t ∈ Ico (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1) := ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
  rw [depcaPiecewiseMap_eq_of_mem_Ico A B f (fun k ↦ y k) ht_Ico]
  exact eq_depca_on_Icc_of_isDEPCASolution_linear hA hB hf hy ⌊t⌋ (Ico_subset_Icc_self ht_Ico)

/-- **Forward difference equation**: every solution `y` of the linear DEPCA satisfies
`y(n + 1) = C(n) y(n) + h(n)` for all `n : ℤ`. -/
theorem depca_recurrence_of_isDEPCASolution_linear {A B : ℝ → (E →L[ℂ] E)}
    (hA : Continuous A) (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    {y : ℝ → E} (hy : IsDEPCASolution (linearDEPCARhs A B f) y) (n : ℤ) :
    y ((n + 1 : ℤ) : ℝ) = depcaDiscreteCoeff A B n (y n) + depcaDiscreteForcing A f n := by
  rw [Int.cast_add, Int.cast_one, depcaDiscreteCoeff_def, depcaDiscreteForcing_def]
  exact eq_depca_on_Icc_of_isDEPCASolution_linear hA hB hf hy n (right_mem_Icc.mpr (by linarith))

private noncomputable def unitClamp (n : ℤ) (u : ℝ) : ℝ := max (n : ℝ) (min u ((n : ℝ) + 1))

private lemma unitClamp_mem_Icc (n : ℤ) (u : ℝ) :
    unitClamp n u ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma unitClamp_eq_self {n : ℤ} {u : ℝ} (hu : u ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    unitClamp n u = u := by simp [unitClamp, min_eq_left hu.2, max_eq_right hu.1]

private noncomputable def depcaIntervalSmooth (A B : ℝ → (E →L[ℂ] E)) (f : ℝ → E)
    (yseq : ℤ → E) (n : ℤ) (t : ℝ) : E :=
  propagator A t (n : ℝ) (yseq n) +
    ∫ u in (n : ℝ)..t,
      propagator A t u (B (unitClamp n u) (yseq n) + piecewiseExtension f n (unitClamp n u))

private lemma depcaIntervalSmooth_eq_on_Icc {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (yseq : ℤ → E)
    (n : ℤ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    depcaIntervalSmooth A B f yseq n t =
      (propagator A t (n : ℝ) + ∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) (yseq n) +
        ∫ u in (n : ℝ)..t, propagator A t u (f u) := by
  rw [depcaIntervalSmooth]
  have hcongr : (∫ u in (n : ℝ)..t,
      propagator A t u (B (unitClamp n u) (yseq n) + piecewiseExtension f n (unitClamp n u))) =
      ∫ u in (n : ℝ)..t, propagator A t u (B u (yseq n) + f u) := by
    refine intervalIntegral.integral_congr_uIoo fun u hu ↦ ?_
    have hu_cc := uIcc_subset_Icc (left_mem_Icc.mpr (by linarith)) ht (Ioo_subset_Icc_self hu)
    rw [unitClamp_eq_self hu_cc,
      piecewiseExtension_apply_of_ne (hu.2.trans_le (max_le (by linarith) ht.2)).ne]
  rw [hcongr, integral_propagator_B_add_f hA hB hf n (yseq n) ht]; simp [add_assoc]

private lemma hasDerivAt_propagator_fst_real {A : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (t s : ℝ) :
    HasDerivAt (fun τ ↦ (propagator A τ s).restrictScalars ℝ)
      (((A t).comp (propagator A t s)).restrictScalars ℝ) t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_propagator_fst hA t s)).congr_deriv (by ext x; rfl)

private lemma hasDerivAt_depcaIntervalSmooth {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (yseq : ℤ → E)
    (n : ℤ) (t : ℝ) :
    HasDerivAt (depcaIntervalSmooth A B f yseq n)
      (A t (depcaIntervalSmooth A B f yseq n t) +
        (B (unitClamp n t) (yseq n) + piecewiseExtension f n (unitClamp n t))) t := by
  let b : ℝ → E := fun u ↦ B (unitClamp n u) (yseq n) + piecewiseExtension f n (unitClamp n u)
  have hb_cont : Continuous b :=
    ((hB.comp (continuous_const.max (continuous_id.min continuous_const))).clm_apply
      continuous_const).add
      ((continuousOn_piecewiseExtension hf n).comp_continuous
        (continuous_const.max (continuous_id.min continuous_const)) (unitClamp_mem_Icc n))
  let g : ℝ → E := fun u ↦ propagator A 0 u (b u)
  have hg_cont : Continuous g :=
    ((continuous_propagator hA).comp (continuous_const.prodMk continuous_id)).clm_apply hb_cont
  let J : ℝ → E := fun τ ↦ ∫ u in (n : ℝ)..τ, g u
  have hJ_deriv : HasDerivAt J (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (n : ℝ) t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hsmooth_eq : depcaIntervalSmooth A B f yseq n =
      fun τ ↦ propagator A τ (n : ℝ) (yseq n) + propagator A τ 0 (J τ) := by
    funext τ; dsimp only [depcaIntervalSmooth, J, g, b]; congr 1
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      ((propagator A τ 0).restrictScalars ℝ) (hg_cont.intervalIntegrable (n : ℝ) τ)
    exact (intervalIntegral.integral_congr fun u _ ↦
      (propagator_comp_apply hA τ 0 u _).symm).trans hcomm
  have hΦn : HasDerivAt (fun τ ↦ propagator A τ (n : ℝ) (yseq n))
      (A t (propagator A t (n : ℝ) (yseq n))) t := by
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      map_zero, add_zero] using
      (hasDerivAt_propagator_fst_real hA t (n : ℝ)).clm_apply (hasDerivAt_const t (yseq n))
  have hΦJ : HasDerivAt (fun τ ↦ propagator A τ 0 (J τ))
      (A t (propagator A t 0 (J t)) + b t) t := by
    refine ((hasDerivAt_propagator_fst_real hA t 0).clm_apply hJ_deriv).congr_deriv ?_
    change A t (propagator A t 0 (J t)) + propagator A t 0 (propagator A 0 t (b t)) = _
    rw [propagator_comp_symm_apply hA]
  rw [hsmooth_eq]
  refine (hΦn.add hΦJ).congr_deriv ?_
  change A t (propagator A t (n : ℝ) (yseq n)) + (A t (propagator A t 0 (J t)) + b t) =
    A t (propagator A t (n : ℝ) (yseq n) + propagator A t 0 (J t)) + b t
  rw [map_add, add_assoc]

private lemma eqOn_depcaPiecewiseMap_depcaIntervalSmooth {A B : ℝ → (E →L[ℂ] E)}
    (hA : Continuous A) (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    {yseq : ℤ → E}
    (hrec : ∀ n : ℤ, yseq (n + 1) = depcaDiscreteCoeff A B n (yseq n) + depcaDiscreteForcing A f n)
    (n : ℤ) :
    EqOn (depcaPiecewiseMap A B f yseq) (depcaIntervalSmooth A B f yseq n)
      (Icc (n : ℝ) ((n : ℝ) + 1)) := fun _ ht ↦ by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [depcaIntervalSmooth_eq_on_Icc hA hB hf yseq n ht,
      depcaPiecewiseMap_eq_of_mem_Ico A B f yseq ⟨ht.1, hlt⟩]
  · have h1 : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, depcaPiecewiseMap_int hA, hrec n, ← h1,
      depcaIntervalSmooth_eq_on_Icc hA hB hf yseq n (right_mem_Icc.mpr (by linarith)),
      depcaDiscreteCoeff_def, depcaDiscreteForcing_def]

/-- **Backward continuity**: if `yseq : ℤ → E` solves `yseq (n + 1) = C(n) yseq(n) + h(n)`
for all `n : ℤ`, then `depcaPiecewiseMap A B f yseq` is continuous on `ℝ`. -/
theorem continuous_depcaPiecewiseMap {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) {yseq : ℤ → E}
    (hrec : ∀ n : ℤ, yseq (n + 1) =
      depcaDiscreteCoeff A B n (yseq n) + depcaDiscreteForcing A f n) :
    Continuous (depcaPiecewiseMap A B f yseq) := by
  have heq_Icc := eqOn_depcaPiecewiseMap_depcaIntervalSmooth hA hB hf hrec
  have hcont_Icc : ∀ n : ℤ,
      ContinuousOn (depcaPiecewiseMap A B f yseq) (Icc (n : ℝ) ((n : ℝ) + 1)) := fun n ↦
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_depcaIntervalSmooth hA hB hf yseq n t).continuousAt).continuousOn.congr
      (heq_Icc n)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let n : ℤ := ⌊t⌋
  have hsub : Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) ⊆
      Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) ((n : ℝ) + 1) := fun x hx ↦ by
    rcases le_or_gt x (n : ℝ) with hle | hgt
    · exact Or.inl ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
    · exact Or.inr ⟨hgt.le, hx.2.le⟩
  exact (((hcont_Icc (n - 1)).union_of_isClosed (hcont_Icc n) isClosed_Icc isClosed_Icc).mono
    hsub).continuousAt (Ioo_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t))

/-- **Backward DEPCA solution theorem**: if `yseq : ℤ → E` solves
`yseq (n + 1) = C(n) yseq(n) + h(n)` for all `n : ℤ`, then `depcaPiecewiseMap A B f yseq`
is a solution of the linear DEPCA `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` on `ℝ`. -/
theorem isDEPCASolution_depcaPiecewiseMap {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) {yseq : ℤ → E}
    (hrec : ∀ n : ℤ, yseq (n + 1) =
      depcaDiscreteCoeff A B n (yseq n) + depcaDiscreteForcing A f n) :
    IsDEPCASolution (linearDEPCARhs A B f) (depcaPiecewiseMap A B f yseq) := by
  have heq_Icc := eqOn_depcaPiecewiseMap_depcaIntervalSmooth hA hB hf hrec
  refine isDEPCASolution_iff_Ioo.mpr
    ⟨continuous_depcaPiecewiseMap hA hB hf hrec, fun n t ht ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · have ht_cc : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) := Ioo_subset_Icc_self ht
    refine ((hasDerivAt_depcaIntervalSmooth hA hB hf yseq n t).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
        heq_Icc n (Ioo_subset_Icc_self hu))).congr_deriv ?_
    rw [← heq_Icc n ht_cc, ← depcaPiecewiseMap_int hA B f yseq n, unitClamp_eq_self ht_cc,
      piecewiseExtension_apply_of_ne ht.2.ne, linearDEPCARhs_apply, add_assoc]
  · have hn_cc : (n : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) := left_mem_Icc.mpr (by linarith)
    refine (((hasDerivAt_depcaIntervalSmooth hA hB hf yseq n (n : ℝ)).hasDerivWithinAt
      (s := Set.Ici (n : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Ico_mem_nhdsGE (by linarith : (n : ℝ) < (n : ℝ) + 1)) fun u hu ↦
        heq_Icc n (Ico_subset_Icc_self hu)) (heq_Icc n hn_cc)).congr_deriv ?_
    rw [← heq_Icc n hn_cc, ← depcaPiecewiseMap_int hA B f yseq n, unitClamp_eq_self hn_cc,
      piecewiseExtension_apply_of_ne (by linarith : (n : ℝ) ≠ (n : ℝ) + 1),
      linearDEPCARhs_apply, add_assoc]
  · have hn_cc : (n : ℝ) ∈ Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) := by
      rw [Int.cast_sub, Int.cast_one]; exact ⟨by linarith, by linarith⟩
    exact (((hasDerivAt_depcaIntervalSmooth hA hB hf yseq (n - 1) (n : ℝ)).hasDerivWithinAt
      (s := Set.Iic (n : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Ioc_mem_nhdsLE (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < (n : ℝ)))
        fun u hu ↦ heq_Icc (n - 1) ⟨hu.1.le, by push_cast; linarith [hu.2]⟩)
      (heq_Icc (n - 1) hn_cc)).differentiableWithinAt

/-- Equivalence between linear DEPCA solutions on `ℝ` and solutions of the discrete recurrence
`y(n + 1) = C(n) y(n) + h(n)` extended via `depcaPiecewiseMap`. -/
theorem isDEPCASolution_linear_iff {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (y : ℝ → E) :
    IsDEPCASolution (linearDEPCARhs A B f) y ↔
      (∀ t : ℝ, y t = depcaPiecewiseMap A B f (fun k ↦ y k) t) ∧
        ∀ n : ℤ, y ((n + 1 : ℤ) : ℝ) =
          depcaDiscreteCoeff A B n (y n) + depcaDiscreteForcing A f n := by
  refine ⟨fun hy ↦ ⟨eq_depcaPiecewiseMap_of_isDEPCASolution_linear hA hB hf hy,
      depca_recurrence_of_isDEPCASolution_linear hA hB hf hy⟩, fun ⟨hmap, hrec⟩ ↦ ?_⟩
  rw [show y = depcaPiecewiseMap A B f (fun k ↦ y k) from funext hmap]
  exact isDEPCASolution_depcaPiecewiseMap hA hB hf hrec

end VariationOfConstants

/-! ### 4. Almost Automorphy Transfer and the Linear DEPCA Theorem -/

section LinearDEPCAThm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma aestronglyMeasurable_of_isPiecewiseContinuousZ {F : Type*}
    [NormedAddCommGroup F] {g : ℝ → F} (hg : IsPiecewiseContinuousZ g) :
    AEStronglyMeasurable g volume := by
  have hunion : (⋃ n : ℤ, Ico (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
    ext t; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    exact ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
  rw [← Measure.restrict_univ (μ := volume), ← hunion, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ ((isPiecewiseContinuousZ_iff.mp hg).1 n).aestronglyMeasurable measurableSet_Ico

private lemma aestronglyMeasurable_shift {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : AEStronglyMeasurable g volume) (s : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ g (u + s)) volume :=
  hg.comp_quasiMeasurePreserving (measurePreserving_add_right volume s).quasiMeasurePreserving

omit [CompleteSpace E] in
private lemma tendsto_clm_apply {T : ℕ → E →L[ℂ] E} {v : ℕ → E} {T₀ : E →L[ℂ] E} {v₀ : E}
    (hT : Tendsto T atTop (𝓝 T₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ T n (v n)) atTop (𝓝 (T₀ v₀)) :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).continuous₂.tendsto (T₀.restrictScalars ℝ, v₀)).comp
    ((((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.tendsto T₀).comp hT).prodMk_nhds
      hv)

private lemma tendsto_integral_bilin {𝕜 G₁ G₂ G₃ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    [NormedAddCommGroup G₃] [NormedSpace 𝕜 G₃] [NormedSpace ℝ G₃]
    (bilin : G₁ →L[𝕜] G₂ →L[𝕜] G₃) {P : ℕ → ℝ → G₁} {P₀ : ℝ → G₁}
    {g : ℕ → ℝ → G₂} {g₀ : ℝ → G₂} {a b CP Cg : ℝ} (hab : a ≤ b)
    (hP_meas : ∀ k : ℕ, AEStronglyMeasurable (P k) (volume.restrict (Ioc a b)))
    (hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Ioc a b)))
    (hP_bd : ∀ k : ℕ, ∀ u ∈ Ioc a b, ‖P k u‖ ≤ CP)
    (hg_bd : ∀ k : ℕ, ∀ u ∈ Ioc a b, ‖g k u‖ ≤ Cg)
    (hP_lim : ∀ u ∈ Ioc a b, Tendsto (fun k ↦ P k u) atTop (𝓝 (P₀ u)))
    (hg_lim : ∀ u ∈ Ioc a b, Tendsto (fun k ↦ g k u) atTop (𝓝 (g₀ u))) :
    Tendsto (fun k ↦ ∫ u in a..b, bilin (P k u) (g k u)) atTop
      (𝓝 (∫ u in a..b, bilin (P₀ u) (g₀ u))) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖bilin‖ * CP * Cg)
    (fun k ↦ bilin.aestronglyMeasurable_comp₂ (hP_meas k) (hg_meas k))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (bilin.le_opNorm₂ (P k u) (g k u)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hP_bd k u hu) (norm_nonneg _)) (hg_bd k u hu)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hP_bd k u hu))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (bilin.continuous₂.tendsto (P₀ u, g₀ u)).comp ((hP_lim u hu).prodMk_nhds (hg_lim u hu))

omit [CompleteSpace E] in
private lemma tendsto_integral_eval_unif {P : ℕ → ℝ → ℝ → E →L[ℂ] E} {P₀ : ℝ × ℝ → E →L[ℂ] E}
    {g : ℕ → ℝ → E} {g₀ : ℝ → E} {a b CP Cg : ℝ} (hab : a ≤ b)
    (hP_cont : ∀ k : ℕ, Continuous (P k b))
    (hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Ioc a b)))
    (hP_bd : ∀ k : ℕ, ∀ u ∈ Ioc a b, ‖P k b u‖ ≤ CP)
    (hg_bd : ∀ k : ℕ, ∀ u ∈ Ioc a b, ‖g k u‖ ≤ Cg)
    (hP_unif : TendstoUniformlyOn (fun k (p : ℝ × ℝ) ↦ P k p.1 p.2) P₀ atTop (Icc a b ×ˢ Icc a b))
    (hg_lim : ∀ u : ℝ, Tendsto (fun k ↦ g k u) atTop (𝓝 (g₀ u))) :
    Tendsto (fun k ↦ ∫ u in a..b, P k b u (g k u)) atTop
      (𝓝 (∫ u in a..b, P₀ (b, u) (g₀ u))) :=
  tendsto_integral_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    (P := fun k u ↦ (P k b u).restrictScalars ℝ) (P₀ := fun u ↦ (P₀ (b, u)).restrictScalars ℝ) hab
    (fun k ↦ ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp
      (hP_cont k)).aestronglyMeasurable)
    hg_meas (fun k u hu ↦ by simpa [ContinuousLinearMap.norm_restrictScalars] using hP_bd k u hu)
    hg_bd (fun u hu ↦ ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.tendsto _).comp
      (hP_unif.tendsto_at (x := (b, u)) ⟨right_mem_Icc.mpr hab, Ioc_subset_Icc_self hu⟩))
    (fun u _ ↦ hg_lim u)

omit [CompleteSpace E] in
private lemma tendsto_depcaPiecewiseMap_term {P : ℕ → ℝ → ℝ → E →L[ℂ] E}
    {P₀ : ℝ × ℝ → E →L[ℂ] E} {B : ℕ → ℝ → E →L[ℂ] E} {B₀ : ℝ → E →L[ℂ] E}
    {f : ℕ → ℝ → E} {f₀ : ℝ → E} {y : ℕ → E} {y₀ : E} {n : ℤ} {t CP CB Cf : ℝ}
    (ht_le : (n : ℝ) ≤ t) (hP_cont : ∀ k : ℕ, Continuous (P k t))
    (hB_meas : ∀ k : ℕ, AEStronglyMeasurable (B k) (volume.restrict (Ioc (n : ℝ) t)))
    (hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) (volume.restrict (Ioc (n : ℝ) t)))
    (hP_bd : ∀ k : ℕ, ∀ u ∈ Ioc (n : ℝ) t, ‖P k t u‖ ≤ CP)
    (hB_bd : ∀ k : ℕ, ∀ u ∈ Ioc (n : ℝ) t, ‖B k u‖ ≤ CB)
    (hf_bd : ∀ k : ℕ, ∀ u ∈ Ioc (n : ℝ) t, ‖f k u‖ ≤ Cf)
    (hP_unif : TendstoUniformlyOn (fun k (p : ℝ × ℝ) ↦ P k p.1 p.2) P₀ atTop
      (Icc (n : ℝ) t ×ˢ Icc (n : ℝ) t))
    (hB_lim : ∀ u : ℝ, Tendsto (fun k ↦ B k u) atTop (𝓝 (B₀ u)))
    (hf_lim : ∀ u : ℝ, Tendsto (fun k ↦ f k u) atTop (𝓝 (f₀ u)))
    (hy_lim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ (P k t (n : ℝ) + ∫ u in (n : ℝ)..t, (P k t u).comp (B k u)) (y k) +
      ∫ u in (n : ℝ)..t, P k t u (f k u)) atTop
      (𝓝 ((P₀ (t, (n : ℝ)) + ∫ u in (n : ℝ)..t, (P₀ (t, u)).comp (B₀ u)) y₀ +
        ∫ u in (n : ℝ)..t, P₀ (t, u) (f₀ u))) := by
  have hPB : Tendsto (fun k ↦ ∫ u in (n : ℝ)..t, (P k t u).comp (B k u)) atTop
      (𝓝 (∫ u in (n : ℝ)..t, (P₀ (t, u)).comp (B₀ u))) :=
    tendsto_integral_bilin (ContinuousLinearMap.compL ℂ E E E) ht_le
      (fun k ↦ (hP_cont k).aestronglyMeasurable) hB_meas hP_bd hB_bd
      (fun u hu ↦ hP_unif.tendsto_at ⟨right_mem_Icc.mpr ht_le, Ioc_subset_Icc_self hu⟩)
      fun u _ ↦ hB_lim u
  have hP0 := hP_unif.tendsto_at (x := (t, (n : ℝ)))
    ⟨right_mem_Icc.mpr ht_le, left_mem_Icc.mpr ht_le⟩
  exact (tendsto_clm_apply (hP0.add hPB) hy_lim).add
    (tendsto_integral_eval_unif ht_le hP_cont hf_meas hP_bd hf_bd hP_unif hf_lim)

private lemma norm_propagator_shift_le_exp {A : ℝ → (E →L[ℂ] E)} (hA : Continuous A) {M_A : ℝ}
    (hMA : ∀ τ : ℝ, ‖A τ‖ ≤ M_A) {a b t u : ℝ} (hba : b - a ≤ 1)
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (σ : ℝ) :
    ‖propagator A (t + σ) (u + σ)‖ ≤ Real.exp M_A := by
  have htu : |(t + σ) - (u + σ)| ≤ 1 := by
    rw [add_sub_add_right_eq_sub]
    exact abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  exact (norm_propagator_le_exp hA hMA _ _).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right ((norm_nonneg (A 0)).trans (hMA 0)) htu))

omit [CompleteSpace E] in
private lemma norm_phitilde_shift_le_exp {M_A : ℝ} (hMA0 : 0 ≤ M_A)
    {Phitilde : ℝ → ℝ → E →L[ℂ] E} (hPhi : ∀ t q : ℝ, ‖Phitilde t q‖ ≤ Real.exp (M_A * |t - q|))
    {a b t u : ℝ} (hba : b - a ≤ 1) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (σ : ℝ) :
    ‖Phitilde (t - σ) (u - σ)‖ ≤ Real.exp M_A := by
  have htu : |(t - σ) - (u - σ)| ≤ 1 := by
    rw [sub_sub_sub_cancel_right]
    exact abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  exact (hPhi _ _).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hMA0 htu))

private lemma norm_phitilde_of_unif {A : ℝ → (E →L[ℂ] E)} (hA : Continuous A) {M_A : ℝ}
    (hMA : ∀ τ : ℝ, ‖A τ‖ ≤ M_A) {Phitilde : ℝ → ℝ → E →L[ℂ] E} {s : ℕ → ℤ}
    (hunif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun k (p : ℝ × ℝ) ↦ propagator A (p.1 + s k) (p.2 + s k))
        (Function.uncurry Phitilde) atTop K)
    (t q : ℝ) : ‖Phitilde t q‖ ≤ Real.exp (M_A * |t - q|) :=
  le_of_tendsto ((hunif {(t, q)} isCompact_singleton).tendsto_at (mem_singleton (t, q))).norm
    (Eventually.of_forall fun k ↦ by
      simpa only [add_sub_add_right_eq_sub] using norm_propagator_le_exp hA hMA (t + s k) (q + s k))

/-- **Discrete almost automorphy of `h(n)`**: if `A` is almost automorphic and `f` is bounded
`ℤ`-almost automorphic, then `depcaDiscreteForcing A f` is discrete almost automorphic. -/
theorem isDiscreteAlmostAutomorphic_depcaDiscreteForcing {A : ℝ → (E →L[ℂ] E)}
    (hA : IsAlmostAutomorphic A) {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    IsDiscreteAlmostAutomorphic (depcaDiscreteForcing A f) := by
  obtain ⟨Ma, hMa_le⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded_range
  obtain ⟨Mf, hMf_le⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  have hMA : ∀ τ : ℝ, ‖A τ‖ ≤ Ma := fun τ ↦ hMa_le _ ⟨τ, rfl⟩
  have hMf : ∀ u : ℝ, ‖f u‖ ≤ Mf := fun u ↦ hMf_le _ ⟨u, rfl⟩
  have hMA0 : 0 ≤ Ma := (norm_nonneg (A 0)).trans (hMA 0)
  have hA_cont := (isAlmostAutomorphic_iff.mp hA).1
  have hf_meas :=
    aestronglyMeasurable_of_isPiecewiseContinuousZ hf.isZAlmostAutomorphic.isPiecewiseContinuousZ
  rw [isDiscreteAlmostAutomorphic_iff]
  intro s'
  obtain ⟨φ₁, Phitilde, hφ₁, hPhi_cont, hPhi_unif⟩ :=
    tendstoUniformlyOn_propagator_of_isAlmostAutomorphic hA s'
  obtain ⟨φ₂, hφ₂, ftilde, hflim⟩ :=
    (isZAlmostAutomorphic_iff.mp hf.isZAlmostAutomorphic).2 (s' ∘ φ₁)
  let s : ℕ → ℤ := fun k ↦ s' (φ₁ (φ₂ k))
  have hPhi_norm := norm_phitilde_of_unif hA_cont hMA fun K hK ↦ (hPhi_unif K hK).1
  have hft_meas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ aestronglyMeasurable_shift hf_meas (s k)) (ae_of_all volume fun u ↦ (hflim u).1)
  have hMft : ∀ u : ℝ, ‖ftilde u‖ ≤ Mf := fun u ↦
    le_of_tendsto (hflim u).1.norm (Eventually.of_forall fun _ ↦ hMf _)
  let htilde : ℤ → E := fun n ↦ ∫ u in (n : ℝ)..((n : ℝ) + 1), Phitilde ((n : ℝ) + 1) u (ftilde u)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, htilde, fun n ↦ ⟨?_, ?_⟩⟩
  · have hshift : (fun k : ℕ ↦ depcaDiscreteForcing A f (n + s k)) =
        fun k : ℕ ↦ ∫ v in (n : ℝ)..((n : ℝ) + 1),
          propagator A (((n : ℝ) + 1) + (s k : ℝ)) (v + (s k : ℝ)) (f (v + (s k : ℝ))) := by
      funext k; rw [depcaDiscreteForcing_def]
      have heq := intervalIntegral.integral_comp_add_right (a := (n : ℝ)) (b := (n : ℝ) + 1)
        (fun u ↦ propagator A (((n : ℝ) + 1) + (s k : ℝ)) u (f u)) (s k : ℝ)
      simp only [Int.cast_add, add_right_comm (n : ℝ) (s k : ℝ) 1]; exact heq.symm
    change Tendsto (fun k ↦ depcaDiscreteForcing A f (n + s k)) atTop (𝓝 (htilde n))
    rw [hshift]
    exact tendsto_integral_eval_unif
      (P := fun k t u ↦ propagator A (t + (s k : ℝ)) (u + (s k : ℝ)))
      (P₀ := Function.uncurry Phitilde) (CP := Real.exp Ma) (Cg := Mf) (by linarith)
      (fun k ↦ (continuous_propagator hA_cont).comp
        (continuous_const.prodMk (continuous_id.add continuous_const)))
      (fun k ↦ (aestronglyMeasurable_shift hf_meas (s k)).mono_measure Measure.restrict_le_self)
      (fun k u hu ↦ norm_propagator_shift_le_exp hA_cont hMA (by linarith)
        (right_mem_Icc.mpr (by linarith)) (Ioc_subset_Icc_self hu) (s k : ℝ))
      (fun _ _ _ ↦ hMf _)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ hφ₂.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hPhi_unif _ (isCompact_Icc.prod isCompact_Icc)).1 ε hε))
      fun u ↦ (hflim u).1
  · have hshift : (fun k : ℕ ↦ htilde (n - s k)) =
        fun k : ℕ ↦ ∫ v in (n : ℝ)..((n : ℝ) + 1),
          Phitilde (((n : ℝ) + 1) - (s k : ℝ)) (v - (s k : ℝ)) (ftilde (v - (s k : ℝ))) := by
      funext k; dsimp only [htilde]
      have heq := intervalIntegral.integral_comp_sub_right (a := (n : ℝ)) (b := (n : ℝ) + 1)
        (fun u ↦ Phitilde (((n : ℝ) + 1) - (s k : ℝ)) u (ftilde u)) (s k : ℝ)
      simp only [Int.cast_sub, sub_add_eq_add_sub]; exact heq.symm
    change Tendsto (fun k ↦ htilde (n - s k)) atTop (𝓝 (depcaDiscreteForcing A f n))
    rw [hshift, depcaDiscreteForcing_def]
    exact tendsto_integral_eval_unif
      (P := fun k t u ↦ Phitilde (t - (s k : ℝ)) (u - (s k : ℝ)))
      (P₀ := fun p : ℝ × ℝ ↦ propagator A p.1 p.2) (CP := Real.exp Ma) (Cg := Mf) (by linarith)
      (fun k ↦ hPhi_cont.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
      (fun k ↦ (aestronglyMeasurable_shift hft_meas (-s k)).mono_measure Measure.restrict_le_self)
      (fun k u hu ↦ norm_phitilde_shift_le_exp hMA0 hPhi_norm (by linarith)
        (right_mem_Icc.mpr (by linarith)) (Ioc_subset_Icc_self hu) (s k : ℝ))
      (fun _ _ _ ↦ hMft _)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ hφ₂.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hPhi_unif _ (isCompact_Icc.prod isCompact_Icc)).2 ε hε))
      fun u ↦ (hflim u).2

omit [CompleteSpace E] in
private lemma norm_integral_propagator_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M_A C : ℝ} (hC0 : 0 ≤ C) {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) {Φ_fn : ℝ → F}
    (hbd : ∀ u ∈ Ι a b, ‖Φ_fn u‖ ≤ Real.exp M_A * C) :
    ‖∫ u in a..b, Φ_fn u‖ ≤ Real.exp M_A * C :=
  (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
    ((mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hba)
      (mul_nonneg (Real.exp_pos _).le hC0)).trans_eq (mul_one _))

/-- Explicit norm bound on `depcaDiscreteForcing A f n`. -/
theorem norm_depcaDiscreteForcing_le {A : ℝ → (E →L[ℂ] E)} (hA : Continuous A) {M_A M_f : ℝ}
    (hMA : ∀ τ : ℝ, ‖A τ‖ ≤ M_A) {f : ℝ → E} (hf : ∀ u : ℝ, ‖f u‖ ≤ M_f) (n : ℤ) :
    ‖depcaDiscreteForcing A f n‖ ≤ Real.exp M_A * M_f := by
  rw [depcaDiscreteForcing_def]
  refine norm_integral_propagator_bound ((norm_nonneg (f 0)).trans (hf 0))
    (by linarith) (by linarith) fun u hu ↦ ?_
  rw [uIoc_of_le (by linarith)] at hu
  have hP := norm_propagator_shift_le_exp hA hMA (by linarith : ((n : ℝ) + 1) - (n : ℝ) ≤ 1)
    (right_mem_Icc.mpr (by linarith)) (Ioc_subset_Icc_self hu) 0
  simpa using ((propagator A _ _).le_opNorm _).trans
    (mul_le_mul (by simpa using hP) (hf u) (norm_nonneg _) (Real.exp_pos _).le)

/-- Explicit norm bound on `depcaPiecewiseMap A B f yseq t`. -/
theorem norm_depcaPiecewiseMap_le {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A) {M_A M_B M_y M_f : ℝ}
    (hMA : ∀ τ : ℝ, ‖A τ‖ ≤ M_A) (hMB : ∀ τ : ℝ, ‖B τ‖ ≤ M_B) {yseq : ℤ → E}
    (hyseq : ∀ k : ℤ, ‖yseq k‖ ≤ M_y) {f : ℝ → E} (hf : ∀ u : ℝ, ‖f u‖ ≤ M_f) (t : ℝ) :
    ‖depcaPiecewiseMap A B f yseq t‖ ≤
      Real.exp M_A * (1 + M_B) * M_y + Real.exp M_A * M_f := by
  let n : ℤ := ⌊t⌋
  have htn1 : (n : ℝ) ≤ t := Int.floor_le t
  have hba : t - (n : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have hPu : ∀ u ∈ Ι (n : ℝ) t, ‖propagator A t u‖ ≤ Real.exp M_A := fun u hu ↦ by
    rw [uIoc_of_le htn1] at hu
    simpa using norm_propagator_shift_le_exp hA hMA hba (right_mem_Icc.mpr htn1)
      (Ioc_subset_Icc_self hu) 0
  have hP0 : ‖propagator A t (n : ℝ)‖ ≤ Real.exp M_A := by
    simpa using norm_propagator_shift_le_exp hA hMA hba (right_mem_Icc.mpr htn1)
      (left_mem_Icc.mpr htn1) 0
  have hPB : ‖∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)‖ ≤ Real.exp M_A * M_B :=
    norm_integral_propagator_bound ((norm_nonneg (B 0)).trans (hMB 0)) htn1 hba fun u hu ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hPu u hu) (hMB u) (norm_nonneg _) (Real.exp_pos _).le)
  have hPf : ‖∫ u in (n : ℝ)..t, propagator A t u (f u)‖ ≤ Real.exp M_A * M_f :=
    norm_integral_propagator_bound ((norm_nonneg (f 0)).trans (hf 0)) htn1 hba fun u hu ↦
      ((propagator A t u).le_opNorm _).trans
        (mul_le_mul (hPu u hu) (hf u) (norm_nonneg _) (Real.exp_pos _).le)
  rw [depcaPiecewiseMap_def]
  change ‖(propagator A t (n : ℝ) + ∫ u in (n : ℝ)..t, (propagator A t u).comp (B u)) (yseq n) +
      ∫ u in (n : ℝ)..t, propagator A t u (f u)‖ ≤ _
  have h1 := ((ContinuousLinearMap.le_opNorm _ (yseq n)).trans
    (mul_le_mul (norm_add_le (propagator A t (n : ℝ)) _) (hyseq n) (norm_nonneg _)
      (by positivity))).trans
    (mul_le_mul_of_nonneg_right (add_le_add hP0 hPB) ((norm_nonneg (yseq 0)).trans (hyseq 0)))
  exact ((norm_add_le _ _).trans (add_le_add h1 hPf)).trans_eq (by ring)

private lemma isPiecewiseContinuousZ_depcaPiecewiseMap {A B : ℝ → (E →L[ℂ] E)} (hA : Continuous A)
    (hB : Continuous B) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (yseq : ℤ → E) :
    IsPiecewiseContinuousZ (depcaPiecewiseMap A B f yseq) := by
  have heq_Ico : ∀ n : ℤ, EqOn (depcaPiecewiseMap A B f yseq) (depcaIntervalSmooth A B f yseq n)
      (Ico (n : ℝ) ((n : ℝ) + 1)) := fun n t ht ↦ by
    rw [depcaIntervalSmooth_eq_on_Icc hA hB hf yseq n (Ico_subset_Icc_self ht),
      depcaPiecewiseMap_eq_of_mem_Ico A B f yseq ht]
  refine isPiecewiseContinuousZ_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ⟨depcaIntervalSmooth A B f yseq
      (n - 1) (n : ℝ), ?_⟩⟩
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_depcaIntervalSmooth hA hB hf yseq n t).continuousAt).continuousOn.congr
      (heq_Ico n)
  · refine ((hasDerivAt_depcaIntervalSmooth hA hB hf yseq (n - 1)
      (n : ℝ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < (n : ℝ))] with
      u hu
    exact (heq_Ico (n - 1) ⟨hu.1, by push_cast; linarith [hu.2]⟩).symm

/-- **Bounded `ℤ`-almost automorphy of `depcaPiecewiseMap`**: if `A, B` are almost automorphic,
`f` is bounded `ℤ`-almost automorphic, and `yseq` is discrete almost automorphic, then
`depcaPiecewiseMap A B f yseq` is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_depcaPiecewiseMap {A B : ℝ → (E →L[ℂ] E)}
    (hA : IsAlmostAutomorphic A) (hB : IsAlmostAutomorphic B)
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f)
    {yseq : ℤ → E} (hy : IsDiscreteAlmostAutomorphic yseq) :
    IsBoundedZAlmostAutomorphic (depcaPiecewiseMap A B f yseq) := by
  obtain ⟨Ma, hMa_le⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded_range
  obtain ⟨Mb, hMb_le⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded_range
  obtain ⟨Mf, hMf_le⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  obtain ⟨My, hMy_le⟩ := isBounded_iff_forall_norm_le.mp hy.isBounded_range
  have hMA : ∀ τ : ℝ, ‖A τ‖ ≤ Ma := fun τ ↦ hMa_le _ ⟨τ, rfl⟩
  have hMB : ∀ τ : ℝ, ‖B τ‖ ≤ Mb := fun τ ↦ hMb_le _ ⟨τ, rfl⟩
  have hMf : ∀ u : ℝ, ‖f u‖ ≤ Mf := fun u ↦ hMf_le _ ⟨u, rfl⟩
  have hMA0 : 0 ≤ Ma := (norm_nonneg (A 0)).trans (hMA 0)
  have hA_cont := (isAlmostAutomorphic_iff.mp hA).1
  have hB_cont := (isAlmostAutomorphic_iff.mp hB).1
  have hf_meas :=
    aestronglyMeasurable_of_isPiecewiseContinuousZ hf.isZAlmostAutomorphic.isPiecewiseContinuousZ
  have hbdd : Bornology.IsBounded (Set.range (depcaPiecewiseMap A B f yseq)) :=
    isBounded_iff_forall_norm_le.mpr ⟨Real.exp Ma * (1 + Mb) * My + Real.exp Ma * Mf, by
      rintro _ ⟨t, rfl⟩
      exact norm_depcaPiecewiseMap_le hA_cont hMA hMB (fun k ↦ hMy_le _ ⟨k, rfl⟩) hMf t⟩
  refine isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_iff.mpr
    ⟨isPiecewiseContinuousZ_depcaPiecewiseMap hA_cont hB_cont
      hf.isZAlmostAutomorphic.isPiecewiseContinuousZ yseq, fun s' ↦ ?_⟩, hbdd⟩
  obtain ⟨φ₁, Phitilde, hφ₁, hPhi_cont, hPhi_unif⟩ :=
    tendstoUniformlyOn_propagator_of_isAlmostAutomorphic hA s'
  obtain ⟨φ₂, hφ₂, Btilde, hBlim⟩ :=
    (isAlmostAutomorphic_iff.mp hB).2 (fun k ↦ ((s' (φ₁ k) : ℤ) : ℝ))
  obtain ⟨φ₃, hφ₃, ftilde, hflim⟩ :=
    (isZAlmostAutomorphic_iff.mp hf.isZAlmostAutomorphic).2 (s' ∘ φ₁ ∘ φ₂)
  obtain ⟨φ₄, hφ₄, ytilde, hylim⟩ :=
    (isDiscreteAlmostAutomorphic_iff.mp hy) (s' ∘ φ₁ ∘ φ₂ ∘ φ₃)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  let s : ℕ → ℤ := fun k ↦ s' (φ k)
  have hPhi_norm := norm_phitilde_of_unif hA_cont hMA fun K hK ↦ (hPhi_unif K hK).1
  have hB_fwd : ∀ u : ℝ, Tendsto (fun k ↦ B (u + s k)) atTop (𝓝 (Btilde u)) := fun u ↦
    (hBlim u).1.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hB_bwd : ∀ u : ℝ, Tendsto (fun k ↦ Btilde (u - s k)) atTop (𝓝 (B u)) := fun u ↦
    (hBlim u).2.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hBt_meas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hB_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (ae_of_all volume hB_fwd)
  have hMBt : ∀ u : ℝ, ‖Btilde u‖ ≤ Mb := fun u ↦
    le_of_tendsto (hB_fwd u).norm (Eventually.of_forall fun _ ↦ hMB _)
  have hf_fwd : ∀ u : ℝ, Tendsto (fun k ↦ f (u + s k)) atTop (𝓝 (ftilde u)) := fun u ↦
    (hflim u).1.comp hφ₄.tendsto_atTop
  have hf_bwd : ∀ u : ℝ, Tendsto (fun k ↦ ftilde (u - s k)) atTop (𝓝 (f u)) := fun u ↦
    (hflim u).2.comp hφ₄.tendsto_atTop
  have hft_meas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ aestronglyMeasurable_shift hf_meas (s k)) (ae_of_all volume hf_fwd)
  have hMft : ∀ u : ℝ, ‖ftilde u‖ ≤ Mf := fun u ↦
    le_of_tendsto (hf_fwd u).norm (Eventually.of_forall fun _ ↦ hMf _)
  let ytilde_fn : ℝ → E := fun t ↦
    (Phitilde t (⌊t⌋ : ℝ) + ∫ u in (⌊t⌋ : ℝ)..t, (Phitilde t u).comp (Btilde u)) (ytilde ⌊t⌋) +
      ∫ u in (⌊t⌋ : ℝ)..t, Phitilde t u (ftilde u)
  refine ⟨φ, hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)), ytilde_fn, fun t ↦ ?_⟩
  let n : ℤ := ⌊t⌋
  have ht_le : (n : ℝ) ≤ t := Int.floor_le t
  have hba : t - (n : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have hφ_sub := hφ₂.comp (hφ₃.comp hφ₄)
  have hUnif_all := hPhi_unif (Icc (n : ℝ) t ×ˢ Icc (n : ℝ) t) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨?_, ?_⟩
  · have hshift : (fun k : ℕ ↦ depcaPiecewiseMap A B f yseq (t + s k)) =
        fun k : ℕ ↦ (propagator A (t + s k) ((n : ℝ) + s k) +
          ∫ v in (n : ℝ)..t, (propagator A (t + s k) (v + s k)).comp (B (v + s k)))
          (yseq (n + s k)) + ∫ v in (n : ℝ)..t, propagator A (t + s k) (v + s k) (f (v + s k)) := by
      funext k; rw [depcaPiecewiseMap_def, Int.floor_add_intCast]
      have hB_chg := intervalIntegral.integral_comp_add_right (a := (n : ℝ)) (b := t)
        (fun u ↦ (propagator A (t + (s k : ℝ)) u).comp (B u)) (s k : ℝ)
      have hf_chg := intervalIntegral.integral_comp_add_right (a := (n : ℝ)) (b := t)
        (fun u ↦ propagator A (t + (s k : ℝ)) u (f u)) (s k : ℝ)
      simp only [Int.cast_add, ← hB_chg, ← hf_chg, n]
    change Tendsto (fun k ↦ depcaPiecewiseMap A B f yseq (t + s k)) atTop (𝓝 (ytilde_fn t))
    rw [hshift]
    exact tendsto_depcaPiecewiseMap_term (P := fun k τ u ↦ propagator A (τ + s k) (u + s k))
      (P₀ := Function.uncurry Phitilde) ht_le
      (fun k ↦ (continuous_propagator hA_cont).comp
        (continuous_const.prodMk (continuous_id.add continuous_const)))
      (fun k ↦ (hB_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self)
      (fun k ↦ (aestronglyMeasurable_shift hf_meas (s k)).mono_measure Measure.restrict_le_self)
      (fun k u hu ↦ norm_propagator_shift_le_exp hA_cont hMA hba (right_mem_Icc.mpr ht_le)
        (Ioc_subset_Icc_self hu) (s k : ℝ))
      (fun _ _ _ ↦ hMB _) (fun _ _ _ ↦ hMf _)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ hφ_sub.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp hUnif_all.1 ε hε))
      hB_fwd hf_fwd (hylim n).1
  · have hshift : (fun k : ℕ ↦ ytilde_fn (t - s k)) =
        fun k : ℕ ↦ (Phitilde (t - s k) ((n : ℝ) - s k) +
          ∫ v in (n : ℝ)..t, (Phitilde (t - s k) (v - s k)).comp (Btilde (v - s k)))
          (ytilde (n - s k)) +
          ∫ v in (n : ℝ)..t, Phitilde (t - s k) (v - s k) (ftilde (v - s k)) := by
      funext k; dsimp only [ytilde_fn]; rw [Int.floor_sub_intCast]
      have hB_chg := intervalIntegral.integral_comp_sub_right (a := (n : ℝ)) (b := t)
        (fun u ↦ (Phitilde (t - (s k : ℝ)) u).comp (Btilde u)) (s k : ℝ)
      have hf_chg := intervalIntegral.integral_comp_sub_right (a := (n : ℝ)) (b := t)
        (fun u ↦ Phitilde (t - (s k : ℝ)) u (ftilde u)) (s k : ℝ)
      simp only [Int.cast_sub, ← hB_chg, ← hf_chg, n]
    change Tendsto (fun k ↦ ytilde_fn (t - s k)) atTop (𝓝 (depcaPiecewiseMap A B f yseq t))
    rw [hshift, depcaPiecewiseMap_def]
    exact tendsto_depcaPiecewiseMap_term (P := fun k τ u ↦ Phitilde (τ - s k) (u - s k))
      (P₀ := fun p : ℝ × ℝ ↦ propagator A p.1 p.2) ht_le
      (fun k ↦ hPhi_cont.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
      (fun k ↦ (aestronglyMeasurable_shift hBt_meas (-s k)).mono_measure Measure.restrict_le_self)
      (fun k ↦ (aestronglyMeasurable_shift hft_meas (-s k)).mono_measure Measure.restrict_le_self)
      (fun k u hu ↦ norm_phitilde_shift_le_exp hMA0 hPhi_norm hba (right_mem_Icc.mpr ht_le)
        (Ioc_subset_Icc_self hu) (s k : ℝ))
      (fun _ _ _ ↦ hMBt _) (fun _ _ _ ↦ hMft _)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ hφ_sub.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp hUnif_all.2 ε hε))
      hB_bwd hf_bwd (hylim n).2

/-- **Linear DEPCA Theorem**: let `A, B` be almost automorphic operator families on a complex
Banach space `E`, let `f` be bounded `ℤ`-almost automorphic, and suppose the discrete homogeneous
system `y(n + 1) = C(n) y(n)` has a discrete Bi-almost automorphic exponential dichotomy with
parameters `(α, K, P)` and fundamental family `Y`. Then the linear DEPCA
`y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` admits a unique compact almost automorphic solution. -/
theorem existsUnique_compactAlmostAutomorphic_sol_linearDEPCA
    {A B : ℝ → (E →L[ℂ] E)} {f : ℝ → E} {α K : ℝ} {P : E →L[ℂ] E} {Y : ℤ → (E ≃L[ℂ] E)}
    (hA : IsAlmostAutomorphic A) (hB : IsAlmostAutomorphic B)
    (hf : IsBoundedZAlmostAutomorphic f)
    (hdich : HasDiscreteBiAAExpDichotomy (depcaDiscreteCoeff A B) α K P Y) :
    ∃! y : ℝ → E, IsDEPCASolution (linearDEPCARhs A B f) y ∧ IsCompactAlmostAutomorphic y := by
  have hA_cont := (isAlmostAutomorphic_iff.mp hA).1
  have hB_cont := (isAlmostAutomorphic_iff.mp hB).1
  have hf_pc := hf.isZAlmostAutomorphic.isPiecewiseContinuousZ
  have h_aa := isDiscreteAlmostAutomorphic_depcaDiscreteForcing hA hf
  obtain ⟨yseq, ⟨hyseq_aa, hyseq_rec⟩, _⟩ := hdich.existsUnique_sol h_aa
  let y : ℝ → E := depcaPiecewiseMap A B f yseq
  have hy_sol := isDEPCASolution_depcaPiecewiseMap hA_cont hB_cont hf_pc hyseq_rec
  have hy_zaa := isBoundedZAlmostAutomorphic_depcaPiecewiseMap hA hB hf hyseq_aa
  have hy_uc := uniformContinuous_of_isDEPCASolution_linear hA.isBounded_range hB.isBounded_range
    hf.isBounded_range hy_zaa.isBounded_range hy_sol
  refine ⟨y, ⟨hy_sol, isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hy_zaa.isZAlmostAutomorphic, hy_uc⟩⟩, fun y₂ ⟨hy₂_sol, hy₂_kaa⟩ ↦ ?_⟩
  have hy₂_bdd : Bornology.IsBounded (Set.range fun k : ℤ ↦ y₂ k) :=
    hy₂_kaa.isAlmostAutomorphic.isBounded_range.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
  have hy₂_seq := hdich.eq_greenSum_of_isBounded h_aa hy₂_bdd
    (depca_recurrence_of_isDEPCASolution_linear hA_cont hB_cont hf_pc hy₂_sol)
  have hy_seq := hdich.eq_greenSum_of_isBounded h_aa hyseq_aa.isBounded_range hyseq_rec
  ext t
  rw [eq_depcaPiecewiseMap_of_isDEPCASolution_linear hA_cont hB_cont hf_pc hy₂_sol t,
    hy₂_seq, ← hy_seq]

/-- Explicit a-priori supremum-norm estimate for any compact almost automorphic solution `y` of
the linear DEPCA `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t)` under a discrete Bi-almost automorphic
exponential dichotomy. -/
theorem norm_le_of_isCompactAlmostAutomorphic_sol_linearDEPCA
    {A B : ℝ → (E →L[ℂ] E)} {f y : ℝ → E} {α K M_A M_B M_f : ℝ} {P : E →L[ℂ] E}
    {Y : ℤ → (E ≃L[ℂ] E)}
    (hA : IsAlmostAutomorphic A) (hB : IsAlmostAutomorphic B)
    (hf : IsBoundedZAlmostAutomorphic f)
    (hdich : HasDiscreteBiAAExpDichotomy (depcaDiscreteCoeff A B) α K P Y)
    (hMA : ∀ t : ℝ, ‖A t‖ ≤ M_A) (hMB : ∀ t : ℝ, ‖B t‖ ≤ M_B) (hMf : ∀ t : ℝ, ‖f t‖ ≤ M_f)
    (hy_sol : IsDEPCASolution (linearDEPCARhs A B f) y)
    (hy_kaa : IsCompactAlmostAutomorphic y) (t : ℝ) :
    ‖y t‖ ≤ Real.exp M_A *
      (Real.exp M_A * (1 + M_B) * K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) + 1) * M_f := by
  have hA_cont := (isAlmostAutomorphic_iff.mp hA).1
  have hB_cont := (isAlmostAutomorphic_iff.mp hB).1
  have hf_pc := hf.isZAlmostAutomorphic.isPiecewiseContinuousZ
  have h_aa := isDiscreteAlmostAutomorphic_depcaDiscreteForcing hA hf
  have hy_bdd : Bornology.IsBounded (Set.range fun k : ℤ ↦ y k) :=
    hy_kaa.isAlmostAutomorphic.isBounded_range.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
  have hy_seq := hdich.eq_greenSum_of_isBounded h_aa hy_bdd
    (depca_recurrence_of_isDEPCASolution_linear hA_cont hB_cont hf_pc hy_sol)
  have hgreen_bound : ∀ k : ℤ,
      ‖y k‖ ≤ K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * (Real.exp M_A * M_f) := fun k ↦ by
    rw [congrFun hy_seq k]
    exact hdich.norm_greenSum_le (norm_depcaDiscreteForcing_le hA_cont hMA hMf) k
  rw [eq_depcaPiecewiseMap_of_isDEPCASolution_linear hA_cont hB_cont hf_pc hy_sol t]
  exact (norm_depcaPiecewiseMap_le hA_cont hMA hMB hgreen_bound hMf t).trans_eq (by ring)

end LinearDEPCAThm

/-! ### 5. Non-Vacuity Witness on `EuclideanSpace ℂ (Fin p)` -/

section LinearDEPCAWitness

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin p)`: with `A = -log 2 • Id` and `B = 0`, the
discrete system `C(n) = (1 / 2) • Id` admits a Bi-almost automorphic exponential dichotomy, so
the linear DEPCA with any bounded `ℤ`-almost automorphic forcing `f` has a unique compact almost
automorphic solution. -/
theorem existsUnique_compactAlmostAutomorphic_sol_linearDEPCA_witness (p : ℕ) [NeZero p]
    {f : ℝ → EuclideanSpace ℂ (Fin p)} (hf : IsBoundedZAlmostAutomorphic f) :
    ∃! y : ℝ → EuclideanSpace ℂ (Fin p),
      IsDEPCASolution (linearDEPCARhs
        (fun _ : ℝ ↦ (-(Real.log 2 : ℂ)) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)))
        0 f) y ∧
        IsCompactAlmostAutomorphic y := by
  let E := EuclideanSpace ℂ (Fin p)
  let A : ℝ → (E →L[ℂ] E) := fun _ ↦ (-(Real.log 2 : ℂ)) • ContinuousLinearMap.id ℂ E
  have hA_cont : Continuous A := continuous_const
  have hprop_eq : ∀ t s : ℝ,
      propagator A t s = (Real.exp (-Real.log 2 * (t - s)) : ℂ) • ContinuousLinearMap.id ℂ E := by
    intro t s
    let T : ℝ → ℝ → E →L[ℝ] E := fun τ σ ↦
      ((Real.exp (-Real.log 2 * (τ - σ)) : ℂ) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
    have hT : Dynamics.IsLinearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) T := by
      refine ⟨fun τ ↦ by simp [T]; rfl, fun τ σ ↦ ?_⟩
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.log 2 * (x - σ)))
          (-Real.log 2 * Real.exp (-Real.log 2 * (τ - σ))) τ := by
        simpa [mul_comm] using (((hasDerivAt_id τ).sub_const σ).const_mul (-Real.log 2)).exp
      have hd_op := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd_exp).smul_const
        ((ContinuousLinearMap.id ℂ E).restrictScalars ℝ)
      refine hd_op.congr_deriv (ContinuousLinearMap.ext fun x ↦ ?_)
      simp only [T, A, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
        Complex.ofReal_neg, neg_smul, mul_smul]; rfl
    have hfun := congrArg (fun F ↦ F t s) (hT.eq_linearODEEvol
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp hA_cont))
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [propagator_apply hA_cont]; exact (DFunLike.congr_fun hfun x).symm
  have hC_eq : depcaDiscreteCoeff A 0 =
      fun _ : ℤ ↦ ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ E := by
    funext n
    rw [depcaDiscreteCoeff_def, hprop_eq ((n : ℝ) + 1) (n : ℝ)]
    simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, intervalIntegral.integral_zero,
      add_zero, add_sub_cancel_left, mul_one, Real.exp_neg, Real.exp_log two_pos]
    congr 1; push_cast; rfl
  obtain ⟨Y, hY⟩ := hasDiscreteBiAAExpDichotomy_half_id (𝕜 := ℂ) (E := E) (by norm_num)
  rw [← hC_eq] at hY
  exact existsUnique_compactAlmostAutomorphic_sol_linearDEPCA
    (isAlmostAutomorphic_const _) (isAlmostAutomorphic_const 0) hf hY

end LinearDEPCAWitness

end Papers.arxiv_2406_08088
