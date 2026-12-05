module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Locally Bounded Measurable Matrix Functions and Carathéodory Transition Matrix

This module develops under standard Lean axioms the locally bounded measurable matrix regularity
on $[0, +\infty)$ and the canonical Carathéodory state-transition matrix $\Phi_A(t, s)$ for the
nonautonomous linear control systems studied in `arXiv:2410.04656v1`.

## Main declarations

* `Papers.arxiv_2410_04656.IsLocBoundedMeasurable`: locally bounded measurable matrix functions
  on $[0, +\infty)$ in Euclidean operator norm, closed under arithmetic, multiplication,
  transposition, continuity, and compact-interval Bochner/interval integrability.
* `Papers.arxiv_2410_04656.transitionMatrix`: canonical Carathéodory state-transition matrix
  $\Phi_A(t, s)$ on $[0, +\infty)$ with cocycle semigroup, inverse, invertibility, Euclidean norm
  lower bound, adjoint duality $\Phi_{-A^\top}(t, \tau) = \Phi_A(\tau, t)^\top$, joint continuity,
  absolute continuity, almost-everywhere forward/backward ODEs, and classical differentiability.

## Source correspondence

* Section 1.2 (lines 104–107), Section 2 (line 206), and Section 3.1 (`\eqref{Psi}`): standing
  measurability and local boundedness hypotheses on $A(\cdot), B(\cdot), C(\cdot)$, the
  state-transition matrix $\Phi_A(t, s)$, and its adjoint identity
  $\Psi_{-A^\top}(t, \tau) = \Phi_A(\tau, t)^\top$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2410_04656

/-! ### Locally Bounded Measurable Matrix Functions -/

section LocBoundedMeasurable
variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Locally bounded measurable matrix functions on $[0, +\infty)$ in Euclidean operator norm. -/
@[expose] def IsLocBoundedMeasurable (M : ℝ → Matrix m n ℝ) : Prop :=
  AEStronglyMeasurable M (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖M t‖ ≤ C
/-- Definitional unfolding of `IsLocBoundedMeasurable`. -/
theorem isLocBoundedMeasurable_def (M : ℝ → Matrix m n ℝ) :
    IsLocBoundedMeasurable M = (AEStronglyMeasurable M (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖M t‖ ≤ C) := rfl
/-- Characterization of `IsLocBoundedMeasurable`. -/
@[simp, grind =] theorem isLocBoundedMeasurable_iff (M : ℝ → Matrix m n ℝ) :
    IsLocBoundedMeasurable M ↔ AEStronglyMeasurable M (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖M t‖ ≤ C := Iff.rfl

private lemma norm_transpose [DecidableEq m] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Restriction of a.e. strong measurability from $[0, +\infty)$ to $[a, b]$ for $0 \le a$. -/
theorem IsLocBoundedMeasurable.aestronglyMeasurable_Icc {M : ℝ → Matrix m n ℝ}
    (hM : IsLocBoundedMeasurable M) {a b : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable M (MeasureTheory.volume.restrict (Set.Icc a b)) :=
  hM.1.mono_measure
    (Measure.restrict_mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)) le_rfl)

/-- Measurable matrix functions bounded on compact subintervals satisfy `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.of_measurable [MeasurableSpace (Matrix m n ℝ)]
    [OpensMeasurableSpace (Matrix m n ℝ)] {M : ℝ → Matrix m n ℝ} (hmeas : Measurable M)
    (hbdd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖M t‖ ≤ C) :
    IsLocBoundedMeasurable M := by
  have hfin : FiniteDimensional ℝ (Matrix m n ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (m → n → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (m → n → ℝ)).injective
  exact ⟨hmeas.aestronglyMeasurable, hbdd⟩

/-- Entrywise measurable locally bounded matrix functions satisfy `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.of_measurable_apply {M : ℝ → Matrix m n ℝ}
    (hmeas : ∀ i j, Measurable (fun t ↦ M t i j))
    (hbdd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖M t‖ ≤ C) :
    IsLocBoundedMeasurable M := by
  classical
  have hsum : M = fun t ↦ ∑ i : m, ∑ j : n, M t i j • Matrix.single i j (1 : ℝ) := by
    ext t i j; simp [Matrix.sum_apply, Matrix.single, ite_and]
  exact ⟨hsum ▸ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (hmeas i j).aestronglyMeasurable.smul aestronglyMeasurable_const, hbdd⟩

/-- Matrix functions continuous on $[0, +\infty)$ satisfy `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.of_continuousOn {M : ℝ → Matrix m n ℝ}
    (hcont : ContinuousOn M (Set.Ici 0)) : IsLocBoundedMeasurable M :=
  ⟨hcont.aestronglyMeasurable measurableSet_Ici, fun _ _ ha _ ↦
    isCompact_Icc.exists_bound_of_continuousOn
      (hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)))⟩

/-- Continuous matrix functions on $\mathbb{R}$ satisfy `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.of_continuous {M : ℝ → Matrix m n ℝ} (hcont : Continuous M) :
    IsLocBoundedMeasurable M := IsLocBoundedMeasurable.of_continuousOn hcont.continuousOn

/-- Constant matrix functions satisfy `IsLocBoundedMeasurable`. -/
theorem isLocBoundedMeasurable_const (M₀ : Matrix m n ℝ) : IsLocBoundedMeasurable (fun _ ↦ M₀) :=
  IsLocBoundedMeasurable.of_continuous continuous_const

/-- Pointwise negation preserves `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.neg {M : ℝ → Matrix m n ℝ} (hM : IsLocBoundedMeasurable M) :
    IsLocBoundedMeasurable (fun t ↦ -M t) :=
  ⟨hM.1.neg, fun a b ha hab ↦ let ⟨C, hC⟩ := hM.2 a b ha hab
    ⟨C, fun t ht ↦ (norm_neg (M t)).trans_le (hC t ht)⟩⟩

/-- Pointwise addition preserves `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.add {M N : ℝ → Matrix m n ℝ} (hM : IsLocBoundedMeasurable M)
    (hN : IsLocBoundedMeasurable N) : IsLocBoundedMeasurable (fun t ↦ M t + N t) :=
  ⟨hM.1.add hN.1, fun a b ha hab ↦
    let ⟨C₁, hC₁⟩ := hM.2 a b ha hab; let ⟨C₂, hC₂⟩ := hN.2 a b ha hab
    ⟨C₁ + C₂, fun t ht ↦ (norm_add_le _ _).trans (add_le_add (hC₁ t ht) (hC₂ t ht))⟩⟩

/-- Pointwise subtraction preserves `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.sub {M N : ℝ → Matrix m n ℝ} (hM : IsLocBoundedMeasurable M)
    (hN : IsLocBoundedMeasurable N) : IsLocBoundedMeasurable (fun t ↦ M t - N t) := by
  simpa only [sub_eq_add_neg] using hM.add hN.neg

/-- Pointwise matrix multiplication preserves `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.mul {M : ℝ → Matrix m n ℝ} {N : ℝ → Matrix n p ℝ}
    (hM : IsLocBoundedMeasurable M) (hN : IsLocBoundedMeasurable N) :
    IsLocBoundedMeasurable (fun t ↦ M t * N t) := by
  refine ⟨(continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable (hM.1.prodMk hN.1),
    fun a b ha hab ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hM.2 a b ha hab; obtain ⟨C₂, hC₂⟩ := hN.2 a b ha hab
  exact ⟨max C₁ 0 * max C₂ 0, fun t ht ↦ (Matrix.l2_opNorm_mul (M t) (N t)).trans
    (mul_le_mul ((hC₁ t ht).trans (le_max_left _ _)) ((hC₂ t ht).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))⟩

/-- Pointwise matrix transposition preserves `IsLocBoundedMeasurable`. -/
theorem IsLocBoundedMeasurable.transpose [DecidableEq m] {M : ℝ → Matrix m n ℝ}
    (hM : IsLocBoundedMeasurable M) : IsLocBoundedMeasurable (fun t ↦ (M t)ᵀ) :=
  ⟨(continuous_id.matrix_transpose).comp_aestronglyMeasurable hM.1, fun a b ha hab ↦
    let ⟨C, hC⟩ := hM.2 a b ha hab
    ⟨C, fun t ht ↦ (norm_transpose (M t)).trans_le (hC t ht)⟩⟩

/-- Compact-interval Bochner integrability of `IsLocBoundedMeasurable` matrix functions. -/
theorem IsLocBoundedMeasurable.integrableOn_Icc {M : ℝ → Matrix m n ℝ}
    (hM : IsLocBoundedMeasurable M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn M (Set.Icc a b) := by
  obtain ⟨C, hC⟩ := hM.2 a b ha hab
  refine (integrableOn_const (C := max C 0) (hs := measure_Icc_lt_top.ne)).mono'
    (hM.aestronglyMeasurable_Icc ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hC t ht).trans (le_max_left _ _)

/-- Interval integrability of `IsLocBoundedMeasurable` matrix functions on `a..b` for $a, b \ge 0$.
-/
theorem IsLocBoundedMeasurable.intervalIntegrable {M : ℝ → Matrix m n ℝ}
    (hM : IsLocBoundedMeasurable M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable M MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hM.integrableOn_Icc ha hab)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hM.integrableOn_Icc hb hba)).symm

/-- Operator-norm integrability of `IsLocBoundedMeasurable` matrix functions on $[a, b]$. -/
theorem IsLocBoundedMeasurable.integrableOn_norm_Icc {M : ℝ → Matrix m n ℝ}
    (hM : IsLocBoundedMeasurable M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun t ↦ ‖M t‖) (Set.Icc a b) := (hM.integrableOn_Icc ha hab).norm

end LocBoundedMeasurable

/-! ### Canonical Carathéodory Transition Matrix -/

section TransitionMatrix

private lemma intervalIntegrable_of_mem_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {a b p q : ℝ} (hg : IntegrableOn g (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hq : q ∈ Set.Icc a b) : IntervalIntegrable g volume p q := by
  rcases le_total p q with hpq | hqp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      (hg.mono_set (Set.Icc_subset_Icc hp.1 hq.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hqp).mpr
      (hg.mono_set (Set.Icc_subset_Icc hq.1 hp.2))).symm

private lemma integrableOn_matrix_mul_continuousOn {l n m : Type*} [Fintype l] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : ℝ → Matrix l n ℝ} {X : ℝ → Matrix n m ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hA : IsLocBoundedMeasurable A)
    (hX : ContinuousOn X (Set.Icc a b)) : IntegrableOn (fun τ ↦ A τ * X τ) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  refine ((hA.integrableOn_norm_Icc ha hab).mul_const (max M 0)).mono'
    ((continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable_Icc ha).prodMk (hX.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (Matrix.l2_opNorm_mul (A τ) (X τ)).trans
    (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left _ _)) (norm_nonneg _))

private noncomputable def matrixMulRightCLM {l n m : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (R : Matrix n m ℝ) : Matrix l n ℝ →L[ℝ] Matrix l m ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X * R, map_add' := fun X Y ↦ Matrix.add_mul X Y R,
      map_smul' := fun c X ↦ Matrix.smul_mul c X R }
    ‖R‖ fun X ↦ (Matrix.l2_opNorm_mul X R).trans_eq (mul_comm _ _)

private noncomputable def matrixTransposeLI {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : Matrix m n ℝ →ₗᵢ[ℝ] Matrix n m ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
  norm_map' := norm_transpose

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma absolutelyContinuousOnInterval_matrix_mul {P Q : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hP : AbsolutelyContinuousOnInterval P a b) (hQ : AbsolutelyContinuousOnInterval Q a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ P t * Q t) a b :=
  (hP.prodMk hQ).comp_of_contDiffAt (φ := fun q : Matrix n n ℝ × Matrix n n ℝ ↦ q.1 * q.2)
    fun _ _ ↦ contDiff_mul.contDiffAt

private lemma isCaratheodoryLipschitzOn_mulLeft {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun τ (X : Matrix n n ℝ) ↦ A τ * X) a b (fun τ ↦ ‖A τ‖) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hab, hA.integrableOn_norm_Icc ha hab, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun _ ↦ (continuous_id.mul continuous_const).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable_Icc ha),
    by simpa only [mul_zero] using integrableOn_zero, Eventually.of_forall fun τ X Y ↦ ?_⟩
  rw [← mul_sub]; exact norm_mul_le (A τ) (X - Y)

private noncomputable def phiZero (A : ℝ → Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ := by
  classical
  exact if hA : IsLocBoundedMeasurable A then
    (isCaratheodoryLipschitzOn_mulLeft hA le_rfl
      (by positivity : (0 : ℝ) ≤ max t 0 + 1)).forwardSol 1 (max t 0) else 1

private noncomputable def psiZero (A : ℝ → Matrix n n ℝ) (s : ℝ) : Matrix n n ℝ :=
  (phiZero (fun r ↦ -(A r)ᵀ) s)ᵀ

private lemma isLocBoundedMeasurable_neg_transpose_iff {A : ℝ → Matrix n n ℝ} :
    IsLocBoundedMeasurable (fun r ↦ -(A r)ᵀ) ↔ IsLocBoundedMeasurable A :=
  ⟨fun h ↦ by simpa using h.transpose.neg, fun h ↦ h.transpose.neg⟩

private lemma phiZero_eq_forwardSol {A : ℝ → Matrix n n ℝ} (hA : IsLocBoundedMeasurable A)
    {T : ℝ} (hT : 0 ≤ T) :
    EqOn (phiZero A) ((isCaratheodoryLipschitzOn_mulLeft hA le_rfl hT).forwardSol 1)
      (Set.Icc 0 T) := by
  intro t ht
  set T₁ : ℝ := max t 0 + 1; set Tm : ℝ := max T T₁
  have hfTm := isCaratheodoryLipschitzOn_mulLeft hA le_rfl (hT.trans (le_max_left T T₁))
  have heq (S : ℝ) (hS : 0 ≤ S) (hSm : S ≤ Tm) :
      EqOn (hfTm.forwardSol 1) ((isCaratheodoryLipschitzOn_mulLeft hA le_rfl hS).forwardSol 1)
        (Set.Icc 0 S) :=
    (isCaratheodoryLipschitzOn_mulLeft hA le_rfl hS).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hfTm.continuousOn_forwardSol 1).mono (Set.Icc_subset_Icc_right hSm))
      fun r hr ↦ hfTm.forwardSol_eq_add_intervalIntegral 1 r ⟨hr.1, hr.2.trans hSm⟩
  have ht_T₁ : max t 0 ∈ Set.Icc 0 T₁ := ⟨le_max_right _ _, by dsimp only [T₁]; linarith⟩
  dsimp only [phiZero]; split_ifs
  rw [← heq T₁ (by positivity) (le_max_right T T₁) ht_T₁, max_eq_left ht.1,
    heq T hT (le_max_left T T₁) ht]

private lemma phiZero_of_nonpos (A : ℝ → Matrix n n ℝ) {t : ℝ} (ht : t ≤ 0) : phiZero A t = 1 := by
  dsimp only [phiZero]; split_ifs <;> simp [max_eq_right ht]

private lemma phiZero_of_not_loc {A : ℝ → Matrix n n ℝ} (hA : ¬ IsLocBoundedMeasurable A) (t : ℝ) :
    phiZero A t = 1 := by
  classical
  dsimp only [phiZero]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hA

private lemma continuous_phiZero (A : ℝ → Matrix n n ℝ) : Continuous (phiZero A) := by
  by_cases hA : IsLocBoundedMeasurable A
  · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    set T : ℝ := max t 0 + 1
    have hT : 0 ≤ T := by positivity
    have ht_lt : t < T := by dsimp only [T]; linarith [le_max_left t 0]
    have hf := isCaratheodoryLipschitzOn_mulLeft hA le_rfl hT
    have hcont : ContinuousOn (fun r : ℝ ↦ hf.forwardSol 1 (max r 0)) (Set.Iio T) :=
      (hf.continuousOn_forwardSol 1).comp (continuous_id.max continuous_const).continuousOn
        fun r hr ↦ ⟨le_max_right _ _, max_le hr.le hT⟩
    refine (hcont.continuousAt (Iio_mem_nhds ht_lt)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_lt] with r hr
    rcases le_or_gt r 0 with hr0 | hr0
    · simp [phiZero_of_nonpos A hr0, max_eq_right hr0]
    · rw [max_eq_left hr0.le, ← phiZero_eq_forwardSol hA hT ⟨hr0.le, hr.le⟩]
  · rw [funext (phiZero_of_not_loc hA)]; exact continuous_const

private lemma continuous_psiZero (A : ℝ → Matrix n n ℝ) : Continuous (psiZero A) :=
  (continuous_phiZero (fun r ↦ -(A r)ᵀ)).matrix_transpose

private lemma phiZero_sub_eq_integral {A : ℝ → Matrix n n ℝ} (hA : IsLocBoundedMeasurable A)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    phiZero A t - phiZero A s = ∫ τ in s..t, A τ * phiZero A τ := by
  set T : ℝ := max t s
  have hT : 0 ≤ T := ht.trans (le_max_left t s)
  have hf := isCaratheodoryLipschitzOn_mulLeft hA le_rfl hT
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht, le_max_left t s⟩
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs, le_max_right t s⟩
  have hint : IntegrableOn (fun τ ↦ A τ * phiZero A τ) (Set.Icc 0 T) :=
    (hf.integrableOn_comp (hf.continuousOn_forwardSol 1)).congr_fun
      (fun τ hτ ↦ by rw [phiZero_eq_forwardSol hA hT hτ]) measurableSet_Icc
  have hphi_eq (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      phiZero A r = 1 + ∫ τ in 0..r, A τ * phiZero A τ := by
    rw [phiZero_eq_forwardSol hA hT hr, hf.forwardSol_eq_add_intervalIntegral 1 r hr]
    exact congrArg (1 + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [phiZero_eq_forwardSol hA hT ((Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hr) hτ)])
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hint ⟨le_rfl, hT⟩ hs_mem)
    (intervalIntegrable_of_mem_Icc hint hs_mem ht_mem)
  rw [hphi_eq t ht_mem, hphi_eq s hs_mem, ← hadj]; abel

private lemma psiZero_mul_phiZero (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    psiZero A t * phiZero A t = 1 := by
  by_cases hA : IsLocBoundedMeasurable A
  · rcases le_or_gt t 0 with ht | ht
    · simp [psiZero, phiZero_of_nonpos _ ht]
    · have hf := isCaratheodoryLipschitzOn_mulLeft hA le_rfl ht.le
      have hAd := isCaratheodoryLipschitzOn_mulLeft hA.transpose.neg le_rfl ht.le
      let T_li := matrixTransposeLI (m := n) (n := n)
      let P : ℝ → Matrix n n ℝ := T_li ∘ hAd.forwardSol 1
      let F : ℝ → Matrix n n ℝ := fun τ ↦ P τ * hf.forwardSol 1 τ
      have hP_ac : AbsolutelyContinuousOnInterval P 0 t :=
        T_li.isometry.absolutelyContinuousOnInterval_comp_iff.mpr
          (hAd.absolutelyContinuousOnInterval_forwardSol 1)
      have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
        absolutelyContinuousOnInterval_matrix_mul hP_ac
          (hf.absolutelyContinuousOnInterval_forwardSol 1)
      have hF_deriv : ∀ᵐ τ, τ ∈ Set.uIcc 0 t → HasDerivAt F 0 τ := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hAd.ae_hasDerivAt_forwardSol 1),
          (ae_restrict_iff' measurableSet_Icc).mp (hf.ae_hasDerivAt_forwardSol 1)]
          with τ hdτ hfτ hτ
        have hτ' : τ ∈ Set.Icc 0 t := Set.uIcc_of_le ht.le ▸ hτ
        have hPτ : HasDerivAt P (-((hAd.forwardSol 1 τ)ᵀ * A τ)) τ := by
          refine (T_li.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
            (hdτ hτ')).congr_deriv ?_
          change (-(A τ)ᵀ * hAd.forwardSol 1 τ)ᵀ = _
          rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, mul_neg]
        refine (hPτ.mul (hfτ hτ')).congr_deriv ?_
        change -((hAd.forwardSol 1 τ)ᵀ * A τ) * hf.forwardSol 1 τ +
          (hAd.forwardSol 1 τ)ᵀ * (A τ * hf.forwardSol 1 τ) = 0
        rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
      obtain ⟨C, hC⟩ := hF_ac.const_of_ae_hasDerivAt_zero hF_deriv
      have hP0 : P 0 = 1 := by change (hAd.forwardSol 1 0)ᵀ = 1; simp
      have hC1 : C = 1 := by simpa [F, hP0] using (hC 0 Set.left_mem_uIcc).symm
      have ht_mem : t ∈ Set.Icc 0 t := ⟨ht.le, le_rfl⟩
      dsimp only [psiZero]
      rw [phiZero_eq_forwardSol hA.transpose.neg ht.le ht_mem,
        phiZero_eq_forwardSol hA ht.le ht_mem]
      exact (hC t Set.right_mem_uIcc).trans hC1
  · have hAd := mt isLocBoundedMeasurable_neg_transpose_iff.mp hA
    simp [psiZero, phiZero_of_not_loc hA, phiZero_of_not_loc hAd]

private lemma phiZero_mul_psiZero (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    phiZero A t * psiZero A t = 1 := by
  have h := psiZero_mul_phiZero A t
  have hdet : IsUnit (phiZero A t).det := Matrix.isUnit_det_of_left_inverse h
  have hinv : psiZero A t = (phiZero A t)⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right (phiZero A t) (psiZero A t) hdet, h, one_mul]
  rw [hinv, Matrix.mul_nonsing_inv _ hdet]

/-- Canonical Carathéodory state-transition matrix $\Phi_A(t, s)$ on $[0, +\infty)$. -/
noncomputable def transitionMatrix (A : ℝ → Matrix n n ℝ) (t s : ℝ) : Matrix n n ℝ :=
  phiZero A t * psiZero A s

/-- At coinciding times $t = s$, $\Phi_A(t, t) = I$. -/
@[simp, grind =] theorem transitionMatrix_self (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    transitionMatrix A t t = 1 := phiZero_mul_psiZero A t

/-- Semigroup composition identity $\Phi_A(t, s)\,\Phi_A(s, r) = \Phi_A(t, r)$. -/
theorem transitionMatrix_mul (A : ℝ → Matrix n n ℝ) (t s r : ℝ) :
    transitionMatrix A t s * transitionMatrix A s r = transitionMatrix A t r := by
  dsimp only [transitionMatrix]
  calc (phiZero A t * psiZero A s) * (phiZero A s * psiZero A r)
    _ = phiZero A t * (psiZero A s * phiZero A s) * psiZero A r := by simp only [Matrix.mul_assoc]
    _ = phiZero A t * psiZero A r := by rw [psiZero_mul_phiZero, mul_one]

/-- Factorization of $\Phi_A(t, s)$ through time $0$. -/
theorem transitionMatrix_def (A : ℝ → Matrix n n ℝ) (t s : ℝ) :
    transitionMatrix A t s = transitionMatrix A t 0 * transitionMatrix A 0 s :=
  (transitionMatrix_mul A t 0 s).symm

/-- Time-reversal inverse identity $\Phi_A(t, s)\,\Phi_A(s, t) = I$. -/
theorem transitionMatrix_mul_symm (A : ℝ → Matrix n n ℝ) (t s : ℝ) :
    transitionMatrix A t s * transitionMatrix A s t = 1 := by
  rw [transitionMatrix_mul, transitionMatrix_self]

/-- Invertibility of $\Phi_A(t, s)$. -/
theorem isUnit_transitionMatrix (A : ℝ → Matrix n n ℝ) (t s : ℝ) :
    IsUnit (transitionMatrix A t s) :=
  ⟨⟨transitionMatrix A t s, transitionMatrix A s t,
    transitionMatrix_mul_symm A t s, transitionMatrix_mul_symm A s t⟩, rfl⟩

/-- Euclidean norm lower bound $\|x\|_2 \le \|\Phi_A(s, t)\|\,\|\Phi_A(t, s) x\|_2$. -/
theorem norm_vec_le_norm_transitionMatrix_mulVec (A : ℝ → Matrix n n ℝ) (t s : ℝ) (x : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm x‖ ≤
      ‖transitionMatrix A s t‖ *
        ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix A t s *ᵥ x)‖ := by
  have hx : x = transitionMatrix A s t *ᵥ (transitionMatrix A t s *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, transitionMatrix_mul_symm, Matrix.one_mulVec]
  conv_lhs => rw [hx]
  exact Matrix.l2_opNorm_mulVec (transitionMatrix A s t)
    ((EuclideanSpace.equiv n ℝ).symm (transitionMatrix A t s *ᵥ x))

/-- Adjoint duality $\Phi_{-A^\top}(t, \tau) = \Phi_A(\tau, t)^\top$ of state-transition matrices.
-/
theorem transitionMatrix_neg_transpose (A : ℝ → Matrix n n ℝ) (t τ : ℝ) :
    transitionMatrix (fun r ↦ -(A r)ᵀ) t τ = (transitionMatrix A τ t)ᵀ := by
  have hinv : (fun r ↦ -(-(A r)ᵀ)ᵀ) = A := by ext r i j; simp
  dsimp only [transitionMatrix, psiZero]
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Joint continuity of $(t, s) \mapsto \Phi_A(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_transitionMatrix (A : ℝ → Matrix n n ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ transitionMatrix A p.1 p.2) :=
  ((continuous_phiZero A).comp continuous_fst).mul ((continuous_psiZero A).comp continuous_snd)
/-- Joint continuity of $(t, s) \mapsto \Phi_A(t, s)$ on $[0, +\infty) \times [0, +\infty)$. -/
theorem continuousOn_transitionMatrix (A : ℝ → Matrix n n ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ transitionMatrix A p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
  (continuous_transitionMatrix A).continuousOn
/-- Continuity of $t \mapsto \Phi_A(t, s)$ on $\mathbb{R}$. -/
theorem continuous_transitionMatrix_fst (A : ℝ → Matrix n n ℝ) (s : ℝ) :
    Continuous (fun t ↦ transitionMatrix A t s) := (continuous_phiZero A).mul continuous_const
/-- Continuity of $s \mapsto \Phi_A(t, s)$ on $\mathbb{R}$. -/
theorem continuous_transitionMatrix_snd (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    Continuous (fun s ↦ transitionMatrix A t s) := continuous_const.mul (continuous_psiZero A)
/-- Continuity of $t \mapsto \Phi_A(t, s)$ on $[0, +\infty)$. -/
theorem continuousOn_transitionMatrix_fst (A : ℝ → Matrix n n ℝ) (s : ℝ) :
    ContinuousOn (fun t ↦ transitionMatrix A t s) (Set.Ici 0) :=
  (continuous_transitionMatrix_fst A s).continuousOn
/-- Continuity of $s \mapsto \Phi_A(t, s)$ on $[0, +\infty)$. -/
theorem continuousOn_transitionMatrix_snd (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    ContinuousOn (fun s ↦ transitionMatrix A t s) (Set.Ici 0) :=
  (continuous_transitionMatrix_snd A t).continuousOn

private lemma integrableOn_mul_transitionMatrix_fst {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun τ ↦ A τ * transitionMatrix A τ s) (Set.Icc a b) :=
  integrableOn_matrix_mul_continuousOn ha hab hA (continuous_transitionMatrix_fst A s).continuousOn

private lemma integrableOn_transitionMatrix_mul_snd {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun τ ↦ -(transitionMatrix A t τ * A τ)) (Set.Icc a b) :=
  (((IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_snd A t)).mul hA).neg
    ).integrableOn_Icc ha hab

/-- Integral equation $\Phi_A(t, s) = I + \int_s^t A(\tau)\,\Phi_A(\tau, s)\,d\tau$ for
$t, s \ge 0$. -/
theorem transitionMatrix_eq_one_add_integral {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transitionMatrix A t s = 1 + ∫ τ in s..t, A τ * transitionMatrix A τ s := by
  have hdiff := phiZero_sub_eq_integral hA ht hs
  have hint := intervalIntegrable_of_mem_Icc
    (integrableOn_matrix_mul_continuousOn (le_min hs ht) (min_le_max (a := s) (b := t)) hA
      (continuous_phiZero A).continuousOn)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hcomm := (matrixMulRightCLM (l := n) (psiZero A s)).intervalIntegral_comp_comm hint
  have hmul := congrArg (matrixMulRightCLM (l := n) (psiZero A s)) hdiff
  rw [map_sub, ← hcomm] at hmul
  change transitionMatrix A t s - phiZero A s * psiZero A s =
    ∫ τ in s..t, (A τ * phiZero A τ) * psiZero A s at hmul
  rw [phiZero_mul_psiZero] at hmul
  exact eq_add_of_sub_eq' (hmul.trans (intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [transitionMatrix, Matrix.mul_assoc]))

private lemma transitionMatrix_eq_add_integral_fst {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (s : ℝ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    transitionMatrix A t s =
      transitionMatrix A a s + ∫ τ in a..t, A τ * transitionMatrix A τ s := by
  have hta := transitionMatrix_eq_one_add_integral hA ht ha
  have hint := intervalIntegrable_of_mem_Icc
    (integrableOn_mul_transitionMatrix_fst hA a (le_min ha ht) (min_le_max (a := a) (b := t)))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hcomm := (matrixMulRightCLM (l := n) (transitionMatrix A a s)).intervalIntegral_comp_comm
    hint
  calc transitionMatrix A t s
    _ = (1 + ∫ τ in a..t, A τ * transitionMatrix A τ a) * transitionMatrix A a s := by
        rw [← transitionMatrix_mul A t a s, hta]
    _ = transitionMatrix A a s + matrixMulRightCLM (l := n) (transitionMatrix A a s)
          (∫ τ in a..t, A τ * transitionMatrix A τ a) := by
        change _ = transitionMatrix A a s + (∫ τ in a..t, A τ * transitionMatrix A τ a) * _
        rw [Matrix.add_mul, Matrix.one_mul]
    _ = transitionMatrix A a s + ∫ τ in a..t, A τ * transitionMatrix A τ s := by
        rw [← hcomm]
        exact congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ by
          change (A τ * transitionMatrix A τ a) * transitionMatrix A a s = _
          rw [Matrix.mul_assoc, transitionMatrix_mul])

private lemma transitionMatrix_eq_add_integral_snd {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (t : ℝ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    transitionMatrix A t s =
      transitionMatrix A t a + ∫ τ in a..s, -(transitionMatrix A t τ * A τ) := by
  let Ad : ℝ → Matrix n n ℝ := fun r ↦ -(A r)ᵀ
  let T_li := matrixTransposeLI (m := n) (n := n)
  have hfst := transitionMatrix_eq_add_integral_fst (A := Ad) hA.transpose.neg t hs ha
  have htr := congrArg T_li hfst
  rw [map_add, ← T_li.intervalIntegral_comp_comm] at htr
  have h1 (r : ℝ) : T_li (transitionMatrix Ad r t) = transitionMatrix A t r := by
    change (transitionMatrix Ad r t)ᵀ = _
    rw [transitionMatrix_neg_transpose, Matrix.transpose_transpose]
  rw [h1 s, h1 a] at htr
  exact htr.trans (congrArg (transitionMatrix A t a + ·) (intervalIntegral.integral_congr fun τ _ ↦
    by
      change (Ad τ * transitionMatrix Ad τ t)ᵀ = _
      rw [Matrix.transpose_mul, transitionMatrix_neg_transpose, Matrix.transpose_transpose]
      simp only [Ad, Matrix.transpose_neg, Matrix.transpose_transpose, mul_neg]))

/-- Absolute continuity of $t \mapsto \Phi_A(t, s)$ on $[a, b] \subseteq [0, +\infty)$. -/
theorem absolutelyContinuousOnInterval_transitionMatrix_fst {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ transitionMatrix A t s) a b :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (integrableOn_mul_transitionMatrix_fst hA s ha hab)).mpr fun _ ht ↦
      transitionMatrix_eq_add_integral_fst hA s (ha.trans ht.1) ha).1
/-- Almost-everywhere forward ODE $\partial_t \Phi_A(t, s) = A(t)\,\Phi_A(t, s)$ on $[a, b]$. -/
theorem ae_hasDerivAt_transitionMatrix_fst {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun r ↦ transitionMatrix A r s) (A t * transitionMatrix A t s) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (integrableOn_mul_transitionMatrix_fst hA s ha hab)).mpr fun _ ht ↦
      transitionMatrix_eq_add_integral_fst hA s (ha.trans ht.1) ha).2
/-- Absolute continuity of $s \mapsto \Phi_A(t, s)$ on $[a, b] \subseteq [0, +\infty)$. -/
theorem absolutelyContinuousOnInterval_transitionMatrix_snd {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun s ↦ transitionMatrix A t s) a b :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (integrableOn_transitionMatrix_mul_snd hA t ha hab)).mpr fun _ hs ↦
      transitionMatrix_eq_add_integral_snd hA t (ha.trans hs.1) ha).1
/-- Almost-everywhere backward ODE $\partial_s \Phi_A(t, s) = -\Phi_A(t, s)\,A(s)$ on $[a, b]$. -/
theorem ae_hasDerivAt_transitionMatrix_snd {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun r ↦ transitionMatrix A t r) (-(transitionMatrix A t s * A s)) s :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (integrableOn_transitionMatrix_mul_snd hA t ha hab)).mpr fun _ hs ↦
      transitionMatrix_eq_add_integral_snd hA t (ha.trans hs.1) ha).2

/-- Classical derivative of $r \mapsto \Phi_A(r, s)$ within $[0, +\infty)$ for continuous $A$. -/
theorem hasDerivWithinAt_transitionMatrix_fst_of_continuousOn {A : ℝ → Matrix n n ℝ}
    (hA : ContinuousOn A (Set.Ici 0)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ transitionMatrix A r s)
      (A t * transitionMatrix A t s) (Set.Ici 0) t := by
  have hloc := IsLocBoundedMeasurable.of_continuousOn hA
  let g : ℝ → Matrix n n ℝ := fun τ ↦ A (max τ 0) * transitionMatrix A τ s
  have hg_cont : Continuous g :=
    (hA.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _).mul
      (continuous_transitionMatrix_fst A s)
  have hderiv : HasDerivAt (fun r ↦ 1 + ∫ τ in s..r, g τ) (g t) t :=
    ((intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable s t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).hasDerivAt).const_add
      (1 : Matrix n n ℝ)
  have heq : ∀ r ∈ Set.Ici 0, (1 + ∫ τ in s..r, g τ) = transitionMatrix A r s := fun r hr ↦ by
    rw [transitionMatrix_eq_one_add_integral hloc hr hs]
    exact congrArg (1 + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ_mem : τ ∈ Set.Icc 0 (max s r) :=
        Set.uIcc_subset_Icc ⟨hs, le_max_left s r⟩ ⟨hr, le_max_right s r⟩ hτ
      dsimp only [g]; rw [max_eq_left hτ_mem.1])
  have hgt : g t = A t * transitionMatrix A t s := by dsimp only [g]; rw [max_eq_left ht]
  rw [← hgt]
  exact hderiv.hasDerivWithinAt.congr (fun r hr ↦ (heq r hr).symm) (heq t ht).symm

/-- Classical derivative $\frac{d}{dt}\Phi_A(t, s) = A(t)\,\Phi_A(t, s)$ for $t > 0$, $s \ge 0$
when $A$ is continuous on $[0, +\infty)$. -/
theorem hasDerivAt_transitionMatrix_fst_of_continuousOn {A : ℝ → Matrix n n ℝ}
    (hA : ContinuousOn A (Set.Ici 0)) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    HasDerivAt (fun r ↦ transitionMatrix A r s) (A t * transitionMatrix A t s) t :=
  (hasDerivWithinAt_transitionMatrix_fst_of_continuousOn hA ht.le hs).hasDerivAt (Ici_mem_nhds ht)

end TransitionMatrix

end Papers.arxiv_2410_04656
