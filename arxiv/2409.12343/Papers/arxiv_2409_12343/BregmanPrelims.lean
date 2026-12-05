module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman Stationarity, Separable Decomposition, and Coordinatewise Minimality

This module formalizes the foundational smoothness, Bregman distance, stationarity, separable
subproblem decomposition, and coordinatewise-minimality theory from Sections 2, 3, and 4.3 of
Fatih Selim Aktaş and Mustafa Çelebi Pınar, "Separable Bregman Framework for Sparsity Constrained
Nonlinear Optimization" (`arXiv:2409.12343`).

## Main declarations

- **Smoothness, kernel generating distances, and relative smoothness**:
  `Papers.arxiv_2409_12343.IsLSmooth`,
  `Papers.arxiv_2409_12343.isLSmooth_iff_hasLipschitzGrad`,
  `Papers.arxiv_2409_12343.IsKernelGeneratingDistance`,
  `Papers.arxiv_2409_12343.kernelBregmanDist`,
  `Papers.arxiv_2409_12343.kernelBregmanDist_nonneg`,
  `Papers.arxiv_2409_12343.kernelBregmanDist_eq_bregmanDivergence`,
  `Papers.arxiv_2409_12343.IsRelativelySmooth`,
  `Papers.arxiv_2409_12343.isLSmooth_iff_descent_lemma`,
  `Papers.arxiv_2409_12343.isRelativelySmooth_iff_bregman_descent`.
- **Stationarity notions and necessary optimality conditions**:
  `Papers.arxiv_2409_12343.IsLStationary`,
  `Papers.arxiv_2409_12343.isLStationary_of_isMinOn`,
  `Papers.arxiv_2409_12343.descent_and_unique_proj_of_lt`,
  `Papers.arxiv_2409_12343.IsBregmanStationary`,
  `Papers.arxiv_2409_12343.isBregmanStationary_of_isMinOn`.
- **Least-squares identity and separable Bregman decomposition**:
  `Papers.arxiv_2409_12343.leastSquares_bregman_identity`,
  `Papers.arxiv_2409_12343.bregmanDivergence_separable`,
  `Papers.arxiv_2409_12343.separable_bregman_subproblem_eq`,
  `Papers.arxiv_2409_12343.isMinOn_separable_bregman_of_top_s`.
- **Coordinatewise minimality and Bregman stationarity**:
  `Papers.arxiv_2409_12343.IsCWMinimum`,
  `Papers.arxiv_2409_12343.isBregmanStationary_of_isCWMinimum`,
  `Papers.arxiv_2409_12343.cw_min_bregman_identity`,
  `Papers.arxiv_2409_12343.isKernelGeneratingDistance_half_norm_sq`.

## Source correspondence

- Section 2 (Preliminaries):
  - `\label{eq:lipschitz_gradient}`: `IsLSmooth`, `isLSmooth_iff_hasLipschitzGrad`.
  - Kernel generating distance and `\label{eq:bregman_distance}`: `IsKernelGeneratingDistance`,
    `kernelBregmanDist`, `kernelBregmanDist_nonneg`, `kernelBregmanDist_eq_bregmanDivergence`.
  - $L$-smooth adaptability: `IsRelativelySmooth`.
  - `\label{eq:lipschitz_descent}` (Descent Lemma): `isLSmooth_iff_descent_lemma`.
  - `\label{eq:bregman_descent_lemma}` (Extended Descent Lemma):
    `isRelativelySmooth_iff_bregman_descent`.
- Section 3 (Bregman Stationarity):
  - `\label{theorem:l_stationarity}`, `\label{eq:lipschitz_descent_lemma2}`:
    `IsLStationary`, `isLStationary_of_isMinOn`, `descent_and_unique_proj_of_lt`.
  - `\label{theorem:bregman_stationarity}`,
    `\label{eq:bregman_stationarity2}`: `IsBregmanStationary`,
    `isBregmanStationary_of_isMinOn`.
  - `\label{eq:H_approximation_LS}`: `leastSquares_bregman_identity` (note: in the source display
    `(\ref{eq:H_approximation_LS})`, `g(y, x)` prints `(x - y)` and `x^*` for `(y - x)` and
    `x`; `leastSquares_bregman_identity` formalizes the exact quadratic Bregman identity).
  - `\label{eq:bregman_descent_seperable}` and `\label{eq:bregman_descent_seperable_solution}`:
    `bregmanDivergence_separable`, `separable_bregman_subproblem_eq`,
    `isMinOn_separable_bregman_of_top_s`.
- Section 4.3 (CW-minimum):
  - `\label{eq:cw_minimum_1}`, `\label{eq:cw_minimum_2}`: `IsCWMinimum`.
  - Separable Bregman stationarity of CW-minima: `isBregmanStationary_of_isCWMinimum`.
  - `\label{eq:cw_min_bregman}`: `cw_min_bregman_identity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_12343

/-! ### Private Calculus and Finite-Sum Helpers -/

private lemma toDual_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    InnerProductSpace.toDual ℝ E (gradient f x) = fderiv ℝ f x :=
  (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ f x)

private lemma fderiv_apply_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
  rw [← toDual_gradient_eq f x, InnerProductSpace.toDual_apply_apply]

private lemma contDiff_one_iff_differentiable_and_continuous_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f ∧ Continuous (gradient f) := by
  rw [contDiff_one_iff_fderiv]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp h
  · have heq : fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ E (gradient f x) := by
      ext x v
      rw [toDual_gradient_eq f x]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp h

private noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      change |z i| ≤ 1 * ‖z‖
      rw [one_mul]
      exact PiLp.norm_apply_le z i)

@[simp]
private lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM i z = z i :=
  rfl

private lemma hasFDerivAt_sum_coord {ι : Type*} [Fintype ι] (h_i : ι → ℝ → ℝ)
    (hh_i : ∀ i : ι, Differentiable ℝ (h_i i)) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i))
      (∑ i : ι, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (h_i i) (x i))).comp (coordCLM i)) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ h_i i (z i))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv (h_i i) (x i))).comp (coordCLM i)) x := fun i _ ↦
    ((hh_i i (x i)).hasDerivAt.hasFDerivAt).comp x (coordCLM i).hasFDerivAt
  simpa only [Finset.sum_fn] using HasFDerivAt.sum hterm

private lemma convexOn_univ_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (g : ι → E → ℝ) (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, g j x) =
        (fun x ↦ g i x) + (fun x ↦ ∑ j ∈ s, g j x) := by
      ext x
      simp [Finset.sum_insert hi]
    rw [hfn]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sdiff_inter_self_eq {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    A \ (A ∩ B) = A \ B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma sum_inter_add_sum_sdiff' {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ A ∩ B, f i + ∑ i ∈ A \ B, f i = ∑ i ∈ A, f i := by
  rw [← sdiff_inter_self_eq A B, add_comm, Finset.sum_sdiff Finset.inter_subset_left]

private lemma card_inter_add_card_sdiff' {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) :
    (A ∩ B).card + (A \ B).card = A.card := by
  have h1 := Finset.card_sdiff (s := A ∩ B) (t := A)
  have h2 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have h3 : (A ∩ B) ∩ A = A ∩ B := by
    ext x
    simp
  rw [sdiff_inter_self_eq, h3] at h1
  omega

private lemma sum_sdiff_le_of_card_le {ι : Type*} {S T : Finset ι}
    {g : ι → ℝ} (hcard : T.card ≤ S.card) (hg_nonneg : ∀ i : ι, 0 ≤ g i)
    (hdom : ∀ i ∈ S, ∀ j ∉ S, g j ≤ g i) :
    ∑ i ∈ T, g i ≤ ∑ i ∈ S, g i := by
  classical
  have hT_split : ∑ i ∈ T, g i = ∑ i ∈ T ∩ S, g i + ∑ i ∈ T \ S, g i :=
    (sum_inter_add_sum_sdiff' T S g).symm
  have hS_split : ∑ i ∈ S, g i = ∑ i ∈ T ∩ S, g i + ∑ i ∈ S \ T, g i := by
    rw [Finset.inter_comm T S, sum_inter_add_sum_sdiff' S T g]
  rw [hT_split, hS_split]
  refine add_le_add le_rfl ?_
  have hcard_diff : (T \ S).card ≤ (S \ T).card := by
    have h1 := card_inter_add_card_sdiff' T S
    have h2 := card_inter_add_card_sdiff' S T
    rw [Finset.inter_comm S T] at h2
    omega
  rcases (T \ S).eq_empty_or_nonempty with hTS_empty | hTS_ne
  · rw [hTS_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ hg_nonneg i
  · have hST_ne : (S \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hST_empty
      rw [hST_empty, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard_diff
      exact hTS_ne.ne_empty hcard_diff
    set μ : ℝ := (S \ T).inf' hST_ne g
    have hμ_nonneg : 0 ≤ μ := (Finset.le_inf' hST_ne g) fun i _ ↦ hg_nonneg i
    have hTS_le : ∑ j ∈ T \ S, g j ≤ ((T \ S).card : ℝ) * μ := by
      have hle : ∀ j ∈ T \ S, g j ≤ μ := fun j hj ↦ by
        rw [Finset.mem_sdiff] at hj
        exact (Finset.le_inf' hST_ne g) fun i hi ↦
          hdom i (Finset.mem_sdiff.mp hi).1 j hj.2
      calc ∑ j ∈ T \ S, g j ≤ ∑ _j ∈ T \ S, μ := Finset.sum_le_sum hle
        _ = ((T \ S).card : ℝ) * μ := by simp [nsmul_eq_mul]
    have hST_ge : ((S \ T).card : ℝ) * μ ≤ ∑ i ∈ S \ T, g i := by
      calc ((S \ T).card : ℝ) * μ = ∑ _i ∈ S \ T, μ := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ S \ T, g i :=
          Finset.sum_le_sum fun i hi ↦ Finset.inf'_le g hi
    have hcard_mul : ((T \ S).card : ℝ) * μ ≤ ((S \ T).card : ℝ) * μ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hμ_nonneg
    linarith

/-! ### 1. Smoothness, Kernel Generating Distances, and Relative Smoothness -/

section Section2

variable {ι : Type*} [Fintype ι]

/-- A real-valued function `f : EuclideanSpace ℝ ι → ℝ` is `L`-smooth if `0 ≤ L`, `f` is
continuously differentiable everywhere, and `gradient f` is globally `L`-Lipschitz. -/
def IsLSmooth (L : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
    ∀ x y : EuclideanSpace ℝ ι, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLSmooth`. -/
theorem isLSmooth_def (L : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsLSmooth L f = (0 ≤ L ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
      ∀ x y : EuclideanSpace ℝ ι, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Characterization of `IsLSmooth`. -/
@[simp, grind =]
theorem isLSmooth_iff {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsLSmooth L f ↔ 0 ≤ L ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
      ∀ x y : EuclideanSpace ℝ ι, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Nonnegativity of the smoothness parameter `L`. -/
theorem IsLSmooth.nonneg {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f) : 0 ≤ L :=
  hf.1

/-- Global differentiability of an `L`-smooth function. -/
theorem IsLSmooth.differentiable {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f) :
    Differentiable ℝ f :=
  hf.2.1

/-- Continuity of the gradient of an `L`-smooth function. -/
theorem IsLSmooth.continuous_grad {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f) :
    Continuous (gradient f) :=
  hf.2.2.1

/-- Global `L`-Lipschitz bound on the gradient of an `L`-smooth function. -/
theorem IsLSmooth.lipschitz {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f)
    (x y : EuclideanSpace ℝ ι) : ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  hf.2.2.2 x y

/-- An `L`-smooth function is continuously differentiable (`ContDiff ℝ 1`). -/
theorem IsLSmooth.contDiff {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_differentiable_and_continuous_gradient.mpr
    ⟨hf.differentiable, hf.continuous_grad⟩

/-- Monotonicity of `IsLSmooth` in the Lipschitz parameter `L`. -/
theorem IsLSmooth.mono {L L' : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f)
    (hLL' : L ≤ L') : IsLSmooth L' f :=
  ⟨hf.nonneg.trans hLL', hf.differentiable, hf.continuous_grad, fun x y ↦
    (hf.lipschitz x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Equivalence between `IsLSmooth L f` and `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem isLSmooth_iff_hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsLSmooth L f ↔ TauCeti.HasLipschitzGrad L f (gradient f) := by
  constructor
  · intro hf
    exact ⟨hf.nonneg, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hf.differentiable x).hasGradientAt, hf.lipschitz⟩
  · intro hf
    refine ⟨hf.nonneg, fun x ↦ (hf.hasFDerivAt x).differentiableAt, hf.continuous_grad,
      hf.lipschitz⟩

/-- Bridge from `IsLSmooth L f` to `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem IsLSmooth.hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  isLSmooth_iff_hasLipschitzGrad.mp hf

/-- A kernel generating distance associated with a nonempty open convex set `C`: `h` is proper,
lower semicontinuous, convex, has effective domain contained in `closure C`, has subdifferential
domain equal to `C`, and has continuously differentiable real representative on `C`. -/
def IsKernelGeneratingDistance (C : Set (EuclideanSpace ℝ ι))
    (h : EuclideanSpace ℝ ι → EReal) : Prop :=
  C.Nonempty ∧ Convex ℝ C ∧ IsOpen C ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2} ∧
    {x | h x ≠ ⊤} ⊆ closure C ∧
    {x | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h x).Nonempty} = C ∧
    ContDiffOn ℝ 1 (fun x ↦ (h x).toReal) C

/-- Definitional unfolding of `IsKernelGeneratingDistance`. -/
theorem isKernelGeneratingDistance_def (C : Set (EuclideanSpace ℝ ι))
    (h : EuclideanSpace ℝ ι → EReal) :
    IsKernelGeneratingDistance C h =
      (C.Nonempty ∧ Convex ℝ C ∧ IsOpen C ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2} ∧
        {x | h x ≠ ⊤} ⊆ closure C ∧
        {x | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h x).Nonempty} = C ∧
        ContDiffOn ℝ 1 (fun x ↦ (h x).toReal) C) :=
  rfl

/-- Characterization of `IsKernelGeneratingDistance`. -/
@[simp, grind =]
theorem isKernelGeneratingDistance_iff {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} :
    IsKernelGeneratingDistance C h ↔
      C.Nonempty ∧ Convex ℝ C ∧ IsOpen C ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2} ∧
        {x | h x ≠ ⊤} ⊆ closure C ∧
        {x | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h x).Nonempty} = C ∧
        ContDiffOn ℝ 1 (fun x ↦ (h x).toReal) C :=
  Iff.rfl

/-- Every point of `C` lies in the effective domain `{x | h x ≠ ⊤}` of a kernel generating
distance `h` associated with `C`. -/
theorem IsKernelGeneratingDistance.ne_top_of_mem {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} (hh : IsKernelGeneratingDistance C h)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ C) : h x ≠ ⊤ := by
  have hsub : x ∈ {z | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z).Nonempty} := by
    simpa only [hh.2.2.2.2.2.2.2.1] using hx
  obtain ⟨g, hg⟩ := hsub
  exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hg

/-- For a kernel generating distance `h` associated with `C`, the interior of the effective domain
`{x | h x ≠ ⊤}` coincides with `C`. -/
theorem IsKernelGeneratingDistance.interior_effDom_eq {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} (hh : IsKernelGeneratingDistance C h) :
    interior {x | h x ≠ ⊤} = C := by
  refine subset_antisymm ?_ ?_
  · have hinter : interior {x | h x ≠ ⊤} ⊆ interior (closure C) :=
      interior_mono hh.2.2.2.2.2.2.1
    rw [hh.2.1.interior_closure_eq_interior_of_nonempty_interior
      (hh.2.2.1.interior_eq.symm ▸ hh.1), hh.2.2.1.interior_eq] at hinter
    exact hinter
  · exact interior_maximal (fun _ hx ↦ hh.ne_top_of_mem hx) hh.2.2.1

/-- The real representative of a kernel generating distance `h` associated with `C` is Fréchet
differentiable at every `x ∈ C`. -/
theorem IsKernelGeneratingDistance.differentiableAt_toReal {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} (hh : IsKernelGeneratingDistance C h)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ C) :
    DifferentiableAt ℝ (fun z ↦ (h z).toReal) x :=
  (hh.2.2.2.2.2.2.2.2.differentiableOn one_ne_zero).differentiableAt (hh.2.2.1.mem_nhds hx)

/-- At every point `x ∈ C`, the gradient of the real representative of a kernel generating distance
`h` belongs to `∂h(x)`. -/
theorem IsKernelGeneratingDistance.gradient_mem_subdifferential {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} (hh : IsKernelGeneratingDistance C h)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ C) :
    gradient (fun z ↦ (h z).toReal) x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h x :=
  TauCeti.gradient_toReal_mem_subdifferential hh.2.2.2.2.2.1 hh.2.2.2.1.ne_bot
    (hh.ne_top_of_mem hx) (hh.differentiableAt_toReal hx)

/-- The Bregman distance `D_h(y, x) = (h y).toReal - (h x).toReal - ⟪∇h(x), y - x⟫_ℝ` generated by
an extended-real kernel `h : EuclideanSpace ℝ ι → EReal` at `(y, x)`. -/
noncomputable def kernelBregmanDist (h : EuclideanSpace ℝ ι → EReal)
    (y x : EuclideanSpace ℝ ι) : ℝ :=
  (h y).toReal - (h x).toReal - ⟪gradient (fun z ↦ (h z).toReal) x, y - x⟫_ℝ

/-- Definitional unfolding of `kernelBregmanDist`. -/
theorem kernelBregmanDist_def (h : EuclideanSpace ℝ ι → EReal) (y x : EuclideanSpace ℝ ι) :
    kernelBregmanDist h y x =
      (h y).toReal - (h x).toReal - ⟪gradient (fun z ↦ (h z).toReal) x, y - x⟫_ℝ :=
  rfl

/-- `kernelBregmanDist` vanishes identically on the diagonal. -/
@[simp, grind =]
theorem kernelBregmanDist_self (h : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    kernelBregmanDist h x x = 0 := by
  simp [kernelBregmanDist_def]

/-- Nonnegativity of `kernelBregmanDist h y x` for `y ∈ dom(h)` and `x ∈ C`. -/
theorem kernelBregmanDist_nonneg {C : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → EReal}
    (hh : IsKernelGeneratingDistance C h) {y x : EuclideanSpace ℝ ι}
    (hy : h y ≠ ⊤) (hx : x ∈ C) : 0 ≤ kernelBregmanDist h y x := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) (hh.gradient_mem_subdifferential hx) hy
  simp only [innerₗ_apply_apply] at hsub
  rw [real_inner_comm] at hsub
  rw [kernelBregmanDist_def]
  linarith

/-- Nonnegativity of `kernelBregmanDist h y x` for `y ∈ C` and `x ∈ C`. -/
theorem kernelBregmanDist_nonneg_of_mem {C : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → EReal} (hh : IsKernelGeneratingDistance C h)
    {y x : EuclideanSpace ℝ ι} (hy : y ∈ C) (hx : x ∈ C) :
    0 ≤ kernelBregmanDist h y x :=
  kernelBregmanDist_nonneg hh (hh.ne_top_of_mem hy) hx

/-- For a real-valued potential `φ : EuclideanSpace ℝ ι → ℝ` coerced into `EReal`,
`kernelBregmanDist` coincides with `bregmanDivergence φ`. -/
theorem kernelBregmanDist_eq_bregmanDivergence (φ : EuclideanSpace ℝ ι → ℝ)
    (y x : EuclideanSpace ℝ ι) :
    kernelBregmanDist (fun z ↦ (φ z : EReal)) y x = bregmanDivergence φ y x := by
  rw [kernelBregmanDist_def, bregmanDivergence_def]
  simp only [EReal.toReal_coe]
  rw [fderiv_apply_eq_inner_gradient]

omit [Fintype ι] in
/-- A function `f` is `L`-relatively smooth with respect to `h` if `0 < L` and
`x ↦ L * h x - f x` is convex on `Set.univ`. -/
def IsRelativelySmooth (L : ℝ) (h f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < L ∧ ConvexOn ℝ Set.univ (fun x ↦ L * h x - f x)

omit [Fintype ι] in
/-- Definitional unfolding of `IsRelativelySmooth`. -/
theorem isRelativelySmooth_def (L : ℝ) (h f : EuclideanSpace ℝ ι → ℝ) :
    IsRelativelySmooth L h f = (0 < L ∧ ConvexOn ℝ Set.univ (fun x ↦ L * h x - f x)) :=
  rfl

omit [Fintype ι] in
/-- Characterization of `IsRelativelySmooth`. -/
@[simp, grind =]
theorem isRelativelySmooth_iff {L : ℝ} {h f : EuclideanSpace ℝ ι → ℝ} :
    IsRelativelySmooth L h f ↔ 0 < L ∧ ConvexOn ℝ Set.univ (fun x ↦ L * h x - f x) :=
  Iff.rfl

omit [Fintype ι] in
/-- Strict positivity of the relative smoothness parameter `L`. -/
theorem IsRelativelySmooth.pos {L : ℝ} {h f : EuclideanSpace ℝ ι → ℝ}
    (hrel : IsRelativelySmooth L h f) : 0 < L :=
  hrel.1

omit [Fintype ι] in
/-- Convexity of `x ↦ L * h x - f x` on `Set.univ`. -/
theorem IsRelativelySmooth.convexOn {L : ℝ} {h f : EuclideanSpace ℝ ι → ℝ}
    (hrel : IsRelativelySmooth L h f) : ConvexOn ℝ Set.univ (fun x ↦ L * h x - f x) :=
  hrel.2

omit [Fintype ι] in
/-- Monotonicity of `IsRelativelySmooth` in `L` when the reference potential `h` is convex. -/
theorem IsRelativelySmooth.mono {L L' : ℝ} {h f : EuclideanSpace ℝ ι → ℝ}
    (hrel : IsRelativelySmooth L h f) (hh : ConvexOn ℝ Set.univ h) (hLL' : L ≤ L') :
    IsRelativelySmooth L' h f := by
  refine ⟨lt_of_lt_of_le hrel.pos hLL', ?_⟩
  have heq : (fun x ↦ L' * h x - f x) = (fun x ↦ L * h x - f x) + (L' - L) • h := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact hrel.convexOn.add (hh.smul (sub_nonneg.mpr hLL'))

/-- **Quadratic descent inequality** for an `L`-smooth function. -/
theorem IsLSmooth.descent_lemma {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : IsLSmooth L f)
    (x y : EuclideanSpace ℝ ι) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have hle := le_add_fderiv_add_div_two convex_univ
    (fun z _ ↦ (hf.differentiable z).hasFDerivAt.hasFDerivWithinAt)
    (fun u _ v _ ↦ by
      rw [← toDual_gradient_eq f u, ← toDual_gradient_eq f v,
        ← map_sub, LinearIsometryEquiv.norm_map]
      exact hf.lipschitz u v)
    (mem_univ y) (mem_univ x)
  rwa [fderiv_apply_eq_inner_gradient] at hle

/-- **Descent Lemma**: for a convex `C^1` function `f` and `0 ≤ L`, `f` is `L`-smooth if and only
if `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y`. -/
theorem isLSmooth_iff_descent_lemma {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ ι → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f) :
    IsLSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ ι,
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨hf_diff, hf_grad⟩ := contDiff_one_iff_differentiable_and_continuous_gradient.mp hf_c1
  refine ⟨fun hf ↦ hf.descent_lemma, fun hdesc ↦ ?_⟩
  rcases hL.eq_or_lt with rfl | hLpos
  · refine ⟨le_rfl, hf_diff, hf_grad, fun x y ↦ ?_⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero]
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hf_diff z).hasGradientAt)).mp hf_conv
    have haff : ∀ u v : EuclideanSpace ℝ ι, f v = f u + ⟪gradient f u, v - u⟫_ℝ := fun u v ↦ by
      have h1 := htan u (mem_univ u) v (mem_univ v)
      have h2 := hdesc u v
      linarith
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f y)) x := by
      refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr ?_
      have hzero : (fun h : EuclideanSpace ℝ ι ↦
          f (x + h) - f x - innerSL ℝ (gradient f y) h) = 0 := by
        ext h
        have hxy := haff y (x + h)
        have hyx := haff y x
        have hsub : x + h - y - (x - y) = h := by abel
        have hlin : f y + ⟪gradient f y, x + h - y⟫_ℝ - (f y + ⟪gradient f y, x - y⟫_ℝ) =
            ⟪gradient f y, x + h - y⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ := by ring
        simp only [Pi.zero_apply, innerSL_apply_apply]
        rw [hxy, hyx, hlin, ← inner_sub_right, hsub, sub_self]
      rw [hzero]
      exact Asymptotics.isLittleO_zero _ _
    have heq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt).unique hfd
    exact innerSL_inj.mp heq
  · have hfg : ∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
      fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt
    have hcoco : ∀ x y : EuclideanSpace ℝ ι,
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
      have hhalf : ∀ u v : EuclideanSpace ℝ ι,
          (1 / (2 * L)) * ‖gradient f u - gradient f v‖ ^ 2 ≤ bregmanDivergence f u v := by
        intro u v
        set w : EuclideanSpace ℝ ι := u - (1 / L) • (gradient f u - gradient f v)
        have hbreg_nn : 0 ≤ bregmanDivergence f w v :=
          (convexOn_univ_iff_bregmanDivergence_nonneg hf_diff).mp hf_conv w v
        have hwu : w - u = -((1 / L) • (gradient f u - gradient f v)) := by
          simp only [w]
          abel
        have hdw := hdesc u w
        rw [(hfg v).bregmanDivergence_eq w] at hbreg_nn
        rw [(hfg v).bregmanDivergence_eq u]
        simp only [innerSL_apply_apply] at hbreg_nn ⊢
        have hsplit : ⟪gradient f v, w - v⟫_ℝ - ⟪gradient f v, u - v⟫_ℝ =
            ⟪gradient f v, w - u⟫_ℝ := by
          rw [← inner_sub_right]
          congr 1
          abel
        have hinter : ⟪gradient f u - gradient f v, w - u⟫_ℝ =
            -(1 / L) * ‖gradient f u - gradient f v‖ ^ 2 := by
          rw [hwu, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
        have hwnorm : ‖w - u‖ ^ 2 = (1 / L) ^ 2 * ‖gradient f u - gradient f v‖ ^ 2 := by
          rw [hwu, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        rw [inner_sub_left] at hinter
        rw [hwnorm] at hdw
        have hcoef : -(1 / L) * ‖gradient f u - gradient f v‖ ^ 2 +
            (L / 2) * ((1 / L) ^ 2 * ‖gradient f u - gradient f v‖ ^ 2) =
            -(1 / (2 * L)) * ‖gradient f u - gradient f v‖ ^ 2 := by
          have hL0 : L ≠ 0 := hLpos.ne'
          field_simp
          ring
        linarith
      intro x y
      have h1 := hhalf x y
      have h2 := hhalf y x
      rw [norm_sub_rev (gradient f y) (gradient f x)] at h2
      have hsymm := (hfg x).bregmanDivergence_add_symm (hfg y)
      have hinner : (innerSL ℝ (gradient f x) - innerSL ℝ (gradient f y)) (x - y) =
          ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
        simp [inner_sub_left]
      have htwo : (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 +
          (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 =
          (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 := by
        have hL0 : L ≠ 0 := hLpos.ne'
        field_simp
        ring
      linarith
    exact ⟨hL, hf_diff, hf_grad, ((baillon_haddad_iff hLpos hfg).mpr hcoco).2⟩

/-- **Bregman descent inequality** for a function relatively smooth with respect to `h`. -/
theorem IsRelativelySmooth.bregman_descent {L : ℝ} {h f : EuclideanSpace ℝ ι → ℝ}
    (hrel : IsRelativelySmooth L h f) (hh_c1 : ContDiff ℝ 1 h) (hf_c1 : ContDiff ℝ 1 f)
    (x y : EuclideanSpace ℝ ι) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x := by
  have hh_diff := hh_c1.differentiable one_ne_zero
  have hf_diff := hf_c1.differentiable one_ne_zero
  have hsm := (Optimization.isRelativelySmoothOn_iff_convexOn_sub convex_univ
    (fun z _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hh_diff z).hasGradientAt)
    (fun z _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt)).mpr
    hrel.convexOn y (mem_univ y) x (mem_univ x)
  rw [fderiv_apply_eq_inner_gradient] at hsm
  linarith

/-- **Bregman (Extended) Descent Lemma**: for `C^1` functions `f, h` and `0 < L`, `f` is
`L`-smooth relative to `h` if and only if
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x` for all `x, y`. -/
theorem isRelativelySmooth_iff_bregman_descent {L : ℝ} (hL : 0 < L)
    {h f : EuclideanSpace ℝ ι → ℝ} (hh_c1 : ContDiff ℝ 1 h) (hf_c1 : ContDiff ℝ 1 f) :
    IsRelativelySmooth L h f ↔
      ∀ x y : EuclideanSpace ℝ ι,
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x := by
  have hh_diff := hh_c1.differentiable one_ne_zero
  have hf_diff := hf_c1.differentiable one_ne_zero
  rw [isRelativelySmooth_iff, ← Optimization.isRelativelySmoothOn_iff_convexOn_sub convex_univ
    (fun z _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hh_diff z).hasGradientAt)
    (fun z _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt)]
  simp only [hL, true_and, Optimization.isRelativelySmoothOn_iff, mem_univ, forall_const]
  refine ⟨fun hsm x y ↦ ?_, fun hdesc y x ↦ ?_⟩
  · have hle := hsm y x
    rw [fderiv_apply_eq_inner_gradient] at hle
    linarith
  · have hle := hdesc x y
    rw [fderiv_apply_eq_inner_gradient]
    linarith

end Section2

/-! ### 2. Stationarity Notions, Least-Squares Identity, and Separable Decomposition -/

section Section3

private lemma inner_add_half_norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g x y : E) {L : ℝ} (hL : L ≠ 0) :
    ⟪g, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 =
      (L / 2) * ‖y - (x - (1 / L) • g)‖ ^ 2 - (L / 2) * ‖x - (x - (1 / L) • g)‖ ^ 2 := by
  have h1 : y - (x - (1 / L) • g) = (y - x) + (1 / L) • g := by abel
  have h2 : x - (x - (1 / L) • g) = (1 / L) • g := by abel
  rw [h1, h2, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_smul_right, real_inner_comm (y - x) g]
  field_simp
  ring

section Stationarity

variable {ι : Type*} [Fintype ι]

/-- A vector `x` is `L`-stationary for `f` at sparsity level `s` if `‖x‖_0 ≤ s` and `x` minimizes
`z ↦ ‖z - (x - (1 / L) • ∇f(x))‖²` over the `s`-sparse set `{z | ‖z‖_0 ≤ s}`. -/
def IsLStationary (f : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  EuclideanSpace.l0Norm x ≤ s ∧
    IsMinOn (fun z ↦ ‖z - (x - (1 / L) • gradient f x)‖ ^ 2)
      {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} x

/-- Definitional unfolding of `IsLStationary`. -/
theorem isLStationary_def (f : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) :
    IsLStationary f L s x = (EuclideanSpace.l0Norm x ≤ s ∧
      IsMinOn (fun z ↦ ‖z - (x - (1 / L) • gradient f x)‖ ^ 2)
        {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} x) :=
  rfl

/-- Characterization of `IsLStationary`. -/
@[simp, grind =]
theorem isLStationary_iff {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} :
    IsLStationary f L s x ↔ EuclideanSpace.l0Norm x ≤ s ∧
      IsMinOn (fun z ↦ ‖z - (x - (1 / L) • gradient f x)‖ ^ 2)
        {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} x :=
  Iff.rfl

/-- **First-order $L$-stationarity necessary condition**: if `f` is `L`-smooth with `0 < L` and
`xStar` minimizes `f` over `{y | ‖y‖_0 ≤ s}`, then `xStar` is `L`-stationary. -/
theorem isLStationary_of_isMinOn {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hL : 0 < L) {s : ℕ}
    {xStar : EuclideanSpace ℝ ι} (hf : IsLSmooth L f)
    (hxStar : EuclideanSpace.l0Norm xStar ≤ s)
    (hmin : IsMinOn f {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} xStar) :
    IsLStationary f L s xStar := by
  refine ⟨hxStar, fun y hy ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  have hdesc := hf.descent_lemma xStar y
  have hquad := inner_add_half_norm_sq_eq (gradient f xStar) xStar y hL.ne'
  have hfy : f xStar ≤ f y := hmin hy
  have hhalf : 0 < L / 2 := half_pos hL
  nlinarith

/-- **Strict-step descent and uniqueness of sparse projection**: if `f` is `Lf`-smooth and
`Lf < L`, then any `s`-sparse minimizer `yStar` of `z ↦ ‖z - (xStar - (1 / L) • ∇f(xStar))‖²`
relative to `xStar` satisfies `f yStar + ((L - Lf) / 2) * ‖yStar - xStar‖² ≤ f xStar`; moreover,
if `xStar` minimizes `f` over `{z | ‖z‖_0 ≤ s}`, then `yStar = xStar`. -/
theorem descent_and_unique_proj_of_lt {f : EuclideanSpace ℝ ι → ℝ} {Lf L : ℝ}
    (hLf : IsLSmooth Lf f) (hLt : Lf < L) {s : ℕ} {xStar yStar : EuclideanSpace ℝ ι}
    (hxStar : EuclideanSpace.l0Norm xStar ≤ s)
    (hyStar : EuclideanSpace.l0Norm yStar ≤ s)
    (hyStar_min : IsMinOn (fun z ↦ ‖z - (xStar - (1 / L) • gradient f xStar)‖ ^ 2)
      {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} yStar) :
    (f yStar + ((L - Lf) / 2) * ‖yStar - xStar‖ ^ 2 ≤ f xStar) ∧
      (IsMinOn f {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} xStar →
        yStar = xStar) := by
  have hLpos : 0 < L := lt_of_le_of_lt hLf.nonneg hLt
  have hdesc : f yStar + ((L - Lf) / 2) * ‖yStar - xStar‖ ^ 2 ≤ f xStar := by
    have h1 := hLf.descent_lemma xStar yStar
    have h2 : f yStar + ((L - Lf) / 2) * ‖yStar - xStar‖ ^ 2 ≤
        f xStar + (⟪gradient f xStar, yStar - xStar⟫_ℝ + (L / 2) * ‖yStar - xStar‖ ^ 2) := by
      linarith
    rw [inner_add_half_norm_sq_eq (gradient f xStar) xStar yStar hLpos.ne'] at h2
    have hproj : ‖yStar - (xStar - (1 / L) • gradient f xStar)‖ ^ 2 ≤
        ‖xStar - (xStar - (1 / L) • gradient f xStar)‖ ^ 2 :=
      hyStar_min hxStar
    have hmul : (L / 2) * ‖yStar - (xStar - (1 / L) • gradient f xStar)‖ ^ 2 ≤
        (L / 2) * ‖xStar - (xStar - (1 / L) • gradient f xStar)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hproj (by positivity)
    linarith
  refine ⟨hdesc, fun hxStar_min ↦ ?_⟩
  have hfx : f xStar ≤ f yStar := hxStar_min hyStar
  have hgap : 0 < (L - Lf) / 2 := half_pos (sub_pos.mpr hLt)
  have hsq_le : ‖yStar - xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq_le (sq_nonneg _))))

/-- A vector `x` is `L`-Bregman stationary for `f` with respect to `h` at sparsity level `s` if
`‖x‖_0 ≤ s` and `x` minimizes `y ↦ ⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x)` over `{y | ‖y‖_0 ≤ s}`. -/
def IsBregmanStationary (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  EuclideanSpace.l0Norm x ≤ s ∧
    IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
      {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} x

/-- Definitional unfolding of `IsBregmanStationary`. -/
theorem isBregmanStationary_def (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) :
    IsBregmanStationary f h L s x = (EuclideanSpace.l0Norm x ≤ s ∧
      IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
        {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} x) :=
  rfl

/-- Characterization of `IsBregmanStationary`. -/
@[simp, grind =]
theorem isBregmanStationary_iff {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} :
    IsBregmanStationary f h L s x ↔ EuclideanSpace.l0Norm x ≤ s ∧
      IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
        {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} x :=
  Iff.rfl

/-- **Bregman stationarity necessary condition and uniqueness**: if `f, h` are `C^1`, `h` is
strictly convex, `f` is `Lh`-smooth relative to `h`, `Lh < L`, and `xStar` minimizes `f` over
`{y | ‖y‖_0 ≤ s}`, then `xStar` is `L`-Bregman stationary and is the unique minimizer of
`z ↦ ⟪∇f(xStar), z - xStar⟫_ℝ + L * D_h(z, xStar)` over `{z | ‖z‖_0 ≤ s}`. -/
theorem isBregmanStationary_of_isMinOn {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {xStar : EuclideanSpace ℝ ι} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hh_sc : StrictConvexOn ℝ Set.univ h) (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hxStar : EuclideanSpace.l0Norm xStar ≤ s)
    (hmin : IsMinOn f {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} xStar) :
    IsBregmanStationary f h L s xStar ∧
      ∀ y : EuclideanSpace ℝ ι, EuclideanSpace.l0Norm y ≤ s →
        IsMinOn (fun z ↦ ⟪gradient f xStar, z - xStar⟫_ℝ + L * bregmanDivergence h z xStar)
          {z : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm z ≤ s} y →
        y = xStar := by
  have hh_diff := hh.differentiable one_ne_zero
  have hbreg_pos : ∀ u v : EuclideanSpace ℝ ι, u ≠ v → 0 < bregmanDivergence h u v :=
    (strictConvexOn_univ_iff_bregmanDivergence_pos hh_diff).mp hh_sc
  have hbreg_nn : ∀ u v : EuclideanSpace ℝ ι, 0 ≤ bregmanDivergence h u v :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hh_diff).mp hh_sc.convexOn
  have hdesc : ∀ y : EuclideanSpace ℝ ι,
      f y ≤ f xStar + ⟪gradient f xStar, y - xStar⟫_ℝ + Lh * bregmanDivergence h y xStar :=
    fun y ↦ hrel.bregman_descent hh hf xStar y
  have hstat : IsBregmanStationary f h L s xStar := by
    refine ⟨hxStar, fun y hy ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero]
    have hfx : f xStar ≤ f y := hmin hy
    have hdy := hdesc y
    have hmul : Lh * bregmanDivergence h y xStar ≤ L * bregmanDivergence h y xStar :=
      mul_le_mul_of_nonneg_right hL.le (hbreg_nn y xStar)
    linarith
  refine ⟨hstat, fun y hy hy_min ↦ ?_⟩
  by_contra hne
  have hpos_breg : 0 < bregmanDivergence h y xStar := hbreg_pos y xStar hne
  have hpos_gap : 0 < L - Lh := sub_pos.mpr hL
  have hle_zero : ⟪gradient f xStar, y - xStar⟫_ℝ + L * bregmanDivergence h y xStar ≤ 0 := by
    have h0 := hy_min hxStar
    dsimp only [Set.mem_ofPred_eq] at h0
    simpa only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] using h0
  have hfx : f xStar ≤ f y := hmin hy
  have hdy := hdesc y
  nlinarith

end Stationarity

section LeastSquaresAndSeparable

private noncomputable def mulVecCLM {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x)
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

@[simp]
private lemma mulVecCLM_apply {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVecCLM A x = WithLp.toLp 2 (A *ᵥ x) :=
  rfl

private lemma inner_mulVecCLM {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ ι) :
    ⟪u, mulVecCLM A v⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ u), v⟫_ℝ := by
  simp only [PiLp.inner_apply, mulVecCLM_apply, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Least-squares Bregman identity**: for `f(x) = ‖A x - b‖²` and `h(x) = ‖A x‖²`,
`∇f(x) = 2 Aᵀ (A x - b)`, `D_h(y, x) = ‖A (y - x)‖²`, and
`f(y) = f(x) + ⟪∇f(x), y - x⟫_ℝ + D_h(y, x)`. -/
theorem leastSquares_bregman_identity {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (b : EuclideanSpace ℝ m) (x y : EuclideanSpace ℝ ι) :
    let f : EuclideanSpace ℝ ι → ℝ := fun z ↦ ‖WithLp.toLp 2 (A *ᵥ z) - b‖ ^ 2
    let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2
    gradient f x = (2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x) - b)) ∧
      bregmanDivergence h y x = ‖WithLp.toLp 2 (A *ᵥ (y - x))‖ ^ 2 ∧
      f y = f x + ⟪gradient f x, y - x⟫_ℝ + bregmanDivergence h y x := by
  intro f h
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ m := mulVecCLM A
  have hf_fderiv : HasFDerivAt f ((2 • innerSL ℝ (T x - b)).comp T) x := by
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ m ↦ ‖w‖ ^ 2)
        (2 • innerSL ℝ (T x - b)) (T x - b) :=
      (hasStrictFDerivAt_norm_sq (T x - b)).hasFDerivAt
    have haff : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ T z - b) T x :=
      T.hasFDerivAt.sub_const b
    exact hnorm.comp x haff
  have hf_grad_at : HasGradientAt f
      ((2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x) - b))) x := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert hf_fderiv using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul]
    rw [inner_mulVecCLM A (T x - b) v]
    simp [T]
  have hgrad_f : gradient f x =
      (2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x) - b)) :=
    hf_grad_at.gradient
  have hh_fderiv : HasFDerivAt h ((2 • innerSL ℝ (T x)).comp T) x :=
    (hasStrictFDerivAt_norm_sq (T x)).hasFDerivAt.comp x T.hasFDerivAt
  have hsub : WithLp.toLp 2 (A *ᵥ WithLp.ofLp (y - x)) =
      WithLp.toLp 2 (A *ᵥ y) - WithLp.toLp 2 (A *ᵥ x) := by
    ext i
    simp [Matrix.mulVec_sub]
  have hsub' : WithLp.toLp 2 (A *ᵥ (y.ofLp - x.ofLp)) =
      WithLp.toLp 2 (A *ᵥ y) - WithLp.toLp 2 (A *ᵥ x) := by
    ext i
    simp [Matrix.mulVec_sub]
  have hbreg_h : bregmanDivergence h y x = ‖WithLp.toLp 2 (A *ᵥ (y - x))‖ ^ 2 := by
    rw [hh_fderiv.bregmanDivergence_eq y]
    simp only [h, ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, nsmul_eq_mul, T, mulVecCLM_apply]
    rw [hsub, hsub', norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (WithLp.toLp 2 (A *ᵥ y)) (WithLp.toLp 2 (A *ᵥ x)), Nat.cast_ofNat]
    ring
  refine ⟨hgrad_f, hbreg_h, ?_⟩
  rw [hgrad_f, hbreg_h]
  simp only [f, real_inner_smul_left]
  have hinner : ⟪WithLp.toLp 2 (A *ᵥ x) - b, WithLp.toLp 2 (A *ᵥ WithLp.ofLp (y - x))⟫_ℝ =
      ⟪WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x) - b)), y - x⟫_ℝ :=
    inner_mulVecCLM A (WithLp.toLp 2 (A *ᵥ x) - b) (y - x)
  rw [← hinner, hsub, hsub']
  have hid : WithLp.toLp 2 (A *ᵥ y) - b =
      (WithLp.toLp 2 (A *ᵥ x) - b) + (WithLp.toLp 2 (A *ᵥ y) - WithLp.toLp 2 (A *ᵥ x)) := by
    abel
  conv_lhs => rw [hid, norm_add_sq_real]

/-- **Separable Bregman divergence decomposition**: for `h(x) = ∑ i, h_i(x_i)` with each `h_i`
differentiable, `D_h(y, x) = ∑ i, D_{h_i}(y_i, x_i)`. -/
theorem bregmanDivergence_separable {ι : Type*} [Fintype ι]
    (h_i : ι → ℝ → ℝ) (hh_i : ∀ i : ι, Differentiable ℝ (h_i i))
    (y x : EuclideanSpace ℝ ι) :
    bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) y x =
      ∑ i : ι, bregmanDivergence (h_i i) (y i) (x i) := by
  rw [(hasFDerivAt_sum_coord h_i hh_i x).bregmanDivergence_eq y]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, coordCLM_apply,
    PiLp.sub_apply, smul_eq_mul, bregmanDivergence_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hh_i i (x i)).hasDerivAt.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- Separable Bregman divergence decomposition for any `h` equal to `fun z ↦ ∑ i, h_i i (z i)`. -/
theorem bregmanDivergence_separable_of_eq {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} (h_i : ι → ℝ → ℝ)
    (hh_eq : ∀ z : EuclideanSpace ℝ ι, h z = ∑ i : ι, h_i i (z i))
    (hh_i : ∀ i : ι, Differentiable ℝ (h_i i)) (y x : EuclideanSpace ℝ ι) :
    bregmanDivergence h y x = ∑ i : ι, bregmanDivergence (h_i i) (y i) (x i) := by
  have heq : h = fun z ↦ ∑ i : ι, h_i i (z i) := funext hh_eq
  rw [heq, bregmanDivergence_separable h_i hh_i y x]

/-- **Separable Bregman subproblem decomposition**:
`⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x) = ∑ i, (∇_i f(x) * (y_i - x_i) + L * D_{h_i}(y_i, x_i))`. -/
theorem separable_bregman_subproblem_eq {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (h_i : ι → ℝ → ℝ)
    (hh_i : ∀ i : ι, Differentiable ℝ (h_i i))
    (L : ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪gradient f x, y - x⟫_ℝ +
        L * bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) y x =
      ∑ i : ι, (gradient f x i * (y i - x i) + L * bregmanDivergence (h_i i) (y i) (x i)) := by
  rw [bregmanDivergence_separable h_i hh_i y x, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  ring

/-- **Top-`s` global minimizer of the sparse separable Bregman subproblem**: if `u i` minimizes
`φ_i(z) = ∇_i f(x)(z - x_i) + L * D_{h_i}(z, x_i)` over `ℝ` for each `i`, and `S` is a subset of
cardinality `min s (Fintype.card ι)` maximizing `φ_i(0) - φ_i(u_i)`, then setting `yStar_i = u_i`
on `S` and `0` outside `S` yields an `s`-sparse global minimizer of the separable Bregman
subproblem on `{y | ‖y‖_0 ≤ s}`. -/
theorem isMinOn_separable_bregman_of_top_s {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (h_i : ι → ℝ → ℝ)
    (hh_i : ∀ i : ι, Differentiable ℝ (h_i i))
    (L : ℝ) (s : ℕ) (x : EuclideanSpace ℝ ι) (u : ι → ℝ)
    (hu : ∀ i : ι,
      IsMinOn (fun z : ℝ ↦ gradient f x i * (z - x i) + L * bregmanDivergence (h_i i) z (x i))
        Set.univ (u i))
    (S : Finset ι) (hS_card : S.card = min s (Fintype.card ι))
    (hS_top : ∀ i ∈ S, ∀ j ∉ S,
      (gradient f x j * (0 - x j) + L * bregmanDivergence (h_i j) 0 (x j)) -
        (gradient f x j * (u j - x j) + L * bregmanDivergence (h_i j) (u j) (x j)) ≤
      (gradient f x i * (0 - x i) + L * bregmanDivergence (h_i i) 0 (x i)) -
        (gradient f x i * (u i - x i) + L * bregmanDivergence (h_i i) (u i) (x i))) :
    let yStar : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i ∈ S then u i else 0)
    EuclideanSpace.l0Norm yStar ≤ s ∧
      IsMinOn
        (fun y : EuclideanSpace ℝ ι ↦
          ⟪gradient f x, y - x⟫_ℝ +
            L * bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) y x)
        {y : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm y ≤ s} yStar := by
  intro yStar
  have hyStar_sparse : EuclideanSpace.l0Norm yStar ≤ s := by
    rw [EuclideanSpace.l0Norm_def]
    have hsub : Finset.univ.filter (fun i : ι ↦ yStar i ≠ 0) ⊆ S := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      by_contra hiS
      exact hi.2 (by simp [yStar, hiS])
    exact (Finset.card_le_card hsub).trans (hS_card ▸ min_le_left s (Fintype.card ι))
  refine ⟨hyStar_sparse, fun y hy ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  rw [separable_bregman_subproblem_eq f h_i hh_i L x yStar,
    separable_bregman_subproblem_eq f h_i hh_i L x y]
  let φ : ι → ℝ → ℝ :=
    fun i z ↦ gradient f x i * (z - x i) + L * bregmanDivergence (h_i i) z (x i)
  let g : ι → ℝ := fun i ↦ φ i 0 - φ i (u i)
  have hg_nn : ∀ i : ι, 0 ≤ g i := fun i ↦ sub_nonneg.mpr (hu i (mem_univ 0))
  let T : Finset ι := Finset.univ.filter (fun i : ι ↦ y i ≠ 0)
  have hT_card : T.card ≤ S.card := by
    rw [hS_card, le_min_iff]
    refine ⟨?_, Finset.card_filter_le Finset.univ _⟩
    simpa [EuclideanSpace.l0Norm_def, T] using hy
  have hy_sum_ge : (∑ i : ι, φ i 0) - ∑ i ∈ T, g i ≤ ∑ i : ι, φ i (y i) := by
    have hT_eq : ∑ i ∈ T, g i = ∑ i ∈ T, φ i 0 - ∑ i ∈ T, φ i (u i) := by
      simp only [g, Finset.sum_sub_distrib]
    have huniv_T : ∑ i : ι, φ i 0 = ∑ i ∈ T, φ i 0 + ∑ i ∈ Finset.univ \ T, φ i 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
    have hy_split : ∑ i : ι, φ i (y i) =
        ∑ i ∈ T, φ i (y i) + ∑ i ∈ Finset.univ \ T, φ i (y i) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
    have hcomp_T : ∑ i ∈ Finset.univ \ T, φ i (y i) = ∑ i ∈ Finset.univ \ T, φ i 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_sdiff] at hi
      have hy0 : y i = 0 := by
        by_contra hne
        exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hy0]
    have hin_T : ∑ i ∈ T, φ i (u i) ≤ ∑ i ∈ T, φ i (y i) :=
      Finset.sum_le_sum fun i _ ↦ hu i (mem_univ (y i))
    linarith
  have hyStar_sum_eq : ∑ i : ι, φ i (yStar i) = (∑ i : ι, φ i 0) - ∑ i ∈ S, g i := by
    have hS_eq : ∑ i ∈ S, g i = ∑ i ∈ S, φ i 0 - ∑ i ∈ S, φ i (u i) := by
      simp only [g, Finset.sum_sub_distrib]
    have huniv_S : ∑ i : ι, φ i 0 = ∑ i ∈ S, φ i 0 + ∑ i ∈ Finset.univ \ S, φ i 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hyStar_split : ∑ i : ι, φ i (yStar i) =
        ∑ i ∈ S, φ i (yStar i) + ∑ i ∈ Finset.univ \ S, φ i (yStar i) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hin_S : ∑ i ∈ S, φ i (yStar i) = ∑ i ∈ S, φ i (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [yStar, hi]
    have hcomp_S : ∑ i ∈ Finset.univ \ S, φ i (yStar i) = ∑ i ∈ Finset.univ \ S, φ i 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [yStar, (Finset.mem_sdiff.mp hi).2]
    linarith
  have hgain_le : ∑ i ∈ T, g i ≤ ∑ i ∈ S, g i :=
    sum_sdiff_le_of_card_le hT_card hg_nn hS_top
  linarith

end LeastSquaresAndSeparable

end Section3

/-! ### 3. Coordinatewise Minimality and Bregman Stationarity -/

section Section4_3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A vector `x` is a coordinatewise (CW) minimum of `f` at sparsity level `s` if `‖x‖_0 ≤ s` and:
either `‖x‖_0 < s` and `x` minimizes `f` along every coordinate line `t ↦ x + t e_i`, or
`‖x‖_0 = s` and `f(x) ≤ f(x - x_i e_i + t e_j)` for every `i` with `x_i ≠ 0`, every `j`, and
every `t : ℝ`. -/
def IsCWMinimum (f : EuclideanSpace ℝ ι → ℝ) (s : ℕ) (x : EuclideanSpace ℝ ι) : Prop :=
  EuclideanSpace.l0Norm x ≤ s ∧
    ((EuclideanSpace.l0Norm x < s ∧
        ∀ (i : ι) (t : ℝ), f x ≤ f (x + EuclideanSpace.single i t)) ∨
     (EuclideanSpace.l0Norm x = s ∧
        ∀ i : ι, x i ≠ 0 → ∀ (j : ι) (t : ℝ),
          f x ≤ f (x - EuclideanSpace.single i (x i) + EuclideanSpace.single j t)))

/-- Definitional unfolding of `IsCWMinimum`. -/
theorem isCWMinimum_def (f : EuclideanSpace ℝ ι → ℝ) (s : ℕ) (x : EuclideanSpace ℝ ι) :
    IsCWMinimum f s x = (EuclideanSpace.l0Norm x ≤ s ∧
      ((EuclideanSpace.l0Norm x < s ∧
          ∀ (i : ι) (t : ℝ), f x ≤ f (x + EuclideanSpace.single i t)) ∨
       (EuclideanSpace.l0Norm x = s ∧
          ∀ i : ι, x i ≠ 0 → ∀ (j : ι) (t : ℝ),
            f x ≤ f (x - EuclideanSpace.single i (x i) + EuclideanSpace.single j t)))) :=
  rfl

/-- Characterization of `IsCWMinimum`. -/
@[simp, grind =]
theorem isCWMinimum_iff {f : EuclideanSpace ℝ ι → ℝ} {s : ℕ} {x : EuclideanSpace ℝ ι} :
    IsCWMinimum f s x ↔ EuclideanSpace.l0Norm x ≤ s ∧
      ((EuclideanSpace.l0Norm x < s ∧
          ∀ (i : ι) (t : ℝ), f x ≤ f (x + EuclideanSpace.single i t)) ∨
       (EuclideanSpace.l0Norm x = s ∧
          ∀ i : ι, x i ≠ 0 → ∀ (j : ι) (t : ℝ),
            f x ≤ f (x - EuclideanSpace.single i (x i) + EuclideanSpace.single j t))) :=
  Iff.rfl

/-- A CW-minimum is `s`-sparse. -/
theorem IsCWMinimum.l0Norm_le {f : EuclideanSpace ℝ ι → ℝ} {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : IsCWMinimum f s x) : EuclideanSpace.l0Norm x ≤ s :=
  hx.1

omit [Fintype ι] in
private lemma add_single_zero (x : EuclideanSpace ℝ ι) (i : ι) :
    x + EuclideanSpace.single i (0 : ℝ) = x := by
  ext k
  simp

private lemma hasDerivAt_add_single {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single i t)) (gradient f x i) 0 := by
  have hsingle_smul : ∀ t : ℝ,
      x + EuclideanSpace.single i t = x + t • EuclideanSpace.single i (1 : ℝ) := fun t ↦ by
    ext k
    simp [PiLp.single_apply]
  have hpath : HasDerivAt (fun t : ℝ ↦ x + EuclideanSpace.single i t)
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    exact h0.congr_of_eventuallyEq (Eventually.of_forall hsingle_smul)
  have hfx0 : HasFDerivAt f (fderiv ℝ f x) (x + EuclideanSpace.single i 0) := by
    rw [add_single_zero]
    exact hf.hasFDerivAt
  have hcomp := hfx0.comp_hasDerivAt (0 : ℝ) hpath
  change HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single i t))
    (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) 0 at hcomp
  rw [fderiv_apply_eq_inner_gradient, EuclideanSpace.inner_single_right] at hcomp
  simpa using hcomp

/-- At any CW-minimum `x`, the gradient vanishes on every nonzero coordinate `x_i ≠ 0`. -/
theorem IsCWMinimum.gradient_eq_zero_of_ne_zero {f : EuclideanSpace ℝ ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : IsCWMinimum f s x) (hf : DifferentiableAt ℝ f x)
    {i : ι} (hi : x i ≠ 0) : gradient f x i = 0 := by
  have hline : ∀ t : ℝ, f x ≤ f (x + EuclideanSpace.single i t) := by
    rcases hx.2 with ⟨_, hlt⟩ | ⟨_, heq⟩
    · exact hlt i
    · intro t
      have hswap := heq i hi i (x i + t)
      have hvec : x - EuclideanSpace.single i (x i) + EuclideanSpace.single i (x i + t) =
          x + EuclideanSpace.single i t := by
        ext k
        by_cases hk : k = i <;> simp [hk]
      rwa [hvec] at hswap
  have hloc : IsLocalMin (fun t : ℝ ↦ f (x + EuclideanSpace.single i t)) 0 :=
    Eventually.of_forall fun t ↦ by
      change f (x + EuclideanSpace.single i 0) ≤ f (x + EuclideanSpace.single i t)
      rw [add_single_zero]
      exact hline t
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_add_single hf i)

/-- At a strictly sub-sparse CW-minimum `‖x‖_0 < s`, the full gradient vanishes. -/
theorem IsCWMinimum.gradient_eq_zero_of_lt {f : EuclideanSpace ℝ ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : IsCWMinimum f s x) (hf : DifferentiableAt ℝ f x)
    (hlt : EuclideanSpace.l0Norm x < s) : gradient f x = 0 := by
  have hcoord : ∀ (i : ι) (t : ℝ), f x ≤ f (x + EuclideanSpace.single i t) := by
    rcases hx.2 with ⟨_, h⟩ | ⟨heq, _⟩
    · exact h
    · exact absurd heq hlt.ne
  ext i
  have hloc : IsLocalMin (fun t : ℝ ↦ f (x + EuclideanSpace.single i t)) 0 :=
    Eventually.of_forall fun t ↦ by
      change f (x + EuclideanSpace.single i 0) ≤ f (x + EuclideanSpace.single i t)
      rw [add_single_zero]
      exact hcoord i t
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_add_single hf i)

/-- **CW-minimality implies Bregman stationarity**: if `x` is a CW-minimum of `f` at sparsity
level `s`, `h(z) = ∑ i, h_i(z_i)` is a separable sum of `C^1` convex functions, `f` is `C^1` and
`Lh`-smooth relative to `h`, and `Lh ≤ L`, then `x` is `L`-Bregman stationary for `f` with respect
to `h`. -/
theorem isBregmanStationary_of_isCWMinimum {f : EuclideanSpace ℝ ι → ℝ} {h_i : ι → ℝ → ℝ}
    {Lh L : ℝ} {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : IsCWMinimum f s x)
    (hh_c1 : ∀ i : ι, ContDiff ℝ 1 (h_i i))
    (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h_i i))
    (hf_c1 : ContDiff ℝ 1 f)
    (hrel : IsRelativelySmooth Lh (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) f)
    (hL : Lh ≤ L) :
    IsBregmanStationary f (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) L s x := by
  set h : EuclideanSpace ℝ ι → ℝ := fun z ↦ ∑ i : ι, h_i i (z i)
  have hh_diff : ∀ i : ι, Differentiable ℝ (h_i i) :=
    fun i ↦ (hh_c1 i).differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f := hf_c1.differentiable one_ne_zero
  have hh_conv_full : ConvexOn ℝ Set.univ h := by
    refine convexOn_univ_sum Finset.univ (fun i (z : EuclideanSpace ℝ ι) ↦ h_i i (z i))
      fun i _ ↦ ?_
    have hc := (hh_conv i).comp_linearMap (coordCLM i).toLinearMap
    rw [Set.preimage_univ] at hc
    exact hc
  have hh_c1_full : ContDiff ℝ 1 h :=
    ContDiff.sum fun i _ ↦ (hh_c1 i).comp (coordCLM i).contDiff
  have hrel_L : IsRelativelySmooth L h f := hrel.mono hh_conv_full hL
  have hLpos : 0 < L := hrel_L.pos
  have hbreg_i_nn : ∀ (i : ι) (a b : ℝ), 0 ≤ bregmanDivergence (h_i i) a b := fun i ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg (hh_diff i)).mp (hh_conv i)
  refine ⟨hx.l0Norm_le, fun y hy ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero]
  rw [separable_bregman_subproblem_eq f h_i hh_diff L x y]
  let φ : ι → ℝ → ℝ :=
    fun i z ↦ gradient f x i * (z - x i) + L * bregmanDivergence (h_i i) z (x i)
  change 0 ≤ ∑ i : ι, φ i (y i)
  have hφ_self : ∀ i : ι, φ i (x i) = 0 := fun i ↦ by
    simp [φ]
  have hφ_supp_nn : ∀ (i : ι) (z : ℝ), x i ≠ 0 → 0 ≤ φ i z := fun i z hxi ↦ by
    have hgi : gradient f x i = 0 := hx.gradient_eq_zero_of_ne_zero (hf_diff x) hxi
    simp only [φ, hgi, zero_mul, zero_add]
    exact mul_nonneg hLpos.le (hbreg_i_nn i z (x i))
  rcases hx.2 with ⟨hlt, _⟩ | ⟨heq, hswap⟩
  · have hgrad0 : gradient f x = 0 := hx.gradient_eq_zero_of_lt (hf_diff x) hlt
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [φ, hgrad0, PiLp.zero_apply, zero_mul, zero_add]
    exact mul_nonneg hLpos.le (hbreg_i_nn i (y i) (x i))
  · let Sx : Finset ι := Finset.univ.filter (fun i : ι ↦ x i ≠ 0)
    let Sy : Finset ι := Finset.univ.filter (fun i : ι ↦ y i ≠ 0)
    have hpair : ∀ i ∈ Sx, ∀ j ∉ Sx, ∀ t : ℝ, 0 ≤ φ i 0 + φ j t := by
      intro i hi j hj t
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter, not_and] at hj
      have hxi : x i ≠ 0 := hi.2
      have hxj : x j = 0 := not_not.mp (hj (Finset.mem_univ j))
      have hij : i ≠ j := fun h ↦ hxi (h ▸ hxj)
      set w : EuclideanSpace ℝ ι :=
        x - EuclideanSpace.single i (x i) + EuclideanSpace.single j t
      have hwi : w i = 0 := by
        simp [w, hij.symm]
      have hwj : w j = t := by
        simp [w, hij, hxj]
      have hwk : ∀ k : ι, k ≠ i → k ≠ j → w k = x k := fun k hki hkj ↦ by
        simp [w, hki, hkj]
      have hdesc_w := hrel_L.bregman_descent hh_c1_full hf_c1 x w
      dsimp only [h] at hdesc_w
      rw [add_assoc, separable_bregman_subproblem_eq f h_i hh_diff L x w] at hdesc_w
      have hsum_w : ∑ k : ι, φ k (w k) = φ i 0 + φ j t := by
        have hsplit1 : ∑ k : ι, φ k (w k) =
            φ i (w i) + ∑ k ∈ Finset.univ.erase i, φ k (w k) := by
          rw [← Finset.add_sum_erase Finset.univ (fun k ↦ φ k (w k)) (Finset.mem_univ i)]
        have hj_erase : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hsplit2 : ∑ k ∈ Finset.univ.erase i, φ k (w k) =
            φ j (w j) + ∑ k ∈ (Finset.univ.erase i).erase j, φ k (w k) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ φ k (w k)) hj_erase]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, φ k (w k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            rw [hwk k hk.2.1 hk.1, hφ_self k]
        rw [hsplit1, hsplit2, hrest, hwi, hwj, add_zero]
      have hfxw : f x ≤ f w := hswap i hxi j t
      linarith
    have hsplit_all : ∑ k : ι, φ k (y k) =
        ∑ k ∈ Sx ∩ Sy, φ k (y k) + ∑ i ∈ Sx \ Sy, φ i 0 + ∑ j ∈ Sy \ Sx, φ j (y j) := by
      have h1 : ∑ k : ι, φ k (y k) = ∑ k ∈ Sx, φ k (y k) + ∑ k ∈ Finset.univ \ Sx, φ k (y k) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ Sx), add_comm]
      have hSx_split : ∑ k ∈ Sx, φ k (y k) =
          ∑ k ∈ Sx ∩ Sy, φ k (y k) + ∑ i ∈ Sx \ Sy, φ i (y i) :=
        (sum_inter_add_sum_sdiff' Sx Sy (fun k ↦ φ k (y k))).symm
      have hSx_diff : ∑ i ∈ Sx \ Sy, φ i (y i) = ∑ i ∈ Sx \ Sy, φ i 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hy0 : y i = 0 := not_not.mp fun hne ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hy0]
      have hcomp_split : ∑ k ∈ Finset.univ \ Sx, φ k (y k) =
          ∑ j ∈ (Finset.univ \ Sx) ∩ Sy, φ j (y j) +
            ∑ k ∈ (Finset.univ \ Sx) \ Sy, φ k (y k) :=
        (sum_inter_add_sum_sdiff' (Finset.univ \ Sx) Sy (fun k ↦ φ k (y k))).symm
      have hinter_eq : (Finset.univ \ Sx) ∩ Sy = Sy \ Sx := by
        ext k
        simp [and_comm]
      have hzero_rest : ∑ k ∈ (Finset.univ \ Sx) \ Sy, φ k (y k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at hk
          have hxk : x k = 0 := not_not.mp fun hne ↦
            hk.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          have hyk : y k = 0 := not_not.mp fun hne ↦
            hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          have hxyk : y k = x k := hyk.trans hxk.symm
          rw [hxyk]
          exact hφ_self k
      rw [h1, hSx_split, hSx_diff, hcomp_split, hinter_eq, hzero_rest, add_zero]
    have hinter_nn : 0 ≤ ∑ k ∈ Sx ∩ Sy, φ k (y k) := Finset.sum_nonneg fun k hk ↦
      hφ_supp_nn k (y k) (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
    have hdiff_nn : 0 ≤ ∑ i ∈ Sx \ Sy, φ i 0 + ∑ j ∈ Sy \ Sx, φ j (y j) := by
      have hcard_le : (Sy \ Sx).card ≤ (Sx \ Sy).card := by
        have hSx_card : Sx.card = s := by simpa [EuclideanSpace.l0Norm_def, Sx] using heq
        have hSy_card : Sy.card ≤ s := by simpa [EuclideanSpace.l0Norm_def, Sy] using hy
        have h1 := card_inter_add_card_sdiff' Sx Sy
        have h2 := card_inter_add_card_sdiff' Sy Sx
        rw [Finset.inter_comm Sy Sx] at h2
        omega
      rcases (Sy \ Sx).eq_empty_or_nonempty with hSy_empty | hSy_ne
      · rw [hSy_empty, Finset.sum_empty, add_zero]
        exact Finset.sum_nonneg fun i hi ↦
          hφ_supp_nn i 0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      · have hSx_ne : (Sx \ Sy).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hSx_empty
          rw [hSx_empty, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard_le
          exact hSy_ne.ne_empty hcard_le
        obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_mem_eq_inf' hSx_ne (fun i ↦ φ i 0)
        obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_mem_eq_inf' hSy_ne (fun j ↦ φ j (y j))
        have hsum_i : ((Sx \ Sy).card : ℝ) * φ i₀ 0 ≤ ∑ i ∈ Sx \ Sy, φ i 0 := by
          calc ((Sx \ Sy).card : ℝ) * φ i₀ 0 = ∑ _i ∈ Sx \ Sy, φ i₀ 0 := by simp [nsmul_eq_mul]
            _ ≤ ∑ i ∈ Sx \ Sy, φ i 0 := Finset.sum_le_sum fun i hi ↦ by
              rw [← hi₀_min]
              exact Finset.inf'_le (fun i ↦ φ i 0) hi
        have hsum_j : ((Sy \ Sx).card : ℝ) * φ j₀ (y j₀) ≤ ∑ j ∈ Sy \ Sx, φ j (y j) := by
          calc ((Sy \ Sx).card : ℝ) * φ j₀ (y j₀) = ∑ _j ∈ Sy \ Sx, φ j₀ (y j₀) := by
                simp [nsmul_eq_mul]
            _ ≤ ∑ j ∈ Sy \ Sx, φ j (y j) := Finset.sum_le_sum fun j hj ↦ by
              rw [← hj₀_min]
              exact Finset.inf'_le (fun j ↦ φ j (y j)) hj
        have hi₀_nn : 0 ≤ φ i₀ 0 :=
          hφ_supp_nn i₀ 0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₀).1).2
        have hp0 : 0 ≤ φ i₀ 0 + φ j₀ (y j₀) :=
          hpair i₀ (Finset.mem_sdiff.mp hi₀).1 j₀ (Finset.mem_sdiff.mp hj₀).2 (y j₀)
        have hcard_split : ((Sx \ Sy).card : ℝ) =
            ((Sx \ Sy).card - (Sy \ Sx).card : ℕ) + ((Sy \ Sx).card : ℝ) := by
          rw [Nat.cast_sub hcard_le]
          ring
        have hcomb : 0 ≤ ((Sx \ Sy).card : ℝ) * φ i₀ 0 + ((Sy \ Sx).card : ℝ) * φ j₀ (y j₀) := by
          rw [hcard_split]
          have h1 : 0 ≤ (((Sx \ Sy).card - (Sy \ Sx).card : ℕ) : ℝ) * φ i₀ 0 :=
            mul_nonneg (Nat.cast_nonneg _) hi₀_nn
          have h2 : 0 ≤ ((Sy \ Sx).card : ℝ) * (φ i₀ 0 + φ j₀ (y j₀)) :=
            mul_nonneg (Nat.cast_nonneg _) hp0
          linarith
        linarith
    linarith

/-- Separable Bregman stationarity of CW-minima for any `h` satisfying
`∀ z, h z = ∑ i, h_i i (z i)`. -/
theorem isBregmanStationary_of_isCWMinimum_of_eq {f h : EuclideanSpace ℝ ι → ℝ}
    (h_i : ι → ℝ → ℝ) {Lh L : ℝ} {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : IsCWMinimum f s x) (hh_eq : ∀ z : EuclideanSpace ℝ ι, h z = ∑ i : ι, h_i i (z i))
    (hh_c1 : ∀ i : ι, ContDiff ℝ 1 (h_i i)) (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h_i i))
    (hf_c1 : ContDiff ℝ 1 f) (hrel : IsRelativelySmooth Lh h f) (hL : Lh ≤ L) :
    IsBregmanStationary f h L s x := by
  have heq : h = fun z ↦ ∑ i : ι, h_i i (z i) := funext hh_eq
  subst heq
  exact isBregmanStationary_of_isCWMinimum hx hh_c1 hh_conv hf_c1 hrel hL

/-- **Quadratic penalty interpretation of CW-minimality**: for
`h_M(z) = f(z) + M * ∑ k ∉ {i, j}, z_k²`,
`f(x) + ⟪∇f(x), y - x⟫_ℝ + D_{h_M}(y, x) = f(y) + M * ∑ k ∉ {i, j}, (y_k - x_k)²`. -/
theorem cw_min_bregman_identity (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) (i j : ι)
    (x y : EuclideanSpace ℝ ι) (hf : DifferentiableAt ℝ f x) :
    let hM : EuclideanSpace ℝ ι → ℝ :=
      fun z ↦ f z + M * ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (z k) ^ 2
    f x + ⟪gradient f x, y - x⟫_ℝ + bregmanDivergence hM y x =
      f y + M * ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (y k - x k) ^ 2 := by
  intro hM
  set s : Finset ι := Finset.univ \ ({i, j} : Finset ι)
  let q : EuclideanSpace ℝ ι → ℝ := fun z ↦ ∑ k ∈ s, (z k) ^ 2
  have hq_fderiv : HasFDerivAt q
      (∑ k ∈ s, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x k)).comp (coordCLM k))
      x := by
    have hterm : ∀ k ∈ s, HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (z k) ^ 2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x k)).comp (coordCLM k)) x :=
      fun k _ ↦ by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x k) (x k) := by
          simpa using hasDerivAt_pow 2 (x k)
        exact hpow.hasFDerivAt.comp x (coordCLM k).hasFDerivAt
    simpa only [Finset.sum_fn] using HasFDerivAt.sum hterm
  have hq_breg : bregmanDivergence q y x = ∑ k ∈ s, (y k - x k) ^ 2 := by
    rw [hq_fderiv.bregmanDivergence_eq y]
    simp only [q, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, coordCLM_apply,
      PiLp.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hM_eq : hM = fun z ↦ f z + M * q z := rfl
  rw [hM_eq, bregmanDivergence_add hf (hq_fderiv.differentiableAt.const_mul M) y,
    bregmanDivergence_const_mul M q y x, hq_breg, bregmanDivergence_def,
    fderiv_apply_eq_inner_gradient]
  ring

/-- When `0 ≤ M`, any function `f` is `1`-relatively smooth with respect to the CW-minimality
quadratic penalty `h_M(z) = f(z) + M * ∑ k ∉ {i, j}, z_k²`. -/
theorem isRelativelySmooth_one_cw_penalty (f : EuclideanSpace ℝ ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (i j : ι) :
    IsRelativelySmooth 1
      (fun z ↦ f z + M * ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (z k) ^ 2) f := by
  refine ⟨zero_lt_one, ?_⟩
  have heq : (fun z : EuclideanSpace ℝ ι ↦
      1 * (f z + M * ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (z k) ^ 2) - f z) =
      fun z ↦ M * ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (z k) ^ 2 := by
    ext z
    ring
  rw [heq]
  have hsq_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have hsum_conv : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ ι ↦ ∑ k ∈ Finset.univ \ ({i, j} : Finset ι), (z k) ^ 2) := by
    refine convexOn_univ_sum (Finset.univ \ ({i, j} : Finset ι))
      (fun k (z : EuclideanSpace ℝ ι) ↦ (z k) ^ 2) fun k _ ↦ ?_
    have hc := hsq_conv.comp_linearMap (coordCLM k).toLinearMap
    rw [Set.preimage_univ] at hc
    exact hc
  simpa using hsum_conv.smul hM

end Section4_3

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The half-squared Euclidean norm `h(z) = ((1 / 2) * ‖z‖² : EReal)` on `Set.univ` is a valid
kernel generating distance. -/
theorem isKernelGeneratingDistance_half_norm_sq {ι : Type*} [Fintype ι] :
    IsKernelGeneratingDistance (Set.univ : Set (EuclideanSpace ℝ ι))
      (fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have hnorm : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) :=
      (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
    simpa [φ, Pi.smul_apply, smul_eq_mul] using hnorm.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have hnorm : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) :=
      contDiff_norm_sq ℝ
    simpa [φ] using contDiff_const.mul hnorm
  have hproper : TauCeti.IsProper (fun z : EuclideanSpace ℝ ι ↦ (φ z : EReal)) :=
    TauCeti.isProper_coe φ
  have hlsc : LowerSemicontinuous (fun z : EuclideanSpace ℝ ι ↦ (φ z : EReal)) :=
    (continuous_coe_real_ereal.comp hφ_c1.continuous).lowerSemicontinuous
  have hepi : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    convert convexOn_iff_convex_epigraph.mp hφ_conv using 1
    ext p
    simp
  have hdom : {x : EuclideanSpace ℝ ι | (φ x : EReal) ≠ ⊤} ⊆
      closure (Set.univ : Set (EuclideanSpace ℝ ι)) := by
    rw [closure_univ]
    exact subset_univ _
  have hsubdiff : {x : EuclideanSpace ℝ ι |
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (φ z : EReal)) x).Nonempty} = Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨gradient φ x, TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun z ↦ EReal.coe_ne_bot (φ z)) (EReal.coe_ne_top (φ x))
      (hφ_c1.differentiable one_ne_zero x)⟩
  have hc1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ ((φ x : EReal)).toReal) Set.univ := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ((φ x : EReal)).toReal) = φ := by
      ext x
      simp
    rw [heq]
    exact hφ_c1.contDiffOn
  exact ⟨univ_nonempty, convex_univ, isOpen_univ, hproper, hlsc, hepi, hdom, hsubdiff, hc1⟩

end Witnesses

end Papers.arxiv_2409_12343
