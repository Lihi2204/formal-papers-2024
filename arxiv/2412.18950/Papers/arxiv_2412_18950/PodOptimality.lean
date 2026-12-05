module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_18950.PodGalerkin

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Necessary Optimality Conditions and Commutativity for the POD-Galerkin Method

Formalization of Section 3.1 of Breiten, Burela, and Schulze
(`arXiv:2412.18950v1`): first-reduce-then-optimize (FRTO) and first-optimize-then-reduce (FOTR)
first-order optimality systems for the POD-Galerkin method, exact quadratic expansion, global
convex optimality and control uniqueness, subspace-invariance commutativity, and a concrete
non-commutativity witness when state and adjoint bases span distinct subspaces.

## Main declarations

- FRTO optimality: `podCost`, `IsPodFrtoAdjointSol`, `podFrtoGrad`, `IsPodFrtoOptimality`,
  `podCost_add_eq`, `podCost_adjoint_ibp`, `podCost_add_eq_frtoGrad`,
  `podCost_hasDerivAt_perturbation`, `isPodFrtoOptimality_first_order_iff`,
  `isPodFrtoOptimality_global_min`, `isPodFrtoOptimality_unique_control`.
- FOTR & commutativity: `IsPodFotrAdjointSol`, `podFotrGrad`, `IsPodFotrOptimality`,
  `isPodFotrAdjointSol_iff_galerkin_residual`,
  `isPodFotrOptimality_iff_isPodFrtoOptimality_of_eq`,
  `isPodFotrOptimality_iff_isPodFrtoOptimality_orthogonal`,
  `isPodFotrOptimality_iff_exists_isPodFrtoOptimality_of_projector_eq`,
  `podFrtoOptimality_exists_nontrivial`, `pod_noncommutativity_fin_two`.

## Source correspondence

From `template.tex` (`arXiv:2412.18950v1`, Section 3.1):
- Eqs. `(12a)`–`(12e)` (`\label{eq_def:OC_FRTO_PODG_1}`–`5`), `(13)`: `podCost`,
  `IsPodFrtoAdjointSol`, `podFrtoGrad`,
  `IsPodFrtoOptimality`, `podCost_add_eq`, `isPodFrtoOptimality_first_order_iff`,
  `isPodFrtoOptimality_global_min`, `isPodFrtoOptimality_unique_control`.
- Eqs. `(14a)`–`(14e)` (`\label{eq_def:OC_FOTR_PODG_1}`–`5`), lines 405–407:
  `IsPodFotrAdjointSol`, `podFotrGrad`, `IsPodFotrOptimality`,
  `isPodFotrAdjointSol_iff_galerkin_residual`,
  `isPodFotrOptimality_iff_isPodFrtoOptimality_of_eq`,
  `isPodFotrOptimality_iff_isPodFrtoOptimality_orthogonal`,
  `isPodFotrOptimality_iff_exists_isPodFrtoOptimality_of_projector_eq`,
  `pod_noncommutativity_fin_two`.
-/

public section

namespace Papers.arxiv_2412_18950

open MeasureTheory Set
open scoped Matrix InnerProductSpace

private lemma real_dotProduct_self_nonneg {k : Type*} [Fintype k] (v : k → ℝ) :
    0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_mulVec_eq {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) (x : k → ℝ) (y : l → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma hasDerivAt_mulVec {k l : Type*} [Finite k] [Fintype l]
    (M : Matrix k l ℝ) {f : ℝ → l → ℝ} {v : l → ℝ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ v) t := by
  have := Fintype.ofFinite k
  exact M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma continuousOn_sum_univ {k : Type*} [Fintype k] {F : k → ℝ → ℝ} {s : Set ℝ}
    (hF : ∀ j, ContinuousOn (F j) s) : ContinuousOn (fun t ↦ ∑ j : k, F j t) s := by
  classical
  induction (Finset.univ : Finset k) using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert j S hj ih =>
    refine ((hF j).add ih).congr fun t _ ↦ ?_
    simp [Finset.sum_insert hj]

private lemma continuousOn_mulVec {k l : Type*} [Fintype l]
    (M : Matrix k l ℝ) {f : ℝ → l → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ M *ᵥ f t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_sum_univ fun j ↦
    (continuousOn_const (c := M i j)).mul ((continuous_apply j).comp_continuousOn hf)

/-! ### 3. POD-G Cost Functional, FRTO Optimality, and Variational Derivation -/

section FrtoOptimality

variable {m p n_c : Type*} [Fintype m] [Fintype p]

/-- POD-G quadratic tracking cost functional. -/
noncomputable def podCost [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
    (dotProduct (C *ᵥ (U_p *ᵥ a_p t - q_d t)) (C *ᵥ (U_p *ᵥ a_p t - q_d t)) +
      μ * dotProduct (u t) (u t))

theorem podCost_def [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ) (q_d : ℝ → m → ℝ)
    (μ t_f : ℝ) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    podCost C U_p q_d μ t_f a_p u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (U_p *ᵥ a_p t - q_d t)) (C *ᵥ (U_p *ᵥ a_p t - q_d t)) +
          μ * dotProduct (u t) (u t)) := by rfl

theorem podCost_apply [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    podCost C U_p q_d μ t_f a_p u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (U_p *ᵥ a_p t - q_d t)) (C *ᵥ (U_p *ᵥ a_p t - q_d t)) +
          μ * dotProduct (u t) (u t)) := by rfl

/-- On a nonnegative horizon `0 ≤ t_f` with `0 ≤ μ`, `podCost` is nonnegative. -/
theorem podCost_nonneg [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ) (q_d : ℝ → m → ℝ)
    {μ t_f : ℝ} (hμ : 0 ≤ μ) (htf : 0 ≤ t_f) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    0 ≤ podCost C U_p q_d μ t_f a_p u := by
  rw [podCost_apply]
  exact mul_nonneg (by norm_num) <| intervalIntegral.integral_nonneg htf fun t _ ↦
    add_nonneg (real_dotProduct_self_nonneg _) (mul_nonneg hμ (real_dotProduct_self_nonneg _))

/-- On the zero-length horizon `t_f = 0`, `podCost` vanishes identically. -/
theorem podCost_zero_horizon [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    podCost C U_p q_d μ 0 a_p u = 0 := by simp [podCost_apply]

/-- FRTO backward adjoint equation predicate on `[0, t_f]`. -/
def IsPodFrtoAdjointSol (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (a_p a_pa : ℝ → p → ℝ) : Prop :=
  a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
    ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
      (-((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t + (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t

theorem isPodFrtoAdjointSol_def (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ)
    (t_f : ℝ) (a_p a_pa : ℝ → p → ℝ) :
    IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa ↔
      a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
          (-((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t + (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t := by
  exact Iff.rfl

theorem isPodFrtoAdjointSol_iff {U_p : Matrix m p ℝ} {A C : Matrix m m ℝ}
    {q_d : ℝ → m → ℝ} {t_f : ℝ} {a_p a_pa : ℝ → p → ℝ} :
    IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa ↔
      a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
          (-((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t + (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t := by
  exact Iff.rfl

/-- FRTO reduced control optimality gradient `μ u(t) + (Bᵀ U_p) a_pa(t)`. -/
def podFrtoGrad (B : Matrix m n_c ℝ) (U_p : Matrix m p ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → p → ℝ) (t : ℝ) : n_c → ℝ :=
  μ • u t + (Bᵀ * U_p) *ᵥ a_pa t

theorem podFrtoGrad_def (B : Matrix m n_c ℝ) (U_p : Matrix m p ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → p → ℝ) (t : ℝ) :
    podFrtoGrad B U_p μ u a_pa t = μ • u t + (Bᵀ * U_p) *ᵥ a_pa t := by rfl

theorem podFrtoGrad_apply (B : Matrix m n_c ℝ) (U_p : Matrix m p ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → p → ℝ) (t : ℝ) :
    podFrtoGrad B U_p μ u a_pa t = μ • u t + (Bᵀ * U_p) *ᵥ a_pa t := by rfl

/-- Complete FRTO POD-G optimality system on `[0, t_f]`. -/
def IsPodFrtoOptimality [Fintype n_c] (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p a_pa : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa ∧
    ∀ t ∈ Set.Icc 0 t_f, podFrtoGrad B U_p μ u a_pa t = 0

theorem isPodFrtoOptimality_def [Fintype n_c] (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p a_pa : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa ∧
        ∀ t ∈ Set.Icc 0 t_f, podFrtoGrad B U_p μ u a_pa t = 0 := by exact Iff.rfl

theorem isPodFrtoOptimality_iff [Fintype n_c] {U_p : Matrix m p ℝ}
    {A C : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    {a_p a_pa : ℝ → p → ℝ} {u : ℝ → n_c → ℝ} :
    IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa ∧
        ∀ t ∈ Set.Icc 0 t_f, podFrtoGrad B U_p μ u a_pa t = 0 := by exact Iff.rfl

private lemma continuousOn_dotProduct {k : Type*} [Fintype k] {f g : ℝ → k → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ dotProduct (f t) (g t)) s :=
  continuousOn_sum_univ fun i ↦
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

private lemma intervalIntegrable_dotProduct {k : Type*} [Fintype k] {t_f : ℝ} (htf : 0 ≤ t_f)
    {f g : ℝ → k → ℝ} (hf : ContinuousOn f (Set.Icc 0 t_f)) (hg : ContinuousOn g (Set.Icc 0 t_f)) :
    IntervalIntegrable (fun t ↦ dotProduct (f t) (g t)) volume 0 t_f :=
  (continuousOn_dotProduct hf hg).intervalIntegrable_of_Icc htf

private lemma eqOn_zero_of_integral_dotProduct_eq_zero {k : Type*} [Fintype k]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → k → ℝ} (hg : ContinuousOn g (Set.Icc 0 t_f))
    (hint : ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (g t) = 0) :
    ∀ t ∈ Set.Icc 0 t_f, g t = 0 := fun t ht ↦ by
  by_contra hne
  have hpos : 0 < ∫ s in (0 : ℝ)..t_f, dotProduct (g s) (g s) :=
    intervalIntegral.integral_pos htf (continuousOn_dotProduct hg hg)
      (fun _ _ ↦ real_dotProduct_self_nonneg _)
      ⟨t, ht, lt_of_le_of_ne (real_dotProduct_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hne))⟩
  exact hpos.ne' hint

private lemma continuous_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • L)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const L t).continuousAt

private lemma exp_smul_mul_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (t : ℝ) :
    NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L) = 1 := by
  have hcomm : Commute (t • L) ((-t) • L) := by
    rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_comm t (-t)]
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma pod_linear_ode_unique (M : Matrix p p ℝ) {t_f : ℝ}
    {y : ℝ → p → ℝ} (hy0 : y 0 = 0) (hyc : ContinuousOn y (Set.Icc 0 t_f))
    (hyd : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt y (M *ᵥ y t) t) :
    ∀ t ∈ Set.Icc 0 t_f, y t = 0 := by
  let L : (p → ℝ) →L[ℝ] (p → ℝ) := M.mulVecLin.toContinuousLinearMap
  let ψ : ℝ → p → ℝ := fun s ↦ NormedSpace.exp (s • (-L)) (y s)
  have hψ_deriv : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt ψ 0 t := fun t ht ↦ by
    have hd := (hasDerivAt_exp_smul_const (-L) t).clm_apply (hyd t ht)
    have hzero : (NormedSpace.exp (t • (-L)) * (-L)) (y t) +
        NormedSpace.exp (t • (-L)) (M *ᵥ y t) = 0 := by
      change NormedSpace.exp (t • (-L)) (-L (y t)) + NormedSpace.exp (t • (-L)) (L (y t)) = 0
      rw [map_neg, neg_add_cancel]
    rwa [hzero] at hd
  have hψ_const := constant_of_has_deriv_right_zero
    ((continuous_exp_smul (-L)).continuousOn.clm_apply hyc)
    fun t ht ↦ (hψ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hy0]
  intro t ht
  have hinv : (NormedSpace.exp (t • L)) ((NormedSpace.exp (t • (-L))) (y t)) = 0 := by
    rw [(hψ_const t ht).trans hψ0, map_zero]
  rw [smul_neg, ← neg_smul, ← mul_apply_eq_comp, exp_smul_mul_neg, one_apply_eq_self] at hinv
  exact hinv

private lemma pod_linear_ode_exists [Fintype n_c] (M : Matrix p p ℝ) (N : Matrix p n_c ℝ)
    {t_f : ℝ} (htf : 0 ≤ t_f) {δu : ℝ → n_c → ℝ} (hdu : ContinuousOn δu (Set.Icc 0 t_f)) :
    ∃ δa_p : ℝ → p → ℝ, δa_p 0 = 0 ∧ ContinuousOn δa_p (Set.Icc 0 t_f) ∧
      ∀ t ∈ Set.Icc 0 t_f, HasDerivAt δa_p (M *ᵥ δa_p t + N *ᵥ δu t) t := by
  let L : (p → ℝ) →L[ℝ] (p → ℝ) := M.mulVecLin.toContinuousLinearMap
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t_f t)
  have hf_cont : Continuous (fun t ↦ N *ᵥ δu (clamp t)) :=
    N.mulVecLin.toContinuousLinearMap.continuous.comp
      (hdu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left _ _, max_le htf (min_le_left _ _)⟩)
  let g : ℝ → p → ℝ := fun s ↦ NormedSpace.exp ((-s) • L) (N *ᵥ δu (clamp s))
  have hg_cont : Continuous g := ((continuous_exp_smul L).comp continuous_neg).clm_apply hf_cont
  let h : ℝ → p → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds t)) hg_cont.continuousAt
  refine ⟨fun t ↦ NormedSpace.exp (t • L) (h t), by simp [h], ?_, fun t ht ↦ ?_⟩
  · exact (continuous_exp_smul L).clm_apply
      (continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt) |>.continuousOn
  · have hd := (hasDerivAt_exp_smul_const' L t).clm_apply (hh_deriv t)
    have hcomp : NormedSpace.exp (t • L) (g t) = N *ᵥ δu (clamp t) := by
      change (NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L)) (N *ᵥ δu (clamp t)) = _
      rw [exp_smul_mul_neg]; rfl
    have hrhs : (L * NormedSpace.exp (t • L)) (h t) + NormedSpace.exp (t • L) (g t) =
        M *ᵥ NormedSpace.exp (t • L) (h t) + N *ᵥ δu t := by
      rw [hcomp]; simp [clamp, min_eq_right ht.2, max_eq_right ht.1]; rfl
    rwa [hrhs] at hd

/-- **Exact quadratic perturbation identity for `podCost`**: on `[0, t_f]` (`0 ≤ t_f`), perturbing
`(a_p, u)` by `(δa_p, δu)` expands `podCost` into base cost, first variation, and quadratic
remainder. -/
theorem podCost_add_eq [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ) {q_d : ℝ → m → ℝ}
    {μ t_f : ℝ} (htf : 0 ≤ t_f) (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p δa_p : ℝ → p → ℝ} {u δu : ℝ → n_c → ℝ}
    (ha : ContinuousOn a_p (Set.Icc 0 t_f)) (hda : ContinuousOn δa_p (Set.Icc 0 t_f))
    (hu : ContinuousOn u (Set.Icc 0 t_f)) (hdu : ContinuousOn δu (Set.Icc 0 t_f)) :
    podCost C U_p q_d μ t_f (a_p + δa_p) (u + δu) =
      podCost C U_p q_d μ t_f a_p u +
        (∫ t in (0 : ℝ)..t_f,
          (dotProduct (C *ᵥ (U_p *ᵥ a_p t - q_d t)) (C *ᵥ (U_p *ᵥ δa_p t)) +
            μ * dotProduct (u t) (δu t))) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          (dotProduct (C *ᵥ (U_p *ᵥ δa_p t)) (C *ᵥ (U_p *ᵥ δa_p t)) +
            μ * dotProduct (δu t) (δu t)) := by
  let r : ℝ → m → ℝ := fun t ↦ C *ᵥ (U_p *ᵥ a_p t - q_d t)
  let d : ℝ → m → ℝ := fun t ↦ C *ᵥ (U_p *ᵥ δa_p t)
  have hr : ContinuousOn r (Set.Icc 0 t_f) :=
    continuousOn_mulVec C ((continuousOn_mulVec U_p ha).sub hqd)
  have hd : ContinuousOn d (Set.Icc 0 t_f) := continuousOn_mulVec C (continuousOn_mulVec U_p hda)
  have hf0 : IntervalIntegrable
      (fun t ↦ dotProduct (r t) (r t) + μ * dotProduct (u t) (u t)) volume 0 t_f :=
    (intervalIntegrable_dotProduct htf hr hr).add
      ((intervalIntegrable_dotProduct htf hu hu).const_mul μ)
  have hf1 : IntervalIntegrable
      (fun t ↦ 2 * (dotProduct (r t) (d t) + μ * dotProduct (u t) (δu t))) volume 0 t_f :=
    ((intervalIntegrable_dotProduct htf hr hd).add
      ((intervalIntegrable_dotProduct htf hu hdu).const_mul μ)).const_mul 2
  have hf2 : IntervalIntegrable
      (fun t ↦ dotProduct (d t) (d t) + μ * dotProduct (δu t) (δu t)) volume 0 t_f :=
    (intervalIntegrable_dotProduct htf hd hd).add
      ((intervalIntegrable_dotProduct htf hdu hdu).const_mul μ)
  have hpoint : ∀ t : ℝ,
      dotProduct (C *ᵥ (U_p *ᵥ (a_p t + δa_p t) - q_d t))
          (C *ᵥ (U_p *ᵥ (a_p t + δa_p t) - q_d t)) + μ * dotProduct (u t + δu t) (u t + δu t) =
      (dotProduct (r t) (r t) + μ * dotProduct (u t) (u t)) +
        2 * (dotProduct (r t) (d t) + μ * dotProduct (u t) (δu t)) +
        (dotProduct (d t) (d t) + μ * dotProduct (δu t) (δu t)) := fun t ↦ by
    have hvec : C *ᵥ (U_p *ᵥ (a_p t + δa_p t) - q_d t) = r t + d t := by
      dsimp [r, d]; rw [Matrix.mulVec_add, add_sub_right_comm, Matrix.mulVec_add]
    rw [hvec, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (d t) (r t),
      dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (δu t) (u t)]; ring
  rw [podCost_apply, podCost_apply]
  have hint : ∫ t in (0 : ℝ)..t_f,
      (dotProduct (C *ᵥ (U_p *ᵥ (a_p + δa_p) t - q_d t))
          (C *ᵥ (U_p *ᵥ (a_p + δa_p) t - q_d t)) + μ * dotProduct ((u + δu) t) ((u + δu) t)) =
      (∫ t in (0 : ℝ)..t_f, (dotProduct (r t) (r t) + μ * dotProduct (u t) (u t))) +
        2 * (∫ t in (0 : ℝ)..t_f, (dotProduct (r t) (d t) + μ * dotProduct (u t) (δu t))) +
        ∫ t in (0 : ℝ)..t_f, (dotProduct (d t) (d t) + μ * dotProduct (δu t) (δu t)) := by
    simp_rw [Pi.add_apply, hpoint]
    rw [intervalIntegral.integral_add (hf0.add hf1) hf2, intervalIntegral.integral_add hf0 hf1,
      intervalIntegral.integral_const_mul]
  rw [hint]; dsimp [r, d]; ring

/-- **FRTO adjoint integration-by-parts identity**: when `a_pa` satisfies `IsPodFrtoAdjointSol` and
`δa_p` satisfies `\dot{δa}_p = U_pᵀ A U_p δa_p + U_pᵀ B δu`, `δa_p 0 = 0`, the state-residual
pairing equals the adjoint-control pairing. -/
theorem podCost_adjoint_ibp [Fintype n_c] (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) {q_d : ℝ → m → ℝ} {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_p a_pa δa_p : ℝ → p → ℝ} {δu : ℝ → n_c → ℝ}
    (hadj : IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa)
    (hδ0 : δa_p 0 = 0) (hδc : ContinuousOn δa_p (Set.Icc 0 t_f))
    (hduc : ContinuousOn δu (Set.Icc 0 t_f))
    (hδd : ∀ t ∈ Set.Icc 0 t_f,
      HasDerivAt δa_p ((podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t) t)
    (hqd : ContinuousOn q_d (Set.Icc 0 t_f)) (hac : ContinuousOn a_p (Set.Icc 0 t_f)) :
    ∫ t in (0 : ℝ)..t_f, dotProduct (C *ᵥ (U_p *ᵥ a_p t - q_d t)) (C *ᵥ (U_p *ᵥ δa_p t)) =
      ∫ t in (0 : ℝ)..t_f, dotProduct ((Bᵀ * U_p) *ᵥ a_pa t) (δu t) := by
  let toE := (WithLp.linearEquiv 2 ℝ (p → ℝ)).symm.toContinuousLinearEquiv
  let r : ℝ → m → ℝ := fun t ↦ C *ᵥ (U_p *ᵥ a_p t - q_d t)
  have hr : ContinuousOn r (Set.Icc 0 t_f) :=
    continuousOn_mulVec C ((continuousOn_mulVec U_p hac).sub hqd)
  have hv_cont : ContinuousOn
      (fun t ↦ (podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t) (Set.Icc 0 t_f) :=
    (continuousOn_mulVec (podReducedA U_p A) hδc).add
      (continuousOn_mulVec (podReducedB U_p B) hduc)
  have hw_cont : ContinuousOn
      (fun t ↦ -((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t + (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)))
      (Set.Icc 0 t_f) :=
    ((continuousOn_mulVec (U_pᵀ * Aᵀ * U_p) hadj.2.1).add
      (continuousOn_mulVec (U_pᵀ * Cᵀ * C) ((continuousOn_mulVec U_p hac).sub hqd))).neg
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset htf
    (toE.continuous.comp_continuousOn hδc) (toE.continuous.comp_continuousOn hadj.2.1)
    ((toE.continuous.comp_continuousOn hv_cont).intervalIntegrable_of_Icc htf)
    ((toE.continuous.comp_continuousOn hw_cont).intervalIntegrable_of_Icc htf)
    (F := ∅) (fun t ht ↦ toE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (hδd t (Ioo_subset_Icc_self ht.1)))
    (fun t ht ↦ toE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (hadj.2.2 t (Ioo_subset_Icc_self ht.1)))
  have hbd_tf : toE (a_pa t_f) = 0 := by simp [hadj.1]
  have hbd_0 : toE (δa_p 0) = 0 := by simp [hδ0]
  simp only [Function.comp_apply, hbd_tf, hbd_0, inner_zero_left, inner_zero_right,
    sub_zero] at hibp
  have hpoint : ∀ t : ℝ,
      inner ℝ (toE (a_pa t)) (toE ((podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t)) +
        inner ℝ (toE (-((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t +
          (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)))) (toE (δa_p t)) =
        dotProduct ((Bᵀ * U_p) *ᵥ a_pa t) (δu t) -
          dotProduct (r t) (C *ᵥ (U_p *ᵥ δa_p t)) := fun t ↦ by
    have hin : ∀ x y : p → ℝ, inner ℝ (toE x) (toE y) = dotProduct x y := fun x y ↦ by
      simp [toE, PiLp.inner_apply, dotProduct, mul_comm]
    have hA : dotProduct (a_pa t) ((podReducedA U_p A) *ᵥ δa_p t) =
        dotProduct ((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t) (δa_p t) := by
      rw [dotProduct_mulVec_eq, podReducedA_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hB : dotProduct (a_pa t) ((podReducedB U_p B) *ᵥ δu t) =
        dotProduct ((Bᵀ * U_p) *ᵥ a_pa t) (δu t) := by
      rw [dotProduct_mulVec_eq, podReducedB_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hC : dotProduct ((U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)) (δa_p t) =
        dotProduct (r t) (C *ᵥ (U_p *ᵥ δa_p t)) := by
      rw [dotProduct_comm, Matrix.mul_assoc U_pᵀ Cᵀ C, ← Matrix.mulVec_mulVec _ U_pᵀ (Cᵀ * C),
        dotProduct_mulVec_eq, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec _ Cᵀ C,
        dotProduct_mulVec_eq, Matrix.transpose_transpose, dotProduct_comm]
    rw [hin, hin, dotProduct_add, neg_dotProduct, add_dotProduct, hA, hB, hC]; ring
  simp_rw [hpoint] at hibp
  have hint_B := intervalIntegrable_dotProduct htf (continuousOn_mulVec (Bᵀ * U_p) hadj.2.1) hduc
  have hint_C := intervalIntegrable_dotProduct htf hr
    (continuousOn_mulVec C (continuousOn_mulVec U_p hδc))
  rw [intervalIntegral.integral_sub hint_B hint_C] at hibp; linarith

/-- **Combined FRTO quadratic perturbation identity** via `podFrtoGrad`. -/
theorem podCost_add_eq_frtoGrad [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) {q_d : ℝ → m → ℝ} {μ t_f : ℝ} (htf : 0 ≤ t_f)
    (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa δa_p : ℝ → p → ℝ} {u δu : ℝ → n_c → ℝ}
    (hac : ContinuousOn a_p (Set.Icc 0 t_f)) (huc : ContinuousOn u (Set.Icc 0 t_f))
    (hadj : IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa)
    (hδ0 : δa_p 0 = 0) (hδc : ContinuousOn δa_p (Set.Icc 0 t_f))
    (hduc : ContinuousOn δu (Set.Icc 0 t_f))
    (hδd : ∀ t ∈ Set.Icc 0 t_f,
      HasDerivAt δa_p ((podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t) t) :
    podCost C U_p q_d μ t_f (a_p + δa_p) (u + δu) =
      podCost C U_p q_d μ t_f a_p u +
        (∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t)) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          (dotProduct (C *ᵥ (U_p *ᵥ δa_p t)) (C *ᵥ (U_p *ᵥ δa_p t)) +
            μ * dotProduct (δu t) (δu t)) := by
  rw [podCost_add_eq C U_p htf hqd hac hδc huc hduc]
  let r : ℝ → m → ℝ := fun t ↦ C *ᵥ (U_p *ᵥ a_p t - q_d t)
  let d : ℝ → m → ℝ := fun t ↦ C *ᵥ (U_p *ᵥ δa_p t)
  have hr : ContinuousOn r (Set.Icc 0 t_f) := by
    simpa only [r, Pi.sub_apply] using continuousOn_mulVec C ((continuousOn_mulVec U_p hac).sub hqd)
  have hd : ContinuousOn d (Set.Icc 0 t_f) := continuousOn_mulVec C (continuousOn_mulVec U_p hδc)
  have hint_C := intervalIntegrable_dotProduct htf hr hd
  have hint_B := intervalIntegrable_dotProduct htf (continuousOn_mulVec (Bᵀ * U_p) hadj.2.1) hduc
  have hint_u := (intervalIntegrable_dotProduct htf huc hduc).const_mul μ
  change _ + (∫ t in (0 : ℝ)..t_f, (dotProduct (r t) (d t) + μ * dotProduct (u t) (δu t))) + _ = _
  rw [intervalIntegral.integral_add hint_C hint_u]
  dsimp only [r, d]
  rw [podCost_adjoint_ibp U_p A C B htf hadj hδ0 hδc hduc hδd hqd hac]
  have hpt : ∀ t : ℝ, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t) =
      dotProduct ((Bᵀ * U_p) *ᵥ a_pa t) (δu t) + μ * dotProduct (u t) (δu t) := fun t ↦ by
    rw [podFrtoGrad_apply, add_dotProduct, smul_dotProduct, smul_eq_mul, add_comm]
  simp_rw [hpt]; rw [intervalIntegral.integral_add hint_B hint_u]

/-- **Directional derivative of `podCost` along `(δa_p, δu)`** at `ε = 0`. -/
theorem podCost_hasDerivAt_perturbation [Fintype n_c] (C : Matrix m m ℝ) (U_p : Matrix m p ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) {q_d : ℝ → m → ℝ} {μ t_f : ℝ} (htf : 0 ≤ t_f)
    (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa δa_p : ℝ → p → ℝ} {u δu : ℝ → n_c → ℝ}
    (hac : ContinuousOn a_p (Set.Icc 0 t_f)) (huc : ContinuousOn u (Set.Icc 0 t_f))
    (hadj : IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa)
    (hδ0 : δa_p 0 = 0) (hδc : ContinuousOn δa_p (Set.Icc 0 t_f))
    (hduc : ContinuousOn δu (Set.Icc 0 t_f))
    (hδd : ∀ t ∈ Set.Icc 0 t_f,
      HasDerivAt δa_p ((podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t) t) :
    HasDerivAt (fun ε : ℝ ↦ podCost C U_p q_d μ t_f (a_p + ε • δa_p) (u + ε • δu))
      (∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t)) 0 := by
  let J0 := podCost C U_p q_d μ t_f a_p u
  let J1 := ∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t)
  let J2 := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
    (dotProduct (C *ᵥ (U_p *ᵥ δa_p t)) (C *ᵥ (U_p *ᵥ δa_p t)) + μ * dotProduct (δu t) (δu t))
  have hpoly : ∀ ε : ℝ, podCost C U_p q_d μ t_f (a_p + ε • δa_p) (u + ε • δu) =
      J0 + ε * J1 + ε ^ 2 * J2 := fun ε ↦ by
    have hεd : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt (ε • δa_p)
        ((podReducedA U_p A) *ᵥ (ε • δa_p) t + (podReducedB U_p B) *ᵥ (ε • δu) t) t :=
      fun t ht ↦ by
        simpa only [Pi.smul_apply, Matrix.mulVec_smul, smul_add] using (hδd t ht).const_smul ε
    rw [podCost_add_eq_frtoGrad C U_p A B htf hqd hac huc hadj (by simp [hδ0])
      (hδc.const_smul ε) (hduc.const_smul ε) hεd]
    have hlin : ∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) ((ε • δu) t) =
        ε * J1 := by
      simp_rw [Pi.smul_apply, dotProduct_smul, smul_eq_mul]
      exact intervalIntegral.integral_const_mul ε _
    have hquad : ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (U_p *ᵥ (ε • δa_p) t)) (C *ᵥ (U_p *ᵥ (ε • δa_p) t)) +
          μ * dotProduct ((ε • δu) t) ((ε • δu) t)) = ε ^ 2 * (2 * J2) := by
      have hpt : ∀ t : ℝ, dotProduct (C *ᵥ (U_p *ᵥ (ε • δa_p) t)) (C *ᵥ (U_p *ᵥ (ε • δa_p) t)) +
            μ * dotProduct ((ε • δu) t) ((ε • δu) t) =
          ε ^ 2 * (dotProduct (C *ᵥ (U_p *ᵥ δa_p t)) (C *ᵥ (U_p *ᵥ δa_p t)) +
            μ * dotProduct (δu t) (δu t)) := fun t ↦ by
        simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]; ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]; dsimp [J2]; ring
    rw [hlin, hquad]; ring
  simp_rw [hpoly]
  have hd := ((hasDerivAt_const (0 : ℝ) J0).add ((hasDerivAt_id (0 : ℝ)).mul_const J1)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const J2)
  convert hd using 1
  · ext ε; simp
  · simp [J1]

private lemma podCost_grad_integral_zero [Fintype n_c] {B : Matrix m n_c ℝ} {U_p : Matrix m p ℝ}
    {μ t_f : ℝ} (htf : 0 ≤ t_f) {u δu : ℝ → n_c → ℝ} {a_pa : ℝ → p → ℝ}
    (hgrad : ∀ t ∈ Set.Icc 0 t_f, podFrtoGrad B U_p μ u a_pa t = 0) :
    ∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t) = 0 := by
  have hcongr : ∫ t in (0 : ℝ)..t_f, dotProduct (podFrtoGrad B U_p μ u a_pa t) (δu t) =
      ∫ _ in (0 : ℝ)..t_f, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le htf] at ht; rw [hgrad t ht, zero_dotProduct]
  rw [hcongr, intervalIntegral.integral_zero]

/-- **First-order necessity equivalence for FRTO POD-G**: on `0 < t_f`, under `IsPodStateSol` and
`IsPodFrtoAdjointSol`, the directional derivative vanishes for all admissible variations iff
`podFrtoGrad B U_p μ u a_pa t = 0` on `[0, t_f]`. -/
theorem isPodFrtoOptimality_first_order_iff [Fintype n_c] (U_p : Matrix m p ℝ)
    (A C : Matrix m m ℝ) (B : Matrix m n_c ℝ) {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (htf : 0 < t_f) (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa : ℝ → p → ℝ} {u : ℝ → n_c → ℝ}
    (hstate : IsPodStateSol U_p A B q₀ t_f a_p u)
    (hadj : IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa) :
    (∀ (δa_p : ℝ → p → ℝ) (δu : ℝ → n_c → ℝ),
      δa_p 0 = 0 → ContinuousOn δa_p (Set.Icc 0 t_f) → ContinuousOn δu (Set.Icc 0 t_f) →
      (∀ t ∈ Set.Icc 0 t_f,
        HasDerivAt δa_p ((podReducedA U_p A) *ᵥ δa_p t + (podReducedB U_p B) *ᵥ δu t) t) →
      HasDerivAt (fun ε : ℝ ↦ podCost C U_p q_d μ t_f (a_p + ε • δa_p) (u + ε • δu)) 0 0) ↔
      ∀ t ∈ Set.Icc 0 t_f, podFrtoGrad B U_p μ u a_pa t = 0 := by
  constructor
  · intro hvar
    let g := fun t ↦ podFrtoGrad B U_p μ u a_pa t
    have hg_cont : ContinuousOn g (Set.Icc 0 t_f) :=
      (hstate.2.2.1.const_smul μ).add (continuousOn_mulVec (Bᵀ * U_p) hadj.2.1)
    obtain ⟨δa_p, hδ0, hδc, hδd⟩ := pod_linear_ode_exists (podReducedA U_p A)
      (podReducedB U_p B) htf.le hg_cont
    have hderiv := podCost_hasDerivAt_perturbation (μ := μ) C U_p A B htf.le hqd hstate.2.1
      hstate.2.2.1 hadj hδ0 hδc hg_cont hδd
    exact eqOn_zero_of_integral_dotProduct_eq_zero htf hg_cont
      (hderiv.unique (hvar δa_p g hδ0 hδc hg_cont hδd))
  · intro hgrad δa_p δu hδ0 hδc hduc hδd
    have hderiv := podCost_hasDerivAt_perturbation (μ := μ) C U_p A B htf.le hqd hstate.2.1
      hstate.2.2.1 hadj hδ0 hδc hduc hδd
    rwa [podCost_grad_integral_zero htf.le hgrad] at hderiv

private lemma podCost_sub_of_frtoOptimality [Fintype n_c] {U_p : Matrix m p ℝ}
    {A C : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {q_d : ℝ → m → ℝ}
    {μ t_f : ℝ} (htf : 0 ≤ t_f) (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa : ℝ → p → ℝ} {u : ℝ → n_c → ℝ}
    (hopt : IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u)
    {a_p' : ℝ → p → ℝ} {u' : ℝ → n_c → ℝ}
    (hsol' : IsPodStateSol U_p A B q₀ t_f a_p' u') :
    podCost C U_p q_d μ t_f a_p' u' = podCost C U_p q_d μ t_f a_p u +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) +
          μ * dotProduct ((u' - u) t) ((u' - u) t)) := by
  obtain ⟨hstate, hadj, hgrad⟩ := hopt
  have hδd : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt (a_p' - a_p)
      ((podReducedA U_p A) *ᵥ (a_p' - a_p) t + (podReducedB U_p B) *ᵥ (u' - u) t) t :=
    fun t ht ↦ by
      simpa only [Pi.sub_apply, Matrix.mulVec_sub, sub_add_sub_comm] using
        (hsol'.2.2.2 t ht).sub (hstate.2.2.2 t ht)
  have hid := podCost_add_eq_frtoGrad (μ := μ) C U_p A B htf hqd hstate.2.1 hstate.2.2.1 hadj
    (by simp [hsol'.1, hstate.1]) (hsol'.2.1.sub hstate.2.1) (hsol'.2.2.1.sub hstate.2.2.1) hδd
  rw [add_sub_cancel, add_sub_cancel, podCost_grad_integral_zero htf hgrad, add_zero] at hid
  exact hid

/-- **Global convex sufficiency for FRTO POD-G**: for `0 ≤ t_f` and `0 ≤ μ`, any solution
`(a_p, a_pa, u)` of `IsPodFrtoOptimality` globally minimizes `podCost` over `IsPodStateSol`. -/
theorem isPodFrtoOptimality_global_min [Fintype n_c] {U_p : Matrix m p ℝ} {A C : Matrix m m ℝ}
    {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (hμ : 0 ≤ μ) (htf : 0 ≤ t_f) (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa : ℝ → p → ℝ} {u : ℝ → n_c → ℝ}
    (hopt : IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u)
    {a_p' : ℝ → p → ℝ} {u' : ℝ → n_c → ℝ}
    (hsol' : IsPodStateSol U_p A B q₀ t_f a_p' u') :
    podCost C U_p q_d μ t_f a_p u ≤ podCost C U_p q_d μ t_f a_p' u' := by
  have hid := podCost_sub_of_frtoOptimality htf hqd hopt hsol'
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
      (dotProduct (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) +
        μ * dotProduct ((u' - u) t) ((u' - u) t)) :=
    mul_nonneg (by norm_num) <| intervalIntegral.integral_nonneg htf fun t _ ↦
      add_nonneg (real_dotProduct_self_nonneg _) (mul_nonneg hμ (real_dotProduct_self_nonneg _))
  linarith

/-- **Strict convex uniqueness of the optimal control and state for FRTO POD-G**: for `0 < μ`
and `0 < t_f`, any admissible pair `(a_p', u')` with cost at most `podCost ... a_p u` agrees
with `(a_p, u)` on `[0, t_f]`. -/
theorem isPodFrtoOptimality_unique_control [Fintype n_c] {U_p : Matrix m p ℝ} {A C : Matrix m m ℝ}
    {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (hμ : 0 < μ) (htf : 0 < t_f) (hqd : ContinuousOn q_d (Set.Icc 0 t_f))
    {a_p a_pa : ℝ → p → ℝ} {u : ℝ → n_c → ℝ}
    (hopt : IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u)
    {a_p' : ℝ → p → ℝ} {u' : ℝ → n_c → ℝ}
    (hsol' : IsPodStateSol U_p A B q₀ t_f a_p' u')
    (hcost : podCost C U_p q_d μ t_f a_p' u' ≤ podCost C U_p q_d μ t_f a_p u) :
    (∀ t ∈ Set.Icc 0 t_f, u' t = u t) ∧ (∀ t ∈ Set.Icc 0 t_f, a_p' t = a_p t) := by
  have hid := podCost_sub_of_frtoOptimality htf.le hqd hopt hsol'
  have hδc := hsol'.2.1.sub hopt.1.2.1
  have hduc := hsol'.2.2.1.sub hopt.1.2.2.1
  have hint_C := intervalIntegrable_dotProduct htf.le
    (continuousOn_mulVec C (continuousOn_mulVec U_p hδc))
    (continuousOn_mulVec C (continuousOn_mulVec U_p hδc))
  have hint_u := (intervalIntegrable_dotProduct htf.le hduc hduc).const_mul μ
  have hquad_nonpos : (∫ t in (0 : ℝ)..t_f,
      dotProduct (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) (C *ᵥ (U_p *ᵥ (a_p' - a_p) t))) +
      ∫ t in (0 : ℝ)..t_f, μ * dotProduct ((u' - u) t) ((u' - u) t) ≤ 0 := by
    rw [← intervalIntegral.integral_add hint_C hint_u]; linarith
  have hC_nn : 0 ≤ ∫ t in (0 : ℝ)..t_f,
      dotProduct (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) (C *ᵥ (U_p *ᵥ (a_p' - a_p) t)) :=
    intervalIntegral.integral_nonneg htf.le fun t _ ↦ real_dotProduct_self_nonneg _
  have hu_nn : 0 ≤ ∫ t in (0 : ℝ)..t_f, μ * dotProduct ((u' - u) t) ((u' - u) t) :=
    intervalIntegral.integral_nonneg htf.le fun t _ ↦
      mul_nonneg hμ.le (real_dotProduct_self_nonneg _)
  have hu_int_zero : ∫ t in (0 : ℝ)..t_f, dotProduct ((u' - u) t) ((u' - u) t) = 0 := by
    have hμu : ∫ t in (0 : ℝ)..t_f, μ * dotProduct ((u' - u) t) ((u' - u) t) = 0 := by linarith
    rw [intervalIntegral.integral_const_mul] at hμu
    exact (mul_eq_zero.mp hμu).resolve_left hμ.ne'
  have hu_eq : ∀ t ∈ Set.Icc 0 t_f, u' t = u t := fun t ht ↦
    sub_eq_zero.mp (eqOn_zero_of_integral_dotProduct_eq_zero htf hduc hu_int_zero t ht)
  refine ⟨hu_eq, fun t ht ↦ ?_⟩
  have hδd_hom : ∀ s ∈ Set.Icc 0 t_f, HasDerivAt (a_p' - a_p)
      ((podReducedA U_p A) *ᵥ (a_p' - a_p) s) s := fun s hs ↦ by
    have hsub : (podReducedA U_p A) *ᵥ (a_p' - a_p) s =
        ((podReducedA U_p A) *ᵥ a_p' s + (podReducedB U_p B) *ᵥ u' s) -
          ((podReducedA U_p A) *ᵥ a_p s + (podReducedB U_p B) *ᵥ u s) := by
      simp [Pi.sub_apply, Matrix.mulVec_sub, hu_eq s hs]
    rw [hsub]; exact (hsol'.2.2.2 s hs).sub (hopt.1.2.2.2 s hs)
  exact sub_eq_zero.mp (pod_linear_ode_unique (podReducedA U_p A)
    (by simp [hsol'.1, hopt.1.1]) hδc hδd_hom t ht)

end FrtoOptimality

/-! ### 4. FOTR Optimality, Commutativity, and Non-Commutativity Witness -/

section FotrAndCommutativity

/-- FOTR backward adjoint equation predicate on `[0, t_f]` using adjoint basis `U_pa`. -/
def IsPodFotrAdjointSol {m p pa : Type*} [Fintype m] [Fintype p] [Fintype pa]
    (U_p : Matrix m p ℝ) (U_pa : Matrix m pa ℝ) (A C : Matrix m m ℝ)
    (q_d : ℝ → m → ℝ) (t_f : ℝ) (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) : Prop :=
  a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
    ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
      (-((U_paᵀ * Aᵀ * U_pa) *ᵥ a_pa t + (U_paᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t

theorem isPodFotrAdjointSol_def {m p pa : Type*} [Fintype m] [Fintype p] [Fintype pa]
    (U_p : Matrix m p ℝ) (U_pa : Matrix m pa ℝ) (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ)
    (t_f : ℝ) (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) :
    IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ↔
      a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
          (-((U_paᵀ * Aᵀ * U_pa) *ᵥ a_pa t + (U_paᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t := by
  exact Iff.rfl

theorem isPodFotrAdjointSol_iff {m p pa : Type*} [Fintype m] [Fintype p]
    [Fintype pa] {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ} {A C : Matrix m m ℝ}
    {q_d : ℝ → m → ℝ} {t_f : ℝ} {a_p : ℝ → p → ℝ} {a_pa : ℝ → pa → ℝ} :
    IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ↔
      a_pa t_f = 0 ∧ ContinuousOn a_pa (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_pa
          (-((U_paᵀ * Aᵀ * U_pa) *ᵥ a_pa t + (U_paᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) t := by
  exact Iff.rfl

/-- FOTR reduced control optimality gradient `μ u(t) + (Bᵀ U_pa) a_pa(t)`. -/
def podFotrGrad {m pa n_c : Type*} [Fintype m] [Fintype pa]
    (B : Matrix m n_c ℝ) (U_pa : Matrix m pa ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → pa → ℝ) (t : ℝ) : n_c → ℝ :=
  μ • u t + (Bᵀ * U_pa) *ᵥ a_pa t

theorem podFotrGrad_def {m pa n_c : Type*} [Fintype m] [Fintype pa]
    (B : Matrix m n_c ℝ) (U_pa : Matrix m pa ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → pa → ℝ) (t : ℝ) :
    podFotrGrad B U_pa μ u a_pa t = μ • u t + (Bᵀ * U_pa) *ᵥ a_pa t := by rfl

theorem podFotrGrad_apply {m pa n_c : Type*} [Fintype m] [Fintype pa]
    (B : Matrix m n_c ℝ) (U_pa : Matrix m pa ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → pa → ℝ) (t : ℝ) :
    podFotrGrad B U_pa μ u a_pa t = μ • u t + (Bᵀ * U_pa) *ᵥ a_pa t := by rfl

/-- Complete FOTR POD-G optimality system on `[0, t_f]`. -/
def IsPodFotrOptimality {m p pa n_c : Type*} [Fintype m] [Fintype p] [Fintype pa] [Fintype n_c]
    (U_p : Matrix m p ℝ) (U_pa : Matrix m pa ℝ) (A C : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ∧
    ∀ t ∈ Set.Icc 0 t_f, podFotrGrad B U_pa μ u a_pa t = 0

theorem isPodFotrOptimality_def {m p pa n_c : Type*} [Fintype m] [Fintype p] [Fintype pa]
    [Fintype n_c] (U_p : Matrix m p ℝ) (U_pa : Matrix m pa ℝ) (A C : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) (u : ℝ → n_c → ℝ) :
    IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ∧
        ∀ t ∈ Set.Icc 0 t_f, podFotrGrad B U_pa μ u a_pa t = 0 := by exact Iff.rfl

theorem isPodFotrOptimality_iff {m p pa n_c : Type*} [Fintype m] [Fintype p]
    [Fintype pa] [Fintype n_c] {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ} {A C : Matrix m m ℝ}
    {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    {a_p : ℝ → p → ℝ} {a_pa : ℝ → pa → ℝ} {u : ℝ → n_c → ℝ} :
    IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodStateSol U_p A B q₀ t_f a_p u ∧ IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ∧
        ∀ t ∈ Set.Icc 0 t_f, podFotrGrad B U_pa μ u a_pa t = 0 := by exact Iff.rfl

/-- **FOTR adjoint Galerkin projection characterization**: when `IsOrthonormalPodBasis U_pa`,
`IsPodFotrAdjointSol` holds iff `fun t ↦ podLift U_pa (a_pa t)` satisfies
`U_paᵀ *ᵥ podLift U_pa (a_pa t_f) = 0` and FOM adjoint Galerkin residual orthogonality. -/
theorem isPodFotrAdjointSol_iff_galerkin_residual {m p pa : Type*} [Fintype m] [Fintype p]
    [Fintype pa] [DecidableEq pa] {U_pa : Matrix m pa ℝ} (hU : IsOrthonormalPodBasis U_pa)
    (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) :
    IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ↔
      ContinuousOn (fun t ↦ podLift U_pa (a_pa t)) (Set.Icc 0 t_f) ∧
        U_paᵀ *ᵥ podLift U_pa (a_pa t_f) = 0 ∧
        ∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ (fun s ↦ podLift U_pa (a_pa s)) t ∧
          U_paᵀ *ᵥ (-deriv (fun s ↦ podLift U_pa (a_pa s)) t -
            (Aᵀ *ᵥ podLift U_pa (a_pa t) + (Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) = 0 := by
  have hterm : a_pa t_f = 0 ↔ U_paᵀ *ᵥ podLift U_pa (a_pa t_f) = 0 := by
    rw [podLift_def, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU, Matrix.one_mulVec]
  have hres : ∀ t w,
      U_paᵀ *ᵥ (-w - (Aᵀ *ᵥ podLift U_pa (a_pa t) + (Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) = 0 ↔
        U_paᵀ *ᵥ w =
          -((U_paᵀ * Aᵀ * U_pa) *ᵥ a_pa t + (U_paᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)) :=
    fun t w ↦ by
      rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_neg, Matrix.mulVec_add, podLift_def,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc U_paᵀ Cᵀ C, neg_eq_iff_eq_neg]
  rw [isPodFotrAdjointSol_iff, hterm]
  have hode := isOrthonormalPodBasis_deriv_podLift_iff hU (t_f := t_f) (a := a_pa)
    (rhs := fun t ↦ -((U_paᵀ * Aᵀ * U_pa) *ᵥ a_pa t + (U_paᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)))
  simp_rw [← hres] at hode; tauto

/-- When `pa = p` and `U_pa = U_p`, FOTR and FRTO adjoint equations coincide identically. -/
theorem isPodFotrAdjointSol_iff_isPodFrtoAdjointSol_of_eq {m p : Type*} [Fintype m] [Fintype p]
    (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (a_p a_pa : ℝ → p → ℝ) :
    IsPodFotrAdjointSol U_p U_p A C q_d t_f a_p a_pa ↔
      IsPodFrtoAdjointSol U_p A C q_d t_f a_p a_pa := by exact Iff.rfl

/-- When `pa = p` and `U_pa = U_p`, the FOTR and FRTO control gradients coincide identically. -/
theorem podFotrGrad_eq_podFrtoGrad {m p n_c : Type*} [Fintype m] [Fintype p]
    (B : Matrix m n_c ℝ) (U_p : Matrix m p ℝ) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → p → ℝ) (t : ℝ) :
    podFotrGrad B U_p μ u a_pa t = podFrtoGrad B U_p μ u a_pa t := by rfl

/-- **Exact FRTO/FOTR commutativity for identical bases**: when `U_pa = U_p`, `IsPodFotrOptimality`
and `IsPodFrtoOptimality` are logically equivalent for all problem data and trajectories. -/
theorem isPodFotrOptimality_iff_isPodFrtoOptimality_of_eq {m p n_c : Type*} [Fintype m] [Fintype p]
    [Fintype n_c] (U_p : Matrix m p ℝ) (A C : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_p a_pa : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    IsPodFotrOptimality U_p U_p A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u := by exact Iff.rfl

/-- **Orthogonal change-of-basis equivalence for adjoints**: if `U_pa = U_p * Q` where `Q` is
orthogonal (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), then `a_pa` solves the FOTR adjoint equation iff
`fun t ↦ Q *ᵥ a_pa t` solves the FRTO adjoint equation for `U_p`. -/
theorem isPodFotrAdjointSol_iff_isPodFrtoAdjointSol_orthogonal {m p pa : Type*} [Fintype m]
    [Fintype p] [Fintype pa] [DecidableEq p] [DecidableEq pa]
    {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ} {Q : Matrix p pa ℝ}
    (hQ_eq : U_pa = U_p * Q) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (A C : Matrix m m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) :
    IsPodFotrAdjointSol U_p U_pa A C q_d t_f a_p a_pa ↔
      IsPodFrtoAdjointSol U_p A C q_d t_f a_p (fun t ↦ Q *ᵥ a_pa t) := by
  subst hQ_eq
  have hback : ∀ t, Qᵀ *ᵥ (Q *ᵥ a_pa t) = a_pa t := fun t ↦ by
    rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hQ_Ut : Q * (U_p * Q)ᵀ = U_pᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
  have hode_eq : ∀ t,
      Q *ᵥ (-(((U_p * Q)ᵀ * Aᵀ * (U_p * Q)) *ᵥ a_pa t +
        ((U_p * Q)ᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t))) =
        -((U_pᵀ * Aᵀ * U_p) *ᵥ (Q *ᵥ a_pa t) +
          (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)) := fun t ↦ by
    rw [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQ_Ut]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨hterm, hcont, hderiv⟩
    refine ⟨by simp [hterm], continuousOn_mulVec Q hcont, fun t ht ↦ ?_⟩
    have hd := hasDerivAt_mulVec Q (hderiv t ht); rwa [hode_eq t] at hd
  · rintro ⟨hterm, hcont, hderiv⟩
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · simpa only [hback t_f, Matrix.mulVec_zero] using congrArg (Qᵀ *ᵥ ·) hterm
    · simpa only [hback] using continuousOn_mulVec Qᵀ hcont
    · have hd := hasDerivAt_mulVec Qᵀ (hderiv t ht)
      rw [← hode_eq t, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] at hd
      simpa only [hback] using hd

/-- Under an orthogonal basis change `U_pa = U_p * Q`, the FOTR and FRTO control gradients match. -/
theorem podFotrGrad_orthogonal {m p pa n_c : Type*} [Fintype m] [Fintype p] [Fintype pa]
    (B : Matrix m n_c ℝ) {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ}
    {Q : Matrix p pa ℝ} (hQ_eq : U_pa = U_p * Q) (μ : ℝ)
    (u : ℝ → n_c → ℝ) (a_pa : ℝ → pa → ℝ) (t : ℝ) :
    podFotrGrad B U_pa μ u a_pa t = podFrtoGrad B U_p μ u (fun s ↦ Q *ᵥ a_pa s) t := by
  subst hQ_eq; simp [podFotrGrad_apply, podFrtoGrad_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- **General orthogonal-change-of-basis commutativity theorem**: if `U_pa = U_p * Q` for an
orthogonal matrix `Q` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), then `(a_p, a_pa, u)` solves
`IsPodFotrOptimality` for `(U_p, U_pa)` iff `(a_p, fun t ↦ Q *ᵥ a_pa t, u)` solves
`IsPodFrtoOptimality` for `U_p`. -/
theorem isPodFotrOptimality_iff_isPodFrtoOptimality_orthogonal {m p pa n_c : Type*} [Fintype m]
    [Fintype p] [Fintype pa] [Fintype n_c] [DecidableEq p] [DecidableEq pa]
    {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ} {Q : Matrix p pa ℝ}
    (hQ_eq : U_pa = U_p * Q) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (A C : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p : ℝ → p → ℝ) (a_pa : ℝ → pa → ℝ) (u : ℝ → n_c → ℝ) :
    IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p a_pa u ↔
      IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p (fun t ↦ Q *ᵥ a_pa t) u := by
  simp_rw [isPodFotrOptimality_iff, isPodFrtoOptimality_iff,
    isPodFotrAdjointSol_iff_isPodFrtoAdjointSol_orthogonal hQ_eq hQtQ hQQt,
    podFotrGrad_orthogonal B hQ_eq]

/-- **Subspace-invariance commutativity theorem**: whenever `U_p` and `U_pa` are orthonormal POD
bases with equal column-space projectors `podProjector U_pa = podProjector U_p`, `(a_p, u)` admits
an FOTR adjoint trajectory iff it admits an FRTO adjoint trajectory. -/
theorem isPodFotrOptimality_iff_exists_isPodFrtoOptimality_of_projector_eq {m p pa n_c : Type*}
    [Fintype m] [Fintype p] [Fintype pa] [Fintype n_c] [DecidableEq p] [DecidableEq pa]
    {U_p : Matrix m p ℝ} {U_pa : Matrix m pa ℝ}
    (hUp : IsOrthonormalPodBasis U_p) (hUpa : IsOrthonormalPodBasis U_pa)
    (hproj : podProjector U_pa = podProjector U_p)
    (A C : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    (∃ a_pa : ℝ → pa → ℝ, IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p a_pa u) ↔
      (∃ a_pa' : ℝ → p → ℝ, IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa' u) := by
  let Q : Matrix p pa ℝ := U_pᵀ * U_pa
  have hQ_eq : U_pa = U_p * Q := by
    rw [← Matrix.mul_one U_pa, ← isOrthonormalPodBasis_iff.mp hUpa, ← Matrix.mul_assoc,
      ← podProjector_def, hproj, podProjector_def, Matrix.mul_assoc]
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = U_paᵀ * (podProjector U_p * U_pa) := by
          simp only [Q, podProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
      _ = 1 := by
          rw [← hproj, podProjector_def, Matrix.mul_assoc U_pa U_paᵀ U_pa,
            isOrthonormalPodBasis_iff.mp hUpa, Matrix.mul_one, isOrthonormalPodBasis_iff.mp hUpa]
  have hQQt : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = U_pᵀ * (podProjector U_pa * U_p) := by
          simp only [Q, podProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
      _ = 1 := by
          rw [hproj, podProjector_def, Matrix.mul_assoc U_p U_pᵀ U_p,
            isOrthonormalPodBasis_iff.mp hUp, Matrix.mul_one, isOrthonormalPodBasis_iff.mp hUp]
  constructor
  · rintro ⟨a_pa, hfotr⟩
    exact ⟨fun t ↦ Q *ᵥ a_pa t, (isPodFotrOptimality_iff_isPodFrtoOptimality_orthogonal
      hQ_eq hQtQ hQQt A C B q₀ q_d μ t_f a_p a_pa u).mp hfotr⟩
  · rintro ⟨a_pa', hfrto⟩
    refine ⟨fun t ↦ Qᵀ *ᵥ a_pa' t, ?_⟩
    have hback : (fun t ↦ Q *ᵥ (Qᵀ *ᵥ a_pa' t)) = a_pa' := by
      ext t i; simp [Matrix.mulVec_mulVec, hQQt]
    rw [isPodFotrOptimality_iff_isPodFrtoOptimality_orthogonal hQ_eq hQtQ hQQt]
    simpa only [hback] using hfrto

private lemma fin1_hasDerivAt_quad (c₀ c₁ t : ℝ) :
    HasDerivAt (fun (s : ℝ) (_ : Fin 1) ↦ c₀ + c₁ * s - s ^ 2 / 2) (fun _ ↦ c₁ - t) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  convert ((hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)).sub
    (((hasDerivAt_id t).pow 2).div_const 2) using 1
  · ext s; dsimp
  · dsimp; ring

private lemma fin1_hasDerivAt_sub_one (t : ℝ) :
    HasDerivAt (fun (s : ℝ) (_ : Fin 1) ↦ s - 1) (fun _ ↦ 1) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  convert (hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ)) using 1
  · ext s; simp
  · simp

/-- Non-degenerate intended-domain witness for `IsPodFrtoOptimality` on `Fin 2` with `A ≠ 0`,
`B ≠ 0`, `C ≠ 0`, `U_pᵀ * B ≠ 0`, `q₀ ≠ 0`, `0 < μ`, `0 < t_f`, and trajectories `q_d`, `a_p`,
`a_pa`, `u` simultaneously nonzero on `[0, t_f]`. -/
theorem podFrtoOptimality_exists_nontrivial :
    ∃ (U_p : Matrix (Fin 2) (Fin 1) ℝ) (A C : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ) (q₀ : Fin 2 → ℝ) (q_d : ℝ → Fin 2 → ℝ) (μ t_f : ℝ)
      (a_p a_pa : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ U_pᵀ * B ≠ 0 ∧ q₀ ≠ 0 ∧ 0 < μ ∧ 0 < t_f ∧
        IsOrthonormalPodBasis U_p ∧
        (∃ t ∈ Set.Icc 0 t_f, q_d t ≠ 0 ∧ a_p t ≠ 0 ∧ a_pa t ≠ 0 ∧ u t ≠ 0) ∧
        IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p a_pa u := by
  let U_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let q_d : ℝ → Fin 2 → ℝ := fun t ↦ ![2 + t - t ^ 2 / 2, 0]
  let a_p : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 + t - t ^ 2 / 2
  let a_pa : ℝ → Fin 1 → ℝ := fun t _ ↦ t - 1
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
  refine ⟨U_p, A, C, B, ![1, 0], q_d, 1, 1, a_p, a_pa, u,
    fun h ↦ by simpa [A] using congr_fun (congr_fun h 0) 1,
    fun h ↦ by simpa [B] using congr_fun (congr_fun h 0) 0,
    one_ne_zero,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [U_p, B, Matrix.mul_apply] at h0,
    fun h ↦ by simpa using congr_fun h 0,
    one_pos, one_pos, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [U_p, Matrix.mul_apply]
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩,
      fun h ↦ by have h0 := congr_fun h 0; norm_num [q_d] at h0,
      fun h ↦ by have h0 := congr_fun h 0; norm_num [a_p] at h0,
      fun h ↦ by have h0 := congr_fun h 0; norm_num [a_pa] at h0,
      fun h ↦ by have h0 := congr_fun h 0; norm_num [u] at h0⟩
  · refine ⟨⟨?_, ?_, ?_, fun t _ ↦ ?_⟩, ⟨?_, ?_, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · ext i; fin_cases i; simp [a_p, U_p, Matrix.mulVec, dotProduct]
    · exact continuousOn_pi.mpr fun _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + t - t ^ 2 / 2).continuousOn
    · exact continuousOn_pi.mpr fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn
    · have hrhs : (podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t = fun _ ↦ 1 - t := by
        ext j; fin_cases j
        simp [podReducedA_def, podReducedB_def, U_p, A, B, u, Matrix.mulVec, dotProduct,
          Matrix.mul_apply]
      rw [hrhs]; simpa [a_p] using fin1_hasDerivAt_quad 1 1 t
    · ext i; fin_cases i; simp [a_pa]
    · exact continuousOn_pi.mpr fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ t - 1).continuousOn
    · have hrhs : -((U_pᵀ * Aᵀ * U_p) *ᵥ a_pa t +
          (U_pᵀ * Cᵀ * C) *ᵥ (U_p *ᵥ a_p t - q_d t)) = fun _ ↦ 1 := by
        ext j; fin_cases j
        simp [U_p, A, C, a_p, q_d, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hrhs]; exact fin1_hasDerivAt_sub_one t
    · ext i; fin_cases i
      simp [podFrtoGrad_apply, B, U_p, u, a_pa, Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- Non-degenerate intended-domain witness for `IsPodStateSol` on `Fin 2`. -/
theorem isPodStateSol_exists_nontrivial :
    ∃ (U_p : Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ) (q₀ : Fin 2 → ℝ) (t_f : ℝ)
      (a_p : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ U_pᵀ * B ≠ 0 ∧ q₀ ≠ 0 ∧ 0 < t_f ∧ IsOrthonormalPodBasis U_p ∧
        (∃ t ∈ Set.Icc 0 t_f, a_p t ≠ 0 ∧ u t ≠ 0) ∧
        IsPodStateSol U_p A B q₀ t_f a_p u := by
  obtain ⟨U_p, A, _, B, q₀, _, _, t_f, a_p, _, u, hA, hB, _, hUB, hq₀, _, htf, hU,
    ⟨t, ht, _, hap, _, hu⟩, hopt⟩ := podFrtoOptimality_exists_nontrivial
  exact ⟨U_p, A, B, q₀, t_f, a_p, u, hA, hB, hUB, hq₀, htf, hU, ⟨t, ht, hap, hu⟩, hopt.1⟩

/-- **Non-commutativity separation witness on `Fin 2`**: when `U_pa` and `U_p` span distinct
subspaces, FRTO and FOTR produce strictly distinct optimal controls (`u_FRTO = 0` vs
`u_FOTR t = ![1 - t]`), and no control can solve both optimality systems simultaneously. -/
theorem pod_noncommutativity_fin_two :
    ∃ (U_p U_pa : Matrix (Fin 2) (Fin 1) ℝ) (A C : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ) (q₀ : Fin 2 → ℝ) (q_d : ℝ → Fin 2 → ℝ) (μ t_f : ℝ),
      0 < μ ∧ 0 < t_f ∧ IsOrthonormalPodBasis U_p ∧ IsOrthonormalPodBasis U_pa ∧ U_p ≠ U_pa ∧
        (∃ a_p₁ a_pa₁ u₁, IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p₁ a_pa₁ u₁ ∧
          ∃ a_p₂ a_pa₂ u₂, IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p₂ a_pa₂ u₂ ∧
            u₁ ≠ u₂) ∧
        (∀ a_p₁ a_pa₁ u₁ a_p₂ a_pa₂ u₂,
          IsPodFrtoOptimality U_p A C B q₀ q_d μ t_f a_p₁ a_pa₁ u₁ →
          IsPodFotrOptimality U_p U_pa A C B q₀ q_d μ t_f a_p₂ a_pa₂ u₂ →
          u₁ 0 ≠ u₂ 0) := by
  let U_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let U_pa : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let C1 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let a_p₂ : ℝ → Fin 1 → ℝ := fun t _ ↦ t - t ^ 2 / 2
  let a_pa₂ : ℝ → Fin 1 → ℝ := fun t _ ↦ t - 1
  let u₂ : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
  have hfrto0 : IsPodFrtoOptimality U_p A0 C1 B 0 q_d 1 1 0 0 0 := by
    refine ⟨⟨by simp, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩,
      ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · have hrhs : (podReducedA U_p A0) *ᵥ (0 : ℝ → Fin 1 → ℝ) t +
          (podReducedB U_p B) *ᵥ (0 : ℝ → Fin 1 → ℝ) t = 0 := by
        simp [podReducedA_def, podReducedB_def, A0]
      rw [hrhs]; exact (hasDerivAt_const t (0 : Fin 1 → ℝ) : HasDerivAt (0 : ℝ → Fin 1 → ℝ) 0 t)
    · have hrhs : -((U_pᵀ * A0ᵀ * U_p) *ᵥ (0 : ℝ → Fin 1 → ℝ) t +
          (U_pᵀ * C1ᵀ * C1) *ᵥ (U_p *ᵥ (0 : ℝ → Fin 1 → ℝ) t - q_d t)) = 0 := by
        ext i; fin_cases i; simp [U_p, A0, C1, q_d]
      rw [hrhs]; exact (hasDerivAt_const t (0 : Fin 1 → ℝ) : HasDerivAt (0 : ℝ → Fin 1 → ℝ) 0 t)
    · simp [podFrtoGrad_apply]
  have hconst_rhs : ∀ (x y : ℝ → Fin 1 → ℝ) (t : ℝ),
      -((U_paᵀ * A0ᵀ * U_pa) *ᵥ y t +
        (U_paᵀ * C1ᵀ * C1) *ᵥ (U_p *ᵥ x t - q_d t)) = fun _ ↦ 1 :=
    fun x y t ↦ by ext i; fin_cases i; simp [U_pa, U_p, A0, C1, q_d, dotProduct]
  have hfotr2 : IsPodFotrOptimality U_p U_pa A0 C1 B 0 q_d 1 1 a_p₂ a_pa₂ u₂ := by
    refine ⟨⟨?_, ?_, ?_, fun t _ ↦ ?_⟩, ⟨?_, ?_, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · ext i; fin_cases i; simp [a_p₂]
    · exact continuousOn_pi.mpr fun _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ t - t ^ 2 / 2).continuousOn
    · exact continuousOn_pi.mpr fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn
    · have hrhs : (podReducedA U_p A0) *ᵥ a_p₂ t + (podReducedB U_p B) *ᵥ u₂ t =
          fun _ ↦ 1 - t := by
        ext j; fin_cases j
        simp [podReducedA_def, podReducedB_def, U_p, A0, B, u₂, Matrix.mulVec, dotProduct,
          Matrix.mul_apply]
      rw [hrhs]; simpa [a_p₂] using fin1_hasDerivAt_quad 0 1 t
    · ext i; fin_cases i; simp [a_pa₂]
    · exact continuousOn_pi.mpr fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ t - 1).continuousOn
    · rw [hconst_rhs a_p₂ a_pa₂ t]; exact fin1_hasDerivAt_sub_one t
    · ext i; fin_cases i
      simp [podFotrGrad_apply, B, U_pa, u₂, a_pa₂, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  refine ⟨U_p, U_pa, A0, C1, B, 0, q_d, 1, 1, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [U_p, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [U_pa, Matrix.mul_apply]
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; norm_num [U_p, U_pa] at h0
  · refine ⟨0, 0, 0, hfrto0, a_p₂, a_pa₂, u₂, hfotr2, fun h ↦ ?_⟩
    have h0 := congr_fun (congr_fun h 0) 0; norm_num [u₂] at h0
  · intro a_p₁ a_pa₁ u₁ a_p₂' a_pa₂' u₂' h1 h2
    have hqd : ContinuousOn q_d (Set.Icc 0 1) := continuousOn_const
    have huniq := (isPodFrtoOptimality_unique_control (q_d := q_d) one_pos one_pos hqd hfrto0
      h1.1 (le_antisymm
        (isPodFrtoOptimality_global_min zero_le_one zero_le_one hqd hfrto0 h1.1)
        (isPodFrtoOptimality_global_min zero_le_one zero_le_one hqd h1 hfrto0.1)).symm.le).1
    have hu1_0 : u₁ 0 = 0 := huniq 0 ⟨le_rfl, zero_le_one⟩
    have hdiff_adj : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (a_pa₂' - a_pa₂) 0 t := fun t ht ↦ by
      have hd' := h2.2.1.2.2 t ht
      have hd2 := hfotr2.2.1.2.2 t ht
      rw [hconst_rhs a_p₂' a_pa₂' t] at hd'
      rw [hconst_rhs a_p₂ a_pa₂ t] at hd2
      simpa using hd'.sub hd2
    have hconst_adj := constant_of_has_deriv_right_zero (h2.2.1.2.1.sub hfotr2.2.1.2.1)
      fun t ht ↦ (hdiff_adj t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    have hdiff0 : (a_pa₂' - a_pa₂) 0 = 0 := by
      have h1_eq := hconst_adj 1 ⟨zero_le_one, le_rfl⟩
      rw [Pi.sub_apply, Pi.sub_apply, h2.2.1.1, hfotr2.2.1.1, sub_self] at h1_eq
      exact h1_eq.symm
    have ha_pa0 : a_pa₂' 0 = a_pa₂ 0 := sub_eq_zero.mp hdiff0
    have hc := congr_fun (h2.2.2 0 ⟨le_rfl, zero_le_one⟩) 0
    have hu2_0 : u₂' 0 0 = 1 := by
      simp only [podFotrGrad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        Pi.zero_apply] at hc
      rw [ha_pa0] at hc
      have hBU : ((Bᵀ * U_pa) *ᵥ a_pa₂ 0) 0 = -1 := by
        simp [B, U_pa, a_pa₂, Matrix.mulVec, Matrix.mul_apply, dotProduct]
      linarith
    intro heq
    have h00 := congr_fun (heq ▸ hu1_0) 0
    simp only [Pi.zero_apply] at h00; linarith

end FotrAndCommutativity


end Papers.arxiv_2412_18950
