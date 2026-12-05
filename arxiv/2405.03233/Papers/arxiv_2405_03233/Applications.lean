module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Papers.arxiv_2405_03233.Existence
public import Papers.arxiv_2405_03233.Complexity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Motivating Nonconvex Nonsmooth Optimization Applications

Instantiates three nonconvex nonsmooth optimization models as genuine `Problem` inhabitants on
Euclidean spaces, proving `ConditionBI` / `ConditionSU`, `exists_ipdsAdmmRun`, `LyapunovPotential`
descent, and end-to-end `O(1 / ε^3)` iteration complexity:
1. **Sparse PCA on the Stiefel manifold**: `ConditionBI`, `P.condNum = 1`, `∀ i, P.A i ≠ 0`, and
   agreement on `Matrix.stiefelMatrixSet` with `(1 / (2 * m)) * ‖D - D V Vᵀ‖_F ^ 2`.
2. **Nonnegative sparse signal recovery**: `ConditionSU` with wide surjective `A_2 = -D` (`m < d₂`),
   strictly non-injective `A_2` (`¬ ConditionBI P`), and `∀ i, P.A i ≠ 0`.
3. **Robust sparse regression (`ℓ_0` ball)**: `ConditionBI` and `P.condNum = 1` for arbitrary `G`
   (plus `∀ i, P.A i ≠ 0` when `G ≠ 0`), and closedness, compactness, and nonconvexity of `l0Ball`.

## Main declarations

- `Papers.arxiv_2405_03233.stiefelVecSet`, `Papers.arxiv_2405_03233.sparsePCALoss`,
  `Papers.arxiv_2405_03233.sparsePCAProblem`,
  `Papers.arxiv_2405_03233.sparsePCAProblem_conditionBI`,
  `Papers.arxiv_2405_03233.exists_sparsePCA_run_and_lyapunov`,
  `Papers.arxiv_2405_03233.sparsePCA_iteration_complexity`: Stiefel-manifold Sparse PCA model.
- `Papers.arxiv_2405_03233.nonnegOrthant`, `Papers.arxiv_2405_03233.nonconvexPhaseLoss`,
  `Papers.arxiv_2405_03233.nonnegSparseRecoveryProblem`,
  `Papers.arxiv_2405_03233.nonnegSparseRecoveryProblem_conditionSU`,
  `Papers.arxiv_2405_03233.exists_strict_SU_nonnegSparseRecovery_witness`,
  `Papers.arxiv_2405_03233.nonnegSparseRecovery_iteration_complexity`: nonnegative-constrained
  sparse recovery under `ConditionSU` (`¬ ConditionBI`).
- `Papers.arxiv_2405_03233.l0Ball`, `Papers.arxiv_2405_03233.robustSparseRegProblem`,
  `Papers.arxiv_2405_03233.robustSparseRegProblem_conditionBI`,
  `Papers.arxiv_2405_03233.robustSparseRegProblem_forall_A_ne_zero`,
  `Papers.arxiv_2405_03233.exists_robustSparseReg_run_and_lyapunov`,
  `Papers.arxiv_2405_03233.robustSparseReg_iteration_complexity`: `ℓ_0`-constrained robust sparse
  regression model.

## Source correspondence

Formalizes Section 2 (`\label{sect:app}`, lines 485–496) and Appendix B (`\label{app:sect:app}`,
lines 1851–1866) of `arXiv:2405.03233` (`arxiv.tex`):
- Sparse PCA (line 489): `sparsePCAProblem`, `sparsePCA_proj_loss_eq_on_stiefel`,
  `sparsePCAProblem_conditionBI`, `exists_sparsePCA_run_and_lyapunov`,
  `sparsePCA_iteration_complexity`.
- Nonnegative-constrained sparse recovery (line 491): `nonnegSparseRecoveryProblem`,
  `nonnegSparseRecoveryProblem_conditionSU`, `nonnegSparseRecovery_not_injective`,
  `exists_strict_SU_nonnegSparseRecovery_witness`, `nonnegSparseRecovery_iteration_complexity`.
- Robust sparse regression (line 1856): `robustSparseRegProblem`,
  `robustSparseRegProblem_conditionBI`, `robustSparseRegProblem_forall_A_ne_zero`,
  `exists_robustSparseReg_run_and_lyapunov`, `robustSparseReg_iteration_complexity`.
-/

public section
open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix
namespace Papers.arxiv_2405_03233

/-! ### Reusable Euclidean `ℓ₁`, Smoothness, Two-Block, and Spectral Helpers -/
section Helpers

/-- Convexity of the coordinate `ℓ_1` norm `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_l1Norm (d : ℕ) :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (EuclideanSpace.l1Norm_add_le _ _).trans_eq ?_⟩
  rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp [smul_eq_mul]

/-- Convexity of the scaled `ℓ_1` regularizer `v ↦ ρ * EuclideanSpace.l1Norm v` for `0 ≤ ρ`. -/
theorem convexOn_mul_l1Norm (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin d) ↦ ρ * EuclideanSpace.l1Norm v) :=
  (convexOn_l1Norm d).smul hρ
private lemma abs_l1Norm_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    |EuclideanSpace.l1Norm x - EuclideanSpace.l1Norm y| ≤ EuclideanSpace.l1Norm (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := EuclideanSpace.l1Norm_add_le (x - y) y; rw [sub_add_cancel] at h; linarith
  · have h := EuclideanSpace.l1Norm_add_le (y - x) x
    rw [sub_add_cancel, show y - x = -(x - y) by abel, EuclideanSpace.l1Norm_neg] at h; linarith

/-- Global `(ρ * √d)`-Lipschitz continuity of `v ↦ ρ * EuclideanSpace.l1Norm v` for `0 ≤ ρ`. -/
theorem lipschitzWith_mul_l1Norm (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzWith (Real.toNNReal (ρ * Real.sqrt d))
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ρ * EuclideanSpace.l1Norm v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul, abs_of_nonneg hρ,
    Real.coe_toNNReal _ (mul_nonneg hρ (Real.sqrt_nonneg d)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_l1Norm_sub_le x y).trans ?_) hρ
  simpa only [Fintype.card_fin] using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm (x - y)

private lemma lipschitzWith_l1Norm (d : ℕ) :
    LipschitzWith (Real.toNNReal (Real.sqrt d))
      (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) := by
  simpa using lipschitzWith_mul_l1Norm d zero_le_one

private lemma hasLipschitzGrad_gradient_of {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) : TauCeti.HasLipschitzGrad L f (gradient f) := by
  have heq : gradient f = g := funext fun x ↦ by
    have hdual : InnerProductSpace.toDual ℝ E (g x) = innerSL ℝ (g x) := by ext v; rfl
    rw [(h.hasFDerivAt x).hasGradientAt.gradient, ← hdual, LinearIsometryEquiv.symm_apply_apply]
  rwa [heq]
private lemma hasLipschitzGrad_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    TauCeti.HasLipschitzGrad 0 (fun _ : E ↦ (0 : ℝ)) (gradient (fun _ : E ↦ (0 : ℝ))) := by
  apply hasLipschitzGrad_gradient_of (g := fun _ ↦ 0); rw [TauCeti.hasLipschitzGrad_iff]
  exact ⟨le_rfl, fun x ↦ by rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) x, fun _ _ ↦ by simp⟩
private lemma hasLipschitzGrad_scaled_norm_sq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.HasLipschitzGrad α (fun y : E ↦ (α / 2) * ‖y‖ ^ 2)
      (gradient (fun y : E ↦ (α / 2) * ‖y‖ ^ 2)) := by
  apply hasLipschitzGrad_gradient_of (g := fun y ↦ α • y); rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hα, fun y ↦ ?_, fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα]⟩
  refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (α / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]; ring
private lemma hasLipschitzGrad_comp_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.HasLipschitzGrad (α * ‖T‖ ^ 2) (fun u : E ↦ (α / 2) * ‖T u‖ ^ 2)
      (fun u : E ↦ α • T.adjoint (T u)) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by positivity, fun u ↦ ?_, fun x y ↦ ?_⟩
  · refine (((hasStrictFDerivAt_norm_sq (T u)).hasFDerivAt.comp u T.hasFDerivAt).const_mul
      (α / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]; ring
  · rw [← smul_sub, ← map_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hα]
    have h1 := T.adjoint.le_opNorm (T (x - y)); rw [ContinuousLinearMap.adjoint.norm_map] at h1
    have h3 : ‖T.adjoint (T (x - y))‖ ≤ ‖T‖ ^ 2 * ‖x - y‖ :=
      (h1.trans (mul_le_mul_of_nonneg_left (T.le_opNorm (x - y)) (norm_nonneg T))).trans_eq
        (by ring)
    exact (mul_le_mul_of_nonneg_left h3 hα).trans_eq (by ring)

private lemma two_block_ereal_sublevel {g₀ g₁ : EReal} {c₀ c₁ M : ℝ}
    (h₀ : (c₀ : EReal) ≤ g₀) (h₁ : (c₁ : EReal) ≤ g₁) (hsum : g₀ + g₁ ≤ (M : EReal)) :
    g₀ ≠ ⊤ ∧ g₀ ≤ ((M - c₁ : ℝ) : EReal) ∧ g₁ ≤ ((M - c₀ : ℝ) : EReal) := by
  have hg₀_bot : g₀ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₀) h₀
  have hg₁_bot : g₁ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₁) h₁
  have hg₀_top : g₀ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top M (top_le_iff.mp
    (by rwa [ht, EReal.top_add_of_ne_bot hg₁_bot] at hsum))
  have hg₁_top : g₁ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top M (top_le_iff.mp
    (by rwa [ht, EReal.add_top_of_ne_bot hg₀_bot] at hsum))
  have heq₀ : g₀ = (g₀.toReal : EReal) := (EReal.coe_toReal hg₀_top hg₀_bot).symm
  have heq₁ : g₁ = (g₁.toReal : EReal) := (EReal.coe_toReal hg₁_top hg₁_bot).symm
  rw [heq₀, EReal.coe_le_coe_iff] at h₀; rw [heq₁, EReal.coe_le_coe_iff] at h₁
  rw [heq₀, heq₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum
  exact ⟨hg₀_top, by rw [heq₀, EReal.coe_le_coe_iff]; linarith,
    by rw [heq₁, EReal.coe_le_coe_iff]; linarith⟩
private lemma one_matrix_ne_zero (m : ℕ) [NeZero m] : (1 : Matrix (Fin m) (Fin m) ℝ) ≠ 0 :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 0
private lemma toEuclideanLin_one_bijective (m : ℕ) :
    Function.Bijective ((1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin) := by
  have hid : ((1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = id := by
    ext x k; change ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.ofLp) k = x.ofLp k; rw [Matrix.one_mulVec]
  exact hid ▸ Function.bijective_id

/-- Whenever `P.gramOuter = 1`, `P.lamDown = 1`, `P.lamUp = 1`, and `P.condNum = 1`. -/
theorem condNum_eq_one_of_gramOuter_eq_one {P : Problem} (hgram : P.gramOuter = 1) :
    P.lamDown = 1 ∧ P.lamUp = 1 ∧ P.condNum = 1 := by
  have heig1 : ∀ {μ : ℝ} {v : Fin P.m → ℝ}, v ⬝ᵥ v = 1 → P.gramOuter *ᵥ v = μ • v → μ = 1 := by
    intro μ v hv1 heq; rw [hgram, Matrix.one_mulVec] at heq
    have hdot := congrArg (dotProduct v) heq
    rwa [dotProduct_smul, smul_eq_mul, hv1, mul_one, eq_comm] at hdot
  obtain ⟨vd, hvd1, heigd⟩ := P.isSymm_gramOuter.exists_unit_eigenvector_minEigenvalue
  obtain ⟨vu, hvu1, heigu⟩ := P.isSymm_gramOuter.exists_unit_eigenvector_maxEigenvalue
  have hdown : P.lamDown = 1 := heig1 hvd1 (by rwa [← P.lamDown_def] at heigd)
  have hup : P.lamUp = 1 := heig1 hvu1 (by rwa [← P.lamUp_def] at heigu)
  exact ⟨hdown, hup, by rw [P.condNum_def, hup, hdown, div_one]⟩

private lemma char_add_bdd {d₀ : ℕ} {f₀ : EuclideanSpace ℝ (Fin d₀) → ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d₀))} {c₀ : ℝ} (hbdd₀ : ∀ u ∈ Ω₀, c₀ ≤ f₀ u)
    (u : EuclideanSpace ℝ (Fin d₀)) :
    (c₀ : EReal) ≤ (f₀ u : EReal) + VariationalAnalysis.charIndicator Ω₀ u := by
  by_cases hu : u ∈ Ω₀
  · rw [VariationalAnalysis.charIndicator_of_mem hu, add_zero, EReal.coe_le_coe_iff]
    exact hbdd₀ u hu
  · rw [VariationalAnalysis.charIndicator_of_notMem hu,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
private abbrev twoVec {α : Type*} (x₀ x₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => x₀
  | ⟨_ + 1, _⟩ => x₁
private abbrev twoDep {d₀ d₁ : ℕ} {Q : ℕ → Sort*} (x₀ : Q d₀) (x₁ : Q d₁) :
    ∀ i : Fin 2, Q (twoVec d₀ d₁ i)
  | ⟨0, _⟩ => x₀
  | ⟨_ + 1, _⟩ => x₁
private lemma twoForall {Q : Fin 2 → Prop} (h₀ : Q 0) (h₁ : Q 1) : ∀ i : Fin 2, Q i
  | ⟨0, _⟩ => h₀
  | ⟨1, _⟩ => h₁
  | ⟨_ + 2, h⟩ => (Nat.not_lt.mpr (Nat.le_add_left 2 _) h).elim
private lemma charIndicator_some_ne_top {d₀ : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin d₀))}
    (hΩ_ne : Ω₀.Nonempty) : ∃ x, VariationalAnalysis.charIndicator Ω₀ x ≠ ⊤ :=
  ⟨hΩ_ne.some, by rw [VariationalAnalysis.charIndicator_of_mem hΩ_ne.some_mem]; simp⟩

private noncomputable def mkTwoBlockProblem {m d₀ d₁ : ℕ} [NeZero m] [NeZero d₀] [NeZero d₁]
    (A₀ : Matrix (Fin m) (Fin d₀) ℝ) (A₁ : Matrix (Fin m) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f₀ : EuclideanSpace ℝ (Fin d₀) → ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin d₀))) (f₁ h₁ : EuclideanSpace ℝ (Fin d₁) → ℝ) (L₀ L₁ : ℝ)
    (C_f C_h : ℝ≥0) (hΩ_closed : IsClosed Ω₀) (hΩ_ne : Ω₀.Nonempty)
    (hf₀_smooth : TauCeti.HasLipschitzGrad L₀ f₀ (gradient f₀))
    (hf₁_smooth : TauCeti.HasLipschitzGrad L₁ f₁ (gradient f₁)) (hf₁_lip : LipschitzWith C_f f₁)
    (hh₁_conv : ConvexOn ℝ Set.univ h₁) (hh₁_lip : LipschitzWith C_h h₁)
    (hA₁_surj : Function.Surjective A₁.toEuclideanLin) {c₀ c₁ ch : ℝ}
    (hbdd₀ : ∀ u ∈ Ω₀, c₀ ≤ f₀ u) (hbdd₁ : ∀ v, c₁ ≤ f₁ v + h₁ v) (hh₁_bdd : ∀ v, ch ≤ h₁ v)
    (hcoer₀ : ∀ M₀ : ℝ, ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ u ∈ Ω₀, f₀ u ≤ M₀ → ‖u‖ ≤ R₀)
    (hcoer₁ : ∀ M₁ : ℝ, ∃ R₁ : ℝ, 0 ≤ R₁ ∧ ∀ v, f₁ v + h₁ v ≤ M₁ → ‖v‖ ≤ R₁) : Problem :=
  { n := 2, m := m, d := twoVec d₀ d₁, neZero_d := twoDep (Q := NeZero) inferInstance inferInstance
    A := twoDep (Q := fun d ↦ Matrix (Fin m) (Fin d) ℝ) A₀ A₁, b := b
    f := twoDep (Q := fun d ↦ EuclideanSpace ℝ (Fin d) → ℝ) f₀ f₁
    h := twoDep (Q := fun d ↦ EuclideanSpace ℝ (Fin d) → EReal)
      (VariationalAnalysis.charIndicator Ω₀) (fun v ↦ (h₁ v : EReal))
    hLast := h₁, h_last := fun _ ↦ rfl
    h_ne_bot := twoForall (VariationalAnalysis.charIndicator_ne_bot Ω₀)
      (fun v ↦ EReal.coe_ne_bot (h₁ v))
    h_proper := twoForall (charIndicator_some_ne_top hΩ_ne) ⟨0, EReal.coe_ne_top _⟩
    h_lsc := twoForall (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hΩ_closed)
      (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hh₁_lip.continuous)
    hLast_convex := hh₁_conv, L := twoVec L₀ L₁, f_smooth := twoForall hf₀_smooth hf₁_smooth
    C_f := C_f, fLast_lip := hf₁_lip, C_h := C_h, hLast_lip := hh₁_lip, aLast_surj := hA₁_surj
    penalized_bddBelow := fun βBar hβ ↦ by
      refine ⟨c₀ + c₁, fun x ↦ ?_⟩; rw [Fin.sum_univ_two, Fin.sum_univ_two, EReal.coe_add]
      have hg₁ : (c₁ : EReal) ≤ (f₁ (x.ofLp 1) : EReal) + (h₁ (x.ofLp 1) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hbdd₁ (x.ofLp 1)
      have hpen : (0 : EReal) ≤
          (((βBar / 2) * ‖(matCLM A₀ (x.ofLp 0) + matCLM A₁ (x.ofLp 1)) - b‖ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
      simpa only [add_zero] using add_le_add (add_le_add (char_add_bdd hbdd₀ (x.ofLp 0)) hg₁) hpen
    prox_nonempty := twoForall
      (prox_nonempty_and_bounded_of_bddBelow (VariationalAnalysis.charIndicator_nonneg Ω₀)
        (charIndicator_some_ne_top hΩ_ne)
        (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hΩ_closed)).1
      (prox_nonempty_and_bounded_of_bddBelow (fun v ↦ EReal.coe_le_coe_iff.mpr (hh₁_bdd v))
        ⟨0, EReal.coe_ne_top _⟩
        (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hh₁_lip.continuous)).1
    obj_coercive := fun M ↦ by
      obtain ⟨R₀, hR₀_nn, hR₀⟩ := hcoer₀ (M - c₁); obtain ⟨R₁, _, hR₁⟩ := hcoer₁ (M - c₀)
      refine ⟨max R₀ R₁, le_trans hR₀_nn (le_max_left _ _), fun x hx ↦ ?_⟩
      rw [Fin.sum_univ_two] at hx
      have hg₁ : (c₁ : EReal) ≤ (f₁ (x.ofLp 1) : EReal) + (h₁ (x.ofLp 1) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hbdd₁ (x.ofLp 1)
      obtain ⟨h0_top, h0_le, h1_le⟩ :=
        two_block_ereal_sublevel (char_add_bdd hbdd₀ (x.ofLp 0)) hg₁ hx
      refine twoForall ?_ ?_
      · have hx0_mem : x.ofLp 0 ∈ Ω₀ := by
          by_contra hnot; apply h0_top; rw [VariationalAnalysis.charIndicator_of_notMem hnot,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        rw [VariationalAnalysis.charIndicator_of_mem hx0_mem, add_zero,
          EReal.coe_le_coe_iff] at h0_le
        exact (hR₀ (x.ofLp 0) hx0_mem h0_le).trans (le_max_left _ _)
      · rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1_le
        exact (hR₁ (x.ofLp 1) h1_le).trans (le_max_right _ _)
    prox_bounded := twoForall
      (prox_nonempty_and_bounded_of_bddBelow (VariationalAnalysis.charIndicator_nonneg Ω₀)
        (charIndicator_some_ne_top hΩ_ne)
        (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hΩ_closed)).2
      (prox_nonempty_and_bounded_of_bddBelow (fun v ↦ EReal.coe_le_coe_iff.mpr (hh₁_bdd v))
        ⟨0, EReal.coe_ne_top _⟩
        (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hh₁_lip.continuous)).2 }
private lemma conditionBI_and_condNum_of_gramOuter_eq_one {P : Problem} (hgram : P.gramOuter = 1)
    (hbij : Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx))) :
    ConditionBI P ∧ P.condNum = 1 := by
  have hcond := (condNum_eq_one_of_gramOuter_eq_one hgram).2.2
  exact ⟨conditionBI_iff.mpr ⟨hbij, by rw [hcond]; norm_num⟩, hcond⟩
private lemma conditionBI_of_gramOuter_eq_one {P : Problem} (hgram : P.gramOuter = 1)
    (hbij : Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx))) (hA : ∀ i, P.A i ≠ 0) :
    ConditionBI P ∧ P.condNum = 1 ∧ (∀ i, P.A i ≠ 0) ∧ 0 < P.aDown :=
  let ⟨hBI, hcond⟩ := conditionBI_and_condNum_of_gramOuter_eq_one hgram hbij
  ⟨hBI, hcond, hA, P.aDown_pos_of_forall_ne_zero hA⟩
private lemma exists_run_and_lyapunov_of_condNum_eq_one {P : Problem}
    (hBI : ConditionBI P) (hκ1 : P.condNum = 1) (hLn0 : P.L P.lastIdx = 0) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / (6 * biVarpi P ξ σ)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (x₀ : PrimalSpace P.n P.d) (z₀ : EuclideanSpace ℝ (Fin P.m)) :
    ∃ (run : IpdsAdmmRun P (choiceBI P ξ δ σ))
        (lyap : LyapunovPotential P (choiceBI P ξ δ σ) run),
      run.β₀ = β₀ ∧ run.x 0 = x₀ ∧ run.z 0 = z₀ ∧
        ∀ t ≥ 1, run.stepEnergy lyap.ε₂ t + lyap.Θ (t + 1) - lyap.Θ t ≤ run.uTail lyap.b t := by
  obtain ⟨hδ_mem, _, heps2⟩ := choiceBI_eps_pos_of_condNum_eq_one hBI hκ1 hξ hσ hδ_pos hδ_le
  have hp := choiceBI_isAdmissible hBI hξ hδ_mem hσ
  have hβ₀_ge : P.L P.lastIdx / ((choiceBI P ξ δ σ).δ * P.lamUp) ≤ β₀ := by
    rw [hLn0, zero_div]; exact hβ₀.le
  obtain ⟨run, hβ, hx, hz⟩ := exists_ipdsAdmmRun P (choiceBI P ξ δ σ) hp hβ₀ hβ₀_ge x₀ z₀
  let lyap := run.lyapunovPotential_BI hp le_rfl (lyapunov_params_BI hBI hξ hδ_mem hσ).1 heps2
  exact ⟨run, lyap, hβ, hx, hz, lyap.descent⟩
end Helpers

/-! ### Application 1: Sparse PCA on the Stiefel Manifold (`ConditionBI`) -/
section SparsePCA
/-- Reshape a vector in `EuclideanSpace ℝ (Fin (d * r))` into a `d × r` real matrix. -/
def vecToMat {d r : ℕ} (u : EuclideanSpace ℝ (Fin (d * r))) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun j k ↦ u (finProdFinEquiv (j, k))
/-- Vectorize a `d × r` real matrix into `EuclideanSpace ℝ (Fin (d * r))`. -/
def matToVec {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) : EuclideanSpace ℝ (Fin (d * r)) :=
  WithLp.toLp 2 (fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
@[simp, grind =] theorem vecToMat_apply {d r : ℕ} (u : EuclideanSpace ℝ (Fin (d * r))) (j : Fin d)
    (k : Fin r) : vecToMat u j k = u (finProdFinEquiv (j, k)) := Eq.symm rfl
@[simp, grind =] theorem matToVec_apply {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (idx : Fin (d * r)) :
    matToVec M idx = M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := Eq.symm rfl
@[simp, grind =] theorem vecToMat_matToVec {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) :
    vecToMat (matToVec M) = M := by ext j k; simp [vecToMat_apply, matToVec_apply]
@[simp, grind =] theorem matToVec_vecToMat {d r : ℕ} (u : EuclideanSpace ℝ (Fin (d * r))) :
    matToVec (vecToMat u) = u := by
  ext idx; rw [matToVec_apply, vecToMat_apply, Prod.mk.eta, Equiv.apply_symm_apply]
private lemma continuous_vecToMat {d r : ℕ} : Continuous (vecToMat (d := d) (r := r)) :=
  continuous_pi fun j ↦ continuous_pi fun k ↦
    (EuclideanSpace.proj (finProdFinEquiv (j, k))).continuous
private lemma norm_matToVec_sq {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) :
    ‖matToVec M‖ ^ 2 = ∑ j : Fin d, ∑ k : Fin r, (M j k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [matToVec_apply]

/-- Vectorized Stiefel manifold `{u ∈ ℝ^{d * r} | (vecToMat u)ᵀ * (vecToMat u) = I_r}`. -/
def stiefelVecSet (d r : ℕ) : Set (EuclideanSpace ℝ (Fin (d * r))) :=
  vecToMat ⁻¹' Matrix.stiefelMatrixSet (Fin d) (Fin r)
theorem stiefelVecSet_def (d r : ℕ) :
    stiefelVecSet d r = vecToMat ⁻¹' Matrix.stiefelMatrixSet (Fin d) (Fin r) := Eq.symm rfl
@[simp, grind =] theorem mem_stiefelVecSet_iff {d r : ℕ} {u : EuclideanSpace ℝ (Fin (d * r))} :
    u ∈ stiefelVecSet d r ↔ (vecToMat u).IsOrthonormalCols := by
  rw [stiefelVecSet_def, Set.mem_preimage, Matrix.mem_stiefelMatrixSet_iff]
/-- Closedness of the vectorized Stiefel constraint set `stiefelVecSet d r`. -/
theorem isClosed_stiefelVecSet (d r : ℕ) : IsClosed (stiefelVecSet d r) :=
  (Matrix.isClosed_stiefelMatrixSet (Fin d) (Fin r)).preimage continuous_vecToMat
/-- Nonemptiness of `stiefelVecSet d r` whenever `r ≤ d`. -/
theorem stiefelVecSet_nonempty {d r : ℕ} (hr : r ≤ d) : (stiefelVecSet d r).Nonempty := by
  obtain ⟨Q, hQ⟩ := (Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin r)).mpr (by simpa using hr)
  exact ⟨matToVec Q, by rw [stiefelVecSet_def, Set.mem_preimage, vecToMat_matToVec]; exact hQ⟩
/-- Every point `u ∈ stiefelVecSet d r` has Euclidean norm `√r`. -/
theorem norm_eq_sqrt_of_mem_stiefelVecSet {d r : ℕ} {u : EuclideanSpace ℝ (Fin (d * r))}
    (hu : u ∈ stiefelVecSet d r) : ‖u‖ = Real.sqrt r := by
  have hunit := Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin d) (Fin r) hu
  rw [Matrix.mem_unitColNormSet_iff] at hunit
  have hsq : ‖u‖ ^ 2 = (r : ℝ) := by
    rw [← matToVec_vecToMat u, norm_matToVec_sq, Finset.sum_comm,
      Finset.sum_congr rfl fun k _ ↦ hunit k]; simp
  rw [← Real.sqrt_sq (norm_nonneg u), hsq]
/-- Genuine nonconvexity of the Stiefel manifold `stiefelVecSet d r` for `1 ≤ r ≤ d`. -/
theorem not_convex_stiefelVecSet {d r : ℕ} [NeZero r] (hr : r ≤ d) :
    ¬ Convex ℝ (stiefelVecSet d r) := by
  intro hconv; obtain ⟨u, hu⟩ := stiefelVecSet_nonempty hr
  have hneg : -u ∈ stiefelVecSet d r := by
    rw [mem_stiefelVecSet_iff, Matrix.isOrthonormalCols_iff]
    have hveq : vecToMat (-u) = -vecToMat u := by ext j k; simp [vecToMat_apply]
    rw [hveq, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact Matrix.isOrthonormalCols_iff.mp (mem_stiefelVecSet_iff.mp hu)
  have hmid := hconv hu hneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [smul_neg, add_neg_cancel] at hmid
  have hnorm := norm_eq_sqrt_of_mem_stiefelVecSet hmid; rw [norm_zero] at hnorm
  linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos r) : (0 : ℝ) < r)]

/-- Smooth nonconvex quadratic Sparse PCA loss
`(1 / (2 * m_data)) * (‖D‖_F ^ 2 - ‖D * vecToMat u‖_F ^ 2)` on `ℝ^{d_feat * r_comp}`. -/
noncomputable def sparsePCALoss {m_data d_feat : ℕ} (r_comp : ℕ)
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (u : EuclideanSpace ℝ (Fin (d_feat * r_comp))) : ℝ :=
  (1 / (2 * (m_data : ℝ))) * ((∑ i : Fin m_data, ∑ j : Fin d_feat, (D i j) ^ 2) -
    ∑ i : Fin m_data, ∑ k : Fin r_comp, ((D * vecToMat u) i k) ^ 2)
theorem sparsePCALoss_def {m_data d_feat : ℕ} (r_comp : ℕ)
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (u : EuclideanSpace ℝ (Fin (d_feat * r_comp))) :
    sparsePCALoss r_comp D u = (1 / (2 * (m_data : ℝ))) *
      ((∑ i : Fin m_data, ∑ j : Fin d_feat, (D i j) ^ 2) -
        ∑ i : Fin m_data, ∑ k : Fin r_comp, ((D * vecToMat u) i k) ^ 2) := Eq.symm rfl
private lemma sum_sq_eq_diag_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : (∑ i : α, ∑ j : β, (M i j) ^ 2) = ∑ i : α, (M * Mᵀ) i i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Exact equivalence on the Stiefel manifold between `sparsePCALoss r_comp D u` and
`(1 / (2 * m_data)) * ‖D - D * Y * Yᵀ‖_F ^ 2` for `Y = vecToMat u`. -/
theorem sparsePCA_proj_loss_eq_on_stiefel {m_data d_feat r_comp : ℕ}
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) {u : EuclideanSpace ℝ (Fin (d_feat * r_comp))}
    (hu : u ∈ stiefelVecSet d_feat r_comp) :
    sparsePCALoss r_comp D u = (1 / (2 * (m_data : ℝ))) *
      ∑ i : Fin m_data, ∑ j : Fin d_feat, ((D - D * vecToMat u * (vecToMat u)ᵀ) i j) ^ 2 := by
  set Y := vecToMat u
  have hYtY : Yᵀ * Y = 1 := Matrix.isOrthonormalCols_iff.mp (mem_stiefelVecSet_iff.mp hu)
  rw [sparsePCALoss_def, sum_sq_eq_diag_mul_transpose D, sum_sq_eq_diag_mul_transpose (D * Y),
    sum_sq_eq_diag_mul_transpose (D - D * Y * Yᵀ)]; congr 1
  have hprod : (D - D * Y * Yᵀ) * (D - D * Y * Yᵀ)ᵀ = D * Dᵀ - (D * Y) * (D * Y)ᵀ := by
    have htr : (D * Y * Yᵀ)ᵀ = Y * (Yᵀ * Dᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hm : (D * Y * Yᵀ) * (Y * (Yᵀ * Dᵀ)) = D * (Y * (Yᵀ * Dᵀ)) := by
      calc (D * Y * Yᵀ) * (Y * (Yᵀ * Dᵀ)) = D * Y * (Yᵀ * Y) * (Yᵀ * Dᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = D * (Y * (Yᵀ * Dᵀ)) := by rw [hYtY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Matrix.transpose_sub, htr, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hm,
      Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; abel
  rw [hprod]; simp only [Matrix.sub_apply, Finset.sum_sub_distrib]

/-- Nonnegativity of `sparsePCALoss r_comp D u` at every Stiefel point `u ∈ stiefelVecSet`. -/
theorem sparsePCALoss_nonneg_of_mem_stiefelVecSet {m_data d_feat r_comp : ℕ}
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) {u : EuclideanSpace ℝ (Fin (d_feat * r_comp))}
    (hu : u ∈ stiefelVecSet d_feat r_comp) : 0 ≤ sparsePCALoss r_comp D u := by
  rw [sparsePCA_proj_loss_eq_on_stiefel D hu]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def pcaLinMap {m_data d_feat : ℕ} (r_comp : ℕ)
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) :
    EuclideanSpace ℝ (Fin (d_feat * r_comp)) →L[ℝ] EuclideanSpace ℝ (Fin (m_data * r_comp)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ matToVec (D * vecToMat u)
      map_add' := fun u v ↦ by
        have hv : vecToMat (u + v) = vecToMat u + vecToMat v := by ext j k; simp [vecToMat_apply]
        rw [hv, Matrix.mul_add]; ext idx; simp [matToVec_apply]
      map_smul' := fun c u ↦ by
        have hv : vecToMat (c • u) = c • vecToMat u := by ext j k; simp [vecToMat_apply]
        rw [hv, Matrix.mul_smul]; ext idx; simp [matToVec_apply] }
private lemma hasLipschitzGrad_sparsePCALoss {m_data d_feat : ℕ} (r_comp : ℕ)
    (D : Matrix (Fin m_data) (Fin d_feat) ℝ) :
    TauCeti.HasLipschitzGrad ((1 / (m_data : ℝ)) * ‖pcaLinMap r_comp D‖ ^ 2)
      (sparsePCALoss r_comp D) (gradient (sparsePCALoss r_comp D)) := by
  set T := pcaLinMap r_comp D; set α : ℝ := 1 / (m_data : ℝ)
  set c₀ : ℝ := (1 / (2 * (m_data : ℝ))) * ∑ i : Fin m_data, ∑ j : Fin d_feat, (D i j) ^ 2
  have hT : ∀ u, T u = matToVec (D * vecToMat u) := fun _ ↦ rfl
  have hq := (hasLipschitzGrad_comp_norm_sq T (show 0 ≤ α by dsimp [α]; positivity)).neg
  apply hasLipschitzGrad_gradient_of (g := fun u ↦ -(α • T.adjoint (T u)))
  have hfeq : sparsePCALoss r_comp D = fun u ↦ c₀ - (α / 2) * ‖T u‖ ^ 2 := by
    funext u; rw [sparsePCALoss_def, hT u, ← norm_matToVec_sq (D * vecToMat u)]; dsimp [c₀, α]; ring
  rw [hfeq, TauCeti.hasLipschitzGrad_iff]
  exact ⟨hq.nonneg, fun u ↦ by simpa [sub_eq_add_neg] using (hq.hasFDerivAt u).const_add c₀,
    hq.lipschitz⟩

/-- Two-block `Problem` instance for Sparse PCA on the Stiefel manifold:
`min_{Y, V} sparsePCALoss(Y) + ι_{Stiefel}(Y) + ρ ‖V‖_1` subject to `-Y + V = 0`. -/
noncomputable def sparsePCAProblem {m_data d_feat r_comp : ℕ} [NeZero d_feat]
    [NeZero r_comp] (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (hr : r_comp ≤ d_feat)
    {ρ : ℝ} (hρ : 0 < ρ) : Problem :=
  mkTwoBlockProblem (-1 : Matrix (Fin (d_feat * r_comp)) (Fin (d_feat * r_comp)) ℝ)
    (1 : Matrix (Fin (d_feat * r_comp)) (Fin (d_feat * r_comp)) ℝ) 0
    (sparsePCALoss r_comp D) (stiefelVecSet d_feat r_comp) (fun _ ↦ 0)
    (fun v ↦ ρ * EuclideanSpace.l1Norm v) ((1 / (m_data : ℝ)) * ‖pcaLinMap r_comp D‖ ^ 2) 0 0
    (Real.toNNReal (ρ * Real.sqrt ((d_feat * r_comp : ℕ) : ℝ)))
    (isClosed_stiefelVecSet d_feat r_comp) (stiefelVecSet_nonempty hr)
    (hasLipschitzGrad_sparsePCALoss r_comp D)
    (hasLipschitzGrad_zero (EuclideanSpace ℝ (Fin (d_feat * r_comp)))) (LipschitzWith.const 0)
    (convexOn_mul_l1Norm (d_feat * r_comp) hρ.le) (lipschitzWith_mul_l1Norm (d_feat * r_comp) hρ.le)
    (toEuclideanLin_one_bijective (d_feat * r_comp)).2 (c₀ := 0) (c₁ := 0) (ch := 0)
    (fun _ hu ↦ sparsePCALoss_nonneg_of_mem_stiefelVecSet D hu)
    (fun v ↦ by simp [mul_nonneg hρ.le (EuclideanSpace.l1Norm_nonneg v)])
    (fun v ↦ mul_nonneg hρ.le (EuclideanSpace.l1Norm_nonneg v))
    (fun _ ↦ ⟨Real.sqrt r_comp, Real.sqrt_nonneg _,
      fun _ hu _ ↦ (norm_eq_sqrt_of_mem_stiefelVecSet hu).le⟩)
    (fun M₁ ↦ ⟨max 0 M₁ / ρ, by positivity, fun v hv ↦ (le_div_iff₀ hρ).mpr (by
      linarith [mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm v) hρ.le,
        le_max_right 0 M₁])⟩)

/-- `sparsePCAProblem` satisfies `ConditionBI`, `P.condNum = 1`, `∀ i, P.A i ≠ 0`, and
`0 < P.aDown`. -/
theorem sparsePCAProblem_conditionBI {m_data d_feat r_comp : ℕ} [NeZero d_feat]
    [NeZero r_comp] (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (hr : r_comp ≤ d_feat)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let P := sparsePCAProblem D hr hρ
    ConditionBI P ∧ P.condNum = 1 ∧ (∀ i, P.A i ≠ 0) ∧ 0 < P.aDown := by
  dsimp only
  refine conditionBI_of_gramOuter_eq_one ?_ (toEuclideanLin_one_bijective (d_feat * r_comp))
    (twoForall (neg_ne_zero.mpr (one_matrix_ne_zero (d_feat * r_comp)))
      (one_matrix_ne_zero (d_feat * r_comp)))
  rw [(sparsePCAProblem D hr hρ).gramOuter_def]
  change (1 : Matrix (Fin (d_feat * r_comp)) (Fin (d_feat * r_comp)) ℝ) *
      (1 : Matrix (Fin (d_feat * r_comp)) (Fin (d_feat * r_comp)) ℝ)ᵀ = 1
  rw [Matrix.transpose_one, Matrix.mul_one]

/-- Trajectory existence and `LyapunovPotential` descent for `sparsePCAProblem` under `choiceBI`. -/
theorem exists_sparsePCA_run_and_lyapunov {m_data d_feat r_comp : ℕ}
    [NeZero d_feat] [NeZero r_comp] (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (hr : r_comp ≤ d_feat)
    {ρ : ℝ} (hρ : 0 < ρ) {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / (6 * biVarpi (sparsePCAProblem D hr hρ) ξ σ)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (x₀ : PrimalSpace (sparsePCAProblem D hr hρ).n (sparsePCAProblem D hr hρ).d)
    (z₀ : EuclideanSpace ℝ (Fin (sparsePCAProblem D hr hρ).m)) :
    let P := sparsePCAProblem D hr hρ
    ∃ (run : IpdsAdmmRun P (choiceBI P ξ δ σ))
        (lyap : LyapunovPotential P (choiceBI P ξ δ σ) run),
      run.β₀ = β₀ ∧ run.x 0 = x₀ ∧ run.z 0 = z₀ ∧
        ∀ t ≥ 1, run.stepEnergy lyap.ε₂ t + lyap.Θ (t + 1) - lyap.Θ t ≤ run.uTail lyap.b t := by
  dsimp only; obtain ⟨hBI, hκ1, _, _⟩ := sparsePCAProblem_conditionBI D hr hρ
  exact exists_run_and_lyapunov_of_condNum_eq_one hBI hκ1 rfl hξ hσ hδ_pos hδ_le hβ₀ x₀ z₀
end SparsePCA

/-! ### Application 2: Nonnegative-Constrained Sparse Signal Recovery (`ConditionSU`) -/
section NonnegSparseRecovery

/-- Nonnegative orthant `{y ∈ ℝ^m | ∀ j, 0 ≤ y j}` on `EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ j : Fin m, 0 ≤ y j}
theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, 0 ≤ y j} := Eq.symm rfl
@[simp, grind =]
theorem mem_nonnegOrthant_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ nonnegOrthant m ↔ ∀ j : Fin m, 0 ≤ y j := Iff.symm Iff.rfl

/-- Closedness of `nonnegOrthant m`. -/
theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  have heq : nonnegOrthant m = ⋂ j : Fin m, (EuclideanSpace.proj j) ⁻¹' Set.Ici (0 : ℝ) := by
    ext y; simp [nonnegOrthant_def]
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_Ici.preimage (EuclideanSpace.proj j).continuous

/-- The origin belongs to `nonnegOrthant m`. -/
theorem zero_mem_nonnegOrthant (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ nonnegOrthant m :=
  fun _ ↦ le_rfl

/-- Smooth bounded-gradient nonconvex coordinate phase penalty `∑ j, (1 - cos (v_j))`. -/
noncomputable def nonconvexPhaseLoss {d₂ : ℕ} (v : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  ∑ j : Fin d₂, (1 - Real.cos (v j))
theorem nonconvexPhaseLoss_def {d₂ : ℕ} (v : EuclideanSpace ℝ (Fin d₂)) :
    nonconvexPhaseLoss v = ∑ j : Fin d₂, (1 - Real.cos (v j)) := Eq.symm rfl

/-- Nonnegativity `0 ≤ nonconvexPhaseLoss v`. -/
theorem nonconvexPhaseLoss_nonneg {d₂ : ℕ} (v : EuclideanSpace ℝ (Fin d₂)) :
    0 ≤ nonconvexPhaseLoss v := by
  rw [nonconvexPhaseLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)

/-- Genuine nonconvexity of `nonconvexPhaseLoss` on `EuclideanSpace ℝ (Fin d₂)` for `d₂ ≥ 1`. -/
theorem not_convexOn_nonconvexPhaseLoss (d₂ : ℕ) [NeZero d₂] :
    ¬ ConvexOn ℝ Set.univ (nonconvexPhaseLoss (d₂ := d₂)) := by
  intro hconv; set v : EuclideanSpace ℝ (Fin d₂) := EuclideanSpace.single 0 (2 * Real.pi)
  set u : EuclideanSpace ℝ (Fin d₂) := EuclideanSpace.single 0 Real.pi
  have hmid := hconv.2 (Set.mem_univ 0) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf0 : nonconvexPhaseLoss (d₂ := d₂) 0 = 0 := by simp [nonconvexPhaseLoss_def]
  have hfv : nonconvexPhaseLoss v = 0 := by
    rw [nonconvexPhaseLoss_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 0 <;> simp [v, hj, Real.cos_two_pi]
  have hm : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d₂)) + (1 / 2 : ℝ) • v = u := by
    ext j; by_cases hj : j = 0 <;> simp [v, u, hj]
  have hfmid : (2 : ℝ) ≤ nonconvexPhaseLoss u := by
    rw [nonconvexPhaseLoss_def]
    have hle := Finset.single_le_sum (f := fun j : Fin d₂ ↦ 1 - Real.cos (u j))
      (fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ (0 : Fin d₂))
    have h0 : 1 - Real.cos (u 0) = 2 := by simp [u, Real.cos_pi]; norm_num
    linarith
  rw [hm, hf0, hfv] at hmid; simp only [smul_zero, add_zero] at hmid; linarith
private lemma lipschitzWith_nonconvexPhaseLoss (d₂ : ℕ) :
    LipschitzWith (Real.toNNReal (Real.sqrt d₂)) (nonconvexPhaseLoss (d₂ := d₂)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    nonconvexPhaseLoss_def, nonconvexPhaseLoss_def, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d₂, ((1 - Real.cos (x j)) - (1 - Real.cos (y j)))|
      ≤ ∑ j : Fin d₂, |(1 - Real.cos (x j)) - (1 - Real.cos (y j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d₂, |(x - y) j| := Finset.sum_le_sum fun j _ ↦ by
        rw [show (1 - Real.cos (x j)) - (1 - Real.cos (y j)) = Real.cos (y j) - Real.cos (x j) by
          ring, PiLp.sub_apply]
        exact (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← neg_sub, abs_neg])
    _ ≤ Real.sqrt d₂ * ‖x - y‖ := by
        rw [← EuclideanSpace.l1Norm_def]
        simpa only [Fintype.card_fin] using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm (x - y)
private lemma hasLipschitzGrad_nonconvexPhaseLoss (d₂ : ℕ) :
    TauCeti.HasLipschitzGrad 1 (nonconvexPhaseLoss (d₂ := d₂))
      (gradient (nonconvexPhaseLoss (d₂ := d₂))) := by
  set sMap : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂) :=
    fun v ↦ WithLp.toLp 2 (fun j : Fin d₂ ↦ Real.sin (v j))
  let pr (j : Fin d₂) : EuclideanSpace ℝ (Fin d₂) →L[ℝ] ℝ := EuclideanSpace.proj j
  apply hasLipschitzGrad_gradient_of (g := sMap); rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun v ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ j : Fin d₂, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d₂) ↦ 1 - Real.cos (w j))
        (Real.sin (v j) • pr j) v := fun j ↦ by
      have hpr : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d₂) ↦ w j) (pr j) v :=
        (pr j).hasFDerivAt
      have h1 := ((Real.hasDerivAt_cos (v j)).comp_hasFDerivAt v hpr).const_sub (1 : ℝ)
      rwa [neg_smul, neg_neg] at h1
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d₂))) fun j _ ↦ hterm j
    have hfeq : (∑ j : Fin d₂, fun w : EuclideanSpace ℝ (Fin d₂) ↦ 1 - Real.cos (w j)) =
        nonconvexPhaseLoss := by ext w; simp [nonconvexPhaseLoss_def]
    rw [hfeq] at hsum; refine hsum.congr_fderiv ?_; ext h
    rw [sum_apply, innerSL_apply_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sMap, pr, smul_eq_mul, mul_comm]
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [sMap] using sq_le_sq.mpr (Real.abs_sin_sub_sin_le (x j) (y j))

/-- Two-block `Problem` instance for nonnegative-constrained sparse signal recovery:
`min_{y, v} (α / 2) ‖y‖ ^ 2 + ι_{y ≥ 0}(y) + nonconvexPhaseLoss v + ρ ‖v‖_1` s.t. `y - D v = b`. -/
noncomputable def nonnegSparseRecoveryProblem {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (D : Matrix (Fin m) (Fin d₂) ℝ) (hD : Function.Surjective D.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) : Problem :=
  mkTwoBlockProblem (1 : Matrix (Fin m) (Fin m) ℝ) (-D) b (fun y ↦ (α / 2) * ‖y‖ ^ 2)
    (nonnegOrthant m) nonconvexPhaseLoss (fun v ↦ ρ * EuclideanSpace.l1Norm v) α 1
    (Real.toNNReal (Real.sqrt d₂)) (Real.toNNReal (ρ * Real.sqrt d₂))
    (isClosed_nonnegOrthant m) ⟨0, zero_mem_nonnegOrthant m⟩
    (hasLipschitzGrad_scaled_norm_sq (EuclideanSpace ℝ (Fin m)) hα.le)
    (hasLipschitzGrad_nonconvexPhaseLoss d₂) (lipschitzWith_nonconvexPhaseLoss d₂)
    (convexOn_mul_l1Norm d₂ hρ.le) (lipschitzWith_mul_l1Norm d₂ hρ.le)
    (fun w ↦ let ⟨v, hv⟩ := hD (-w); ⟨v, by rw [map_neg, LinearMap.neg_apply, hv, neg_neg]⟩)
    (c₀ := 0) (c₁ := 0) (ch := 0) (fun _ _ ↦ by positivity)
    (fun v ↦ add_nonneg (nonconvexPhaseLoss_nonneg v)
      (mul_nonneg hρ.le (EuclideanSpace.l1Norm_nonneg v)))
    (fun v ↦ mul_nonneg hρ.le (EuclideanSpace.l1Norm_nonneg v))
    (fun M₀ ↦ ⟨Real.sqrt (2 * max 0 M₀ / α), Real.sqrt_nonneg _, fun y _ hy ↦ by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hα).mpr (by linarith [le_max_right 0 M₀]))⟩)
    (fun M₁ ↦ ⟨max 0 M₁ / ρ, by positivity, fun v hv ↦ (le_div_iff₀ hρ).mpr (by
      linarith [nonconvexPhaseLoss_nonneg v,
        mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm v) hρ.le, le_max_right 0 M₁])⟩)

/-- `nonnegSparseRecoveryProblem` satisfies `ConditionSU`, `∀ i, P.A i ≠ 0`, and `0 < P.aDown`. -/
theorem nonnegSparseRecoveryProblem_conditionSU {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (D : Matrix (Fin m) (Fin d₂) ℝ) (hD : Function.Surjective D.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    let P := nonnegSparseRecoveryProblem D hD b hα hρ
    ConditionSU P ∧ (∀ i, P.A i ≠ 0) ∧ 0 < P.aDown := by
  dsimp only; have hnegD : -D ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hD (EuclideanSpace.single 0 1)
    rw [neg_eq_zero.mp h0, map_zero, LinearMap.zero_apply] at hv
    have h01 : (0 : ℝ) = 1 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w 0) hv
    norm_num at h01
  have hA : ∀ i : Fin (nonnegSparseRecoveryProblem D hD b hα hρ).n,
      (nonnegSparseRecoveryProblem D hD b hα hρ).A i ≠ 0 := twoForall (one_matrix_ne_zero m) hnegD
  exact ⟨(nonnegSparseRecoveryProblem D hD b hα hρ).conditionSU, hA,
    (nonnegSparseRecoveryProblem D hD b hα hρ).aDown_pos_of_forall_ne_zero hA⟩

/-- When `m < d₂`, `A_2 = -D` is strictly non-injective (`¬ ConditionBI P`, `ConditionSU P`). -/
theorem nonnegSparseRecovery_not_injective {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (D : Matrix (Fin m) (Fin d₂) ℝ) (hD : Function.Surjective D.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hmd : m < d₂) :
    let P := nonnegSparseRecoveryProblem D hD b hα hρ
    ¬ Function.Injective (Matrix.toEuclideanLin (P.A P.lastIdx)) ∧ ¬ ConditionBI P := by
  dsimp only; set P := nonnegSparseRecoveryProblem D hD b hα hρ
  have hnot_inj : ¬ Function.Injective (Matrix.toEuclideanLin (P.A P.lastIdx)) := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hle; change d₂ ≤ m at hle; omega
  exact ⟨hnot_inj, fun hBI ↦ hnot_inj (conditionBI_iff.mp hBI).1.1⟩

/-- Canonical wide coordinate-projection matrix `D ∈ ℝ^{m × d₂}`, surjective for `m ≤ d₂`. -/
def wideProjMatrix (m d₂ : ℕ) : Matrix (Fin m) (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
theorem wideProjMatrix_def (m d₂ : ℕ) :
    wideProjMatrix m d₂ = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := Eq.symm rfl

/-- Surjectivity of `wideProjMatrix m d₂` onto `EuclideanSpace ℝ (Fin m)` for `m ≤ d₂`. -/
theorem wideProjMatrix_surjective {m d₂ : ℕ} (hmd : m ≤ d₂) :
    Function.Surjective (wideProjMatrix m d₂).toEuclideanLin := by
  intro y; refine ⟨WithLp.toLp 2 (fun j : Fin d₂ ↦ if hj : j.val < m then y ⟨j.val, hj⟩ else 0), ?_⟩
  ext i; change (wideProjMatrix m d₂ *ᵥ
      (fun j : Fin d₂ ↦ if hj : j.val < m then y ⟨j.val, hj⟩ else 0)) i = y i
  rw [Matrix.mulVec_apply_eq_sum, wideProjMatrix_def]; simp only [Matrix.of_apply]
  set j₀ : Fin d₂ := ⟨i.val, lt_of_lt_of_le i.isLt hmd⟩; rw [Finset.sum_eq_single j₀]
  · simp [j₀, i.isLt]
  · intro j _ hj; simp [show i.val ≠ j.val from fun hv ↦ hj (Fin.ext hv.symm)]
  · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim

/-- Unconditional trajectory existence and `LyapunovPotential` descent for
`nonnegSparseRecoveryProblem` under `choiceSU`. -/
theorem exists_nonnegSparseRecovery_run_and_lyapunov {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (D : Matrix (Fin m) (Fin d₂) ℝ) (hD : Function.Surjective D.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {α ρ β₀ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
    (hβ₀_ge : (nonnegSparseRecoveryProblem D hD b hα hρ).L
        (nonnegSparseRecoveryProblem D hD b hα hρ).lastIdx /
      ((choiceSU (nonnegSparseRecoveryProblem D hD b hα hρ)).δ *
        (nonnegSparseRecoveryProblem D hD b hα hρ).lamUp) ≤ β₀)
    (x₀ : PrimalSpace (nonnegSparseRecoveryProblem D hD b hα hρ).n
        (nonnegSparseRecoveryProblem D hD b hα hρ).d)
    (z₀ : EuclideanSpace ℝ (Fin (nonnegSparseRecoveryProblem D hD b hα hρ).m)) :
    let P := nonnegSparseRecoveryProblem D hD b hα hρ
    ∃ (run : IpdsAdmmRun P (choiceSU P)) (lyap : LyapunovPotential P (choiceSU P) run),
      run.β₀ = β₀ ∧ run.x 0 = x₀ ∧ run.z 0 = z₀ ∧
        ∀ t ≥ 1, run.stepEnergy lyap.ε₂ t + lyap.Θ (t + 1) - lyap.Θ t ≤ run.uTail lyap.b t := by
  dsimp only
  obtain ⟨run, hβ, hx, hz⟩ := exists_ipdsAdmmRun (nonnegSparseRecoveryProblem D hD b hα hρ)
    (choiceSU (nonnegSparseRecoveryProblem D hD b hα hρ))
    (choiceSU_isAdmissible (nonnegSparseRecoveryProblem D hD b hα hρ)) hβ₀ hβ₀_ge x₀ z₀
  let lyap := run.lyapunovPotential_choiceSU; exact ⟨run, lyap, hβ, hx, hz, lyap.descent⟩

/-- Concrete strictly-surjective witness (`m < d₂`) where `ConditionSU` holds, `ConditionBI` fails,
`∀ i, P.A i ≠ 0`, and an IPDS-ADMM run with `LyapunovPotential` exists. -/
theorem exists_strict_SU_nonnegSparseRecovery_witness {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (hmd : m < d₂) :
    let P := nonnegSparseRecoveryProblem (wideProjMatrix m d₂)
      (wideProjMatrix_surjective hmd.le) 0 zero_lt_one zero_lt_one
    ConditionSU P ∧ ¬ ConditionBI P ∧ (∀ i, P.A i ≠ 0) ∧
      ∃ (run : IpdsAdmmRun P (choiceSU P)), Nonempty (LyapunovPotential P (choiceSU P) run) := by
  dsimp only; have hsurj := wideProjMatrix_surjective hmd.le
  obtain ⟨hSU, hA, _⟩ :=
    nonnegSparseRecoveryProblem_conditionSU (wideProjMatrix m d₂) hsurj 0 zero_lt_one zero_lt_one
  obtain ⟨_, hnotBI⟩ :=
    nonnegSparseRecovery_not_injective (wideProjMatrix m d₂) hsurj 0 zero_lt_one zero_lt_one hmd
  obtain ⟨run, lyap, _, _, _, _⟩ := exists_nonnegSparseRecovery_run_and_lyapunov
    (wideProjMatrix m d₂) hsurj 0 zero_lt_one zero_lt_one
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right _ _) 0 0
  exact ⟨hSU, hnotBI, hA, run, ⟨lyap⟩⟩
end NonnegSparseRecovery

/-! ### Application 3: Robust Sparse Regression with `ℓ_0` Cardinality Ball (`ConditionBI`) -/
section RobustSparseRegression
private lemma l0Norm_le_of_forall_notMem_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (S : Finset (Fin d)) (h : ∀ j : Fin d, j ∉ S → v j = 0) :
    EuclideanSpace.l0Norm v ≤ S.card := by
  let _ := Classical.decPred (fun j : Fin d ↦ v j ≠ 0); rw [EuclideanSpace.l0Norm_def]
  exact Finset.card_le_card fun j hj ↦ by
    by_contra hjS; exact (Finset.mem_filter.mp hj).2 (h j hjS)
private lemma card_le_l0Norm_of_forall_mem_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (S : Finset (Fin d)) (h : ∀ j ∈ S, v j ≠ 0) : S.card ≤ EuclideanSpace.l0Norm v := by
  let _ := Classical.decPred (fun j : Fin d ↦ v j ≠ 0); rw [EuclideanSpace.l0Norm_def]
  exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h j hj⟩

/-- Nonconvex `ℓ_0` cardinality-ball set `{v ∈ ℝ^d | ‖v‖_0 ≤ s ∧ ‖v‖ ≤ R}`. -/
def l0Ball (d s : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | EuclideanSpace.l0Norm v ≤ s ∧ ‖v‖ ≤ R}
theorem l0Ball_def (d s : ℕ) (R : ℝ) :
    l0Ball d s R = {v : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm v ≤ s ∧ ‖v‖ ≤ R} :=
  Eq.symm rfl
@[simp, grind =]
theorem mem_l0Ball_iff {d s : ℕ} {R : ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ l0Ball d s R ↔ EuclideanSpace.l0Norm v ≤ s ∧ ‖v‖ ≤ R := Iff.symm Iff.rfl

/-- The origin belongs to `l0Ball d s R` whenever `0 ≤ R`. -/
theorem zero_mem_l0Ball {d s : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ l0Ball d s R := by
  rw [mem_l0Ball_iff, EuclideanSpace.l0Norm_zero, norm_zero]; exact ⟨Nat.zero_le s, hR⟩

/-- Closedness of the `ℓ_0` cardinality ball `l0Ball d s R`. -/
theorem isClosed_l0Ball (d s : ℕ) (R : ℝ) : IsClosed (l0Ball d s R) := by
  have hl0 : {v : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm v ≤ s} =
      ⋃ S ∈ {S : Finset (Fin d) | S.card ≤ s},
        ⋂ j ∈ {j : Fin d | j ∉ S}, (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) ⁻¹' {(0 : ℝ)} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun ⟨S, hS, hz⟩ ↦ (l0Norm_le_of_forall_notMem_zero S hz).trans hS⟩
    let _ := Classical.decPred (fun j : Fin d ↦ v j ≠ 0)
    refine ⟨Finset.univ.filter (fun j : Fin d ↦ v j ≠ 0), by rwa [← EuclideanSpace.l0Norm_def],
      fun j hj ↦ ?_⟩
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hclosed_l0 : IsClosed {v : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm v ≤ s} :=
    hl0 ▸ Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦
      isClosed_biInter fun j _ ↦ isClosed_singleton.preimage (EuclideanSpace.proj j).continuous
  have heq : l0Ball d s R =
      {v : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm v ≤ s} ∩ Metric.closedBall 0 R := by
    ext v; simp [l0Ball_def, Metric.mem_closedBall, dist_zero_right]
  exact heq ▸ hclosed_l0.inter Metric.isClosed_closedBall

/-- Compactness of `l0Ball d s R`. -/
theorem isCompact_l0Ball (d s : ℕ) (R : ℝ) : IsCompact (l0Ball d s R) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    (isClosed_l0Ball d s R) fun _ hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_l0Ball_iff.mp hv).2

/-- Genuine nonconvexity of `l0Ball d s R` whenever `1 ≤ s < d` and `0 < R`. -/
theorem not_convex_l0Ball {d s : ℕ} {R : ℝ} (hs1 : 1 ≤ s) (hsd : s < d) (hR : 0 < R) :
    ¬ Convex ℝ (l0Ball d s R) := by
  intro hconv; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set a : ℝ := R / d; have ha : 0 < a := div_pos hR hd_pos
  set mkVec : Finset (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun S ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j ∈ S then a else 0)
  have hmem : ∀ S : Finset (Fin d), S.card ≤ s → mkVec S ∈ l0Ball d s R := fun S hS ↦ by
    rw [mem_l0Ball_iff]; refine ⟨(l0Norm_le_of_forall_notMem_zero S fun j hj ↦ ?_).trans hS, ?_⟩
    · simp [mkVec, hj]
    · refine (EuclideanSpace.norm_le_l1Norm (mkVec S)).trans ?_; rw [EuclideanSpace.l1Norm_def]
      refine (Finset.sum_le_sum (g := fun _ ↦ a) fun j _ ↦ ?_).trans_eq ?_
      · change |if j ∈ S then a else 0| ≤ a; split_ifs <;> simp [abs_of_pos ha, ha.le]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [a]; field_simp [hd_pos.ne']
  set S₁ : Finset (Fin d) := Finset.univ.map ⟨fun k : Fin s ↦ ⟨k.val, lt_trans k.isLt hsd⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  set j₀ : Fin d := ⟨0, by omega⟩; set j_s : Fin d := ⟨s, hsd⟩
  have hj₀_mem : j₀ ∈ S₁ := Finset.mem_map.mpr ⟨⟨0, hs1⟩, Finset.mem_univ _, rfl⟩
  have hjs_not : j_s ∉ S₁ := fun hm ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm; have : k.val = s := congrArg Fin.val hk; omega
  set S₂ : Finset (Fin d) := insert j_s (S₁.erase j₀)
  have hS₁_card : S₁.card = s := by simp [S₁]
  have hS₂_le : S₂.card ≤ s :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_erase_of_mem hj₀_mem, hS₁_card]; omega)
  have hmid := mem_l0Ball_iff.mp (hconv (hmem S₁ hS₁_card.le) (hmem S₂ hS₂_le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hcard : (insert j_s S₁).card ≤ EuclideanSpace.l0Norm
      ((1 / 2 : ℝ) • mkVec S₁ + (1 / 2 : ℝ) • mkVec S₂) := by
    refine card_le_l0Norm_of_forall_mem_ne_zero (insert j_s S₁) fun j hj ↦ ?_
    change (1 / 2 : ℝ) * (if j ∈ S₁ then a else 0) + (1 / 2 : ℝ) * (if j ∈ S₂ then a else 0) ≠ 0
    rcases Finset.mem_insert.mp hj with rfl | hj₁
    · have h₂ : j_s ∈ S₂ := Finset.mem_insert_self _ _
      simp only [h₂, hjs_not, ↓reduceIte]; linarith
    · simp only [hj₁, ↓reduceIte]; split_ifs <;> linarith
  rw [Finset.card_insert_of_notMem hjs_not, hS₁_card] at hcard; linarith [hmid.1]

/-- Two-block `Problem` instance for Robust Sparse Regression with `ℓ_0` cardinality ball:
`min_{v, y} ι_{l0Ball d s R}(v) + ‖y‖_1` subject to `-G v + y = -z`. -/
noncomputable def robustSparseRegProblem {m d : ℕ} [NeZero m] [NeZero d] (s : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (G : Matrix (Fin m) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin m)) : Problem :=
  mkTwoBlockProblem (-G) (1 : Matrix (Fin m) (Fin m) ℝ) (-z) (fun _ ↦ 0) (l0Ball d s R)
    (fun _ ↦ 0) EuclideanSpace.l1Norm 0 0 0 (Real.toNNReal (Real.sqrt m))
    (isClosed_l0Ball d s R) ⟨0, zero_mem_l0Ball hR⟩
    (hasLipschitzGrad_zero (EuclideanSpace ℝ (Fin d)))
    (hasLipschitzGrad_zero (EuclideanSpace ℝ (Fin m))) (LipschitzWith.const 0)
    (convexOn_l1Norm m) (lipschitzWith_l1Norm m) (toEuclideanLin_one_bijective m).2
    (c₀ := 0) (c₁ := 0) (ch := 0) (fun _ _ ↦ le_rfl)
    (fun y ↦ by simp [EuclideanSpace.l1Norm_nonneg y]) EuclideanSpace.l1Norm_nonneg
    (fun _ ↦ ⟨R, hR, fun _ hu _ ↦ (mem_l0Ball_iff.mp hu).2⟩)
    (fun M₁ ↦ ⟨max 0 M₁, le_max_left 0 M₁, fun y hy ↦
      (EuclideanSpace.norm_le_l1Norm y).trans (by linarith [le_max_right 0 M₁])⟩)

/-- For every matrix `G` (including `G = 0`), `robustSparseRegProblem s hR G z` satisfies
`ConditionBI` with `P.condNum = 1`. -/
theorem robustSparseRegProblem_conditionBI {m d : ℕ} [NeZero m] [NeZero d] (s : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (G : Matrix (Fin m) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    let P := robustSparseRegProblem s hR G z
    ConditionBI P ∧ P.condNum = 1 := by
  dsimp only
  refine conditionBI_and_condNum_of_gramOuter_eq_one ?_ (toEuclideanLin_one_bijective m)
  rw [(robustSparseRegProblem s hR G z).gramOuter_def]
  change (1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1
  rw [Matrix.transpose_one, Matrix.mul_one]

/-- Whenever `G ≠ 0`, every block constraint matrix of `robustSparseRegProblem s hR G z` is nonzero
and `0 < P.aDown`. -/
theorem robustSparseRegProblem_forall_A_ne_zero {m d : ℕ} [NeZero m] [NeZero d] (s : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {G : Matrix (Fin m) (Fin d) ℝ} (hG : G ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    let P := robustSparseRegProblem s hR G z
    (∀ i, P.A i ≠ 0) ∧ 0 < P.aDown := by
  dsimp only
  have hA : ∀ i : Fin (robustSparseRegProblem s hR G z).n,
      (robustSparseRegProblem s hR G z).A i ≠ 0 :=
    twoForall (neg_ne_zero.mpr hG) (one_matrix_ne_zero m)
  exact ⟨hA, (robustSparseRegProblem s hR G z).aDown_pos_of_forall_ne_zero hA⟩

/-- Trajectory existence and `LyapunovPotential` descent for `robustSparseRegProblem` under
`choiceBI`. -/
theorem exists_robustSparseReg_run_and_lyapunov {m d : ℕ} [NeZero m] [NeZero d] (s : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (G : Matrix (Fin m) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin m))
    {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / (6 * biVarpi (robustSparseRegProblem s hR G z) ξ σ)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (x₀ : PrimalSpace (robustSparseRegProblem s hR G z).n (robustSparseRegProblem s hR G z).d)
    (z₀ : EuclideanSpace ℝ (Fin (robustSparseRegProblem s hR G z).m)) :
    let P := robustSparseRegProblem s hR G z
    ∃ (run : IpdsAdmmRun P (choiceBI P ξ δ σ))
        (lyap : LyapunovPotential P (choiceBI P ξ δ σ) run),
      run.β₀ = β₀ ∧ run.x 0 = x₀ ∧ run.z 0 = z₀ ∧
        ∀ t ≥ 1, run.stepEnergy lyap.ε₂ t + lyap.Θ (t + 1) - lyap.Θ t ≤ run.uTail lyap.b t := by
  dsimp only; obtain ⟨hBI, hκ1⟩ := robustSparseRegProblem_conditionBI s hR G z
  exact exists_run_and_lyapunov_of_condNum_eq_one hBI hκ1 rfl hξ hσ hδ_pos hδ_le hβ₀ x₀ z₀
end RobustSparseRegression

/-! ### End-to-End `O(1 / ε^3)` Iteration Complexity on the Three Concrete Applications -/

/-- Every IPDS-ADMM trajectory on `sparsePCAProblem` achieves `O(T^{-1/3})` ergodic criticality
residual and finds an `ε`-critical point in `O(1 / ε^3)` iterations under `choiceBI`. -/
theorem sparsePCA_iteration_complexity {m_data d_feat r_comp : ℕ} [NeZero d_feat]
    [NeZero r_comp] (D : Matrix (Fin m_data) (Fin d_feat) ℝ) (hr : r_comp ≤ d_feat)
    {ρ : ℝ} (hρ : 0 < ρ) {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / (6 * biVarpi (sparsePCAProblem D hr hρ) ξ σ)))
    (run : IpdsAdmmRun (sparsePCAProblem D hr hρ) (choiceBI (sparsePCAProblem D hr hρ) ξ δ σ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          (sparsePCAProblem D hr hρ).critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) → ∃ tBar ∈ Finset.Icc 1 T,
        (sparsePCAProblem D hr hρ).IsEpsCriticalPoint ε
          (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) :=
  let ⟨hBI, hκ1, _, _⟩ := sparsePCAProblem_conditionBI D hr hρ
  iteration_complexity_BI_conformal hBI hκ1 hξ hσ hδ run

/-- Every IPDS-ADMM trajectory on `nonnegSparseRecoveryProblem` achieves `O(T^{-1/3})` ergodic
criticality residual and finds an `ε`-critical point in `O(1 / ε^3)` iterations under `choiceSU`. -/
theorem nonnegSparseRecovery_iteration_complexity {m d₂ : ℕ} [NeZero m] [NeZero d₂]
    (D : Matrix (Fin m) (Fin d₂) ℝ) (hD : Function.Surjective D.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (run : IpdsAdmmRun (nonnegSparseRecoveryProblem D hD b hα hρ)
      (choiceSU (nonnegSparseRecoveryProblem D hD b hα hρ))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          (nonnegSparseRecoveryProblem D hD b hα hρ).critResidual
            (run.approxPoint (t + 1)) (run.z (t + 1)) ≤ C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) → ∃ tBar ∈ Finset.Icc 1 T,
        (nonnegSparseRecoveryProblem D hD b hα hρ).IsEpsCriticalPoint ε
          (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) :=
  iteration_complexity_SU run

/-- Every IPDS-ADMM trajectory on `robustSparseRegProblem` achieves `O(T^{-1/3})` ergodic
criticality residual and finds an `ε`-critical point in `O(1 / ε^3)` iterations under `choiceBI`. -/
theorem robustSparseReg_iteration_complexity {m d : ℕ} [NeZero m] [NeZero d] (s : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (G : Matrix (Fin m) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin m))
    {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / (6 * biVarpi (robustSparseRegProblem s hR G z) ξ σ)))
    (run : IpdsAdmmRun (robustSparseRegProblem s hR G z)
      (choiceBI (robustSparseRegProblem s hR G z) ξ δ σ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          (robustSparseRegProblem s hR G z).critResidual
            (run.approxPoint (t + 1)) (run.z (t + 1)) ≤ C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) → ∃ tBar ∈ Finset.Icc 1 T,
        (robustSparseRegProblem s hR G z).IsEpsCriticalPoint ε
          (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) :=
  let ⟨hBI, hκ1⟩ := robustSparseRegProblem_conditionBI s hR G z
  iteration_complexity_BI_conformal hBI hκ1 hξ hσ hδ run

end Papers.arxiv_2405_03233
end

