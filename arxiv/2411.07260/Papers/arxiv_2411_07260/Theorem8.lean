module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Some generalized
   inequalities in Riemannian Geometry", arXiv:2411.07260, https://arxiv.org/abs/2411.07260v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07260.Defs
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Formal Refutation of the Eighth Theorem in arXiv:2411.07260

Formalization (under standard Lean axioms) of a non-vacuity witness and counterexample refuting
the eighth claimed generalized Hardy-type inequality in Shouvik Datta Choudhury,
*Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260`).

On the two-dimensional Euclidean space `E₂ = EuclideanSpace ℝ (Fin 2)`, the smooth positive
function `ρ(x) = exp (x 0)` with constant weight `a = 1` satisfies `‖∇ρ(x)‖ = ρ(x)` and
`Δρ(x) = ρ(x)`, witnessing every hypothesis of `Theorem8Stmt` with `c₁ = m₁ = c₂ = m₂ = 1`.
Testing with translated compactly supported bumps `φ_L(x) = B₀(x - L • e₀)` for `p = 2` and
`α = 0` keeps the right-hand side constant in `L` while the left-hand side grows like
`(1 / 4) * exp (-4 * L) * I₀` (`I₀ > 0`) as `L → -∞`, refuting `Theorem8Stmt`.

## Main declarations

- `Papers.arxiv_2411_07260.theorem8_nonvacuity`: inhabits all standing and local hypotheses of
  `Theorem8Stmt` on `EuclideanSpace ℝ (Fin 2)` with `ρ(x) = Real.exp (x 0)` and `a(x) = 1`.
- `Papers.arxiv_2411_07260.theorem8_disproof`: standard-axiom refutation `¬ Theorem8Stmt`.
-/

public section

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2411_07260

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def e0 : E2 := EuclideanSpace.single 0 1

@[simp]
private lemma e0_apply_zero : e0 0 = 1 := by
  simp [e0]

@[simp]
private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma inner_e0_eq (v : E2) : inner ℝ e0 v = v 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

private lemma contMDiff_exp_coord :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x : E2 ↦ Real.exp (x 0)) := by
  rw [contMDiff_iff_contDiff]
  exact Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private lemma mgradient_coord (x : E2) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, E2) (fun y : E2 ↦ y 0) x =
      (NormedSpace.fromTangentSpace x).symm e0 := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, inner_e0_eq, mvfderiv_eq_fderiv]
  have hfd : HasFDerivAt (fun y : E2 ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [hfd.fderiv]
  rfl

private lemma mgradient_exp_coord (x : E2) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, E2) (fun y : E2 ↦ Real.exp (y 0)) x =
      (NormedSpace.fromTangentSpace x).symm (Real.exp (x 0) • e0) := by
  have hcomp : (fun y : E2 ↦ Real.exp (y 0)) = Real.exp ∘ (fun y : E2 ↦ y 0) := rfl
  have hcoord : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ) (fun y : E2 ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.mdifferentiableAt
  rw [hcomp, TauCeti.Manifold.mgradient_comp_hasDerivAt (f := fun y : E2 ↦ y 0)
    (Real.hasDerivAt_exp (x 0)) hcoord, mgradient_coord]
  exact (map_smul (NormedSpace.fromTangentSpace x).symm (Real.exp (x 0)) e0).symm

private lemma norm_mgradient_exp_coord (x : E2) :
    ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) (fun y : E2 ↦ Real.exp (y 0)) x‖ = Real.exp (x 0) := by
  rw [mgradient_exp_coord, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma laplaceBeltrami_coord (x : E2) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E2) (fun y : E2 ↦ y 0) x = 0 := by
  let L : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  change TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E2) L x = 0
  rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian (L.contDiff (n := 2)) x,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis L
      (stdOrthonormalBasis ℝ E2)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2 : iteratedFDeriv ℝ 2 L x = 0 := by
    ext v
    have hd1 : fderiv ℝ L = fun _ ↦ L := funext fun y ↦ L.hasFDerivAt.fderiv
    rw [iteratedFDeriv_two_apply, hd1, fderiv_const_apply]
    simp
  rw [h2]
  simp

private lemma laplaceBeltrami_exp_coord (x : E2) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E2) (fun y : E2 ↦ Real.exp (y 0)) x =
      Real.exp (x 0) := by
  have hcomp : (fun y : E2 ↦ Real.exp (y 0)) = Real.exp ∘ (fun y : E2 ↦ y 0) := rfl
  have hcoord : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 2 (fun y : E2 ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff
  rw [hcomp, TauCeti.Manifold.laplaceBeltrami_comp 𝓘(ℝ, E2) isOpen_univ
    Real.contDiff_exp.contDiffOn hcoord (fun _ ↦ mem_univ _) x, laplaceBeltrami_coord,
    mul_zero, zero_add, Real.deriv_exp, Real.deriv_exp]
  have hn : ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) (fun y : E2 ↦ y 0) x‖ = 1 := by
    rw [mgradient_coord, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
    exact norm_e0
  rw [hn, one_pow, mul_one]

/-- Non-vacuity witness for `Theorem8Stmt`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with
`ρ(x) = exp (x 0)`, constant weight `a(x) = 1`, and `c₁ = m₁ = c₂ = m₂ = 1` satisfies every standing
and local hypothesis of the eighth theorem in `arXiv:2411.07260`. -/
theorem theorem8_nonvacuity :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SigmaCompactSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M)
      (_ : CompleteSpace M) (_ : Nonempty M) (_ : ConnectedSpace M) (_ : NoncompactSpace M),
      2 ≤ Module.finrank ℝ E ∧
      ∃ (ρ a : M → ℝ) (c₁ m₁ c₂ m₂ : ℝ),
        0 < c₁ ∧
        0 < c₂ ∧
        ContMDiff I 𝓘(ℝ) ∞ ρ ∧
        (∀ x, 0 < ρ x) ∧
        (∀ x, c₁ * (ρ x) ^ m₁ ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) ∧
        (∀ x, c₂ * (ρ x) ^ m₂ ≤ TauCeti.Manifold.laplaceBeltrami I ρ x) ∧
        ContMDiff I 𝓘(ℝ) ∞ a ∧
        (∀ x, 0 ≤ a x) ∧
        (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x)
          (TauCeti.Manifold.mgradient I ρ x)) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ∞)
  refine ⟨E2, inferInstance, inferInstance, inferInstance,
    E2, inferInstance, 𝓘(ℝ, E2), inferInstance,
    E2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · simp [E2]
  · refine ⟨fun x ↦ Real.exp (x 0), fun _ ↦ 1, 1, 1, 1, 1, zero_lt_one, zero_lt_one,
      contMDiff_exp_coord, fun x ↦ Real.exp_pos (x 0), ?_, ?_, contMDiff_const,
      fun _ ↦ zero_le_one, ?_⟩
    · intro x
      rw [Real.rpow_one, one_mul, norm_mgradient_exp_coord]
    · intro x
      rw [Real.rpow_one, one_mul, laplaceBeltrami_exp_coord]
    · intro x
      rw [TauCeti.Manifold.mgradient_const, Pi.zero_apply, inner_zero_left]

/-- Formal disproof of `Theorem8Stmt` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), via `M = EuclideanSpace ℝ (Fin 2)`, `ρ(x) = exp (x 0)`, `a = 1`, `p = 2`, `α = 0`,
and translated compactly supported bump functions `φ_L(x) = B₀(x - L • e₀)` as `L → -∞`. -/
theorem theorem8_disproof : ¬ Theorem8Stmt := by
  intro hthm
  rw [theorem8Stmt_iff] at hthm
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ∞)
  let ρ : E2 → ℝ := fun x ↦ Real.exp (x 0)
  let a : E2 → ℝ := fun _ ↦ 1
  have hρ_grad : ∀ x : E2, 1 * (ρ x) ^ (1 : ℝ) ≤ ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ x‖ := by
    intro x
    rw [Real.rpow_one, one_mul, norm_mgradient_exp_coord]
  have hρ_lap : ∀ x : E2, 1 * (ρ x) ^ (1 : ℝ) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E2) ρ x := by
    intro x
    rw [Real.rpow_one, one_mul, laplaceBeltrami_exp_coord]
  have ha_grad : ∀ x : E2, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) a x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ x) := by
    intro x
    rw [TauCeti.Manifold.mgradient_const, Pi.zero_apply, inner_zero_left]
  have hspec := hthm E2 E2 𝓘(ℝ, E2) E2 (by simp [E2]) ρ a 1 1 1 1 zero_lt_one zero_lt_one
    contMDiff_exp_coord (fun x ↦ Real.exp_pos (x 0)) hρ_grad hρ_lap contMDiff_const
    (fun _ ↦ zero_le_one) ha_grad 2 0 one_lt_two
  let B₀ : ContDiffBump (0 : E2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let I₀ : ℝ := ∫ y : E2, Real.exp (-4 * y 0) * |B₀ y| ^ 2 ∂volume
  let J₀ : ℝ := ∫ y : E2, ‖gradient B₀ y‖ ^ 2 ∂volume
  have hI₀_cont : Continuous (fun y : E2 ↦ Real.exp (-4 * y 0) * |B₀ y| ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).mul
      (B₀.continuous.abs.pow 2)
  have hI₀_supp : HasCompactSupport (fun y : E2 ↦ Real.exp (-4 * y 0) * |B₀ y| ^ 2) :=
    (B₀.hasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ 2) (by simp)).mul_left
  have hI₀_int : Integrable (fun y : E2 ↦ Real.exp (-4 * y 0) * |B₀ y| ^ 2) volume :=
    hI₀_cont.integrable_of_hasCompactSupport hI₀_supp
  have hI₀_pos : 0 < I₀ := by
    refine integral_pos_of_integrable_nonneg_ne_zero hI₀_cont hI₀_int
      (fun y ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (x := 0) ?_
    have hB0 : B₀ 0 = 1 := B₀.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [hB0]
  let M₀ : ℝ := 4 * (|J₀| + 1) / I₀
  have hM₀_pos : 0 < M₀ := div_pos (by positivity) hI₀_pos
  let L : ℝ := -(Real.log (M₀ + 1)) / 4
  let φ : E2 → ℝ := fun x ↦ B₀ (x - L • e0)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    B₀.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ_supp : HasCompactSupport φ := by
    have hK : IsCompact (closedBall (L • e0) 1) := isCompact_closedBall _ _
    refine HasCompactSupport.intro hK fun x hx ↦ ?_
    apply B₀.zero_of_le_dist
    rw [dist_zero_right, ← dist_eq_norm]
    exact le_of_lt (by simpa [B₀, mem_closedBall] using hx)
  have hbound := hspec φ hφ_cd.contMDiff hφ_supp
  have hvol : TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 = (volume : Measure E2) :=
    TauCeti.Manifold.riemannianVolume_euclideanSpace 2
  rw [hvol] at hbound
  have hK_val : ((1 : ℝ) ^ (2 : ℝ) * 1 / 2) ^ (2 : ℝ) = (1 / 4 : ℝ) := by norm_num
  have hgrad_φ : ∀ x : E2, gradient φ x = gradient B₀ (x - L • e0) := by
    intro x
    have h1 : HasFDerivAt (fun y : E2 ↦ y - L • e0) (ContinuousLinearMap.id ℝ E2) x :=
      (hasFDerivAt_id x).sub_const (L • e0)
    have h2 : HasFDerivAt (fun y : E2 ↦ B₀ y) (fderiv ℝ (fun y : E2 ↦ B₀ y) (x - L • e0))
        (x - L • e0) :=
      ((B₀.contDiff.of_le (by simp : (1 : ℕ∞) ≤ ∞)).differentiable one_ne_zero
        (x - L • e0)).hasFDerivAt
    have hcomp : fderiv ℝ φ x = fderiv ℝ (fun y : E2 ↦ B₀ y) (x - L • e0) := by
      have hc := (h2.comp x h1).fderiv.trans (ContinuousLinearMap.comp_id _)
      convert hc
      rfl
    rw [gradient, gradient, hcomp]
  have hrhs : ∫ x : E2, a x * (ρ x) ^ (0 : ℝ) *
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) φ x‖ ^ (2 : ℝ) ∂volume = J₀ := by
    have hpt : (fun x : E2 ↦ a x * (ρ x) ^ (0 : ℝ) *
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E2) φ x‖ ^ (2 : ℝ)) =
        fun x : E2 ↦ ‖gradient B₀ (x - L • e0)‖ ^ 2 := by
      ext x
      rw [TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad_φ]
      simp [a]
    rw [hpt]
    exact integral_sub_right_eq_self (fun y : E2 ↦ ‖gradient B₀ y‖ ^ 2) (L • e0)
  have hlhs_zero : ∫ x : E2, (ρ x) ^ ((0 : ℝ) - 2 * 1) * |φ x| ^ (2 : ℝ) *
      inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) a x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E2) ρ x) ∂volume = 0 := by
    simp [a, TauCeti.Manifold.mgradient_const]
  have hlhs_main : ∫ x : E2, a x * (ρ x) ^ ((0 : ℝ) - 2 * (1 + 1)) * |φ x| ^ (2 : ℝ) ∂volume =
      Real.exp (-4 * L) * I₀ := by
    have hpt : (fun x : E2 ↦ a x * (ρ x) ^ ((0 : ℝ) - 2 * (1 + 1)) * |φ x| ^ (2 : ℝ)) =
        fun x : E2 ↦
          Real.exp (-4 * L) * (Real.exp (-4 * (x - L • e0) 0) * |B₀ (x - L • e0)| ^ 2) := by
      ext x
      have hcoord : (x - L • e0) 0 = x 0 - L := by simp [e0]
      have hexp : (ρ x) ^ ((0 : ℝ) - 2 * (1 + 1)) =
          Real.exp (-4 * L) * Real.exp (-4 * (x - L • e0) 0) := by
        rw [show (0 : ℝ) - 2 * (1 + 1) = -4 by norm_num, Real.rpow_def_of_pos (Real.exp_pos _),
          Real.log_exp, ← Real.exp_add, hcoord]
        congr 1
        ring
      have hsq : |φ x| ^ (2 : ℝ) = |B₀ (x - L • e0)| ^ 2 := by
        simp [φ]
      rw [hexp, hsq]
      simp [a, mul_assoc]
    rw [hpt, integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (fun y : E2 ↦ Real.exp (-4 * y 0) * |B₀ y| ^ 2) (L • e0)
  dsimp only at hbound
  rw [hK_val, hlhs_main, hlhs_zero, mul_zero, add_zero, hrhs] at hbound
  have hexp_L : Real.exp (-4 * L) = M₀ + 1 := by
    rw [show -4 * L = Real.log (M₀ + 1) by dsimp only [L]; ring, Real.exp_log (by positivity)]
  have hgt : J₀ < (1 / 4 : ℝ) * (Real.exp (-4 * L) * I₀) := by
    rw [hexp_L]
    have hcancel : (1 / 4 : ℝ) * (M₀ * I₀) = |J₀| + 1 := by
      dsimp only [M₀]
      field_simp [hI₀_pos.ne']
    nlinarith [le_abs_self J₀]
  linarith

end Papers.arxiv_2411_07260
