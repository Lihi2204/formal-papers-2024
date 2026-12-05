module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02511.OperatorMLipschitz

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# DeepONet Universal Approximation of Gain-Scheduling Backstepping Kernel Operators

Formalizes `\ref{theorem:DeepOnet}`, `\ref{def-operatorK}`, `\ref{theorem:NO_k}`, and
`\ref{theorem:NO_k_weak}` from `arXiv:2401.02511v1`.

## Main declarations

- `Papers.arxiv_2401_02511.deepONet_universal_approximation`,
  `Papers.arxiv_2401_02511.deepONet_scalar_universal_approximation`
- `Papers.arxiv_2401_02511.operatorK`, `operatorK1`, `operatorK2`, `operatorK3`, `operatorM`,
  `operatorM_regularity`, `operatorK_global_regularity`, `operatorM_lipschitz`
- `Papers.arxiv_2401_02511.IsAdmissibleGainC01`, `evalDeepONetKernel_contDiff`,
  `evalDeepONetKernel_hasRectC11Regularity`
- `Papers.arxiv_2401_02511.theorem_NO_k_uniform`, `theorem_NO_k`,
  `theorem_NO_k_weak_uniform`, `theorem_NO_k_weak`, `theorem_NO_k_weak_strict`

## Source correspondence

- `\label{theorem:DeepOnet}`: `deepONet_universal_approximation`,
  `deepONet_scalar_universal_approximation`.
- `\label{def-operatorK}`: `operatorK`..`operatorK3`, `operatorM`, `operatorM_regularity`,
  `operatorK_global_regularity`, `operatorM_lipschitz`.
- `\label{theorem:NO_k}`: `theorem_NO_k_uniform`, `theorem_NO_k`.
- `\label{theorem:NO_k_weak}`: `theorem_NO_k_weak_uniform`, `theorem_NO_k_weak`,
  `theorem_NO_k_weak_strict`.

## Formalization Notes

- `\label{theorem:DeepOnet}` requires `X.Nonempty` for sensor selection `x_j ∈ X`.
- `\label{theorem:NO_k}` and `\label{theorem:NO_k_weak}` write `\forall \beta, \exists
  \hat{\mathcal{K}}`, whereas `\ref{theorem:DeepOnet}` requires compactness of the gain class
  (closed bounds `\leq B_*` with common `K > 0`) and yields a single uniform DeepONet.
- `\label{sec:gain-only}` bullet list writes `\beta, \beta_x` Lipschitz instead of
  `\beta, \beta_\nu` Lipschitz (`IsAdmissibleGainWeak`), as corrected in the prose below it.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. DeepONet Universal Approximation Theorem (`theorem:DeepOnet`) -/

section DeepONetUAT

private lemma norm_toLp_fin1 (r : ℝ) :
    ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  have hsq : ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1)), abs_nonneg r]

/-- **DeepONet $C^0$ Universal Approximation Theorem** (`\ref{theorem:DeepOnet}`). -/
theorem deepONet_universal_approximation {d_x d_y d_u d_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    {G : C(X, EuclideanSpace ℝ (Fin d_u)) → C(Y, EuclideanSpace ℝ (Fin d_v))}
    (hG : ContinuousOn G U) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepOperator.DeepONet (m * d_u) d_y d_v p), (∀ k, sensors k ∈ X) ∧
        ∀ u ∈ U, ∀ y : Y, ‖D.eval σ (DeepOperator.sensorEncode sensors
          (Function.extend Subtype.val u 0)) y.1 - G u y‖ < ε :=
  DeepOperator.exists_deepONet_approx_compactOn hX hX_ne hY hU hG hσ hσ_np hε

/-- Scalar-output form of `\ref{theorem:DeepOnet}` for operators `G : U → C(Y, ℝ)`. -/
theorem deepONet_scalar_universal_approximation {d_x d_y d_u : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    {G : C(X, EuclideanSpace ℝ (Fin d_u)) → C(Y, ℝ)} (hG : ContinuousOn G U)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepOperator.DeepONet (m * d_u) d_y 1 p), (∀ k, sensors k ∈ X) ∧
        ∀ u ∈ U, ∀ y : Y, |D.evalScalar σ (DeepOperator.sensorEncode sensors
          (Function.extend Subtype.val u 0)) y.1 - G u y| < ε := by
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let lift : C(Y, ℝ) → C(Y, EuclideanSpace ℝ (Fin 1)) := fun f ↦ ⟨fun y ↦ WithLp.toLp 2 ![f y],
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i; exact f.continuous)⟩
  have hlift_cont : Continuous lift := Metric.continuous_iff.mpr fun f δ hδ ↦
    ⟨δ, hδ, fun g hg ↦ ((ContinuousMap.dist_le dist_nonneg).2 fun y ↦ by
      rw [dist_eq_norm, show lift g y - lift f y = WithLp.toLp 2 ![g y - f y] from by
        ext i; fin_cases i; rfl, norm_toLp_fin1, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist y).trans_lt hg⟩
  obtain ⟨mStar, pStar, hm, hp, happrox⟩ := deepONet_universal_approximation
    hX hX_ne hY hU (hlift_cont.comp_continuousOn hG) hσ hσ_np hε
  refine ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨s, D, hs, hbd⟩ := happrox m hm' p hp'; ⟨s, D, hs, fun u hu y ↦ ?_⟩⟩
  simpa [D.evalScalar_eq_eval_zero, Real.norm_eq_abs, lift] using
    (PiLp.norm_apply_le (D.eval σ (DeepOperator.sensorEncode s
      (Function.extend Subtype.val u 0)) y.1 - lift (G u) y) 0).trans_lt (hbd u hu y)

end DeepONetUAT

/-! ### 2. Kernel Operators $\mathcal{K}, \mathcal{K}_1, \mathcal{K}_2, \mathcal{K}_3,
$\mathcal{M}$ (`def-operatorK`) -/

section OperatorK

/-- Exact Volterra backstepping kernel operator `\mathcal{K}(\beta)`. -/
noncomputable def operatorK (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ := backsteppingKernel β x ν
lemma operatorK_def (β : ℝ → ℝ → ℝ) :
    operatorK β = backsteppingKernel β := funext₂ (operatorK.eq_1 β)
@[simp, grind =] lemma operatorK_apply (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    operatorK β x ν = backsteppingKernel β x ν := operatorK.eq_1 β x ν

/-- First derivative operator `\mathcal{K}_1(\beta) = \partial_\nu \mathcal{K}(\beta)`. -/
noncomputable def operatorK1 (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ := dnu Bν (operatorK β) x ν
lemma operatorK1_def (Bν : ℝ) (β : ℝ → ℝ → ℝ) :
    operatorK1 Bν β = dnu Bν (operatorK β) := funext₂ (operatorK1.eq_1 Bν β)
@[simp, grind =] lemma operatorK1_apply (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    operatorK1 Bν β x ν = dnu Bν (backsteppingKernel β) x ν := by
  rw [operatorK1_def, operatorK_def]

/-- Mixed derivative operator `\mathcal{K}_2(\beta) = \partial_\nu \partial_x \mathcal{K}`. -/
noncomputable def operatorK2 (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ := dxnu Bν (operatorK β) x ν
lemma operatorK2_def (Bν : ℝ) (β : ℝ → ℝ → ℝ) :
    operatorK2 Bν β = dxnu Bν (operatorK β) := funext₂ (operatorK2.eq_1 Bν β)
@[simp, grind =] lemma operatorK2_apply (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    operatorK2 Bν β x ν = dxnu Bν (backsteppingKernel β) x ν := by
  rw [operatorK2_def, operatorK_def]

/-- Spatial derivative operator `\mathcal{K}_3(\beta) = \partial_x \mathcal{K}(\beta)`. -/
noncomputable def operatorK3 (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ := dx (operatorK β) x ν
lemma operatorK3_def (β : ℝ → ℝ → ℝ) : operatorK3 β = dx (operatorK β) :=
  funext₂ (operatorK3.eq_1 β)
@[simp, grind =] lemma operatorK3_apply (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    operatorK3 β x ν = dx (backsteppingKernel β) x ν := by rw [operatorK3_def, operatorK_def]

/-- Combined kernel-and-derivative operator `\mathcal{M}(\beta)` from `\ref{def-operatorK}`. -/
noncomputable def operatorM (Bν : ℝ) (β : ℝ → ℝ → ℝ) :
    (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (operatorK β, operatorK1 Bν β, operatorK2 Bν β, operatorK3 β)
lemma operatorM_def (Bν : ℝ) (β : ℝ → ℝ → ℝ) : operatorM Bν β =
    (operatorK β, operatorK1 Bν β, operatorK2 Bν β, operatorK3 β) := operatorM.eq_1 Bν β
@[simp, grind =] lemma operatorM_apply (Bν : ℝ) (β : ℝ → ℝ → ℝ) : operatorM Bν β =
    (operatorK β, operatorK1 Bν β, operatorK2 Bν β, operatorK3 β) := operatorM.eq_1 Bν β

private lemma contDiffOn_one_rect_of_partialDerivs {Bν : ℝ} {f fx fnu : ℝ → ℝ → ℝ}
    (hfx : ContinuousOn (Function.uncurry fx) (domainRect Bν))
    (hfnu : ContinuousOn (Function.uncurry fnu) (domainRect Bν))
    (hx_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ f ξ ν) (fx x ν) (Icc (0 : ℝ) 1) x)
    (hν_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ f x η) (fnu x ν) (Icc (-Bν) Bν) ν) :
    ContDiffOn ℝ 1 (Function.uncurry f) (domainRect Bν) := by
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    fx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fnu p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (n := (0 : WithTop ℕ∞)) (by simp)).mpr
    fun p₀ hp₀ ↦ ⟨domainRect Bν, by rw [insert_eq_of_mem hp₀]; exact self_mem_nhdsWithin,
      fun h ↦ by simp at h, L, ?_, contDiffOn_zero.mpr ((hfx.smul continuousOn_const).add
      (hfnu.smul continuousOn_const))⟩
  rintro ⟨x₀, ν₀⟩ ⟨hx₀, hν₀⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_uniform_slope_bound_rect (f := fun η ξ ↦ f ξ η)
    (fnu := fun η ξ ↦ fx ξ η) (hfx.comp continuous_swap.continuousOn
      (s := Icc (-Bν) Bν ×ˢ Icc (0 : ℝ) 1) fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun η hη ξ hξ ↦ hx_d ξ hξ η hη) hx₀ (by positivity : 0 < ε / 4)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp ((hfx.comp
    (continuous_const.prodMk continuous_id).continuousOn (s := Icc (-Bν) Bν)
    fun _ hη ↦ ⟨hx₀, hη⟩) ν₀ hν₀) (ε / 4) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hν_d x₀ hx₀ ν₀ hν₀))
      (by positivity : 0 < ε / 2))
  filter_upwards [inter_mem_nhdsWithin (domainRect Bν) (Metric.ball_mem_nhds (x₀, ν₀)
    (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos))] with ⟨x, η⟩ hm
  have hnorm : ‖(x, η) - (x₀, ν₀)‖ = max |x - x₀| |η - ν₀| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hm' : max |x - x₀| |η - ν₀| < min (min δ₁ δ₂) δ₃ :=
    hnorm ▸ dist_eq_norm (x, η) (x₀, ν₀) ▸ Metric.mem_ball.mp hm.2
  have ht1 := hδ₁ x hm.1.1 (((le_max_left _ _).trans_lt hm').trans_le
    ((min_le_left _ _).trans (min_le_left _ _))) η hm.1.2
  have hη_lt := (le_max_right _ _).trans_lt hm'
  have ht2 : |(fx x₀ η - fx x₀ ν₀) * (x - x₀)| ≤ (ε / 4) * |x - x₀| :=
    abs_mul (fx x₀ η - fx x₀ ν₀) (x - x₀) ▸ mul_le_mul_of_nonneg_right
      (Real.dist_eq (fx x₀ η) (fx x₀ ν₀) ▸ hδ₂ hm.1.2
        (Real.dist_eq η ν₀ ▸ hη_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).le
      (abs_nonneg _)
  have ht3 : |f x₀ η - f x₀ ν₀ - fnu x₀ ν₀ * (η - ν₀)| ≤ (ε / 2) * |η - ν₀| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hδ₃
      ⟨by simpa [Real.dist_eq] using hη_lt.trans_le (min_le_right _ _), hm.1.2⟩
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    show f x η - f x₀ ν₀ - L (x₀, ν₀) ((x, η) - (x₀, ν₀)) =
      (f x η - f x₀ η - fx x₀ η * (x - x₀)) + (fx x₀ η - fx x₀ ν₀) * (x - x₀) +
        (f x₀ η - f x₀ ν₀ - fnu x₀ ν₀ * (η - ν₀)) by simp [L]; ring, hnorm]
  nlinarith [(abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    ht3), le_max_left |x - x₀| |η - ν₀|, le_max_right |x - x₀| |η - ν₀|]

/-- Rectangular $C^{1,1}$ mapping property of `\mathcal{M}` (`\ref{def-operatorK}`). -/
theorem operatorM_regularity {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) :
    HasRectC11Regularity Bν (operatorK β) ∧
      ContDiffOn ℝ 1 (Function.uncurry (operatorK β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (operatorK1 Bν β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (operatorK2 Bν β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (operatorK3 β)) (domainRect Bν) := by
  simp only [operatorK1_def, operatorK2_def, operatorK3_def, operatorK_def]
  have hk := backsteppingKernel_hasRectC11Regularity hBν hreg
  exact ⟨hk, contDiffOn_one_rect_of_partialDerivs hk.2.1 hk.2.2.1 hk.2.2.2.2.1
    hk.2.2.2.2.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.1⟩

/-- Global $C^1([0, 1] × \mathbb{R})$ mapping property of `\mathcal{K}`. -/
theorem operatorK_global_regularity {β : ℝ → ℝ → ℝ} (hβ : HasGlobalC1Regularity β) :
    (HasGlobalC1Regularity (operatorK β) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      operatorK β x ν = -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * operatorK β y ν) ∧
    (∀ k : ℝ → ℝ → ℝ, HasGlobalC1Regularity k → (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      k x ν = -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * k y ν) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, k x ν = operatorK β x ν) :=
  operatorK_def β ▸ lemma_k_knu_global hβ

/-- Lipschitz continuity of `\mathcal{M}` (`\ref{lemma:M_Lipschitzness}`). -/
theorem operatorM_lipschitz {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) {β₁ β₂ : ℝ → ℝ → ℝ}
    (hbd₁ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₁)
    (hbd₂ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₂) :
    0 < operatorMLipschitzConst Bβ Bβν Bβx Bβxν ∧
      rectSupNorm Bν (fun x ν ↦ operatorK β₁ x ν - operatorK β₂ x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦ operatorK1 Bν β₁ x ν - operatorK1 Bν β₂ x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦ operatorK2 Bν β₁ x ν - operatorK2 Bν β₂ x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦ operatorK3 β₁ x ν - operatorK3 β₂ x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) := by
  simp only [operatorK_apply, operatorK1_apply, operatorK2_apply, operatorK3_apply]
  obtain ⟨hpos, h0, h1, h3, h2⟩ := M_lipschitz hBν hbd₁ hbd₂; exact ⟨hpos, h0, h1, h2, h3⟩

end OperatorK

/-! ### 3. `IsAdmissibleGainC01` and Smoothness of `evalDeepONetKernel` -/

section WeakGainAndSmoothKernel

/-- Minimal $C^{0,1}_\nu$ admissible gain class used for `\ref{theorem:NO_k_weak}`. -/
def IsAdmissibleGainC01 (K Bν Bβ Bβν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry β) (domainRect Bν) ∧
  ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
    HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ ∧ |dnu Bν β x ν| ≤ Bβν) ∧
  IsLipschitzOnRect K Bν β ∧ IsLipschitzOnRect K Bν (dnu Bν β)

lemma isAdmissibleGainC01_iff {K Bν Bβ Bβν : ℝ} {β : ℝ → ℝ → ℝ} :
    IsAdmissibleGainC01 K Bν Bβ Bβν β ↔
      ContinuousOn (Function.uncurry β) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ ∧ |dnu Bν β x ν| ≤ Bβν) ∧
      IsLipschitzOnRect K Bν β ∧ IsLipschitzOnRect K Bν (dnu Bν β) :=
  iff_of_eq (IsAdmissibleGainC01.eq_1 K Bν Bβ Bβν β)

/-- Forget `dx` and `dxnu` bounds/regularity from `IsAdmissibleGainWeak`. -/
lemma IsAdmissibleGainWeak.toC01 {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ}
    (h : IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β) : IsAdmissibleGainC01 K Bν Bβ Bβν β :=
  isAdmissibleGainC01_iff.mpr ⟨h.1.1.1, h.1.1.2.2.1, h.1.1.2.2.2.2.2.1,
    fun x hx ν hν ↦ ⟨(h.1.2 x hx ν hν).1, (h.1.2 x hx ν hν).2.1⟩, h.2.1, h.2.2⟩

/-- Forget `dx` and `dxnu` Lipschitz conditions from `IsAdmissibleGainFull`. -/
lemma IsAdmissibleGainFull.toWeak {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ}
    (h : IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β) :
    IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β := ⟨h.1, h.2.1, h.2.2.1⟩

/-- Forget `dx` and `dxnu` bounds/regularity/Lipschitzness from `IsAdmissibleGainFull`. -/
lemma IsAdmissibleGainFull.toC01 {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ}
    (h : IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β) : IsAdmissibleGainC01 K Bν Bβ Bβν β :=
  h.toWeak.toC01

private lemma contDiff_rectPt2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ rectPt2 p.1 p.2) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiff_fst; exact contDiff_snd])

/-- Every `Real.tanh`-activated `DeepONet` kernel is globally `C^∞` on `ℝ × ℝ`. -/
theorem evalDeepONetKernel_contDiff {m p : ℕ} (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
    (D : DeepOperator.DeepONet (m * 1) 2 1 p) (β : ℝ → ℝ → ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (evalDeepONetKernel sensors D β)) :=
  (D.contDiff_evalScalar_tanh (DeepOperator.sensorEncode sensors
    fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![β (z 0) (z 1)])).comp contDiff_rectPt2

private lemma diffAt_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ f ξ ν) x :=
  show DifferentiableAt ℝ (Function.uncurry f ∘ fun ξ ↦ (ξ, ν)) x from
    (hf.differentiable (by simp) (x, ν)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const ν))

private lemma diffAt_snd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun η ↦ f x η) ν :=
  show DifferentiableAt ℝ (Function.uncurry f ∘ fun η ↦ (x, η)) ν from
    (hf.differentiable (by simp) (x, ν)).comp ν
      ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma dx_eq_deriv_of_cd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ν : ℝ) : dx f x ν = deriv (fun ξ ↦ f ξ ν) x :=
  dx_apply f x ν ▸ (diffAt_fst hf x ν).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma dnu_eq_deriv_of_cd {Bν : ℝ} (hBν : 0 < Bν) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : ℝ) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    dnu Bν f x ν = deriv (fun η ↦ f x η) ν :=
  dnu_apply Bν f x ν ▸ (diffAt_snd hf x ν).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)

private lemma contDiff_deriv_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun x η ↦ deriv (fun ξ ↦ f ξ η) x)) :=
  (show Function.uncurry (fun x η ↦ deriv (fun ξ ↦ f ξ η) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) from by
    ext ⟨x, ν⟩
    exact ((hf.differentiable (by simp) (x, ν)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x ν))).deriv) ▸
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma continuous_deriv_snd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun η ↦ f p.1 η) p.2) :=
  (show (fun p : ℝ × ℝ ↦ deriv (fun η ↦ f p.1 η) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) from by
    ext ⟨x, ν⟩
    exact ((hf.differentiable (by simp) (x, ν)).hasFDerivAt.comp_hasDerivAt ν
      ((hasDerivAt_const ν x).prodMk (hasDerivAt_id ν))).deriv) ▸
    ((hf.fderiv_right (m := ∞) le_rfl).continuous).clm_apply continuous_const

private lemma dxnu_eq_deriv_of_cd {Bν : ℝ} (hBν : 0 < Bν) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) : dxnu Bν f x ν = deriv (fun η ↦ deriv (fun ξ ↦ f ξ η) x) ν :=
  dxnu_apply Bν f x ν ▸ (derivWithin_congr (fun η _ ↦ dx_eq_deriv_of_cd hf hx η)
    (dx_eq_deriv_of_cd hf hx ν)).trans
    ((diffAt_snd (contDiff_deriv_fst hf) x ν).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν))

private lemma hasRectC11Regularity_of_contDiff {Bν : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) : HasRectC11Regularity Bν f := by
  have hg_cd := contDiff_deriv_fst hf
  have hdx_c : ContinuousOn (Function.uncurry (dx f)) (domainRect Bν) :=
    hg_cd.continuous.continuousOn.congr fun p hp ↦ dx_eq_deriv_of_cd hf hp.1 p.2
  have hdx_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ f ξ ν) (dx f x ν) (Icc (0 : ℝ) 1) x := fun x hx ν _ ↦
    (dx_eq_deriv_of_cd hf hx ν).symm ▸ (diffAt_fst hf x ν).hasDerivAt.hasDerivWithinAt
  rcases lt_trichotomy Bν 0 with _ | rfl | hpos
  · have hemp : domainRect Bν = ∅ :=
      eq_empty_of_forall_notMem fun _ hp ↦ by linarith [hp.2.1, hp.2.2]
    refine ⟨hemp ▸ continuousOn_empty _, hdx_c, hemp ▸ continuousOn_empty _,
      hemp ▸ continuousOn_empty _, hdx_d, ?_, ?_⟩ <;>
      exact fun _ _ _ hν ↦ by linarith [hν.1, hν.2]
  · have hd0 (h : ℝ → ℝ → ℝ) (x ν : ℝ) :
        derivWithin (fun η ↦ h x η) (Icc (-(0 : ℝ)) 0) ν = 0 := by
      rw [show Icc (-(0 : ℝ)) 0 = {(0 : ℝ)} by simp]; by_cases hν : ν = 0
      · subst hν; exact derivWithin_zero_of_not_accPt
          (by rw [accPt_iff_clusterPt, inf_principal]; simp [ClusterPt])
      · exact derivWithin_zero_of_notMem_closure (by simpa using hν)
    have hsd (h : ℝ → ℝ → ℝ) (x ν : ℝ) (hν : ν ∈ Icc (-(0 : ℝ)) 0) :
        HasDerivWithinAt (fun η ↦ h x η) 0 (Icc (-(0 : ℝ)) 0) ν := by
      obtain rfl : ν = 0 := by linarith [hν.1, hν.2]
      simpa [show Icc (-(0 : ℝ)) 0 = {(0 : ℝ)} by simp] using
        (hasFDerivWithinAt_singleton (𝕜 := ℝ) (fun η ↦ h x η) 0).hasDerivWithinAt
    refine ⟨hf.continuous.continuousOn, hdx_c,
      (continuousOn_const.congr fun p _ ↦ (dnu_apply 0 f p.1 p.2).trans (hd0 f p.1 p.2)),
      (continuousOn_const.congr fun p _ ↦ (dxnu_apply 0 f p.1 p.2).trans (hd0 (dx f) p.1 p.2)),
      hdx_d, fun x _ ν hν ↦ (dnu_apply 0 f x ν ▸ hd0 f x ν).symm ▸ hsd f x ν hν,
      fun x _ ν hν ↦ (dxnu_apply 0 f x ν ▸ hd0 (dx f) x ν).symm ▸ hsd (dx f) x ν hν⟩
  · refine ⟨hf.continuous.continuousOn, hdx_c,
      (continuous_deriv_snd hf).continuousOn.congr
        (fun p hp ↦ dnu_eq_deriv_of_cd hpos hf p.1 hp.2),
      (continuous_deriv_snd hg_cd).continuousOn.congr
        (fun p hp ↦ dxnu_eq_deriv_of_cd hpos hf hp.1 hp.2),
      hdx_d, fun x _ ν hν ↦ (dnu_eq_deriv_of_cd hpos hf x hν).symm ▸
        (diffAt_snd hf x ν).hasDerivAt.hasDerivWithinAt,
      fun x hx ν hν ↦ dxnu_eq_deriv_of_cd hpos hf hx hν ▸
        (diffAt_snd hg_cd x ν).hasDerivAt.hasDerivWithinAt.congr
          (fun η _ ↦ dx_eq_deriv_of_cd hf hx η) (dx_eq_deriv_of_cd hf hx ν)⟩

/-- Every `Real.tanh`-activated `DeepONet` kernel satisfies `HasRectC11Regularity Bν`. -/
theorem evalDeepONetKernel_hasRectC11Regularity {m p : ℕ} (Bν : ℝ)
    (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
    (D : DeepOperator.DeepONet (m * 1) 2 1 p) (β : ℝ → ℝ → ℝ) :
    HasRectC11Regularity Bν (evalDeepONetKernel sensors D β) :=
  hasRectC11Regularity_of_contDiff (evalDeepONetKernel_contDiff sensors D β)

end WeakGainAndSmoothKernel

/-! ### 4. Compactness, Homeomorphism, and `theorem:NO_k` & `theorem:NO_k_weak` -/

section CompactnessAndApproximation

private abbrev RBox (Bν : ℝ) := DeepOperator.rectBox 0 1 (-Bν) Bν
private abbrev RMap (Bν : ℝ) (d : ℕ) := C(RBox Bν, EuclideanSpace ℝ (Fin d))

private lemma euclid_norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← sq_abs (v i), sq, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j ↦ |v i| * |v j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v i)]

private lemma isCompact_of_isClosed_lipschitz_bounded {X : Type*} {d : ℕ}
    [PseudoMetricSpace X] [CompactSpace X] {S : Set C(X, EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_bd : ∃ R : ℝ, ∀ f ∈ S, ∀ z : X, ‖f z‖ ≤ R)
    (hS_lip : ∃ L : ℝ, ∀ f ∈ S, ∀ z₁ z₂ : X, dist (f z₁) (f z₂) ≤ L * dist z₁ z₂) :
    IsCompact S := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X (EuclideanSpace ℝ (Fin d))
  rw [← e.toHomeomorph.isCompact_image]; obtain ⟨R, hR⟩ := hS_bd; obtain ⟨L, hL⟩ := hS_lip
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 R)
    (isCompact_closedBall 0 R) (e '' S) (e.toHomeomorph.isClosed_image.mpr hS_closed)
    (fun _ z ⟨f, hf, hgf⟩ ↦ by simpa [e, ← hgf] using hR f hf z)
    (Metric.equicontinuous_of_continuity_modulus (fun t ↦ L * t)
      (by simpa using (continuous_id.const_mul L).tendsto 0)
      ((↑) : ↥(e '' S) → X → EuclideanSpace ℝ (Fin d)) fun x y g ↦ let ⟨f, hf, hgf⟩ := g.2
        (show dist (g.1 x) (g.1 y) = dist (f x) (f y) by rw [← hgf]; rfl) ▸ hL f hf x y)

private lemma tendsto_integral_of_tendstoUniformly_Icc {a b : ℝ} (hab : a ≤ b)
    {g : ℕ → ℝ → ℝ} {gLim : ℝ → ℝ} (hg : ∀ n, ContinuousOn (g n) (Icc a b))
    (hgLim : ContinuousOn gLim (Icc a b))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Icc a b, |g n r - gLim r| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (fun n ↦ ∫ r in a..x, g n r) atTop (𝓝 (∫ r in a..x, gLim r)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hba : 0 < b - a + 1 := by linarith
  obtain ⟨N, hN⟩ := hunif (ε / (b - a + 1)) (div_pos hε hba); refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : uIcc a x ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hx
  rw [Real.dist_eq, ← intervalIntegral.integral_sub ((hg n).mono hsub).intervalIntegrable
    (hgLim.mono hsub).intervalIntegrable]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
    (f := fun r ↦ g n r - gLim r) (C := ε / (b - a + 1)) fun r hr ↦
      Real.norm_eq_abs _ ▸ hN n hn r (hsub (uIoc_subset_uIcc hr))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.1)] at hbd
  exact hbd.trans_lt (by
    simpa [div_mul_cancel₀ ε hba.ne'] using
      mul_lt_mul_of_pos_left (by linarith [hx.2] : x - a < b - a + 1) (div_pos hε hba))

private lemma hasDerivWithinAt_of_uniform_ftc_limit {a b : ℝ} (hab : a < b)
    {f g : ℕ → ℝ → ℝ} {fLim gLim : ℝ → ℝ} (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hg : ∀ n, ContinuousOn (g n) (Icc a b)) (hgLim : ContinuousOn gLim (Icc a b))
    (hderiv : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (f n) (g n t) (Icc a b) t)
    (hpt : ∀ t ∈ Icc a b, Tendsto (fun n ↦ f n t) atTop (𝓝 (fLim t)))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Icc a b, |g n r - gLim r| ≤ ε) :
    ∀ t ∈ Icc a b, HasDerivWithinAt fLim (gLim t) (Icc a b) t ∧
      derivWithin fLim (Icc a b) t = gLim t := by
  have heq (x) (hx : x ∈ Icc a b) : fLim x = fLim a + ∫ r in a..x, gLim r := by
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    linarith [tendsto_nhds_unique (((hpt x hx).sub (hpt a ⟨le_rfl, hab.le⟩)).congr
      fun n ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hf n).mono hsub)
        (fun r hr ↦ (hderiv n r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hx.2)))
        ((hg n).mono (uIcc_of_le hx.1 ▸ hsub)).intervalIntegrable).symm)
      (tendsto_integral_of_tendstoUniformly_Icc hab.le hg hgLim hunif hx)]
  intro t ht; have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hd := ((intervalIntegral.integral_hasDerivWithinAt_right
    ((hgLim.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ht)).intervalIntegrable)
    (hgLim.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hgLim t ht)).const_add (fLim a)).congr heq (heq t ht)
  exact ⟨hd, hd.derivWithin (uniqueDiffOn_Icc hab t ht)⟩

private lemma rectPt2_of_coe {a b c d : ℝ} (z : DeepOperator.rectBox a b c d) :
    rectPt2 (z.1 0) (z.1 1) = z.1 := by ext i; fin_cases i <;> rfl

private lemma dist_rectPt2_eq {Bν : ℝ} (z₁ z₂ : RBox Bν) :
    dist (rectPt2 (z₁.1 0) (z₁.1 1)) (rectPt2 (z₂.1 0) (z₂.1 1)) = dist z₁ z₂ := by
  rw [rectPt2_of_coe z₁, rectPt2_of_coe z₂, Subtype.dist_eq]

private lemma rectBox_coord_mem_domainRect {Bν : ℝ} (z : RBox Bν) :
    (z.1 0, z.1 1) ∈ domainRect Bν := DeepOperator.mem_rectBox_iff.mp z.2

private noncomputable def extractCoord {Bν : ℝ} {d : ℕ} (F : RMap Bν d) (i : Fin d)
    (x ν : ℝ) : ℝ := by
  classical
  exact if h : rectPt2 x ν ∈ RBox Bν then F ⟨rectPt2 x ν, h⟩ i else 0

private lemma extractCoord_eq_on_rect {Bν : ℝ} {d : ℕ} (F : RMap Bν d) (i : Fin d)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    extractCoord F i x ν = F ⟨rectPt2 x ν, rectPt2_mem_rectBox_iff.mpr ⟨hx, hν⟩⟩ i := by
  classical
  rw [extractCoord.eq_1, dite_eq_left (rectPt2_mem_rectBox_iff.mpr ⟨hx, hν⟩)]

private lemma extractCoord_coe {Bν : ℝ} {d : ℕ} (F : RMap Bν d) (i : Fin d) (z : RBox Bν) :
    extractCoord F i (z.1 0) (z.1 1) = F z i :=
  (extractCoord_eq_on_rect F i (rectBox_coord_mem_domainRect z).1
    (rectBox_coord_mem_domainRect z).2).trans
    (congrArg (fun p : RBox Bν ↦ F p i) (Subtype.ext (rectPt2_of_coe z)))

private lemma coord_eq_of_extract {Bν : ℝ} {d : ℕ} (F₁ F₂ : RMap Bν d) (i : Fin d)
    (z : RBox Bν) (h : extractCoord F₁ i (z.1 0) (z.1 1) = extractCoord F₂ i (z.1 0) (z.1 1)) :
    F₁ z i = F₂ z i := (extractCoord_coe F₁ i z).symm.trans (h.trans (extractCoord_coe F₂ i z))

private lemma extractCoord_eq_of_eq {Bν : ℝ} {d : ℕ} (F : RMap Bν d) (i : Fin d)
    (g : ℝ → ℝ → ℝ) (h : ∀ z : RBox Bν, F z i = g (z.1 0) (z.1 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, extractCoord F i x ν = g x ν :=
  fun _ hx _ hν ↦ (extractCoord_eq_on_rect F i hx hν).trans (h _)

private lemma extractCoord_continuousOn {Bν : ℝ} {d : ℕ} (F : RMap Bν d) (i : Fin d) :
    ContinuousOn (Function.uncurry (extractCoord F i)) (domainRect Bν) := by
  rw [continuousOn_iff_continuous_domRestrict, show (domainRect Bν : Set (ℝ × ℝ)).domRestrict
      (Function.uncurry (extractCoord F i)) = fun p ↦
        F ⟨rectPt2 p.1.1 p.1.2, rectPt2_mem_rectBox_iff.mpr p.2⟩ i from
      funext fun ⟨⟨_, _⟩, hm⟩ ↦ extractCoord_eq_on_rect F i hm.1 hm.2]
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (F.continuous.comp
    (Continuous.subtype_mk (contDiff_rectPt2.continuous.comp continuous_subtype_val) _))

private lemma backsteppingKernel_congr_rect {Bν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (hβ₁ : ContinuousOn (Function.uncurry β₁) (domainRect Bν))
    (hβ₂ : ContinuousOn (Function.uncurry β₂) (domainRect Bν))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, β₁ x ν = β₂ x ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    backsteppingKernel β₁ x ν = backsteppingKernel β₂ x ν :=
  backsteppingKernel_unique hβ₂ hν
    (slice_left_continuousOn (backsteppingKernel_continuousOn hβ₁) hν)
    (fun ξ hξ ↦ by
      rw [backsteppingKernel_eq hβ₁ hξ hν, heq ξ hξ ν hν]
      exact congrArg _ (intervalIntegral.integral_congr fun y hy ↦
        heq (ξ - y) (sub_mem_Icc hξ (uIcc_of_le hξ.1 ▸ hy)) ν hν ▸ rfl)) x hx

private lemma dx_congr_rect {Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, f₁ x ν = f₂ x ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) : dx f₁ x ν = dx f₂ x ν :=
  dx_apply f₁ x ν ▸ dx_apply f₂ x ν ▸ derivWithin_congr (fun _ hξ ↦ heq _ hξ ν hν) (heq x hx ν hν)

private lemma dnu_congr_rect {Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, f₁ x ν = f₂ x ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) : dnu Bν f₁ x ν = dnu Bν f₂ x ν :=
  dnu_apply Bν f₁ x ν ▸ dnu_apply Bν f₂ x ν ▸
    derivWithin_congr (fun _ hη ↦ heq x hx _ hη) (heq x hx ν hν)

private lemma dxnu_congr_rect {Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, f₁ x ν = f₂ x ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dxnu Bν f₁ x ν = dxnu Bν f₂ x ν :=
  dxnu_apply Bν f₁ x ν ▸ dxnu_apply Bν f₂ x ν ▸
    derivWithin_congr (fun _ hη ↦ dx_congr_rect heq hx hη) (dx_congr_rect heq hx hν)

private lemma isLipschitzOnRect_congr {K Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, f₁ x ν = f₂ x ν)
    (hf : IsLipschitzOnRect K Bν f₂) : IsLipschitzOnRect K Bν f₁ :=
  fun _ hx₁ _ hν₁ _ hx₂ _ hν₂ ↦ heq _ hx₁ _ hν₁ ▸ heq _ hx₂ _ hν₂ ▸ hf _ hx₁ _ hν₁ _ hx₂ _ hν₂

private lemma isAdmissibleGainC01_congr {K Bν Bβ Bβν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (hβ₁ : ContinuousOn (Function.uncurry β₁) (domainRect Bν))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, β₁ x ν = β₂ x ν)
    (hadm : IsAdmissibleGainC01 K Bν Bβ Bβν β₂) : IsAdmissibleGainC01 K Bν Bβ Bβν β₁ :=
  have h := isAdmissibleGainC01_iff.mp hadm
  have hd (x) (hx : x ∈ Icc (0 : ℝ) 1) (ν) (hν : ν ∈ Icc (-Bν) Bν) := dnu_congr_rect heq hx hν
  isAdmissibleGainC01_iff.mpr ⟨hβ₁, h.2.1.congr (fun ⟨x, ν⟩ hp ↦ hd x hp.1 ν hp.2),
    fun x hx ν hν ↦ ((h.2.2.1 x hx ν hν).congr (fun η hη ↦ heq x hx η hη)
      (heq x hx ν hν)).congr_deriv (hd x hx ν hν).symm,
    fun x hx ν hν ↦ heq x hx ν hν ▸ hd x hx ν hν ▸ h.2.2.2.1 x hx ν hν,
    isLipschitzOnRect_congr heq h.2.2.2.2.1, isLipschitzOnRect_congr hd h.2.2.2.2.2⟩

private lemma isAdmissibleGainFull_congr {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (hβ₁ : ContinuousOn (Function.uncurry β₁) (domainRect Bν))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, β₁ x ν = β₂ x ν)
    (hadm : IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β₂) :
    IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β₁ :=
  have hc := isAdmissibleGainC01_iff.mp (isAdmissibleGainC01_congr hβ₁ heq hadm.toC01)
  have hdx (x) (hx : x ∈ Icc (0 : ℝ) 1) (ν) (hν : ν ∈ Icc (-Bν) Bν) := dx_congr_rect heq hx hν
  have hxn (x) (hx : x ∈ Icc (0 : ℝ) 1) (ν) (hν : ν ∈ Icc (-Bν) Bν) := dxnu_congr_rect heq hx hν
  ⟨⟨⟨hc.1, hadm.1.1.2.1.congr (fun ⟨x, ν⟩ hp ↦ hdx x hp.1 ν hp.2), hc.2.1,
    hadm.1.1.2.2.2.1.congr (fun ⟨x, ν⟩ hp ↦ hxn x hp.1 ν hp.2),
    fun x hx ν hν ↦ ((hadm.1.1.2.2.2.2.1 x hx ν hν).congr (fun ξ hξ ↦ heq ξ hξ ν hν)
      (heq x hx ν hν)).congr_deriv (hdx x hx ν hν).symm, hc.2.2.1,
    fun x hx ν hν ↦ ((hadm.1.1.2.2.2.2.2.2 x hx ν hν).congr (fun η hη ↦ hdx x hx η hη)
      (hdx x hx ν hν)).congr_deriv (hxn x hx ν hν).symm⟩,
    fun x hx ν hν ↦ hdx x hx ν hν ▸ hxn x hx ν hν ▸ ⟨(hc.2.2.2.1 x hx ν hν).1,
      (hc.2.2.2.1 x hx ν hν).2, (hadm.1.2 x hx ν hν).2.2.1, (hadm.1.2 x hx ν hν).2.2.2⟩⟩,
    hc.2.2.2.2.1, hc.2.2.2.2.2,
    isLipschitzOnRect_congr hdx hadm.2.2.2.1, isLipschitzOnRect_congr hxn hadm.2.2.2.2⟩

private lemma coord_sub_abs_le_dist {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {d : ℕ}
    (F₁ F₂ : C(X, EuclideanSpace ℝ (Fin d))) (i : Fin d) (z : X) :
    |F₁ z i - F₂ z i| ≤ dist F₁ F₂ :=
  (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le (F₁ z - F₂ z) i).trans_eq
    (dist_eq_norm (F₁ z) (F₂ z)).symm).trans (ContinuousMap.dist_apply_le_dist z)

private lemma rectSupNorm_extract_sub_le {Bν : ℝ} (hBν : 0 ≤ Bν) {d : ℕ} [CompactSpace (RBox Bν)]
    (F₁ F₂ : RMap Bν d) (i : Fin d) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, g₁ x ν = extractCoord F₁ i x ν)
    (hg₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, g₂ x ν = extractCoord F₂ i x ν) :
    rectSupNorm Bν (fun x ν ↦ g₁ x ν - g₂ x ν) ≤ dist F₁ F₂ :=
  rectSupNorm_le hBν fun x hx ν hν ↦ by
    rw [hg₁ x hx ν hν, hg₂ x hx ν hν, extractCoord_eq_on_rect F₁ i hx hν,
      extractCoord_eq_on_rect F₂ i hx hν]
    exact coord_sub_abs_le_dist F₁ F₂ i ⟨rectPt2 x ν, rectPt2_mem_rectBox_iff.mpr ⟨hx, hν⟩⟩

private lemma coord_tendsto_of_tendsto {Bν : ℝ} {d : ℕ} [CompactSpace (RBox Bν)]
    {Fn : ℕ → RMap Bν d} {FLim : RMap Bν d} (hLim : Tendsto Fn atTop (𝓝 FLim)) :
    (∀ i : Fin d, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |extractCoord (Fn n) i x ν - extractCoord FLim i x ν| ≤ ε) ∧
    (∀ i : Fin d, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      Tendsto (fun n ↦ extractCoord (Fn n) i x ν) atTop (𝓝 (extractCoord FLim i x ν))) :=
  have hu (i : Fin d) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ ν ∈ Icc (-Bν) Bν, |extractCoord (Fn n) i x ν - extractCoord FLim i x ν| ≤ ε :=
    let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLim ε hε
    ⟨N, fun n hn x hx ν hν ↦ by
      rw [extractCoord_eq_on_rect (Fn n) i hx hν, extractCoord_eq_on_rect FLim i hx hν]
      exact (coord_sub_abs_le_dist (Fn n) FLim i
        ⟨rectPt2 x ν, rectPt2_mem_rectBox_iff.mpr ⟨hx, hν⟩⟩).trans (hN n hn).le⟩
  ⟨hu, fun i x hx ν hν ↦ Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := hu i (ε / 2) (half_pos hε)
    ⟨N, fun n hn ↦ (hN n hn x hx ν hν).trans_lt (half_lt_self hε)⟩⟩

private lemma coord_bound_lip_of_seq {Bν K B : ℝ} {d : ℕ} {Fn : ℕ → RMap Bν d} {FLim : RMap Bν d}
    (hpt : ∀ i : Fin d, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      Tendsto (fun n ↦ extractCoord (Fn n) i x ν) atTop (𝓝 (extractCoord FLim i x ν)))
    (i : Fin d) {gn : ℕ → ℝ → ℝ → ℝ} {gLim : ℝ → ℝ → ℝ}
    (hgn : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, gn n x ν = extractCoord (Fn n) i x ν)
    (hgLim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, gLim x ν = extractCoord FLim i x ν)
    (hbn : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |gn n x ν| ≤ B)
    (hln : ∀ n, IsLipschitzOnRect K Bν (gn n)) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |gLim x ν| ≤ B) ∧ IsLipschitzOnRect K Bν gLim :=
  ⟨fun x hx ν hν ↦ (hgLim x hx ν hν).symm ▸ le_of_tendsto (hpt i x hx ν hν).abs
      (Eventually.of_forall fun n ↦ hgn n x hx ν hν ▸ hbn n x hx ν hν),
    fun x₁ hx₁ ν₁ hν₁ x₂ hx₂ ν₂ hν₂ ↦ (hgLim x₁ hx₁ ν₁ hν₁).symm ▸ (hgLim x₂ hx₂ ν₂ hν₂).symm ▸
      le_of_tendsto ((hpt i x₁ hx₁ ν₁ hν₁).sub (hpt i x₂ hx₂ ν₂ hν₂)).abs
      (Eventually.of_forall fun n ↦ hgn n x₁ hx₁ ν₁ hν₁ ▸ hgn n x₂ hx₂ ν₂ hν₂ ▸
        hln n x₁ hx₁ ν₁ hν₁ x₂ hx₂ ν₂ hν₂)⟩

private lemma hasDerivWithinAt_nu_of_seq_limit {Bν : ℝ} (hBν : 0 < Bν) {d : ℕ}
    {Fn : ℕ → RMap Bν d} {FLim : RMap Bν d}
    (hunif : ∀ i : Fin d, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |extractCoord (Fn n) i x ν - extractCoord FLim i x ν| ≤ ε)
    (hpt : ∀ i : Fin d, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      Tendsto (fun n ↦ extractCoord (Fn n) i x ν) atTop (𝓝 (extractCoord FLim i x ν)))
    (j k : Fin d) (hd_seq : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ extractCoord (Fn n) j x η)
        (extractCoord (Fn n) k x ν) (Icc (-Bν) Bν) ν) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ extractCoord FLim j x η)
        (extractCoord FLim k x ν) (Icc (-Bν) Bν) ν ∧
        derivWithin (fun η ↦ extractCoord FLim j x η) (Icc (-Bν) Bν) ν =
          extractCoord FLim k x ν := fun x hx ν hν ↦
  let sl (G : RMap Bν d) (c : Fin d) := (extractCoord_continuousOn G c).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hη ↦ ⟨hx, hη⟩
  hasDerivWithinAt_of_uniform_ftc_limit (neg_lt_self hBν) (fun n ↦ sl (Fn n) j)
    (fun n ↦ sl (Fn n) k) (sl FLim k) (fun n t ht ↦ hd_seq n x hx t ht)
    (fun t ht ↦ hpt j x hx t ht)
    (fun ε hε ↦ let ⟨N, hN⟩ := hunif k ε hε; ⟨N, fun n hn r hr ↦ hN n hn x hx r hr⟩) ν hν

private noncomputable def proj0 {Bν : ℝ} {d : ℕ} [NeZero d] (F : RMap Bν d) : RMap Bν 1 :=
  ⟨fun z ↦ WithLp.toLp 2 ![F z 0], (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    exact ((continuous_apply (0 : Fin d)).comp (PiLp.continuous_ofLp 2 _)).comp F.continuous)⟩

@[simp] private lemma proj0_apply {Bν : ℝ} {d : ℕ} [NeZero d] (F : RMap Bν d) (z : RBox Bν) :
    proj0 F z = WithLp.toLp 2 ![F z 0] := rfl

private lemma continuous_proj0 {Bν : ℝ} {d : ℕ} [NeZero d] [CompactSpace (RBox Bν)] :
    Continuous (proj0 (Bν := Bν) (d := d)) :=
  Metric.continuous_iff.mpr fun F ε hε ↦ ⟨ε, hε, fun G hGF ↦
    (ContinuousMap.dist_lt_iff hε).2 fun z ↦ by
      rw [dist_eq_norm, show proj0 G z - proj0 F z = WithLp.toLp 2 ![G z 0 - F z 0] from by
        ext i; fin_cases i; rfl, norm_toLp_fin1]
      exact (coord_sub_abs_le_dist G F 0 z).trans_lt hGF⟩

private lemma proj0_injOn_of_eq {Bν : ℝ} {d : ℕ} [NeZero d] {S : Set (RMap Bν d)}
    (hdet : ∀ F₁ ∈ S, ∀ F₂ ∈ S, (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      extractCoord F₁ 0 x ν = extractCoord F₂ 0 x ν) → F₁ = F₂) :
    Set.InjOn (proj0 (Bν := Bν) (d := d)) S := fun F₁ h₁ F₂ h₂ hpeq ↦
  hdet F₁ h₁ F₂ h₂ fun x hx ν hν ↦ by
    rw [extractCoord_eq_on_rect F₁ 0 hx hν, extractCoord_eq_on_rect F₂ 0 hx hν]
    exact congrArg (fun f : RMap Bν 1 ↦ f ⟨rectPt2 x ν, rectPt2_mem_rectBox_iff.mpr ⟨hx, hν⟩⟩ 0)
      hpeq

private lemma exists_homeo_proj0_of_compact {Bν : ℝ} {d : ℕ} [NeZero d] [CompactSpace (RBox Bν)]
    {S : Set (RMap Bν d)} (hS : IsCompact S) (hinj : Set.InjOn (proj0 (Bν := Bν) (d := d)) S) :
    ∃ inv : RMap Bν 1 → RMap Bν d, (∀ F ∈ S, inv (proj0 F) = F) ∧
      (∀ u ∈ proj0 '' S, inv u ∈ S ∧ proj0 (inv u) = u) ∧ ContinuousOn inv (proj0 '' S) := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS; let φ := proj0 (Bν := Bν) (d := d)
  let hH : S ≃ₜ (φ '' S) := (Continuous.subtype_mk (continuous_proj0.comp continuous_subtype_val)
    _).homeoOfEquivCompactToT2 (f :=
      { toFun := fun a ↦ ⟨φ a.1, ⟨a.1, a.2, rfl⟩⟩
        invFun := fun b ↦ ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
        left_inv := fun a ↦
          have h : φ a.1 ∈ φ '' S := ⟨a.1, a.2, rfl⟩
          Subtype.ext (hinj (Classical.choose_spec h).1 a.2 (Classical.choose_spec h).2)
        right_inv := fun b ↦ Subtype.ext (Classical.choose_spec b.2).2 })
  let inv : RMap Bν 1 → RMap Bν d :=
    Function.extend Subtype.val (fun b : (φ '' S) ↦ (hH.symm b).1) 0
  have hinv_eq (b : (φ '' S)) : inv b.1 = (hH.symm b).1 :=
    Subtype.val_injective.extend_apply (fun x : (φ '' S) ↦ (hH.symm x).1) 0 b
  refine ⟨inv, fun a ha ↦ hinv_eq ⟨φ a, a, ha, rfl⟩ ▸ congrArg Subtype.val
      (hH.symm_apply_apply ⟨a, ha⟩),
    fun b hb ↦ hinv_eq ⟨b, hb⟩ ▸ ⟨(hH.symm ⟨b, hb⟩).2,
      congrArg Subtype.val (hH.apply_symm_apply ⟨b, hb⟩)⟩, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict, show (φ '' S).domRestrict inv =
    fun b : (φ '' S) ↦ (hH.symm b).1 from funext hinv_eq]
  exact continuous_subtype_val.comp hH.symm.continuous

private lemma continuous_rectBox_comp {Bν : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (domainRect Bν)) :
    Continuous (fun z : RBox Bν ↦ g (z.1 0) (z.1 1)) :=
  have h := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_subtype_val
  hg.comp_continuous (((continuous_apply 0).comp h).prodMk ((continuous_apply 1).comp h))
    rectBox_coord_mem_domainRect

private noncomputable def rectOp {Bν : ℝ} {d : ℕ} [NeZero d] (S : Set (RMap Bν d))
    (kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hcont : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν))
    (F : RMap Bν d) : C(RBox Bν, ℝ) := by
  classical
  exact if hF : F ∈ S then ⟨fun z ↦ kOp (extractCoord F 0) (z.1 0) (z.1 1),
    continuous_rectBox_comp (hcont F hF)⟩ else 0

private lemma rectOp_apply_mem {Bν : ℝ} {d : ℕ} [NeZero d] {S : Set (RMap Bν d)}
    {kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hcont : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν))
    {F : RMap Bν d} (hF : F ∈ S) (z : RBox Bν) :
    rectOp S kOp hcont F z = kOp (extractCoord F 0) (z.1 0) (z.1 1) := by
  classical
  rw [rectOp.eq_1]; split_ifs; rfl

private lemma extend_rectOp_eq {Bν : ℝ} {d : ℕ} [NeZero d] {S : Set (RMap Bν d)}
    {inv : RMap Bν 1 → RMap Bν d} {kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hc : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν))
    {u : RMap Bν 1} (hm : inv u ∈ S) {ξ η : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1)
    (hη : η ∈ Icc (-Bν) Bν) :
    Function.extend Subtype.val (⇑(rectOp S kOp hc (inv u)))
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (WithLp.toLp 2 ![ξ, η]) =
      kOp (extractCoord (inv u) 0) ξ η :=
  let z : RBox Bν := ⟨rectPt2 ξ η, rectPt2_mem_rectBox_iff.mpr ⟨hξ, hη⟩⟩
  (Subtype.val_injective.extend_apply (⇑(rectOp S kOp hc (inv u))) 0 z).trans
    (rectOp_apply_mem hc hm z)

private lemma continuousOn_rectOp_comp {Bν : ℝ} {d : ℕ} [NeZero d] [CompactSpace (RBox Bν)]
    {S : Set (RMap Bν d)} {U₀ : Set (RMap Bν 1)} {inv : RMap Bν 1 → RMap Bν d}
    (hinv : ContinuousOn inv U₀) (hmaps : MapsTo inv U₀ S) (kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hcont : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν))
    {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ F₁ ∈ S, ∀ F₂ ∈ S, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |kOp (extractCoord F₁ 0) x ν - kOp (extractCoord F₂ 0) x ν| ≤ C * dist F₁ F₂) :
    ContinuousOn (rectOp S kOp hcont ∘ inv) U₀ := by
  refine (Metric.continuousOn_iff.mpr fun F₁ hF₁ η hη ↦
    ⟨η / (C + 1), div_pos hη (by linarith), fun F₂ hF₂ hdist ↦ ?_⟩).comp hinv hmaps
  exact ((ContinuousMap.dist_le (mul_nonneg hC dist_nonneg)).2 fun z ↦ by
    have hz := rectBox_coord_mem_domainRect z
    rw [Real.dist_eq, rectOp_apply_mem hcont hF₂, rectOp_apply_mem hcont hF₁]
    exact hlip F₂ hF₂ F₁ hF₁ (z.1 0) hz.1 (z.1 1) hz.2).trans_lt
    ((mul_le_mul_of_nonneg_left hdist.le hC).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < C + 1)]; nlinarith))

private lemma hasDerivWithinAt_nu_rectOp {Bν : ℝ} {d : ℕ} [NeZero d]
    {S : Set (RMap Bν d)} {U₀ : Set (RMap Bν 1)} {inv : RMap Bν 1 → RMap Bν d}
    (hmaps : MapsTo inv U₀ S) (kOp0 kOp1 : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (h0c : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp0 (extractCoord F 0))) (domainRect Bν))
    (h1c : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp1 (extractCoord F 0))) (domainRect Bν))
    (hd : ∀ F ∈ S, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kOp0 (extractCoord F 0) x η)
        (kOp1 (extractCoord F 0) x ν) (Icc (-Bν) Bν) ν) :
    ∀ u ∈ U₀, ∀ (x) (hx : x ∈ Icc (0 : ℝ) 1) (ν) (hν : ν ∈ Icc (-Bν) Bν),
      HasDerivWithinAt (fun η ↦ Function.extend Subtype.val
          (⇑((rectOp S kOp0 h0c ∘ inv) u)) 0 (WithLp.toLp 2 ![x, η]))
        ((rectOp S kOp1 h1c ∘ inv) u ⟨WithLp.toLp 2 ![x, ν],
          DeepOperator.mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc (-Bν) Bν) ν := fun _ hu x hx ν hν ↦
  (rectOp_apply_mem h1c (hmaps hu) _).symm ▸ (hd _ (hmaps hu) x hx ν hν).congr
    (fun _ hη ↦ extend_rectOp_eq h0c (hmaps hu) hx hη) (extend_rectOp_eq h0c (hmaps hu) hx hν)

private lemma rectOp_inv_apply {Bν : ℝ} {d : ℕ} [NeZero d] {S : Set (RMap Bν d)}
    {inv : RMap Bν 1 → RMap Bν d} {kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {hc : ∀ F ∈ S, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν)}
    {F : RMap Bν d} (hF : F ∈ S) (hinv : inv (proj0 F) = F) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    (rectOp S kOp hc ∘ inv) (proj0 F) ⟨WithLp.toLp 2 ![x, ν],
        DeepOperator.mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩ =
      kOp (extractCoord F 0) x ν :=
  (congrArg (fun G ↦ rectOp S kOp hc G _) hinv).trans (rectOp_apply_mem hc hF _)

private lemma evalScalar_proj0_eq {Bν : ℝ} {d m p : ℕ} [NeZero d]
    (sensors : Fin m → EuclideanSpace ℝ (Fin 2)) (hsens : ∀ k, sensors k ∈ RBox Bν)
    (D : DeepOperator.DeepONet (m * 1) 2 1 p) (F : RMap Bν d) (β : ℝ → ℝ → ℝ)
    (hF0 : ∀ z : RBox Bν, F z 0 = β (z.1 0) (z.1 1)) (ξ η : ℝ) :
    D.evalScalar Real.tanh (DeepOperator.sensorEncode sensors
        (Function.extend Subtype.val (⇑(proj0 F)) 0)) (WithLp.toLp 2 ![ξ, η]) =
      evalDeepONetKernel sensors D β ξ η :=
  (congrArg (fun enc ↦ D.evalScalar Real.tanh enc (WithLp.toLp 2 ![ξ, η])) <| by
    rw [DeepOperator.sensorEncode_eq_iff]; intro k
    simpa [proj0_apply, hF0 ⟨sensors k, hsens k⟩] using
      Subtype.val_injective.extend_apply (⇑(proj0 F)) 0 ⟨sensors k, hsens k⟩).trans
    (evalDeepONetKernel_apply sensors D β ξ η).symm

private lemma sub_lt_of_approx_eq {a b c d ε : ℝ} (h : |b - a| < ε) (h1 : a = c) (h2 : d = b) :
    |c - d| < ε := h1 ▸ h2 ▸ abs_sub_comm b a ▸ h

private lemma backsteppingKernel_extractCoord_eq {Bν : ℝ} {d : ℕ} [NeZero d] (F : RMap Bν d)
    {β : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hF0 : ∀ z : RBox Bν, F z 0 = β (z.1 0) (z.1 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      backsteppingKernel (extractCoord F 0) x ν = backsteppingKernel β x ν := fun _ hx _ hν ↦
  backsteppingKernel_congr_rect (extractCoord_continuousOn F 0) hβ
    (extractCoord_eq_of_eq F 0 β hF0) hx hν

private def fullGainSet (K Bν Bβ Bβν Bβx Bβxν : ℝ) : Set (RMap Bν 4) :=
  {F | ∃ β, IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β ∧
    ∀ z : RBox Bν, F z = WithLp.toLp 2 ![β (z.1 0) (z.1 1), dnu Bν β (z.1 0) (z.1 1),
      dx β (z.1 0) (z.1 1), dxnu Bν β (z.1 0) (z.1 1)]}

private def c01GainSet (K Bν Bβ Bβν : ℝ) : Set (RMap Bν 2) :=
  {F | ∃ β, IsAdmissibleGainC01 K Bν Bβ Bβν β ∧
    ∀ z : RBox Bν, F z = WithLp.toLp 2 ![β (z.1 0) (z.1 1), dnu Bν β (z.1 0) (z.1 1)]}

private lemma extract_mem_full {K Bν Bβ Bβν Bβx Bβxν : ℝ} {F : RMap Bν 4}
    (hF : F ∈ fullGainSet K Bν Bβ Bβν Bβx Bβxν) :
    IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν (extractCoord F 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        dnu Bν (extractCoord F 0) x ν = extractCoord F 1 x ν ∧
        dx (extractCoord F 0) x ν = extractCoord F 2 x ν ∧
        dxnu Bν (extractCoord F 0) x ν = extractCoord F 3 x ν :=
  let ⟨β, hadm, hFeq⟩ := hF
  have heq := extractCoord_eq_of_eq F 0 β fun z ↦ by rw [hFeq z]; rfl
  ⟨isAdmissibleGainFull_congr (extractCoord_continuousOn F 0) heq hadm, fun x hx ν hν ↦ by
    simp only [dnu_congr_rect heq hx hν, dx_congr_rect heq hx hν, dxnu_congr_rect heq hx hν,
      extractCoord_eq_on_rect F _ hx hν, hFeq]; exact ⟨rfl, rfl, rfl⟩⟩

private lemma extract_mem_c01 {K Bν Bβ Bβν : ℝ} {F : RMap Bν 2}
    (hF : F ∈ c01GainSet K Bν Bβ Bβν) :
    IsAdmissibleGainC01 K Bν Bβ Bβν (extractCoord F 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        dnu Bν (extractCoord F 0) x ν = extractCoord F 1 x ν :=
  let ⟨β, hadm, hFeq⟩ := hF
  have heq := extractCoord_eq_of_eq F 0 β fun z ↦ by rw [hFeq z]; rfl
  ⟨isAdmissibleGainC01_congr (extractCoord_continuousOn F 0) heq hadm, fun x hx ν hν ↦ by
    simp only [dnu_congr_rect heq hx hν, extractCoord_eq_on_rect F 1 hx hν, hFeq]; rfl⟩

private lemma isClosed_c01Limit {K Bν Bβ Bβν : ℝ} (hBν : 0 < Bν) {d : ℕ} [NeZero d]
    [CompactSpace (RBox Bν)] {Fn : ℕ → RMap Bν d} {FLim : RMap Bν d}
    (hLim : Tendsto Fn atTop (𝓝 FLim)) (j1 : Fin d)
    (hseq : ∀ n, IsAdmissibleGainC01 K Bν Bβ Bβν (extractCoord (Fn n) 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        dnu Bν (extractCoord (Fn n) 0) x ν = extractCoord (Fn n) j1 x ν) :
    IsAdmissibleGainC01 K Bν Bβ Bβν (extractCoord FLim 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun η ↦ extractCoord FLim 0 x η)
          (extractCoord FLim j1 x ν) (Icc (-Bν) Bν) ν ∧
        dnu Bν (extractCoord FLim 0) x ν = extractCoord FLim j1 x ν := by
  obtain ⟨hunif, hpt⟩ := coord_tendsto_of_tendsto hLim
  have hadm (n) := isAdmissibleGainC01_iff.mp (hseq n).1
  have hdnu := hasDerivWithinAt_nu_of_seq_limit hBν hunif hpt 0 j1 fun n x hx t ht ↦
    ((hadm n).2.2.1 x hx t ht).congr_deriv ((hseq n).2 x hx t ht)
  have heq {x ν} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :=
    dnu_apply Bν (extractCoord FLim 0) x ν ▸ (hdnu x hx ν hν).2
  obtain ⟨hb0, hl0⟩ := coord_bound_lip_of_seq hpt 0 (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun n x hx ν hν ↦ ((hadm n).2.2.2.1 x hx ν hν).1) (fun n ↦ (hadm n).2.2.2.2.1)
  obtain ⟨hb1, hl1⟩ := coord_bound_lip_of_seq hpt j1 (fun n _ hx _ hν ↦ (hseq n).2 _ hx _ hν)
    (fun _ hx _ hν ↦ heq hx hν) (fun n x hx ν hν ↦ ((hadm n).2.2.2.1 x hx ν hν).2)
    (fun n ↦ (hadm n).2.2.2.2.2)
  exact ⟨isAdmissibleGainC01_iff.mpr ⟨extractCoord_continuousOn FLim 0,
      (extractCoord_continuousOn FLim j1).congr fun _ hp ↦ heq hp.1 hp.2,
      fun x hx ν hν ↦ (heq hx hν).symm ▸ (hdnu x hx ν hν).1,
      fun x hx ν hν ↦ ⟨hb0 x hx ν hν, hb1 x hx ν hν⟩, hl0, hl1⟩,
    fun x hx ν hν ↦ ⟨(hdnu x hx ν hν).1, heq hx hν⟩⟩

private lemma isCompact_fullGainSet {K Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    [CompactSpace (RBox Bν)] : IsCompact (fullGainSet K Bν Bβ Bβν Bβx Bβxν) := by
  refine isCompact_of_isClosed_lipschitz_bounded (IsSeqClosed.isClosed fun Fn FLim hFn hLim ↦ ?_)
    ⟨Bβ + Bβν + Bβx + Bβxν, fun F ⟨_, hadm, hFeq⟩ z ↦ by
      have hz := rectBox_coord_mem_domainRect z; have hb := hadm.1.2 (z.1 0) hz.1 (z.1 1) hz.2
      refine (euclid_norm_le_sum_abs (F z)).trans ?_; rw [Fin.sum_univ_four, hFeq z]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩
    ⟨4 * K, fun F ⟨_, hadm, hFeq⟩ z₁ z₂ ↦ by
      have h₁ := rectBox_coord_mem_domainRect z₁; have h₂ := rectBox_coord_mem_domainRect z₂
      rw [dist_eq_norm]; refine (euclid_norm_le_sum_abs (F z₁ - F z₂)).trans ?_
      rw [Fin.sum_univ_four, hFeq z₁, hFeq z₂]; have hd := dist_rectPt2_eq z₁ z₂
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hd ▸ hadm.2.1 _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2, hd ▸ hadm.2.2.1 _ h₁.1 _ h₁.2 _ h₂.1
        _ h₂.2, hd ▸ hadm.2.2.2.1 _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2,
        hd ▸ hadm.2.2.2.2 _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2]⟩
  obtain ⟨hunif, hpt⟩ := coord_tendsto_of_tendsto hLim
  have hex (n) := extract_mem_full (hFn n)
  obtain ⟨hc01, hdnu_lim⟩ := isClosed_c01Limit hBν hLim 1
    fun n ↦ ⟨(hex n).1.toC01, fun x hx ν hν ↦ ((hex n).2 x hx ν hν).1⟩
  have hc01' := isAdmissibleGainC01_iff.mp hc01; let f0 := extractCoord FLim 0
  have hdx_lim (ν) (hν : ν ∈ Icc (-Bν) Bν) := hasDerivWithinAt_of_uniform_ftc_limit zero_lt_one
    (fun n ↦ slice_left_continuousOn (extractCoord_continuousOn (Fn n) 0) hν)
    (fun n ↦ slice_left_continuousOn (extractCoord_continuousOn (Fn n) 2) hν)
    (slice_left_continuousOn (extractCoord_continuousOn FLim 2) hν)
    (fun n t ht ↦ ((hex n).1.1.1.2.2.2.2.1 t ht ν hν).congr_deriv ((hex n).2 t ht ν hν).2.1)
    (fun t ht ↦ hpt 0 t ht ν hν)
    (fun ε hε ↦ let ⟨N, hN⟩ := hunif 2 ε hε; ⟨N, fun n hn r hr ↦ hN n hn r hr ν hν⟩)
  have hdx_eq {x ν} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :=
    dx_apply f0 x ν ▸ (hdx_lim ν hν x hx).2
  have hd3 := hasDerivWithinAt_nu_of_seq_limit hBν hunif hpt 2 3 fun n x hx t ht ↦
    ((hex n).1.1.1.2.2.2.2.2.2 x hx t ht).congr
      (fun η hη ↦ ((hex n).2 x hx η hη).2.1.symm) ((hex n).2 x hx t ht).2.1.symm
      |>.congr_deriv ((hex n).2 x hx t ht).2.2
  have hdxnu_eq {x ν} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :=
    dxnu_apply Bν f0 x ν ▸ derivWithin_congr (fun _ hη ↦ hdx_eq hx hη) (hdx_eq hx hν) ▸
      (hd3 x hx ν hν).2
  obtain ⟨hb2, hl2⟩ := coord_bound_lip_of_seq hpt 2 (fun n _ hx _ hν ↦ ((hex n).2 _ hx _ hν).2.1)
    (fun _ hx _ hν ↦ hdx_eq hx hν) (fun n _ hx _ hν ↦ ((hex n).1.1.2 _ hx _ hν).2.2.1)
    fun n ↦ (hex n).1.2.2.2.1
  obtain ⟨hb3, hl3⟩ := coord_bound_lip_of_seq hpt 3 (fun n _ hx _ hν ↦ ((hex n).2 _ hx _ hν).2.2)
    (fun _ hx _ hν ↦ hdxnu_eq hx hν) (fun n _ hx _ hν ↦ ((hex n).1.1.2 _ hx _ hν).2.2.2)
    fun n ↦ (hex n).1.2.2.2.2
  refine ⟨f0, ⟨⟨⟨hc01'.1, (extractCoord_continuousOn FLim 2).congr fun _ hp ↦ hdx_eq hp.1 hp.2,
    hc01'.2.1, (extractCoord_continuousOn FLim 3).congr fun _ hp ↦ hdxnu_eq hp.1 hp.2,
    fun x hx ν hν ↦ (hdx_eq hx hν).symm ▸ (hdx_lim ν hν x hx).1, hc01'.2.2.1,
    fun x hx ν hν ↦ (hdxnu_eq hx hν).symm ▸ (hd3 x hx ν hν).1.congr
      (fun _ hη ↦ hdx_eq hx hη) (hdx_eq hx hν)⟩,
    fun x hx ν hν ↦ ⟨(hc01'.2.2.2.1 x hx ν hν).1, (hc01'.2.2.2.1 x hx ν hν).2,
      hb2 x hx ν hν, hb3 x hx ν hν⟩⟩, hc01'.2.2.2.2.1, hc01'.2.2.2.2.2, hl2, hl3⟩,
    fun z ↦ by
      have hz := rectBox_coord_mem_domainRect z; ext i
      fin_cases i <;> [skip; rw [(hdnu_lim (z.1 0) hz.1 (z.1 1) hz.2).2];
        rw [hdx_eq hz.1 hz.2]; rw [hdxnu_eq hz.1 hz.2]] <;>
        exact (extractCoord_coe FLim _ z).symm⟩

private lemma isCompact_c01GainSet {K Bν Bβ Bβν : ℝ} (hBν : 0 < Bν) [CompactSpace (RBox Bν)] :
    IsCompact (c01GainSet K Bν Bβ Bβν) := by
  refine isCompact_of_isClosed_lipschitz_bounded (IsSeqClosed.isClosed fun Fn FLim hFn hLim ↦ ?_)
    ⟨Bβ + Bβν, fun F ⟨_, hadm, hFeq⟩ z ↦ by
      have hz := rectBox_coord_mem_domainRect z
      have hb := (isAdmissibleGainC01_iff.mp hadm).2.2.2.1 (z.1 0) hz.1 (z.1 1) hz.2
      refine (euclid_norm_le_sum_abs (F z)).trans ?_; rw [Fin.sum_univ_two, hFeq z]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hb.1, hb.2]⟩
    ⟨2 * K, fun F ⟨_, hadm, hFeq⟩ z₁ z₂ ↦ by
      have h₁ := rectBox_coord_mem_domainRect z₁; have h₂ := rectBox_coord_mem_domainRect z₂
      rw [dist_eq_norm]; refine (euclid_norm_le_sum_abs (F z₁ - F z₂)).trans ?_
      rw [Fin.sum_univ_two, hFeq z₁, hFeq z₂]; have hd := dist_rectPt2_eq z₁ z₂
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hd ▸ (isAdmissibleGainC01_iff.mp hadm).2.2.2.2.1 _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2,
        hd ▸ (isAdmissibleGainC01_iff.mp hadm).2.2.2.2.2 _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2]⟩
  obtain ⟨hadm, hdnu_lim⟩ := isClosed_c01Limit hBν hLim 1 fun n ↦ extract_mem_c01 (hFn n)
  refine ⟨extractCoord FLim 0, hadm, fun z ↦ ?_⟩
  have hz := rectBox_coord_mem_domainRect z; ext i
  fin_cases i <;> [skip; rw [(hdnu_lim (z.1 0) hz.1 (z.1 1) hz.2).2]] <;>
    exact (extractCoord_coe FLim _ z).symm

/-- **Uniform Full-Kernel DeepONet Approximation Theorem** (`\ref{theorem:NO_k}`): uniform
`C^∞` DeepONet approximation of `(k, ∂_ν k, ∂_ν ∂_x k, ∂_x k)` over `IsAdmissibleGainFull`
and `[0, 1] × [-Bν, Bν]`. -/
theorem theorem_NO_k_uniform {K Bν Bβ Bβν Bβx Bβxν : ℝ}
    (_hK : 0 < K) (hBν : 0 < Bν) (hBβ : 0 < Bβ) (_hBβν : 0 < Bβν)
    (_hBβx : 0 < Bβx) (_hBβxν : 0 < Bβxν) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ k, sensors k ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        ∀ β : ℝ → ℝ → ℝ, IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β →
          let k := backsteppingKernel β; let kHat := evalDeepONetKernel sensors D β
          ContDiff ℝ ∞ (Function.uncurry kHat) ∧ HasRectC11Regularity Bν kHat ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
            |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
              |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| < ε := by
  have hX := DeepOperator.isCompact_rectBox 0 1 (-Bν) Bν
  have : CompactSpace (RBox Bν) := isCompact_iff_compactSpace.mp hX
  let S4 := fullGainSet K Bν Bβ Bβν Bβx Bβxν
  have hS4_comp := isCompact_fullGainSet (K := K) (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx)
    (Bβxν := Bβxν) hBν
  obtain ⟨invS4, hinv_left, hinv_right, hinv_cont⟩ := exists_homeo_proj0_of_compact hS4_comp
    (proj0_injOn_of_eq fun F₁ h₁ F₂ h₂ h0 ↦ by
      obtain ⟨_, hc₁⟩ := extract_mem_full h₁; obtain ⟨_, hc₂⟩ := extract_mem_full h₂
      ext z i; have hz := rectBox_coord_mem_domainRect z
      refine coord_eq_of_extract F₁ F₂ i z ?_; fin_cases i
      · exact h0 _ hz.1 _ hz.2
      · exact (hc₁ _ hz.1 _ hz.2).1 ▸ (hc₂ _ hz.1 _ hz.2).1 ▸ dnu_congr_rect h0 hz.1 hz.2
      · exact (hc₁ _ hz.1 _ hz.2).2.1 ▸ (hc₂ _ hz.1 _ hz.2).2.1 ▸ dx_congr_rect h0 hz.1 hz.2
      · exact (hc₁ _ hz.1 _ hz.2).2.2 ▸ (hc₂ _ hz.1 _ hz.2).2.2 ▸ dxnu_congr_rect h0 hz.1 hz.2)
  let U₀ : Set (RMap Bν 1) := proj0 '' S4
  let reg4 (F : RMap Bν 4) (hF : F ∈ S4) :=
    backsteppingKernel_hasRectC11Regularity hBν (extract_mem_full hF).1.1.1
  let h0c F hF := (reg4 F hF).1; let hXc F hF := (reg4 F hF).2.1
  let hNuc F hF := (reg4 F hF).2.2.1; let hXnuc F hF := (reg4 F hF).2.2.2.1
  let L := operatorMLipschitzConst Bβ Bβν Bβx Bβxν
  have hmaps : MapsTo invS4 U₀ S4 := fun u hu ↦ (hinv_right u hu).1
  have hContM (kOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
      (hc : ∀ F ∈ S4, ContinuousOn (Function.uncurry (kOp (extractCoord F 0))) (domainRect Bν))
      (hlip : ∀ F₁ ∈ S4, ∀ F₂ ∈ S4,
        rectSupNorm Bν (fun x ν ↦ kOp (extractCoord F₁ 0) x ν - kOp (extractCoord F₂ 0) x ν) ≤
          L * gainHNorm Bν (fun x ν ↦ extractCoord F₁ 0 x ν - extractCoord F₂ 0 x ν)) :
      ContinuousOn (rectOp S4 kOp hc ∘ invS4) U₀ :=
    continuousOn_rectOp_comp (C := 4 * L) hinv_cont hmaps kOp hc
      (mul_nonneg (by norm_num) (operatorMLipschitzConst_pos hBβ.le).le)
      fun F₁ h₁ F₂ h₂ x hx ν hν ↦ by
        obtain ⟨hadm₁, hc₁⟩ := extract_mem_full h₁
        obtain ⟨hadm₂, hc₂⟩ := extract_mem_full h₂
        have hs := rectSupNorm_extract_sub_le hBν.le F₁ F₂
        refine (abs_le_rectSupNorm
          (continuousOn_uncurry_sub (hc F₁ h₁) (hc F₂ h₂)) hx hν).trans
          ((hlip F₁ h₁ F₂ h₂).trans ((mul_le_mul_of_nonneg_left (?_ :
            gainHNorm Bν (fun ξ η ↦ extractCoord F₁ 0 ξ η - extractCoord F₂ 0 ξ η) ≤
              4 * dist F₁ F₂) (operatorMLipschitzConst_pos hBβ.le).le).trans_eq (by ring)))
        rw [gainHNorm_sub_eq hadm₁.1.1 hadm₂.1.1]
        linarith [hs 0 (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
          hs 1 (fun _ hx _ hν ↦ (hc₁ _ hx _ hν).1) (fun _ hx _ hν ↦ (hc₂ _ hx _ hν).1),
          hs 2 (fun _ hx _ hν ↦ (hc₁ _ hx _ hν).2.1) (fun _ hx _ hν ↦ (hc₂ _ hx _ hν).2.1),
          hs 3 (fun _ hx _ hν ↦ (hc₁ _ hx _ hν).2.2) (fun _ hx _ hν ↦ (hc₂ _ hx _ hν).2.2)]
  have hdx_G : ∀ u ∈ U₀, ∀ (x) (hx : x ∈ Icc (0 : ℝ) 1) (ν) (hν : ν ∈ Icc (-Bν) Bν),
      HasDerivWithinAt (fun ξ ↦ Function.extend Subtype.val
          (⇑((rectOp S4 backsteppingKernel h0c ∘ invS4) u)) 0 (WithLp.toLp 2 ![ξ, ν]))
        ((rectOp S4 (dx ∘ backsteppingKernel) hXc ∘ invS4) u ⟨WithLp.toLp 2 ![x, ν],
          DeepOperator.mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc (0 : ℝ) 1) x := fun _ hu x hx ν hν ↦
    (rectOp_apply_mem (kOp := dx ∘ backsteppingKernel) hXc (hmaps hu) _).symm ▸
      ((reg4 _ (hmaps hu)).2.2.2.2.1 x hx ν hν).congr
        (fun _ hξ ↦ extend_rectOp_eq h0c (hmaps hu) hξ hν)
        (extend_rectOp_eq h0c (hmaps hu) hx hν)
  have hM {F₁ F₂ : RMap Bν 4} (h₁ : F₁ ∈ S4) (h₂ : F₂ ∈ S4) :=
    M_lipschitz hBν (extract_mem_full h₁).1.1 (extract_mem_full h₂).1.1
  obtain ⟨mStar, pStar, hm, hp, happrox⟩ :=
    DeepOperator.exists_deepONet_c11_approx_compact zero_lt_one (neg_lt_self hBν) hX
      (DeepOperator.nonempty_rectBox zero_le_one (by linarith : -Bν ≤ Bν))
      (hS4_comp.image continuous_proj0) (rectOp S4 backsteppingKernel h0c ∘ invS4)
      (rectOp S4 (dx ∘ backsteppingKernel) hXc ∘ invS4)
      (rectOp S4 (dnu Bν ∘ backsteppingKernel) hNuc ∘ invS4)
      (rectOp S4 (dxnu Bν ∘ backsteppingKernel) hXnuc ∘ invS4)
      (hContM _ h0c fun F₁ h₁ F₂ h₂ ↦ (hM h₁ h₂).2.1)
      (hContM _ hXc fun F₁ h₁ F₂ h₂ ↦ (hM h₁ h₂).2.2.2.1)
      (hContM _ hNuc fun F₁ h₁ F₂ h₂ ↦ (hM h₁ h₂).2.2.1)
      (hContM _ hXnuc fun F₁ h₁ F₂ h₂ ↦ (hM h₁ h₂).2.2.2.2) hdx_G
      (hasDerivWithinAt_nu_rectOp hmaps backsteppingKernel (dnu Bν ∘ backsteppingKernel)
        h0c hNuc fun F hF ↦ (reg4 F hF).2.2.2.2.2.1)
      (hasDerivWithinAt_nu_rectOp hmaps (dx ∘ backsteppingKernel) (dxnu Bν ∘ backsteppingKernel)
        hXc hXnuc fun F hF ↦ (reg4 F hF).2.2.2.2.2.2)
      NeuralNetwork.contDiff_tanh DeepOperator.not_isPolynomialFun_tanh (by linarith : 0 < ε / 4)
  refine ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨sensors, D, hsens, hbd⟩ := happrox m hm' p hp'; ⟨sensors, D, hsens, fun β hadm ↦ ?_⟩⟩
  let kHat := evalDeepONetKernel sensors D β
  have hkHat_cd := evalDeepONetKernel_contDiff sensors D β
  refine ⟨hkHat_cd, evalDeepONetKernel_hasRectC11Regularity Bν sensors D β, fun x hx ν hν ↦ ?_⟩
  let F : RMap Bν 4 := ⟨fun z ↦ WithLp.toLp 2 ![β (z.1 0) (z.1 1), dnu Bν β (z.1 0) (z.1 1),
      dx β (z.1 0) (z.1 1), dxnu Bν β (z.1 0) (z.1 1)],
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp <;> [exact continuous_rectBox_comp hadm.1.1.1;
        exact continuous_rectBox_comp hadm.1.1.2.2.1; exact continuous_rectBox_comp hadm.1.1.2.1;
        exact continuous_rectBox_comp hadm.1.1.2.2.2.1])⟩
  have hF : F ∈ S4 := ⟨β, hadm, fun _ ↦ rfl⟩
  have hka := backsteppingKernel_extractCoord_eq F hadm.1.1.1 fun _ ↦ rfl
  have hpt := hbd (proj0 F) ⟨F, hF, rfl⟩ x hx ν hν
  simp only [evalScalar_proj0_eq sensors hsens D F β fun _ ↦ rfl,
    rectOp_inv_apply hF (hinv_left F hF) hx hν] at hpt
  linarith [sub_lt_of_approx_eq hpt.1 (hka x hx ν hν) rfl,
    sub_lt_of_approx_eq hpt.2.2.1 (dnu_congr_rect hka hx hν)
      (dnu_eq_deriv_of_cd hBν hkHat_cd x hν),
    sub_lt_of_approx_eq hpt.2.2.2.1 (dxnu_congr_rect hka hx hν)
      (dxnu_eq_deriv_of_cd hBν hkHat_cd hx hν),
    sub_lt_of_approx_eq hpt.2.1 (dx_congr_rect hka hx hν) (dx_eq_deriv_of_cd hkHat_cd hx ν)]

/-- **Full-Kernel DeepONet Approximation Theorem** (`\ref{theorem:NO_k}`): pointwise strict-bound
statement over `IsStrictAdmissibleGainFull`. -/
theorem theorem_NO_k {Bν Bβ Bβν Bβx Bβxν : ℝ}
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    {β : ℝ → ℝ → ℝ} (hβ : IsStrictAdmissibleGainFull Bν Bβ Bβν Bβx Bβxν β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ k, sensors k ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        let k := backsteppingKernel β; let kHat := evalDeepONetKernel sensors D β
        ContDiff ℝ ∞ (Function.uncurry kHat) ∧ HasRectC11Regularity Bν kHat ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
          |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
            |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| < ε :=
  let ⟨_, hK, hadm, _⟩ := hβ
  let ⟨mStar, pStar, hm, hp, happrox⟩ := theorem_NO_k_uniform hK hBν hBβ hBβν hBβx hBβxν hε
  ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨s, D, hs, hall⟩ := happrox m hm' p hp'; ⟨s, D, hs, hall β hadm⟩⟩

/-- **Uniform $C^{0,1}_\nu$ DeepONet Approximation Theorem** (`\ref{theorem:NO_k_weak}` over
`IsAdmissibleGainC01`): uniform `C^∞` DeepONet approximation of `(k, ∂_ν k)`. -/
theorem theorem_NO_k_weak_uniform {K Bν Bβ Bβν : ℝ}
    (_hK : 0 < K) (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ k, sensors k ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        ∀ β : ℝ → ℝ → ℝ, IsAdmissibleGainC01 K Bν Bβ Bβν β →
          let k := backsteppingKernel β; let kHat := evalDeepONetKernel sensors D β
          ContDiff ℝ ∞ (Function.uncurry kHat) ∧ HasRectC11Regularity Bν kHat ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
            |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| < ε := by
  have hX := DeepOperator.isCompact_rectBox 0 1 (-Bν) Bν
  have : CompactSpace (RBox Bν) := isCompact_iff_compactSpace.mp hX
  let S2 := c01GainSet K Bν Bβ Bβν
  have hS2_comp := isCompact_c01GainSet (K := K) (Bβ := Bβ) (Bβν := Bβν) hBν
  obtain ⟨invS2, hinv_left, hinv_right, hinv_cont⟩ := exists_homeo_proj0_of_compact hS2_comp
    (proj0_injOn_of_eq fun F₁ h₁ F₂ h₂ h0 ↦ by
      obtain ⟨_, hc₁⟩ := extract_mem_c01 h₁; obtain ⟨_, hc₂⟩ := extract_mem_c01 h₂
      ext z i; have hz := rectBox_coord_mem_domainRect z; refine coord_eq_of_extract F₁ F₂ i z ?_
      fin_cases i <;> [exact h0 _ hz.1 _ hz.2;
        exact hc₁ _ hz.1 _ hz.2 ▸ hc₂ _ hz.1 _ hz.2 ▸ dnu_congr_rect h0 hz.1 hz.2])
  let U₀ : Set (RMap Bν 1) := proj0 '' S2
  let c01 (F : RMap Bν 2) (hF : F ∈ S2) := isAdmissibleGainC01_iff.mp (extract_mem_c01 hF).1
  let contK F hF := backsteppingKernel_continuousOn (c01 F hF).1
  let contKnu F hF :=
    backsteppingKernel_dnu_continuousOn hBν (c01 F hF).1 (c01 F hF).2.1 (c01 F hF).2.2.1
  have hmaps : MapsTo invS2 U₀ S2 := fun u hu ↦ (hinv_right u hu).1
  have hD0_le (F₁ F₂ : RMap Bν 2) :=
    rectSupNorm_extract_sub_le hBν.le F₁ F₂ 0 (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hC0 := (kernelLipschitzConst_pos hBβ.le).le
  have hC1 := (kernelDnuLipschitzConst_pos hBβ.le hBβν.le).le
  have hG_c := continuousOn_rectOp_comp hinv_cont hmaps backsteppingKernel contK hC0
    fun F₁ h₁ F₂ h₂ _ hx _ hν ↦ (backsteppingKernel_lipschitz hBν.le (c01 F₁ h₁).1 (c01 F₂ h₂).1
      (fun _ hξ _ hη ↦ ((c01 F₁ h₁).2.2.2.1 _ hξ _ hη).1)
      (fun _ hξ _ hη ↦ ((c01 F₂ h₂).2.2.2.1 _ hξ _ hη).1) hx hν).trans
      (mul_le_mul_of_nonneg_left (hD0_le F₁ F₂) hC0)
  have hGnu_c := continuousOn_rectOp_comp hinv_cont hmaps (dnu Bν ∘ backsteppingKernel) contKnu
    (mul_nonneg zero_le_two hC1) fun F₁ h₁ F₂ h₂ _ hx _ hν ↦ by
      have hA₁ := c01 F₁ h₁; have hA₂ := c01 F₂ h₂
      exact ((dnu_backsteppingKernel_lipschitz hBν hA₁.1 hA₂.1 hA₁.2.1 hA₂.2.1 hA₁.2.2.1
        hA₂.2.2.1 hA₁.2.2.2.1 hA₂.2.2.2.1 hx hν).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hD0_le F₁ F₂) (rectSupNorm_extract_sub_le hBν.le F₁ F₂ 1
          (extract_mem_c01 h₁).2 (extract_mem_c01 h₂).2)) hC1)).trans_eq (by ring)
  have hdnu_G := hasDerivWithinAt_nu_rectOp hmaps backsteppingKernel
    (dnu Bν ∘ backsteppingKernel) contK contKnu fun F hF _ hx _ hν ↦
      backsteppingKernel_hasDerivWithinAt_dnu hBν
        (c01 F hF).1 (c01 F hF).2.1 (c01 F hF).2.2.1 hx hν
  obtain ⟨mStar, pStar, hm, hp, happrox⟩ :=
    DeepOperator.exists_deepONet_c01_approx_compact zero_lt_one (neg_lt_self hBν) hX
      (DeepOperator.nonempty_rectBox zero_le_one (by linarith : -Bν ≤ Bν))
      (hS2_comp.image continuous_proj0) (rectOp S2 backsteppingKernel contK ∘ invS2)
      (rectOp S2 (dnu Bν ∘ backsteppingKernel) contKnu ∘ invS2) hG_c hGnu_c hdnu_G
      NeuralNetwork.contDiff_tanh DeepOperator.not_isPolynomialFun_tanh (by linarith : 0 < ε / 2)
  refine ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨sensors, D, hsens, hbd⟩ := happrox m hm' p hp'; ⟨sensors, D, hsens, fun β hadm ↦ ?_⟩⟩
  have hadm' := isAdmissibleGainC01_iff.mp hadm; let kHat := evalDeepONetKernel sensors D β
  have hkHat_cd := evalDeepONetKernel_contDiff sensors D β
  refine ⟨hkHat_cd, evalDeepONetKernel_hasRectC11Regularity Bν sensors D β, fun x hx ν hν ↦ ?_⟩
  let F : RMap Bν 2 := ⟨fun z ↦ WithLp.toLp 2 ![β (z.1 0) (z.1 1), dnu Bν β (z.1 0) (z.1 1)],
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp <;>
        [exact continuous_rectBox_comp hadm'.1; exact continuous_rectBox_comp hadm'.2.1])⟩
  have hF : F ∈ S2 := ⟨β, hadm, fun _ ↦ rfl⟩
  have hka := backsteppingKernel_extractCoord_eq F hadm'.1 fun _ ↦ rfl
  have hpt := hbd (proj0 F) ⟨F, hF, rfl⟩ x hx ν hν
  simp only [evalScalar_proj0_eq sensors hsens D F β fun _ ↦ rfl,
    rectOp_inv_apply hF (hinv_left F hF) hx hν] at hpt
  linarith [sub_lt_of_approx_eq hpt.1 (hka x hx ν hν) rfl,
    sub_lt_of_approx_eq hpt.2 (dnu_congr_rect hka hx hν) (dnu_eq_deriv_of_cd hBν hkHat_cd x hν)]

/-- **Weak (Gain-Only) DeepONet Approximation Theorem** (`\ref{theorem:NO_k_weak}`): uniform
DeepONet approximation of `(k, ∂_ν k)` over `IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν`. -/
theorem theorem_NO_k_weak {K Bν Bβ Bβν Bβx Bβxν : ℝ}
    (hK : 0 < K) (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν)
    (_hBβx : 0 < Bβx) (_hBβxν : 0 < Bβxν) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ k, sensors k ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        ∀ β : ℝ → ℝ → ℝ, IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β →
          let k := backsteppingKernel β; let kHat := evalDeepONetKernel sensors D β
          ContDiff ℝ ∞ (Function.uncurry kHat) ∧ HasRectC11Regularity Bν kHat ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
            |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| < ε :=
  let ⟨mStar, pStar, hm, hp, happrox⟩ := theorem_NO_k_weak_uniform hK hBν hBβ hBβν hε
  ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨s, D, hs, hall⟩ := happrox m hm' p hp'; ⟨s, D, hs, fun β hadm ↦ hall β hadm.toC01⟩⟩

/-- Pointwise strict-bound variant of `\ref{theorem:NO_k_weak}` when `K > 0` may depend on
`β`. -/
theorem theorem_NO_k_weak_strict {Bν Bβ Bβν Bβx Bβxν : ℝ}
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    {β : ℝ → ℝ → ℝ}
    (hβ : ∃ K > 0, IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        |β x ν| < Bβ ∧ |dnu Bν β x ν| < Bβν ∧ |dx β x ν| < Bβx ∧ |dxnu Bν β x ν| < Bβxν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ k, sensors k ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        let k := backsteppingKernel β; let kHat := evalDeepONetKernel sensors D β
        ContDiff ℝ ∞ (Function.uncurry kHat) ∧ HasRectC11Regularity Bν kHat ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
          |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| < ε :=
  let ⟨_, hK, hadm, _⟩ := hβ
  let ⟨mStar, pStar, hm, hp, happrox⟩ := theorem_NO_k_weak hK hBν hBβ hBβν hBβx hBβxν hε
  ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦
    let ⟨s, D, hs, hall⟩ := happrox m hm' p hp'; ⟨s, D, hs, hall β hadm⟩⟩

end CompactnessAndApproximation

end Papers.arxiv_2401_02511
