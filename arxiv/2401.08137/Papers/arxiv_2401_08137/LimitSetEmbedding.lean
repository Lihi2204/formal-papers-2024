module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.LimitSetConstancy
public import Papers.arxiv_2401_08137.PlanarProjection

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Planar Limit-Set Embedding for Reduced Cyclic Feedback Systems

This module formalizes Theorem `\ref{main}` and Remark 4.1 from Section 4 of Gao–Zhou
(`arXiv:2401.08137v1`, `main.tex` L882–885, L1290–1368) under standard Lean axioms, in both
sign-parameterized (`simpleSign Δ`) and reduced negative cyclic feedback (`Δ = -1`) forms:

1. **Pairwise `lambdaSetWith` separation and planar injectivity on `ω^P(x₀)`**:
   `omegaLimit_sub_mem_lambdaSetWith`, `omegaLimit_sub_mem_lambdaSet`,
   `injOn_firstTwoProj_omegaLimit_with`, and `existsUnique_mem_omegaLimit_firstTwoProj_eq`.
2. **Cutoff-Poincaré planar homeomorphism, `ℤ`-dynamics, Lipschitz bounds, and embedding**:
   `omegaLimit_planar_int_dynamical_system_with`, `thm4_2_limitSet_embedding_with`,
   `thm4_2_limitSet_embedding`, and `omegaLimit_euclidean_planarHomeomorph_with`.
3. **Intrinsic cutoff-free stroboscopic limit-set embedding**: `stroboscopicLimitSet`,
   `thm4_2_limitSet_embedding_intrinsic_with`, `thm4_2_limitSet_embedding_intrinsic`, and
   `thm4_2_limitSet_embedding_of_isBounded`.
4. **Non-equilibrium `Fin 4` periodic-orbit witness**:
   `exists_fin4_periodic_limitSet_embedding_witness` on a proper open ball `Ω ⊊ (Fin 4 → ℝ)`.

## Source correspondence & errata

Corresponds to `main.tex` (Section 4, L882–885, L1290–1368,
Theorem `\ref{main}` and Remark 4.1). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Part 1: Pairwise `lambdaSetWith` Separation and Injectivity on `ω^P(x₀)` -/

section OmegaLimitSeparation

variable {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ ε : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

local notation "cutoffK" => closure (φ₀ '' Set.Ici (0 : ℝ))
local notation "cutoffG" => cutoffField Ω cutoffK ε f

/-- Distinct points `x, y` in `ω^P(x₀)` of a reduced cyclic feedback system satisfy
`x - y ∈ lambdaSetWith (simpleSign Δ)`. -/
theorem omegaLimit_sub_mem_lambdaSetWith (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y) : x - y ∈ lambdaSetWith (simpleSign Δ) := by
  obtain ⟨_, _, _, _, hC⟩ := thm4_1_limitSet_constancy_with hf hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy
  simpa only [nonautFlow_self] using (hC 0).1

/-- Specialization of `omegaLimit_sub_mem_lambdaSetWith` to `Δ = -1`: distinct points in `ω^P(x₀)`
have difference in `lambdaSet`. -/
theorem omegaLimit_sub_mem_lambdaSet (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {x y : Fin n → ℝ}
    (hx : x ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hy : y ∈
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀)
    (hxy : x ≠ y) : x - y ∈ lambdaSet := by
  obtain ⟨_, _, _, _, hC⟩ := thm4_1_limitSet_constancy hf hε hT hcthick hg_per hg_cont
    hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy
  simpa only [nonautFlow_self] using (hC 0).1

/-- `firstTwoProj` is injective on `ω^P(x₀)` for any `IsSimpleCyclicFeedbackField Ω T Δ f`. -/
theorem injOn_firstTwoProj_omegaLimit_with (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK) :
    Set.InjOn firstTwoProj
      (Dynamics.discreteOmegaLimit
        ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀) :=
  injOn_firstTwoProj_of_sub_mem_lambdaSetWith fun _ hx _ hy hxy ↦
    omegaLimit_sub_mem_lambdaSetWith hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy

/-- Every `y ∈ firstTwoProj '' ω^P(x₀)` admits a unique preimage `x ∈ ω^P(x₀)` with
`firstTwoProj x = y`. -/
theorem existsUnique_mem_omegaLimit_firstTwoProj_eq (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hε : 0 < ε) (hT : 0 < T) (hcthick : Metric.cthickening ε cutoffK ⊆ Ω)
    (hg_per : ∀ t z, cutoffG (t + T) z = cutoffG t z)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffG t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffG t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) (hK_comp : IsCompact cutoffK)
    {y : Fin 2 → ℝ}
    (hy : y ∈ firstTwoProj ''
      Dynamics.discreteOmegaLimit ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀) :
    ∃! x : Fin n → ℝ,
      x ∈ Dynamics.discreteOmegaLimit
        ⇑(poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip) x₀ ∧
      firstTwoProj x = y := by
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx, rfl⟩, fun x' ⟨hx', heq⟩ ↦
    injOn_firstTwoProj_omegaLimit_with hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx' hx heq⟩

end OmegaLimitSeparation

/-! ### Part 2: Cutoff-Poincaré Planar Homeomorphism, `ℤ`-Dynamics, and Planar Embedding -/

section CutoffLimitSetEmbedding

section WithDelta

variable {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ ε : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
  (hf : IsSimpleCyclicFeedbackField Ω T Δ f) (hε : 0 < ε) (hT : 0 < T)
  (hcthick : Metric.cthickening ε (closure (φ₀ '' Set.Ici (0 : ℝ))) ⊆ Ω)
  (hg_per : ∀ t z, cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f (t + T) z =
    cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t z)
  (hg_cont : ∀ z, Continuous (fun t ↦ cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t z))
  (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t))
  (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
  (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
  (hK_comp : IsCompact (closure (φ₀ '' Set.Ici (0 : ℝ))))
include hf hε hcthick hφ₀_init hφ₀_cont hφ₀_deriv hK_comp

local notation "cutoffK" => closure (φ₀ '' Set.Ici (0 : ℝ))
local notation "cutoffG" => cutoffField Ω cutoffK ε f
local notation "cutoffP" => poincareHomeomorph cutoffG T hT hg_per hg_cont hg_lip
local notation "cutoffM" => Dynamics.discreteOmegaLimit ⇑cutoffP x₀
local notation "cutoffM_inv" => image_omegaLimit_eq cutoffG T hT hg_per hg_cont hg_lip x₀
local notation "cutoffM_comp" =>
  isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
local notation "cutoffM_lam" =>
  fun _ hx _ hy hxy ↦ omegaLimit_sub_mem_lambdaSetWith hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy

/-- Continuous discrete `ℤ`-dynamical system on `firstTwoProj '' ω^P(x₀)` intertwining
`nonautFlow cutoffG 0 (k * T)` and dynamically embedding `P|_{ω^P(x₀)}`. -/
theorem omegaLimit_planar_int_dynamical_system_with :
    let _ : AddAction ℤ (firstTwoProj '' cutoffM) :=
      planarIntAddAction cutoffP cutoffM_inv cutoffM_comp cutoffM_lam
    IsContinuousAddAction ℤ (firstTwoProj '' cutoffM) ∧
    (∀ k : ℤ, Continuous fun y : firstTwoProj '' cutoffM ↦ k +ᵥ y) ∧
    (∀ y : firstTwoProj '' cutoffM, (0 : ℤ) +ᵥ y = y) ∧
    (∀ (k₁ k₂ : ℤ) (y : firstTwoProj '' cutoffM), (k₁ + k₂) +ᵥ y = k₁ +ᵥ (k₂ +ᵥ y)) ∧
    (∀ (k : ℤ) {x : Fin n → ℝ} (hx : x ∈ cutoffM),
      ((k +ᵥ (⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ : firstTwoProj '' cutoffM)).1 : Fin 2 → ℝ) =
        firstTwoProj (nonautFlow cutoffG 0 ((k : ℝ) * T) x)) ∧
    Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph cutoffP cutoffM_inv)
      ⇑(planarInducedHomeomorph cutoffP cutoffM_inv cutoffM_comp cutoffM_lam) := by
  let _ : AddAction ℤ (firstTwoProj '' cutoffM) :=
    planarIntAddAction cutoffP cutoffM_inv cutoffM_comp cutoffM_lam
  obtain ⟨hcont_act, hcont_k, hzero, hadd, heq⟩ :=
    planar_int_dynamical_system cutoffP cutoffM_inv cutoffM_comp cutoffM_lam
  refine ⟨hcont_act, hcont_k, hzero, hadd, fun k x hx ↦ ?_,
    (isTopologicallyConjugate_planarInducedHomeomorph
      cutoffP cutoffM_inv cutoffM_comp cutoffM_lam).dynamicalEmbedsIn⟩
  rw [heq k hx, poincareHomeomorph_zpow_apply]

/-- Planar limit-set homeomorphism and dynamical embedding for `IsSimpleCyclicFeedbackField`:
`M = ω^P(x₀)` and `firstTwoProj '' M` are nonempty compact, `firstTwoProj` induces a `1`-Lipschitz
conjugacy `e : M ≃ₜ firstTwoProj '' M`, and `P|_M` embeds dynamically into a continuous map
`Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)`. -/
theorem thm4_2_limitSet_embedding_with :
    ((cutoffM).Nonempty ∧ IsCompact cutoffM ∧ IsCompact (firstTwoProj '' cutoffM)) ∧
    Set.InjOn firstTwoProj cutoffM ∧
    (∃ e : cutoffM ≃ₜ (firstTwoProj '' cutoffM),
      (∀ z : cutoffM, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧
      e.IsTopologicalConjugacy ⇑(invariantSetHomeomorph cutoffP cutoffM_inv)
        ⇑(planarInducedHomeomorph cutoffP cutoffM_inv cutoffM_comp cutoffM_lam) ∧
      Dynamics.IsTopologicallyConjugate ⇑(invariantSetHomeomorph cutoffP cutoffM_inv)
        ⇑(planarInducedHomeomorph cutoffP cutoffM_inv cutoffM_comp cutoffM_lam)) ∧
    ∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous Φ ∧
      (∀ x ∈ cutoffM, Φ (firstTwoProj x) = firstTwoProj (cutoffP x)) ∧
      Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph cutoffP cutoffM_inv) Φ :=
  ⟨⟨nonempty_omegaLimit hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp,
      cutoffM_comp, isCompact_image_firstTwoProj cutoffM_comp⟩,
    injOn_firstTwoProj_of_sub_mem_lambdaSetWith cutoffM_lam,
    ⟨planarSubsetHomeomorph cutoffM_comp cutoffM_lam,
      coe_planarSubsetHomeomorph_apply cutoffM_comp cutoffM_lam,
      lipschitzWith_one_planarSubsetHomeomorph cutoffM_comp cutoffM_lam,
      isTopologicalConjugacy_planarSubsetHomeomorph cutoffP cutoffM_inv cutoffM_comp cutoffM_lam,
      isTopologicallyConjugate_planarInducedHomeomorph
        cutoffP cutoffM_inv cutoffM_comp cutoffM_lam⟩,
    exists_continuous_dynamicalEmbedsIn_plane cutoffP cutoffM_inv cutoffM_comp cutoffM_lam⟩

/-- Euclidean `L^2`-norm `1`-Lipschitz planar limit-set homeomorphism on
`WithLp.toLp 2 '' ω^P(x₀) ⊆ EuclideanSpace ℝ (Fin n)` via `firstTwoProjEuclidean n`. -/
theorem omegaLimit_euclidean_planarHomeomorph_with :
    let M_E := WithLp.toLp 2 '' cutoffM
    M_E.Nonempty ∧ IsCompact M_E ∧ IsCompact (firstTwoProjEuclidean n '' M_E) ∧
    Set.InjOn (firstTwoProjEuclidean n) M_E ∧
    ∃ e_E : ↥M_E ≃ₜ ↥(firstTwoProjEuclidean n '' M_E),
      (∀ z : ↥M_E, (e_E z : EuclideanSpace ℝ (Fin 2)) = firstTwoProjEuclidean n z.1) ∧
      LipschitzWith 1 ⇑e_E := by
  intro M_E
  have hM_ne := nonempty_omegaLimit hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
  have hM_inj := injOn_firstTwoProj_omegaLimit_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
  have hcont_toLp : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm.continuous
  have hME_comp : IsCompact M_E := (cutoffM_comp).image hcont_toLp
  have hproj_lip : LipschitzWith 1 (firstTwoProjEuclidean n) :=
    lipschitzWith_one_firstTwoProjEuclidean n
  have hME_inj : Set.InjOn (firstTwoProjEuclidean n) M_E := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have hproj_eq : firstTwoProj x₁ = firstTwoProj x₂ := by
      simpa only [ofLp_firstTwoProjEuclidean] using congrArg WithLp.ofLp heq
    exact congrArg (WithLp.toLp 2) (hM_inj hx₁ hx₂ hproj_eq)
  let e_E : M_E ≃ₜ (firstTwoProjEuclidean n '' M_E) :=
    compactInjOnHomeomorph hME_comp hproj_lip.continuous.continuousOn hME_inj
  refine ⟨hM_ne.image _, hME_comp, hME_comp.image hproj_lip.continuous, hME_inj, e_E,
    coe_compactInjOnHomeomorph_apply hME_comp hproj_lip.continuous.continuousOn hME_inj, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  change dist ((e_E z₁ : firstTwoProjEuclidean n '' M_E) : EuclideanSpace ℝ (Fin 2))
      ((e_E z₂ : firstTwoProjEuclidean n '' M_E) : EuclideanSpace ℝ (Fin 2)) ≤
    (1 : ℝ≥0) * dist z₁.1 z₂.1
  rw [coe_compactInjOnHomeomorph_apply, coe_compactInjOnHomeomorph_apply]
  exact lipschitzWith_iff_dist_le_mul.mp hproj_lip z₁.1 z₂.1

end WithDelta

section NegativeFeedback

variable {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T ε : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
  (hf : IsSimpleCyclicFeedbackField Ω T (-1) f) (hε : 0 < ε) (hT : 0 < T)
  (hcthick : Metric.cthickening ε (closure (φ₀ '' Set.Ici (0 : ℝ))) ⊆ Ω)
  (hg_per : ∀ t z, cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f (t + T) z =
    cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t z)
  (hg_cont : ∀ z, Continuous (fun t ↦ cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t z))
  (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω (closure (φ₀ '' Set.Ici (0 : ℝ))) ε f t))
  (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
  (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
  (hK_comp : IsCompact (closure (φ₀ '' Set.Ici (0 : ℝ))))

local notation "cutoffNegK" => closure (φ₀ '' Set.Ici (0 : ℝ))
local notation "cutoffNegG" => cutoffField Ω cutoffNegK ε f
local notation "cutoffNegP" => poincareHomeomorph cutoffNegG T hT hg_per hg_cont hg_lip
local notation "cutoffNegM" => Dynamics.discreteOmegaLimit ⇑cutoffNegP x₀
local notation "cutoffNegM_inv" => image_omegaLimit_eq cutoffNegG T hT hg_per hg_cont hg_lip x₀
local notation "cutoffNegM_comp" =>
  isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
local notation "cutoffNegM_lam" =>
  fun _ hx _ hy hxy ↦ omegaLimit_sub_mem_lambdaSetWith hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hx hy hxy

/-- Planar limit-set homeomorphism and dynamical embedding for reduced negative cyclic feedback
fields (`Δ = -1`), corresponding to Section 4 Theorem `\ref{main}`. -/
theorem thm4_2_limitSet_embedding :
    ((cutoffNegM).Nonempty ∧ IsCompact cutoffNegM ∧ IsCompact (firstTwoProj '' cutoffNegM)) ∧
    Set.InjOn firstTwoProj cutoffNegM ∧
    (∃ e : cutoffNegM ≃ₜ (firstTwoProj '' cutoffNegM),
      (∀ z : cutoffNegM, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧
      e.IsTopologicalConjugacy ⇑(invariantSetHomeomorph cutoffNegP cutoffNegM_inv)
        ⇑(planarInducedHomeomorph cutoffNegP cutoffNegM_inv cutoffNegM_comp cutoffNegM_lam) ∧
      Dynamics.IsTopologicallyConjugate ⇑(invariantSetHomeomorph cutoffNegP cutoffNegM_inv)
        ⇑(planarInducedHomeomorph cutoffNegP cutoffNegM_inv cutoffNegM_comp cutoffNegM_lam)) ∧
    ∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous Φ ∧
      (∀ x ∈ cutoffNegM, Φ (firstTwoProj x) = firstTwoProj (cutoffNegP x)) ∧
      Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph cutoffNegP cutoffNegM_inv) Φ :=
  thm4_2_limitSet_embedding_with hf hε hT hcthick hg_per hg_cont hg_lip
    hφ₀_init hφ₀_cont hφ₀_deriv hK_comp

end NegativeFeedback

end CutoffLimitSetEmbedding

/-! ### Part 3: Intrinsic Cutoff-Free Stroboscopic Limit-Set Embedding -/

section IntrinsicLimitSetEmbedding

private lemma global_sol_eq_nonautFlow_of_mem_orbitClosure {n : ℕ} {Ω K : Set (Fin n → ℝ)}
    {ε : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0}
    (hε : 0 < ε) (hcthick : Metric.cthickening ε K ⊆ Ω)
    (hg_cont : ∀ z, Continuous (fun t ↦ cutoffField Ω K ε f t z))
    (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω K ε f t))
    {z : Fin n → ℝ} {φ_z : ℝ → Fin n → ℝ}
    (hφ_init : φ_z 0 = z) (hφ_mem : ∀ t : ℝ, φ_z t ∈ K)
    (hφ_deriv : ∀ t : ℝ, HasDerivAt φ_z (f t (φ_z t)) t) :
    ∀ t : ℝ, φ_z t = nonautFlow (cutoffField Ω K ε f) 0 t z :=
  nonautFlow_eq_of_hasDerivAt_univ hg_cont hg_lip hφ_init fun t ↦ by
    rw [cutoffField_eq_of_mem hε hcthick f t (hφ_mem t)]
    exact hφ_deriv t

variable {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

/-- Stroboscopic `ω`-limit set `{z | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ (m * T))}`
of a forward trajectory `φ₀` sampled at integer multiples of period `T`. -/
def stroboscopicLimitSet {n : ℕ} (φ₀ : ℝ → Fin n → ℝ) (T : ℝ) : Set (Fin n → ℝ) :=
  {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))}

/-- Defining equality for `stroboscopicLimitSet`. -/
theorem stroboscopicLimitSet_def {n : ℕ} (φ₀ : ℝ → Fin n → ℝ) (T : ℝ) :
    stroboscopicLimitSet φ₀ T =
      {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} := (rfl)

/-- Membership characterization of `stroboscopicLimitSet`. -/
@[simp, grind =]
theorem mem_stroboscopicLimitSet_iff {n : ℕ} {φ₀ : ℝ → Fin n → ℝ} {T : ℝ} {z : Fin n → ℝ} :
    z ∈ stroboscopicLimitSet φ₀ T ↔
      MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T)) := Iff.rfl

local notation "strobOmega" => stroboscopicLimitSet φ₀ T

/-- Cutoff-free sign-parameterized planar limit-set embedding for `IsSimpleCyclicFeedbackField`:
the stroboscopic limit set `stroboscopicLimitSet φ₀ T` embeds `1`-Lipschitz-homeomorphically
into `Fin 2 → ℝ`, carries an intrinsic Poincaré homeomorphism `P_ω` uniquely determined by
global solutions of `f` in `closure (φ₀ '' Ici 0)`, and dynamically embeds into a continuous
planar map `Φ`. -/
theorem thm4_2_limitSet_embedding_intrinsic_with (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0)))
    (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω) :
    ((strobOmega).Nonempty ∧ IsCompact strobOmega ∧ IsCompact (firstTwoProj '' strobOmega)) ∧
    (∀ x ∈ strobOmega, ∀ y ∈ strobOmega, x ≠ y → x - y ∈ lambdaSetWith (simpleSign Δ)) ∧
    Set.InjOn firstTwoProj strobOmega ∧
    Nonempty (↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) ∧
    ∃ (e : ↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) (P_ω : ↥strobOmega ≃ₜ ↥strobOmega)
      (P_π : ↥(firstTwoProj '' strobOmega) ≃ₜ ↥(firstTwoProj '' strobOmega))
      (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ z : ↥strobOmega, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧
      (∀ z : ↥strobOmega,
        (∃ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 ∧ ∀ t : ℝ,
          φ_z t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_z t ∈ Ω ∧ HasDerivAt φ_z (f t (φ_z t)) t) ∧
        ∀ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 →
          (∀ t : ℝ, φ_z t ∈ closure (φ₀ '' Set.Ici 0)) →
          (∀ t : ℝ, HasDerivAt φ_z (f t (φ_z t)) t) →
          (P_ω z : Fin n → ℝ) = φ_z T ∧ ∀ k : ℤ, ((P_ω ^ k) z : Fin n → ℝ) = φ_z ((k : ℝ) * T)) ∧
      e.IsTopologicalConjugacy ⇑P_ω ⇑P_π ∧ Dynamics.IsTopologicallyConjugate ⇑P_ω ⇑P_π ∧
      Continuous Φ ∧ (∀ z : ↥strobOmega, Φ (firstTwoProj z.1) = firstTwoProj (P_ω z).1) ∧
      Dynamics.DynamicalEmbedsIn ⇑P_ω Φ := by
  let ω : Set (Fin n → ℝ) := strobOmega
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨hT, hΩ_open, _, _, _, hf_c1, hf_per, _, _, _⟩
  obtain ⟨ε, hε, hcthick, L, hg_per, hg_cont, hg_lip,
    _, hiter_eq, _, hM_ne, hM_comp, hM_inv, _, hglobal, _⟩ :=
    omega_limit_global_sol_of_compact_forwardOrbit hΩ_open hf_c1 hT hf_per
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub
  let K := closure (φ₀ '' Set.Ici (0 : ℝ))
  let g := cutoffField Ω K ε f
  let P := poincareHomeomorph g T hT hg_per hg_cont hg_lip
  have hseq : (fun m : ℕ ↦ (P^[m]) x₀) = fun m : ℕ ↦ φ₀ ((m : ℝ) * T) := funext hiter_eq
  have hM_eq : Dynamics.discreteOmegaLimit ⇑P x₀ = ω := by
    ext z; rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, hseq]; rfl
  have hω_ne : ω.Nonempty := hM_eq ▸ hM_ne
  have hω_comp : IsCompact ω := hM_eq ▸ hM_comp
  have hω_inv : ⇑P '' ω = ω := hM_eq ▸ hM_inv
  have hω_lam : ∀ x ∈ ω, ∀ y ∈ ω, x ≠ y → x - y ∈ lambdaSetWith (simpleSign Δ) :=
    fun x hx y hy hxy ↦ omegaLimit_sub_mem_lambdaSetWith hf hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp (hM_eq.symm ▸ hx) (hM_eq.symm ▸ hy) hxy
  let e : ω ≃ₜ (firstTwoProj '' ω) := planarSubsetHomeomorph hω_comp hω_lam
  let P_ω : ω ≃ₜ ω := invariantSetHomeomorph P hω_inv
  let P_π := planarInducedHomeomorph P hω_inv hω_comp hω_lam
  obtain ⟨Φ, hΦ_cont, hΦ_eq, hΦ_emb⟩ :=
    exists_continuous_dynamicalEmbedsIn_plane P hω_inv hω_comp hω_lam
  refine ⟨⟨hω_ne, hω_comp, isCompact_image_firstTwoProj hω_comp⟩, hω_lam,
    injOn_firstTwoProj_of_sub_mem_lambdaSetWith hω_lam, ⟨e⟩, e, P_ω, P_π, Φ,
    coe_planarSubsetHomeomorph_apply hω_comp hω_lam,
    lipschitzWith_one_planarSubsetHomeomorph hω_comp hω_lam,
    fun z ↦ ⟨⟨fun t ↦ nonautFlow g 0 t z.1, nonautFlow_self g 0 z.1,
        hglobal z.1 (hM_eq.symm ▸ z.2)⟩, fun φ_z hφ_init hφ_mem hφ_d ↦ ?_⟩,
    isTopologicalConjugacy_planarSubsetHomeomorph P hω_inv hω_comp hω_lam,
    isTopologicallyConjugate_planarInducedHomeomorph P hω_inv hω_comp hω_lam, hΦ_cont,
    fun z ↦ (hΦ_eq z.1 z.2).trans
      (congrArg firstTwoProj (coe_invariantSetHomeomorph_apply P hω_inv z).symm),
    hΦ_emb⟩
  have hφ_flow := global_sol_eq_nonautFlow_of_mem_orbitClosure hε hcthick hg_cont hg_lip
    hφ_init hφ_mem hφ_d
  exact ⟨by rw [coe_invariantSetHomeomorph_apply, poincareHomeomorph_apply, hφ_flow T],
    fun k ↦ by rw [coe_invariantSetHomeomorph_zpow_apply, poincareHomeomorph_zpow_apply, hφ_flow]⟩

/-- Cutoff-free planar limit-set embedding for reduced negative cyclic feedback fields
(`Δ = -1`). -/
theorem thm4_2_limitSet_embedding_intrinsic (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0)))
    (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω) :
    ((strobOmega).Nonempty ∧ IsCompact strobOmega ∧ IsCompact (firstTwoProj '' strobOmega)) ∧
    (∀ x ∈ strobOmega, ∀ y ∈ strobOmega, x ≠ y → x - y ∈ lambdaSet) ∧
    Set.InjOn firstTwoProj strobOmega ∧
    Nonempty (↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) ∧
    ∃ (e : ↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) (P_ω : ↥strobOmega ≃ₜ ↥strobOmega)
      (P_π : ↥(firstTwoProj '' strobOmega) ≃ₜ ↥(firstTwoProj '' strobOmega))
      (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ z : ↥strobOmega, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧
      (∀ z : ↥strobOmega,
        (∃ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 ∧ ∀ t : ℝ,
          φ_z t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_z t ∈ Ω ∧ HasDerivAt φ_z (f t (φ_z t)) t) ∧
        ∀ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 →
          (∀ t : ℝ, φ_z t ∈ closure (φ₀ '' Set.Ici 0)) →
          (∀ t : ℝ, HasDerivAt φ_z (f t (φ_z t)) t) →
          (P_ω z : Fin n → ℝ) = φ_z T ∧ ∀ k : ℤ, ((P_ω ^ k) z : Fin n → ℝ) = φ_z ((k : ℝ) * T)) ∧
      e.IsTopologicalConjugacy ⇑P_ω ⇑P_π ∧ Dynamics.IsTopologicallyConjugate ⇑P_ω ⇑P_π ∧
      Continuous Φ ∧ (∀ z : ↥strobOmega, Φ (firstTwoProj z.1) = firstTwoProj (P_ω z).1) ∧
      Dynamics.DynamicalEmbedsIn ⇑P_ω Φ := by
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨hcomp_pkg, hω_lam, hinj, hne_homeo, hex⟩ :=
    thm4_2_limitSet_embedding_intrinsic_with hf hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub
  exact ⟨hcomp_pkg, fun x hx y hy hxy ↦ by
    simpa only [hsim, lambdaSetWith_feedbackSign] using hω_lam x hx y hy hxy,
    hinj, hne_homeo, hex⟩

/-- Bounded forward-trajectory variant of `thm4_2_limitSet_embedding_intrinsic` using
`Bornology.IsBounded (φ₀ '' Set.Ici 0)` in place of explicit compactness of its closure. -/
theorem thm4_2_limitSet_embedding_of_isBounded (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hφ₀_bdd : Bornology.IsBounded (φ₀ '' Set.Ici 0))
    (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω) :
    ((strobOmega).Nonempty ∧ IsCompact strobOmega ∧ IsCompact (firstTwoProj '' strobOmega)) ∧
    (∀ x ∈ strobOmega, ∀ y ∈ strobOmega, x ≠ y → x - y ∈ lambdaSet) ∧
    Set.InjOn firstTwoProj strobOmega ∧
    Nonempty (↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) ∧
    ∃ (e : ↥strobOmega ≃ₜ ↥(firstTwoProj '' strobOmega)) (P_ω : ↥strobOmega ≃ₜ ↥strobOmega)
      (P_π : ↥(firstTwoProj '' strobOmega) ≃ₜ ↥(firstTwoProj '' strobOmega))
      (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ z : ↥strobOmega, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧
      (∀ z : ↥strobOmega,
        (∃ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 ∧ ∀ t : ℝ,
          φ_z t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_z t ∈ Ω ∧ HasDerivAt φ_z (f t (φ_z t)) t) ∧
        ∀ φ_z : ℝ → Fin n → ℝ, φ_z 0 = z.1 →
          (∀ t : ℝ, φ_z t ∈ closure (φ₀ '' Set.Ici 0)) →
          (∀ t : ℝ, HasDerivAt φ_z (f t (φ_z t)) t) →
          (P_ω z : Fin n → ℝ) = φ_z T ∧ ∀ k : ℤ, ((P_ω ^ k) z : Fin n → ℝ) = φ_z ((k : ℝ) * T)) ∧
      e.IsTopologicalConjugacy ⇑P_ω ⇑P_π ∧ Dynamics.IsTopologicallyConjugate ⇑P_ω ⇑P_π ∧
      Continuous Φ ∧ (∀ z : ↥strobOmega, Φ (firstTwoProj z.1) = firstTwoProj (P_ω z).1) ∧
      Dynamics.DynamicalEmbedsIn ⇑P_ω Φ :=
  thm4_2_limitSet_embedding_intrinsic hf hφ₀_init hφ₀_cont hφ₀_deriv
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hφ₀_bdd.closure⟩) hK_sub

end IntrinsicLimitSetEmbedding

/-! ### Part 4: Non-Equilibrium `Fin 4` Periodic-Orbit Planar Embedding Witness -/

section Witnesses

private lemma not_injective_firstTwoProj_four :
    ¬ Function.Injective (firstTwoProj (n := 4)) := by
  intro hinj
  have heq : firstTwoProj (![0, 0, 1, 0] : Fin 4 → ℝ) = firstTwoProj (0 : Fin 4 → ℝ) := by
    rw [firstTwoProj_eq_vec2 (by decide), firstTwoProj_zero]; ext k; fin_cases k <;> rfl
  have h := congrFun (hinj heq) 2
  norm_num at h

/-- Concrete 4-dimensional non-equilibrium periodic-orbit witness exercising
`thm4_2_limitSet_embedding_intrinsic` on `Ω ⊊ (Fin 4 → ℝ)`: `firstTwoProj` fails global
injectivity on `Fin 4 → ℝ`, yet the nontrivial stroboscopic limit set `ω` (`#ω ≥ 2`) embeds
`1`-Lipschitz-homeomorphically and dynamically into `Fin 2 → ℝ`. -/
theorem exists_fin4_periodic_limitSet_embedding_witness :
    ¬ Function.Injective (firstTwoProj (n := 4)) ∧
    ∃ (Ω : Set (Fin 4 → ℝ)) (T : ℝ) (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (φ₀ : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ) (ω : Set (Fin 4 → ℝ)),
      ω = {z : Fin 4 → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} ∧
      Ω ≠ Set.univ ∧ IsSimpleCyclicFeedbackField Ω T (-1) f ∧
      φ₀ 0 = x₀ ∧ ContinuousOn φ₀ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      Bornology.IsBounded (φ₀ '' Set.Ici 0) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧ closure (φ₀ '' Set.Ici 0) ⊆ Ω ∧
      ω.Nontrivial ∧ (firstTwoProj '' ω).Nontrivial ∧
      IsCompact ω ∧ IsCompact (firstTwoProj '' ω) ∧ Set.InjOn firstTwoProj ω ∧
      ∃ (e : ω ≃ₜ (firstTwoProj '' ω)) (P_ω : ω ≃ₜ ω) (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        (∀ z : ω, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e ∧ Continuous Φ ∧
        (∀ z : ω, Φ (firstTwoProj z.1) = firstTwoProj (P_ω z).1) ∧
        Dynamics.DynamicalEmbedsIn ⇑P_ω Φ := by
  refine ⟨not_injective_firstTwoProj_four, ?_⟩
  obtain ⟨Ω, T, f, φ₀, x₀, x, y, hΩ_ne, hf, hφ₀_init, hφ₀_cont, hφ₀_deriv,
    hK_comp, hK_sub, hx_cl, hy_cl, hxy, _⟩ := exists_fin4_thm4_1_intrinsic_witness
  have hφ₀_bdd : Bornology.IsBounded (φ₀ '' Set.Ici 0) :=
    hK_comp.isBounded.subset subset_closure
  obtain ⟨⟨_, hω_comp, hproj_comp⟩, _, hinj, _, e, P_ω, _, Φ,
    he_apply, he_lip, _, _, _, hΦ_cont, hΦ_eq, hΦ_emb⟩ :=
    thm4_2_limitSet_embedding_intrinsic hf hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub
  let ω : Set (Fin 4 → ℝ) :=
    {z : Fin 4 → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))}
  exact ⟨Ω, T, f, φ₀, x₀, ω, rfl, hΩ_ne, hf, hφ₀_init, hφ₀_cont, hφ₀_deriv, hφ₀_bdd, hK_comp,
    hK_sub, ⟨x, hx_cl, y, hy_cl, hxy⟩,
    ⟨firstTwoProj x, ⟨x, hx_cl, rfl⟩, firstTwoProj y, ⟨y, hy_cl, rfl⟩,
      fun heq ↦ hxy (hinj hx_cl hy_cl heq)⟩,
    hω_comp, hproj_comp, hinj, e, P_ω, Φ, he_apply, he_lip, hΦ_cont, hΦ_eq, hΦ_emb⟩

end Witnesses

end Papers.arxiv_2401_08137
