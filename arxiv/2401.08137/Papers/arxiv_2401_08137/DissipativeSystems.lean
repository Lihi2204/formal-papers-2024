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

public import Papers.arxiv_2401_08137.DissipativeTrapping
public import Papers.arxiv_2401_08137.LimitSetConstancy
public import Papers.arxiv_2401_08137.PlanarProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Dissipative General Cyclic Systems and Planar Limit-Set Embedding

This module combines the diagonal sign-gauge reduction, finite-time dissipative box entry,
sign-parameterized limit-set sign-variation constancy, and planar projection theory to establish
the compact planar dynamical embedding of Poincaré $\omega$-limit sets for general time-periodic
dissipative cyclic feedback systems (arbitrary sign signature $\delta \in \{1, -1\}^n$) under
standard Lean axioms:

1. **Absorbing-cube containment of stroboscopic limit sets**:
   `omegaLimit_subset_closedBall_of_finite_time_entry`,
   `discreteOmegaLimit_subset_closedBall_of_finite_time_entry`, and
   `image_firstTwoProj_subset_closedBall`.
2. **Diagonal sign-gauge bridge for general cyclic limit sets**:
   `gaugeLinearEquiv_mem_lambdaSetWith_iff`, `firstTwoProj_gaugeLinearEquiv_eq_iff`,
   `injOn_firstTwoProj_of_gaugeLinearEquiv_sub_mem_lambdaSetWith`,
   `gauge_limitSet_constancy_intrinsic`, `gauge_sub_mem_lambdaSetWith_of_mapClusterPt`, and
   `injOn_firstTwoProj_stroboscopicLimit`.
3. **Planar dynamical embedding for dissipative cyclic systems**:
   `thm5_1_dissipative_embedding` (for open convex domains $\Omega$ containing the invariant box
   `Metric.closedBall 0 (max ‖x₀‖ C)`) and `thm5_1_dissipative_embedding_univ` (for
   $\Omega = \mathbb{R}^n$ with no domain-containment hypothesis).
4. **Non-reduced `Fin 4` dissipative witnesses**:
   `exists_fin4_nonreduced_dissipative_witness` (negative feedback product on `Set.univ`) and
   `exists_fin4_nonreduced_pos_and_proper_domain_witness` (positive feedback product on a proper
   open convex ball $\Omega \neq \mathrm{univ}$).

## Source correspondence

Corresponds to `main.tex` Section 5.1 (L1370–1431) and Section 5.2 (Theorem 5.1, L1434–1449).

## Formalization notes

Section 5.2 (`main.tex` L1442–1448) states forward trapping and limit-set embedding for arbitrary
$x_0 \in \Omega$ on any nonempty open convex $\Omega \subseteq \mathbb{R}^n$; when
`Metric.closedBall 0 (max ‖x₀‖ C) ⊈ Ω`, trajectories can exit $\Omega$ in finite time even when
$[-C, C]^n \subseteq \Omega$ and **(H)** holds on $\mathbb{R}^n$ (see `Counterexamples.lean` and
`README.md`). Both `thm5_1_dissipative_embedding` (with `closedBall 0 (max ‖x₀‖ C) ⊆ Ω`) and
`thm5_1_dissipative_embedding_univ` ($\Omega = \mathrm{univ}$) are proved.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Absorbing-cube containment of stroboscopic limit sets -/

section AbsorbingCubeLimitSet

/-- If a forward trajectory `φ₀` enters `Metric.closedBall 0 C` at some finite time `t₁ ≥ 0` and
remains there for all `t ≥ t₁`, then every cluster point of the period-`T` stroboscopic sequence
`m ↦ φ₀ (m * T)` (`0 < T`) lies in `Metric.closedBall 0 C`. -/
theorem omegaLimit_subset_closedBall_of_finite_time_entry {n : ℕ} {C T : ℝ} (hT : 0 < T)
    {φ₀ : ℝ → Fin n → ℝ}
    (hentry : ∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) :
    {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} ⊆
      Metric.closedBall (0 : Fin n → ℝ) C := by
  obtain ⟨t₁, _, ht₁⟩ := hentry
  intro z hz
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      φ₀ ((m : ℝ) * T) ∈ Metric.closedBall (0 : Fin n → ℝ) C := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (t₁ / T), fun m hm ↦ ht₁ ((m : ℝ) * T) ?_⟩
    exact (div_le_iff₀ hT).mp ((Nat.le_ceil (t₁ / T)).trans (Nat.cast_le.mpr hm))
  by_contra hz_not
  have hfreq := (mapClusterPt_iff_frequently.mp hz) _
    (isClosed_closedBall.isOpen_compl.mem_nhds hz_not)
  exact hfreq (hev.mono fun _ hm hmc ↦ hmc hm)

/-- If the forward iterates of `P` at `x₀` agree with `m ↦ φ₀ (m * T)` (`0 < T`) and `φ₀` enters
`Metric.closedBall 0 C` in finite time and remains there, then
`Dynamics.discreteOmegaLimit P x₀ ⊆ Metric.closedBall 0 C`. -/
theorem discreteOmegaLimit_subset_closedBall_of_finite_time_entry {n : ℕ} {C T : ℝ} (hT : 0 < T)
    {P : (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hiter : ∀ m : ℕ, (P^[m]) x₀ = φ₀ ((m : ℝ) * T))
    (hentry : ∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) :
    Dynamics.discreteOmegaLimit P x₀ ⊆ Metric.closedBall (0 : Fin n → ℝ) C := by
  intro z hz
  have hseq : (fun m : ℕ ↦ (P^[m]) x₀) = fun m : ℕ ↦ φ₀ ((m : ℝ) * T) := funext hiter
  exact omegaLimit_subset_closedBall_of_finite_time_entry hT hentry
    (hseq ▸ Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt.mp hz)

/-- If `M ⊆ Metric.closedBall (0 : Fin n → ℝ) C`, then its planar projection `firstTwoProj '' M`
is contained in `Metric.closedBall (0 : Fin 2 → ℝ) C`. -/
theorem image_firstTwoProj_subset_closedBall {n : ℕ} {C : ℝ} {M : Set (Fin n → ℝ)}
    (hM : M ⊆ Metric.closedBall (0 : Fin n → ℝ) C) :
    firstTwoProj '' M ⊆ Metric.closedBall (0 : Fin 2 → ℝ) C := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hx
  simpa [Metric.mem_closedBall, dist_zero_right] using (norm_firstTwoProj_le x).trans hx'

end AbsorbingCubeLimitSet

/-! ### Diagonal sign-gauge bridge for general cyclic limit sets -/

section GaugeLimitSetBridge

/-- Every coordinate of the sign signature `δ` of a cyclic feedback field lies in `{1, -1}`. -/
theorem IsCyclicFeedbackField.sign_eq_one_or_neg_one {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {T : ℝ} {δ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsCyclicFeedbackField Ω T δ f) (i : Fin n) :
    δ i = 1 ∨ δ i = -1 :=
  (isCyclicFeedbackField_iff.mp hf).2.2.2.2.1 i

private lemma simpleSign_mul_self_of_pm_one {n : ℕ} {Δ : ℝ} (hΔ : Δ = 1 ∨ Δ = -1) (i : Fin n) :
    simpleSign Δ i * simpleSign Δ i = 1 := by
  rw [simpleSign_def]; split_ifs
  · rcases hΔ with rfl | rfl <;> norm_num
  · norm_num

/-- Diagonal sign-gauge invariance of the open dense cyclic sign cone: for any sign signature
`δ : Fin n → ℝ` with entries in `{1, -1}`,
`gaugeLinearEquiv δ hδ z ∈ lambdaSetWith (simpleSign (feedbackProduct δ))` if and only if
`z ∈ lambdaSetWith δ`. -/
theorem gaugeLinearEquiv_mem_lambdaSetWith_iff {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (z : Fin n → ℝ) :
    gaugeLinearEquiv δ hδ z ∈ lambdaSetWith (simpleSign (feedbackProduct δ)) ↔
      z ∈ lambdaSetWith δ := by
  let Δ := feedbackProduct δ
  have hΔ : Δ = 1 ∨ Δ = -1 := feedbackProduct_eq_one_or_neg_one hδ
  rw [mem_lambdaSetWith_iff, mem_lambdaSetWith_iff]
  refine forall_congr' fun i ↦ ?_
  have hzero : gaugeLinearEquiv δ hδ z i = 0 ↔ z i = 0 := by
    rw [gaugeLinearEquiv_apply, mul_eq_zero]; exact or_iff_right (gaugeWeight_ne_zero hδ i)
  have hμ : gaugeWeight δ (ODE.cyclicNext i) * gaugeWeight δ (ODE.cyclicPrev i) =
      (simpleSign Δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i)) * (simpleSign Δ i * δ i) := by
    calc gaugeWeight δ (ODE.cyclicNext i) * gaugeWeight δ (ODE.cyclicPrev i)
        = (gaugeWeight δ i * gaugeWeight δ i) *
            (gaugeWeight δ (ODE.cyclicNext i) * gaugeWeight δ (ODE.cyclicPrev i)) := by
            rw [gaugeWeight_mul_self hδ i, one_mul]
      _ = (gaugeWeight δ i * gaugeWeight δ (ODE.cyclicNext i)) *
            (gaugeWeight δ i * gaugeWeight δ (ODE.cyclicPrev i)) := by ring
      _ = (simpleSign Δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i)) *
            (simpleSign Δ i * δ i) := by
            rw [gaugeWeight_mul_next_eq_simpleSign hδ i, gaugeWeight_mul_prev_eq_simpleSign hδ i]
  have hprod : simpleSign Δ i * simpleSign Δ (ODE.cyclicNext i) *
      gaugeLinearEquiv δ hδ z (ODE.cyclicNext i) * gaugeLinearEquiv δ hδ z (ODE.cyclicPrev i) =
      δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z (ODE.cyclicPrev i) := by
    rw [gaugeLinearEquiv_apply, gaugeLinearEquiv_apply]
    calc simpleSign Δ i * simpleSign Δ (ODE.cyclicNext i) *
          (gaugeWeight δ (ODE.cyclicNext i) * z (ODE.cyclicNext i)) *
          (gaugeWeight δ (ODE.cyclicPrev i) * z (ODE.cyclicPrev i))
        = simpleSign Δ i * simpleSign Δ (ODE.cyclicNext i) *
            (gaugeWeight δ (ODE.cyclicNext i) * gaugeWeight δ (ODE.cyclicPrev i)) *
            (z (ODE.cyclicNext i) * z (ODE.cyclicPrev i)) := by ring
      _ = (simpleSign Δ i * simpleSign Δ i) *
            (simpleSign Δ (ODE.cyclicNext i) * simpleSign Δ (ODE.cyclicNext i)) *
            (δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z (ODE.cyclicPrev i)) := by
            rw [hμ]; ring
      _ = δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z (ODE.cyclicPrev i) := by
            rw [simpleSign_mul_self_of_pm_one hΔ i,
              simpleSign_mul_self_of_pm_one hΔ (ODE.cyclicNext i), one_mul, one_mul]
  rw [hzero, hprod]

/-- `firstTwoProj` agrees on `gaugeLinearEquiv δ hδ x` and `gaugeLinearEquiv δ hδ y` if and only
if it agrees on the untransformed vectors `x` and `y`. -/
theorem firstTwoProj_gaugeLinearEquiv_eq_iff {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x y : Fin n → ℝ) :
    firstTwoProj (gaugeLinearEquiv δ hδ x) = firstTwoProj (gaugeLinearEquiv δ hδ y) ↔
      firstTwoProj x = firstTwoProj y := by
  have himp : ∀ u v : Fin n → ℝ, firstTwoProj u = firstTwoProj v →
      firstTwoProj (gaugeLinearEquiv δ hδ u) = firstTwoProj (gaugeLinearEquiv δ hδ v) := by
    intro u v huv; ext k
    have hk_eq := congrFun huv k
    simp only [firstTwoProj_apply] at hk_eq ⊢
    split_ifs with hk
    · simp only [hk, ↓reduceDIte] at hk_eq
      rw [gaugeLinearEquiv_apply, gaugeLinearEquiv_apply, hk_eq]
    · rfl
  refine ⟨fun h ↦ ?_, himp x y⟩
  have h' := himp _ _ h
  rwa [gaugeLinearEquiv_self_apply, gaugeLinearEquiv_self_apply] at h'

/-- If `gaugeLinearEquiv δ hδ x - gaugeLinearEquiv δ hδ y ∈ lambdaSetWith δ'` for all distinct
`x, y ∈ M`, then `firstTwoProj` is injective directly on the untransformed subset `M`. -/
theorem injOn_firstTwoProj_of_gaugeLinearEquiv_sub_mem_lambdaSetWith {n : ℕ} [NeZero n]
    {δ δ' : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {M : Set (Fin n → ℝ)}
    (hM : ∀ x ∈ M, ∀ y ∈ M, x ≠ y →
      gaugeLinearEquiv δ hδ x - gaugeLinearEquiv δ hδ y ∈ lambdaSetWith δ') :
    Set.InjOn firstTwoProj M := by
  intro x hx y hy hxy
  by_contra hne
  have hGxy := (firstTwoProj_gaugeLinearEquiv_eq_iff hδ x y).mpr hxy
  have hsub : firstTwoProj (gaugeLinearEquiv δ hδ x - gaugeLinearEquiv δ hδ y) = 0 := by
    rw [firstTwoProj_sub, hGxy, sub_self]
  exact firstTwoProj_ne_zero_of_mem_lambdaSetWith (hM x hx y hy hne) hsub

/-- Intrinsic limit-set sign-variation constancy for general cyclic feedback systems with
arbitrary sign signature `δ`: for any forward trajectory `φ₀` on `[0, ∞)` with compact
forward-orbit closure inside `Ω` and any distinct stroboscopic cluster points `x, y` of
`m ↦ φ₀ (m * T)`, there exist global two-sided trajectories `φ_x, φ_y` of `f` in
`closure (φ₀ '' Set.Ici 0) ⊆ Ω` starting at `x, y` whose gauge-transformed difference stays in
`lambdaSetWith (simpleSign (feedbackProduct δ))` (equivalently `φ_x t - φ_y t ∈ lambdaSetWith δ`)
with constant `sigmaWith (simpleSign (feedbackProduct δ))` on all of `ℝ`. -/
theorem gauge_limitSet_constancy_intrinsic {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {T : ℝ} {δ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hf : IsCyclicFeedbackField Ω T δ f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω)
    {x y : Fin n → ℝ}
    (hx : x ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hy : y ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hxy : x ≠ y) :
    let G := gaugeLinearEquiv δ hf.sign_eq_one_or_neg_one
    ∃ φ_x φ_y : ℝ → Fin n → ℝ, φ_x 0 = x ∧ φ_y 0 = y ∧
      (∀ t : ℝ, φ_x t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_x t ∈ Ω ∧ HasDerivAt φ_x (f t (φ_x t)) t) ∧
      (∀ t : ℝ, φ_y t ∈ closure (φ₀ '' Set.Ici 0) ∧ φ_y t ∈ Ω ∧ HasDerivAt φ_y (f t (φ_y t)) t) ∧
      ∃ C : ℕ, C ≤ n ∧ (feedbackProduct δ = -1 → 1 ≤ C ∧ C ≤ tildeN n ∧ Odd C) ∧
        (feedbackProduct δ = 1 → Even C) ∧
        ∀ t : ℝ, G (φ_x t) - G (φ_y t) ∈ lambdaSetWith (simpleSign (feedbackProduct δ)) ∧
          φ_x t - φ_y t ∈ lambdaSetWith δ ∧
          sigmaWith (simpleSign (feedbackProduct δ)) (G (φ_x t) - G (φ_y t)) = C := by
  let hδ := hf.sign_eq_one_or_neg_one
  let G := gaugeLinearEquiv δ hδ
  let ψ₀ : ℝ → Fin n → ℝ := fun t ↦ G (φ₀ t)
  have hfG := isSimpleCyclicFeedbackField_gaugeTransformField hf hδ
  have hψ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt ψ₀ (gaugeTransformField δ f t (ψ₀ t)) t :=
    fun t ht ↦ (hasDerivAt_gaugeTransform_iff hδ).mp (hφ₀_deriv t ht)
  have hcl_eq : closure (ψ₀ '' Set.Ici 0) = G '' closure (φ₀ '' Set.Ici 0) := by
    rw [← Set.image_image G φ₀ (Set.Ici 0)]
    exact (G.toHomeomorph.image_closure (φ₀ '' Set.Ici 0)).symm
  have hKG_comp : IsCompact (closure (ψ₀ '' Set.Ici 0)) :=
    hcl_eq ▸ hK_comp.image G.continuous
  have hKG_sub : closure (ψ₀ '' Set.Ici 0) ⊆ G '' Ω := hcl_eq ▸ Set.image_mono hK_sub
  have hcl_tr : ∀ {w : Fin n → ℝ},
      MapClusterPt w Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T)) →
        MapClusterPt (G w) Filter.atTop (fun m : ℕ ↦ ψ₀ ((m : ℝ) * T)) := fun hw ↦ by
    change MapClusterPt (G _) Filter.atTop (G ∘ fun m : ℕ ↦ φ₀ ((m : ℝ) * T))
    rw [MapClusterPt, ← Filter.map_map, ← MapClusterPt]
    exact G.toHomeomorph.isInducing.mapClusterPt_iff.mpr hw
  obtain ⟨ψ_x, ψ_y, hψx0, hψy0, hψx_sol, hψy_sol, C, hCn, hCneg, hCpos, hC⟩ :=
    thm4_1_limitSet_constancy_intrinsic_with hfG (congrArg G hφ₀_init)
      (G.continuous.comp_continuousOn hφ₀_cont) hψ₀_deriv hKG_comp hKG_sub
      (hcl_tr hx) (hcl_tr hy) (G.injective.ne hxy)
  have hpull : ∀ {ψ : ℝ → Fin n → ℝ},
      (∀ t : ℝ, ψ t ∈ closure (ψ₀ '' Set.Ici 0) ∧ ψ t ∈ G '' Ω ∧
        HasDerivAt ψ (gaugeTransformField δ f t (ψ t)) t) →
      ∀ t : ℝ, G (ψ t) ∈ closure (φ₀ '' Set.Ici 0) ∧ G (ψ t) ∈ Ω ∧
        HasDerivAt (fun s ↦ G (ψ s)) (f t (G (ψ t))) t := fun {ψ} hψ t ↦ by
    obtain ⟨hmem_cl, ⟨v, hv, hv_eq⟩, hder⟩ := hψ t
    rw [hcl_eq] at hmem_cl; rcases hmem_cl with ⟨u, hu, hu_eq⟩
    refine ⟨by rw [← hu_eq, gaugeLinearEquiv_self_apply]; exact hu,
      by rw [← hv_eq, gaugeLinearEquiv_self_apply]; exact hv,
      (hasDerivAt_gaugeTransform_iff hδ).mpr ?_⟩
    have hself : (fun s ↦ G (G (ψ s))) = ψ := funext fun _ ↦ gaugeLinearEquiv_self_apply δ hδ _
    rwa [hself, gaugeLinearEquiv_self_apply]
  refine ⟨fun t ↦ G (ψ_x t), fun t ↦ G (ψ_y t),
    by dsimp; rw [hψx0, gaugeLinearEquiv_self_apply],
    by dsimp; rw [hψy0, gaugeLinearEquiv_self_apply],
    hpull hψx_sol, hpull hψy_sol, C, hCn, hCneg, hCpos, fun t ↦ ?_⟩
  have hGx : G (G (ψ_x t)) = ψ_x t := gaugeLinearEquiv_self_apply δ hδ (ψ_x t)
  have hGy : G (G (ψ_y t)) = ψ_y t := gaugeLinearEquiv_self_apply δ hδ (ψ_y t)
  rw [hGx, hGy]
  obtain ⟨hlamG, hsigG⟩ := hC t
  have hsubG : G (G (ψ_x t) - G (ψ_y t)) = ψ_x t - ψ_y t := by rw [map_sub, hGx, hGy]
  exact ⟨hlamG, (gaugeLinearEquiv_mem_lambdaSetWith_iff hδ _).mp (hsubG ▸ hlamG), hsigG⟩

/-- For any general cyclic feedback field `IsCyclicFeedbackField Ω T δ f` and forward trajectory
`φ₀` with compact forward-orbit closure inside `Ω`, any two distinct stroboscopic cluster points
`x, x'` satisfy `G x - G x' ∈ lambdaSetWith (simpleSign (feedbackProduct δ))` and
`x - x' ∈ lambdaSetWith δ`. -/
theorem gauge_sub_mem_lambdaSetWith_of_mapClusterPt {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {T : ℝ} {δ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hf : IsCyclicFeedbackField Ω T δ f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω)
    {x x' : Fin n → ℝ}
    (hx : x ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hx' : x' ∈ {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))})
    (hxx' : x ≠ x') :
    let G := gaugeLinearEquiv δ hf.sign_eq_one_or_neg_one
    G x - G x' ∈ lambdaSetWith (simpleSign (feedbackProduct δ)) ∧ x - x' ∈ lambdaSetWith δ := by
  obtain ⟨φ_x, φ_x', hx0, hx'0, -, -, _, -, -, -, hC⟩ :=
    gauge_limitSet_constancy_intrinsic hf hφ₀_init hφ₀_cont hφ₀_deriv hK_comp hK_sub hx hx' hxx'
  obtain ⟨hlamG, hlam, -⟩ := hC 0
  rw [hx0, hx'0] at hlamG hlam
  exact ⟨hlamG, hlam⟩

/-- `firstTwoProj` is injective directly on the untransformed stroboscopic limit set of any
forward trajectory `φ₀` of a general cyclic feedback field `IsCyclicFeedbackField Ω T δ f` with
compact forward-orbit closure inside `Ω`. -/
theorem injOn_firstTwoProj_stroboscopicLimit {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {T : ℝ} {δ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hf : IsCyclicFeedbackField Ω T δ f)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω) :
    Set.InjOn firstTwoProj
      {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} :=
  injOn_firstTwoProj_of_gaugeLinearEquiv_sub_mem_lambdaSetWith hf.sign_eq_one_or_neg_one
    fun _ hx _ hy hne ↦
      (gauge_sub_mem_lambdaSetWith_of_mapClusterPt hf hφ₀_init hφ₀_cont hφ₀_deriv
        hK_comp hK_sub hx hy hne).1

end GaugeLimitSetBridge

/-! ### Planar dynamical embedding for dissipative cyclic feedback systems -/

section DissipativeEmbedding

/-- Compact planar limit-set homeomorphism and ambient dynamical embedding for general
time-periodic dissipative cyclic feedback systems on an open convex domain `Ω` containing
`Metric.closedBall 0 (max ‖x₀‖ C)`. -/
theorem thm5_1_dissipative_embedding {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {C T : ℝ} {δ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsCyclicFeedbackField Ω T δ f) (hdiss : IsDissipativeCyclic Ω C T f)
    (x₀ : Fin n → ℝ) (hbox : Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ⊆ Ω) :
    ∃ (φ₀ : ℝ → Fin n → ℝ) (P : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)),
      let M := Dynamics.discreteOmegaLimit ⇑P x₀
      φ₀ 0 = x₀ ∧ Continuous φ₀ ∧ (∀ t ≥ 0, φ₀ t ∈ Ω) ∧
      (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∀ ψ : ℝ → Fin n → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t ≥ 0, ψ t ∈ Ω) → (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) → ∀ t ≥ 0, ψ t = φ₀ t) ∧
      (∀ m : ℕ, (P^[m]) x₀ = φ₀ ((m : ℝ) * T)) ∧
      M = {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} ∧
      ⇑P '' M = M ∧
      (∀ x ∈ M, ∃ φ_x : ℝ → Fin n → ℝ,
        φ_x 0 = x ∧ φ_x T = P x ∧ ∀ t : ℝ, φ_x t ∈ Ω ∧ HasDerivAt φ_x (f t (φ_x t)) t) ∧
      M.Nonempty ∧ IsCompact M ∧ M ⊆ Metric.closedBall (0 : Fin n → ℝ) C ∧
      IsCompact (firstTwoProj '' M) ∧
      firstTwoProj '' M ⊆ Metric.closedBall (0 : Fin 2 → ℝ) C ∧
      Set.InjOn firstTwoProj M ∧
      (∃ e : M ≃ₜ (firstTwoProj '' M),
        (∀ z : M, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e) ∧
      (∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous Φ ∧
        (∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (P x)) ∧
        Dynamics.DynamicalEmbedsIn
          ⇑(invariantSetHomeomorph P (image_discreteOmegaLimit_eq P x₀)) Φ) := by
  rcases isCyclicFeedbackField_iff.mp hf with ⟨hT, hΩ_open, -, -, -, hf_c1, hf_per, -, -, -⟩
  obtain ⟨φ₀, hinit, hcont, -, hmem_Ω, hderiv, hK_comp, -, hK_sub, -, hentry, huniq⟩ :=
    hf.exists_global_sol_and_finite_time_entry hdiss x₀ hbox
  have hderiv_Ioi : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t :=
    fun t ht ↦ hderiv t (Set.mem_Ioi.mp ht).le
  obtain ⟨ε, _, _, L, hg_per, hg_cont, hg_lip, _, hiter_eq, _, hM_ne, hM_comp, hM_inv, _,
      hglobal, _⟩ :=
    omega_limit_global_sol_of_compact_forwardOrbit hΩ_open hf_c1 hT hf_per
      hinit hcont.continuousOn hderiv_Ioi hK_comp hK_sub
  let g := cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f
  let P := poincareHomeomorph g T hT hg_per hg_cont hg_lip
  let M := Dynamics.discreteOmegaLimit ⇑P x₀
  have hseq : (fun m : ℕ ↦ (P^[m]) x₀) = fun m : ℕ ↦ φ₀ ((m : ℝ) * T) := funext hiter_eq
  have hM_eq :
      M = {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} := by
    ext z; rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, hseq]; rfl
  have hM_ball : M ⊆ Metric.closedBall (0 : Fin n → ℝ) C :=
    discreteOmegaLimit_subset_closedBall_of_finite_time_entry hT hiter_eq hentry
  have hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ := fun x hx y hy hxy ↦
    (gauge_sub_mem_lambdaSetWith_of_mapClusterPt hf hinit hcont.continuousOn hderiv_Ioi
      hK_comp hK_sub (hM_eq ▸ hx) (hM_eq ▸ hy) hxy).2
  have hM_global_sol : ∀ x ∈ M, ∃ φ_x : ℝ → Fin n → ℝ,
      φ_x 0 = x ∧ φ_x T = P x ∧ ∀ t : ℝ, φ_x t ∈ Ω ∧ HasDerivAt φ_x (f t (φ_x t)) t :=
    fun x hx ↦ ⟨fun t ↦ nonautFlow g 0 t x, nonautFlow_self g 0 x,
      (poincareHomeomorph_apply g T hT hg_per hg_cont hg_lip x).symm, fun t ↦ (hglobal x hx t).2⟩
  refine ⟨φ₀, P, hinit, hcont, hmem_Ω, hderiv, hentry, huniq, hiter_eq, hM_eq, hM_inv,
    hM_global_sol, hM_ne, hM_comp, hM_ball, isCompact_image_firstTwoProj hM_comp,
    image_firstTwoProj_subset_closedBall hM_ball,
    injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam,
    ⟨planarSubsetHomeomorph hM_comp hM_lam, coe_planarSubsetHomeomorph_apply hM_comp hM_lam,
      lipschitzWith_one_planarSubsetHomeomorph hM_comp hM_lam⟩,
    exists_continuous_dynamicalEmbedsIn_plane P (image_discreteOmegaLimit_eq P x₀) hM_comp hM_lam⟩

/-- Global specialization of `thm5_1_dissipative_embedding` to `Ω = Set.univ`, requiring no
domain-containment hypothesis on `x₀` or `C`. -/
theorem thm5_1_dissipative_embedding_univ {n : ℕ} [NeZero n]
    {C T : ℝ} {δ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsCyclicFeedbackField (Set.univ : Set (Fin n → ℝ)) T δ f)
    (hdiss : IsDissipativeCyclic (Set.univ : Set (Fin n → ℝ)) C T f) (x₀ : Fin n → ℝ) :
    ∃ (φ₀ : ℝ → Fin n → ℝ) (P : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)),
      let M := Dynamics.discreteOmegaLimit ⇑P x₀
      φ₀ 0 = x₀ ∧ Continuous φ₀ ∧ (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∀ ψ : ℝ → Fin n → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) → ∀ t ≥ 0, ψ t = φ₀ t) ∧
      (∀ m : ℕ, (P^[m]) x₀ = φ₀ ((m : ℝ) * T)) ∧
      M = {z : Fin n → ℝ | MapClusterPt z Filter.atTop (fun m : ℕ ↦ φ₀ ((m : ℝ) * T))} ∧
      ⇑P '' M = M ∧
      (∀ x ∈ M, ∃ φ_x : ℝ → Fin n → ℝ,
        φ_x 0 = x ∧ φ_x T = P x ∧ ∀ t : ℝ, HasDerivAt φ_x (f t (φ_x t)) t) ∧
      M.Nonempty ∧ IsCompact M ∧ M ⊆ Metric.closedBall (0 : Fin n → ℝ) C ∧
      IsCompact (firstTwoProj '' M) ∧
      firstTwoProj '' M ⊆ Metric.closedBall (0 : Fin 2 → ℝ) C ∧
      Set.InjOn firstTwoProj M ∧
      (∃ e : M ≃ₜ (firstTwoProj '' M),
        (∀ z : M, (e z : Fin 2 → ℝ) = firstTwoProj z.1) ∧ LipschitzWith 1 ⇑e) ∧
      (∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous Φ ∧
        (∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (P x)) ∧
        Dynamics.DynamicalEmbedsIn
          ⇑(invariantSetHomeomorph P (image_discreteOmegaLimit_eq P x₀)) Φ) := by
  obtain ⟨φ₀, P, hinit, hcont, -, hderiv, hentry, huniq, hiter, hM_eq, hM_inv, hsol,
      hM_ne, hM_comp, hM_ball, himg_comp, himg_ball, hinj, he, hΦ⟩ :=
    thm5_1_dissipative_embedding hf hdiss x₀ (Set.subset_univ _)
  refine ⟨φ₀, P, hinit, hcont, hderiv, hentry,
    fun ψ hψ0 hψc hψd ↦ huniq ψ hψ0 hψc (fun _ _ ↦ Set.mem_univ _) hψd,
    hiter, hM_eq, hM_inv, fun x hx ↦ ?_, hM_ne, hM_comp, hM_ball, himg_comp, himg_ball, hinj,
    he, hΦ⟩
  obtain ⟨φ_x, hx0, hxT, hxd⟩ := hsol x hx
  exact ⟨φ_x, hx0, hxT, fun t ↦ (hxd t).2⟩

end DissipativeEmbedding

/-! ### Non-reduced `Fin 4` dissipative witnesses -/

section Witnesses

private noncomputable def nonreducedDissipativeField (δ : Fin 4 → ℝ) :
    ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun t x i ↦ -(3 + Real.cos (2 * Real.pi * t)) * x i + δ i * x (ODE.cyclicPrev i)

private lemma partialDeriv_nonreducedDissipativeField (δ : Fin 4 → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    partialDeriv (nonreducedDissipativeField δ) t x i j =
      -(3 + Real.cos (2 * Real.pi * t)) * (if j = i then 1 else 0) +
        δ i * (if j = ODE.cyclicPrev i then 1 else 0) := by
  let pi := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  let pp := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) (ODE.cyclicPrev i)
  have hfd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ nonreducedDissipativeField δ t y i)
      ((-(3 + Real.cos (2 * Real.pi * t))) • pi + δ i • pp) x :=
    (pi.hasFDerivAt.const_mul (-(3 + Real.cos (2 * Real.pi * t)))).add
      (pp.hasFDerivAt.const_mul (δ i))
  rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]
  simp only [add_apply, smul_apply, smul_eq_mul, pi, pp, ContinuousLinearMap.proj_apply,
    Pi.single_apply]
  congr 2 <;> simp [@eq_comm (Fin 4)]

private lemma isCyclicFeedbackField_nonreducedDissipativeField {Ω : Set (Fin 4 → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {δ : Fin 4 → ℝ} (hδ : ∀ i : Fin 4, δ i = 1 ∨ δ i = -1) :
    IsCyclicFeedbackField Ω 1 δ (nonreducedDissipativeField δ) := by
  refine isCyclicFeedbackField_iff.mpr ⟨one_pos, hΩ_open, hΩ_conv, hΩ_ne, hδ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiff.contDiffOn ?_; rw [contDiff_pi]; intro i
    have hcos : ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ -(3 + Real.cos (2 * Real.pi * p.1))) :=
      (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).neg
    exact (hcos.mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).comp contDiff_snd)).add
      (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (ODE.cyclicPrev i)).comp contDiff_snd))
  · intro t x _; ext i; dsimp [nonreducedDissipativeField]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · intro t x _ i j hji hjp _; rw [partialDeriv_nonreducedDissipativeField]; simp [hji, hjp]
  · intro t x _ i
    have hp_ne : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by decide) i
    rw [partialDeriv_nonreducedDissipativeField]
    simp only [hp_ne, ↓reduceIte, mul_zero, zero_add, mul_one]
    rcases hδ i with h | h <;> norm_num [h]
  · intro t x _ i
    rw [partialDeriv_nonreducedDissipativeField]
    simp [cyclicNext_ne_self (by decide) i, cyclicNext_ne_cyclicPrev (by decide) i]

private lemma isDissipativeCyclic_nonreducedDissipativeField (Ω : Set (Fin 4 → ℝ))
    {δ : Fin 4 → ℝ} (hδ : ∀ i : Fin 4, δ i = 1 ∨ δ i = -1) :
    IsDissipativeCyclic Ω 1 1 (nonreducedDissipativeField δ) := by
  rw [isDissipativeCyclic_def]
  refine ⟨one_pos, fun t _ x _ i hCi hprev _ ↦ ?_⟩
  dsimp [nonreducedDissipativeField]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
  have hxi_sq : 1 ≤ (x i) ^ 2 := by rw [← sq_abs]; nlinarith
  have hδ_abs : |δ i| = 1 := by rcases hδ i with h | h <;> simp [h]
  have hcross : δ i * x (ODE.cyclicPrev i) * x i ≤ (x i) ^ 2 := calc
    δ i * x (ODE.cyclicPrev i) * x i ≤ |δ i * x (ODE.cyclicPrev i) * x i| := le_abs_self _
    _ = |x (ODE.cyclicPrev i)| * |x i| := by rw [abs_mul, abs_mul, hδ_abs, one_mul]
    _ ≤ |x i| * |x i| := mul_le_mul_of_nonneg_right hprev (abs_nonneg _)
    _ = (x i) ^ 2 := by rw [← sq_abs, pow_two]
  nlinarith

private lemma two_vec_not_mem_closedBall_one :
    (fun _ : Fin 4 ↦ (2 : ℝ)) ∉ Metric.closedBall (0 : Fin 4 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff_abs_le zero_le_one]; push Not; exact ⟨0, by norm_num⟩

/-- Non-vacuity witness on `Fin 4 → ℝ`: an explicit `1`-periodic cyclic feedback vector field on
`Set.univ` with non-reduced sign signature `δ = ![-1, -1, -1, 1]` (`∀ Δ, δ ≠ simpleSign Δ` and
`feedbackProduct δ = -1`), satisfying `IsCyclicFeedbackField Set.univ 1 δ f` and
`IsDissipativeCyclic Set.univ 1 1 f`, together with an initial state `x₀` outside the absorbing
cube `Metric.closedBall 0 1`, its global unique forward ODE trajectory `φ₀`, and the true global
time-`1` Poincaré homeomorphism `P` of `f` satisfying `thm5_1_dissipative_embedding_univ`. -/
theorem exists_fin4_nonreduced_dissipative_witness :
    ∃ (δ : Fin 4 → ℝ) (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x₀ : Fin 4 → ℝ)
      (φ₀ : ℝ → Fin 4 → ℝ) (P : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)),
      (∀ Δ : ℝ, δ ≠ simpleSign Δ) ∧ feedbackProduct δ = -1 ∧
      IsCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 δ f ∧
      IsDissipativeCyclic (Set.univ : Set (Fin 4 → ℝ)) 1 1 f ∧
      x₀ ∉ Metric.closedBall (0 : Fin 4 → ℝ) 1 ∧
      φ₀ 0 = x₀ ∧ Continuous φ₀ ∧ (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin 4 → ℝ) 1) ∧
      (∀ ψ : ℝ → Fin 4 → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) → ∀ t ≥ 0, ψ t = φ₀ t) ∧
      (∀ x : Fin 4 → ℝ, ∃ φ_x : ℝ → Fin 4 → ℝ,
        φ_x 0 = x ∧ φ_x 1 = P x ∧ ∀ t : ℝ, HasDerivAt φ_x (f t (φ_x t)) t) ∧
      (∀ m : ℕ, (P^[m]) x₀ = φ₀ (m : ℝ)) ∧
      Dynamics.discreteOmegaLimit ⇑P x₀ ⊆ Metric.closedBall (0 : Fin 4 → ℝ) 1 ∧
      Set.InjOn firstTwoProj (Dynamics.discreteOmegaLimit ⇑P x₀) ∧
      (∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous Φ ∧
        (∀ x ∈ Dynamics.discreteOmegaLimit ⇑P x₀, Φ (firstTwoProj x) = firstTwoProj (P x)) ∧
        Dynamics.DynamicalEmbedsIn
          ⇑(invariantSetHomeomorph P (image_discreteOmegaLimit_eq P x₀)) Φ) := by
  let δ : Fin 4 → ℝ := ![-1, -1, -1, 1]
  let f := nonreducedDissipativeField δ
  let x₀ : Fin 4 → ℝ := fun _ ↦ 2
  have hδ : ∀ i : Fin 4, δ i = 1 ∨ δ i = -1 := fun i ↦ by fin_cases i <;> simp [δ]
  have hnot_sim : ∀ Δ : ℝ, δ ≠ simpleSign Δ := fun Δ h_eq ↦ by
    have h1 := congrFun h_eq 1; simp [δ] at h1; norm_num at h1
  have hprod : feedbackProduct δ = -1 := by simp [feedbackProduct_def, Fin.prod_univ_four, δ]
  have hf := isCyclicFeedbackField_nonreducedDissipativeField isOpen_univ convex_univ
    Set.univ_nonempty hδ
  have hdiss := isDissipativeCyclic_nonreducedDissipativeField Set.univ hδ
  have hf_per : ∀ t x, f (t + 1) x = f t x := fun t x ↦ by
    ext i; dsimp [f, nonreducedDissipativeField]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hf_cont : ∀ x, Continuous (fun t ↦ f t x) := fun x ↦ continuous_pi fun i ↦
    ((continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).neg.mul continuous_const).add continuous_const
  have hf_lip : ∀ t, LipschitzWith 5 (f t) := fun t ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply]
    dsimp [f, nonreducedDissipativeField]
    have hcos_abs : |-(3 + Real.cos (2 * Real.pi * t))| ≤ 4 := by
      have h1 : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
      have h2 : Real.cos (2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
      rw [abs_neg, abs_of_nonneg (by linarith)]
      linarith
    have hδ_abs : |δ i| = 1 := by rcases hδ i with h | h <;> simp [h]
    have hxi : |x i - y i| ≤ ‖x - y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) i
    have hxp : |x (ODE.cyclicPrev i) - y (ODE.cyclicPrev i)| ≤ ‖x - y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) (ODE.cyclicPrev i)
    have hsplit : -(3 + Real.cos (2 * Real.pi * t)) * x i + δ i * x (ODE.cyclicPrev i) -
        (-(3 + Real.cos (2 * Real.pi * t)) * y i + δ i * y (ODE.cyclicPrev i)) =
        -(3 + Real.cos (2 * Real.pi * t)) * (x i - y i) +
          δ i * (x (ODE.cyclicPrev i) - y (ODE.cyclicPrev i)) := by ring
    rw [hsplit]
    calc |-(3 + Real.cos (2 * Real.pi * t)) * (x i - y i) +
          δ i * (x (ODE.cyclicPrev i) - y (ODE.cyclicPrev i))|
        ≤ |-(3 + Real.cos (2 * Real.pi * t)) * (x i - y i)| +
          |δ i * (x (ODE.cyclicPrev i) - y (ODE.cyclicPrev i))| := abs_add_le _ _
      _ = |-(3 + Real.cos (2 * Real.pi * t))| * |x i - y i| +
          |δ i| * |x (ODE.cyclicPrev i) - y (ODE.cyclicPrev i)| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * ‖x - y‖ + 1 * ‖x - y‖ := add_le_add
          (mul_le_mul hcos_abs hxi (abs_nonneg _) (by norm_num))
          (by rw [hδ_abs]; exact mul_le_mul_of_nonneg_left hxp zero_le_one)
      _ = 5 * ‖x - y‖ := by ring
  let P := poincareHomeomorph f 1 one_pos hf_per hf_cont hf_lip
  obtain ⟨φ₀, P_cut, hinit, hcont, hderiv, hentry, huniq, hiter_cut, -, -, hsol,
      -, -, hM_cut_ball, -, -, hinj_cut, -, ⟨Φ, hΦ_cont, hΦ_eq_cut, hΦ_emb_cut⟩⟩ :=
    thm5_1_dissipative_embedding_univ hf hdiss x₀
  have hφ₀_flow : ∀ t ≥ 0, φ₀ t = nonautFlow f 0 t x₀ := fun t ht ↦
    nonautFlow_eq_of_hasDerivAt hf_cont hf_lip ⟨le_rfl, ht⟩ hcont.continuousOn hinit
      (fun s hs ↦ hderiv s hs.1.le) t ⟨ht, le_rfl⟩
  have hiter : ∀ m : ℕ, (P^[m]) x₀ = φ₀ (m : ℝ) := fun m ↦ by
    rw [poincareHomeomorph_iterate_apply f 1 one_pos hf_per hf_cont hf_lip m x₀, mul_one]
    exact (hφ₀_flow (m : ℝ) (Nat.cast_nonneg m)).symm
  have hiter_eq_cut : (fun m : ℕ ↦ (P^[m]) x₀) = fun m : ℕ ↦ (P_cut^[m]) x₀ := by
    funext m
    rw [hiter m]
    simpa only [mul_one] using (hiter_cut m).symm
  have hM_eq : Dynamics.discreteOmegaLimit ⇑P x₀ = Dynamics.discreteOmegaLimit ⇑P_cut x₀ := by
    ext z
    rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt,
      Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, hiter_eq_cut]
  have hP_eq : ∀ x ∈ Dynamics.discreteOmegaLimit ⇑P_cut x₀, P x = P_cut x := by
    intro x hx
    obtain ⟨φ_x, hx0, hx1, hxd⟩ := hsol x hx
    rw [poincareHomeomorph_apply f 1 one_pos hf_per hf_cont hf_lip x,
      ← nonautFlow_eq_of_hasDerivAt_univ hf_cont hf_lip hx0 hxd 1, hx1]
  have hP_global : ∀ x : Fin 4 → ℝ, ∃ φ_x : ℝ → Fin 4 → ℝ,
      φ_x 0 = x ∧ φ_x 1 = P x ∧ ∀ t : ℝ, HasDerivAt φ_x (f t (φ_x t)) t := fun x ↦
    ⟨fun t ↦ nonautFlow f 0 t x, nonautFlow_self f 0 x,
      (poincareHomeomorph_apply f 1 one_pos hf_per hf_cont hf_lip x).symm,
      fun t ↦ hasDerivAt_nonautFlow hf_cont hf_lip 0 t x⟩
  have hconj : Dynamics.IsTopologicallyConjugate
      ⇑(invariantSetHomeomorph P (image_discreteOmegaLimit_eq P x₀))
      ⇑(invariantSetHomeomorph P_cut (image_discreteOmegaLimit_eq P_cut x₀)) := by
    refine Dynamics.isTopologicallyConjugate_iff.mpr ⟨Homeomorph.setCongr hM_eq, ?_⟩
    rw [Homeomorph.isTopologicalConjugacy_iff]
    rintro ⟨x, hx⟩
    have hcoe : ∀ y : ↥(Dynamics.discreteOmegaLimit ⇑P x₀),
        ((Homeomorph.setCongr hM_eq y : ↥(Dynamics.discreteOmegaLimit ⇑P_cut x₀)) : Fin 4 → ℝ) =
          y.1 := fun _ ↦ rfl
    apply Subtype.ext
    rw [hcoe, coe_invariantSetHomeomorph_apply, coe_invariantSetHomeomorph_apply, hcoe]
    exact hP_eq x (hM_eq ▸ hx)
  refine ⟨δ, f, x₀, φ₀, P, hnot_sim, hprod, hf, hdiss, two_vec_not_mem_closedBall_one,
    hinit, hcont, hderiv, hentry, huniq, hP_global, hiter, hM_eq ▸ hM_cut_ball,
    hM_eq ▸ hinj_cut, ⟨Φ, hΦ_cont, fun x hx ↦ ?_, hconj.dynamicalEmbedsIn_iff_left.mpr hΦ_emb_cut⟩⟩
  have hx' : x ∈ Dynamics.discreteOmegaLimit ⇑P_cut x₀ := hM_eq ▸ hx
  rw [hΦ_eq_cut x hx', hP_eq x hx']

/-- Non-vacuity witness on a proper bounded open convex subset `Ω ⊂ Fin 4 → ℝ` (`Ω ≠ Set.univ`)
with non-reduced positive-feedback sign signature `δ = ![-1, -1, 1, 1]` (`feedbackProduct δ = 1`),
jointly satisfying all hypotheses of `thm5_1_dissipative_embedding` for an initial point outside
`Metric.closedBall 0 1`. -/
theorem exists_fin4_nonreduced_pos_and_proper_domain_witness :
    ∃ (Ω : Set (Fin 4 → ℝ)) (δ : Fin 4 → ℝ) (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (x₀ : Fin 4 → ℝ), Ω ≠ Set.univ ∧ (∀ Δ : ℝ, δ ≠ simpleSign Δ) ∧ feedbackProduct δ = 1 ∧
      IsCyclicFeedbackField Ω 1 δ f ∧ IsDissipativeCyclic Ω 1 1 f ∧
      x₀ ∉ Metric.closedBall (0 : Fin 4 → ℝ) 1 ∧
      Metric.closedBall (0 : Fin 4 → ℝ) (max ‖x₀‖ 1) ⊆ Ω := by
  let Ω : Set (Fin 4 → ℝ) := Metric.ball 0 3
  let δ : Fin 4 → ℝ := ![-1, -1, 1, 1]
  let x₀ : Fin 4 → ℝ := fun _ ↦ 2
  have hδ : ∀ i : Fin 4, δ i = 1 ∨ δ i = -1 := fun i ↦ by fin_cases i <;> simp [δ]
  have hΩ_ne_univ : Ω ≠ Set.univ := fun h ↦ by
    have hmem : (fun _ : Fin 4 ↦ (4 : ℝ)) ∈ Ω := h.symm ▸ Set.mem_univ _
    have h0 := (norm_le_pi_norm (fun _ : Fin 4 ↦ (4 : ℝ)) 0).trans_lt
      (by simpa [Ω, dist_zero_right] using hmem : ‖(fun _ : Fin 4 ↦ (4 : ℝ))‖ < 3)
    norm_num at h0
  have hnot_sim : ∀ Δ : ℝ, δ ≠ simpleSign Δ := fun Δ h_eq ↦ by
    have h1 := congrFun h_eq 1; simp [δ] at h1; norm_num at h1
  have hprod : feedbackProduct δ = 1 := by simp [feedbackProduct_def, Fin.prod_univ_four, δ]
  have hx₀_norm : ‖x₀‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num [x₀]
  exact ⟨Ω, δ, nonreducedDissipativeField δ, x₀, hΩ_ne_univ, hnot_sim, hprod,
    isCyclicFeedbackField_nonreducedDissipativeField Metric.isOpen_ball (convex_ball 0 3)
      ⟨0, Metric.mem_ball_self (by norm_num)⟩ hδ,
    isDissipativeCyclic_nonreducedDissipativeField Ω hδ, two_vec_not_mem_closedBall_one,
    (Metric.closedBall_subset_closedBall (max_le hx₀_norm (by norm_num))).trans
      (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3))⟩

end Witnesses

end Papers.arxiv_2401_08137
