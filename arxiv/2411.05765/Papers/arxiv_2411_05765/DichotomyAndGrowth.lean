module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heli Elorreaga, Juan Peña, Gonzalo Robledo,
   "Uniform $h$-dichotomies: noncritical uniformity and expansivity", arXiv:2411.05765,
   https://arxiv.org/abs/2411.05765v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05765.LinearSystem

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform `h`-Dichotomies and Uniform Bounded `h`-Growth / `h`-Decay

This module formalizes Definition `1` (`HasUniformHDichotomy`), solution splitting into
`h`-contractions and `h`-expansions, and Section 3 of Elorreaga, Peña, and Robledo
(`arXiv:2411.05765`) on uniform bounded `h`-growth, uniform bounded `h`-decay, uniform
continuity with respect to initial conditions, and the exponent comparison `α ≤ β`.

## Main declarations

- `Papers.arxiv_2411_05765.IsInvariantProjector`: idempotent family `P(t)` satisfying
  `P(t) Φ(t, s) = Φ(t, s) P(s)`.
- `Papers.arxiv_2411_05765.HasUniformHDichotomy`,
  `Papers.arxiv_2411_05765.HasUniformHDichotomyWith`: uniform `h`-dichotomy on `ℐ ⊆ J`
  (Definition `1`, `(1.2)`–`(1.3)`), together with equivalent forms `(2.5)` and `(2.12)`.
- `Papers.arxiv_2411_05765.HasUniformBoundedHGrowth`,
  `Papers.arxiv_2411_05765.HasUniformBoundedHDecay`,
  `Papers.arxiv_2411_05765.HasUniformBoundedHGrowthDecay`: Definitions `2`, `3`, and `4`.
- `Papers.arxiv_2411_05765.hasUniformBoundedHGrowth_iff`: Lemma `3.1` (`(3.5)`).
- `Papers.arxiv_2411_05765.hasUniformBoundedHDecay_iff`: Lemma `3.2` (`(3.6)`).
- `Papers.arxiv_2411_05765.hasUniformBoundedHGrowthDecay_iff`: Lemma `3.3` (`(3.8)`).
- `Papers.arxiv_2411_05765.hasUniformBoundedHGrowthDecay_iff_uniformContinuous_initialData`:
  Remark `1`.
- `Papers.arxiv_2411_05765.alpha_le_beta_of_dichotomy_of_boundedGrowthDecay`: Lemma `3.4`.

## Source correspondence

- Section 1 (`arXiv:2411.05765`, Definition `1`, `(1.2)`–`(1.4)`): `IsInvariantProjector`,
  `HasUniformHDichotomyWith`, `HasUniformHDichotomy`, `solution_splitting`.
- Section 2 (`(2.5)`, `(2.12)`): `hasUniformHDichotomy_iff_mul_inv`,
  `hasUniformHDichotomy_iff_dist`.
- Section 3 (`(3.1)`–`(3.8)`, Lemmas `3.1`–`3.4`, Remark `1`):
  `HasUniformBoundedHGrowth`, `HasUniformBoundedHDecay`, `HasUniformBoundedHGrowthDecay`,
  `hasUniformBoundedHGrowth_of_stepanovBound`, `hasUniformBoundedHGrowth_iff`,
  `hasUniformBoundedHDecay_iff`, `hasUniformBoundedHGrowthDecay_iff`,
  `uniformContinuous_initialData_of_boundedHGrowthDecay`,
  `hasUniformBoundedHGrowthDecay_iff_uniformContinuous_initialData`,
  `alpha_le_beta_of_dichotomy_of_boundedGrowthDecay`.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Real Set Topology

namespace Papers.arxiv_2411_05765

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An invariant projector family `P(t)` for `x'(t) = A(t) x(t)` on `ℐ ⊆ J`: each `P(t)` is
idempotent (`P(t)^2 = P(t)`) and commutes with the transition operator `Φ(t, s)`. -/
structure IsInvariantProjector (J : Set ℝ) (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ)
    (P : ℝ → (E →L[ℝ] E)) : Prop where
  /-- `P(t)` is a projection for every `t ∈ ℐ`. -/
  idempotent : ∀ t ∈ ℐ, P t * P t = P t
  /-- Invariance `P(t) Φ(t, s) = Φ(t, s) P(s)` for all `t, s ∈ ℐ`. -/
  invariant : ∀ t ∈ ℐ, ∀ s ∈ ℐ,
    P t * transitionMatrix J A t s = transitionMatrix J A t s * P s

omit [CompleteSpace E] in
lemma IsInvariantProjector.complement_idempotent {J : Set ℝ} {A : ℝ → (E →L[ℝ] E)} {ℐ : Set ℝ}
    {P : ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector J A ℐ P) {t : ℝ} (ht : t ∈ ℐ) :
    (1 - P t) * (1 - P t) = 1 - P t := by
  calc (1 - P t) * (1 - P t) = 1 - P t - P t + P t * P t := by noncomm_ring
    _ = 1 - P t := by rw [hP.idempotent t ht]; abel

omit [CompleteSpace E] in
lemma IsInvariantProjector.complement_invariant {J : Set ℝ} {A : ℝ → (E →L[ℝ] E)} {ℐ : Set ℝ}
    {P : ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector J A ℐ P) {t s : ℝ} (ht : t ∈ ℐ)
    (hs : s ∈ ℐ) :
    (1 - P t) * transitionMatrix J A t s = transitionMatrix J A t s * (1 - P s) := by
  calc (1 - P t) * transitionMatrix J A t s
      = transitionMatrix J A t s - P t * transitionMatrix J A t s := by noncomm_ring
    _ = transitionMatrix J A t s - transitionMatrix J A t s * P s := by
          rw [hP.invariant t ht s hs]
    _ = transitionMatrix J A t s * (1 - P s) := by noncomm_ring

/-- Explicit-witness form of uniform `h`-dichotomy on `ℐ ⊆ J` with invariant projector
family `P(t)`, constant `K ≥ 1`, and exponent `α > 0`. -/
@[expose, nolint defsWithUnderscore] def HasUniformHDichotomyWith (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) (P : ℝ → (E →L[ℝ] E)) (K α : ℝ) : Prop :=
  1 ≤ K ∧ 0 < α ∧ IsInvariantProjector J A ℐ P ∧
    (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
      ‖transitionMatrix J A t s * P s‖ ≤ K * (h.val t / h.val s) ^ (-α)) ∧
    (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
      ‖transitionMatrix J A t s * (1 - P s)‖ ≤ K * (h.val s / h.val t) ^ (-α))

/-- Definition `1`: the system `x'(t) = A(t) x(t)` has a *uniform `h`-dichotomy* on `ℐ ⊆ J`
if there exist an invariant projector family `P(t)` and constants `K ≥ 1`, `α > 0` satisfying
`(1.3)` with `Q(t) = I - P(t)`. -/
@[expose, nolint defsWithUnderscore] def HasUniformHDichotomy (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) : Prop :=
  ∃ (P : ℝ → (E →L[ℝ] E)) (K α : ℝ), 1 ≤ K ∧ 0 < α ∧ IsInvariantProjector J A ℐ P ∧
    (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
      ‖transitionMatrix J A t s * P s‖ ≤ K * (h.val t / h.val s) ^ (-α)) ∧
    (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
      ‖transitionMatrix J A t s * (1 - P s)‖ ≤ K * (h.val s / h.val t) ^ (-α))

omit [CompleteSpace E] in
/-- Alternative perspective `(2.5)` for uniform `h`-dichotomy using `h(t * s^{*-1})^{-\alpha}`. -/
theorem hasUniformHDichotomy_iff_mul_inv {J : Set ℝ} (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} {ℐ : Set ℝ} :
    HasUniformHDichotomy J h A ℐ ↔
      ∃ (P : ℝ → (E →L[ℝ] E)) (K α : ℝ), 1 ≤ K ∧ 0 < α ∧ IsInvariantProjector J A ℐ P ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
          ‖transitionMatrix J A t s * P s‖ ≤ K * h.val (h.mul t (h.inv s)) ^ (-α)) ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
          ‖transitionMatrix J A t s * (1 - P s)‖ ≤ K * h.val (h.mul s (h.inv t)) ^ (-α)) := by
  simp only [HasUniformHDichotomy, h.val_mul, h.val_inv, ← div_eq_mul_inv]

omit [CompleteSpace E] in
/-- Alternative perspective `(2.12)` for uniform `h`-dichotomy using `h(d_*(t, s))^{-\alpha}`. -/
theorem hasUniformHDichotomy_iff_dist {J : Set ℝ} (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} {ℐ : Set ℝ} :
    HasUniformHDichotomy J h A ℐ ↔
      ∃ (P : ℝ → (E →L[ℝ] E)) (K α : ℝ), 1 ≤ K ∧ 0 < α ∧ IsInvariantProjector J A ℐ P ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
          ‖transitionMatrix J A t s * P s‖ ≤ K * h.val (h.dist t s) ^ (-α)) ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
          ‖transitionMatrix J A t s * (1 - P s)‖ ≤ K * h.val (h.dist t s) ^ (-α)) := by
  rw [hasUniformHDichotomy_iff_mul_inv]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, K, α, hK, hα, hP, h1, h2⟩
    refine ⟨P, K, α, hK, hα, hP, ?_, ?_⟩
    · intro s t hs ht hst
      rw [h.dist_of_le hst]
      exact h1 s t hs ht hst
    · intro s t hs ht hts
      rw [h.dist_of_ge hts]
      exact h2 s t hs ht hts
  · rintro ⟨P, K, α, hK, hα, hP, h1, h2⟩
    refine ⟨P, K, α, hK, hα, hP, ?_, ?_⟩
    · intro s t hs ht hst
      have := h1 s t hs ht hst
      rwa [h.dist_of_le hst] at this
    · intro s t hs ht hts
      have := h2 s t hs ht hts
      rwa [h.dist_of_ge hts] at this

/-- Solution decomposition `(1.4)` into `h`-contractive and `h`-expansive parts. -/
theorem solution_splitting {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) (P : ℝ → (E →L[ℝ] E)) (t₀ t : J) :
    x t = transitionMatrix J A t t₀ (P t₀ (x t₀)) +
      transitionMatrix J A t t₀ ((1 - P t₀) (x t₀)) := by
  have hsum : P t₀ (x t₀) + (1 - P t₀) (x t₀) = x t₀ := by
    simp [one_apply_eq_self]
  rw [← map_add, hsum]
  exact eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx t₀.2 t.2

/-- Definition `2` (`(3.1)`): uniform bounded `h`-growth on `ℐ ⊆ J`. -/
@[expose, nolint defsWithUnderscore] def HasUniformBoundedHGrowth (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) : Prop :=
  ∃ (T : J) (C : ℝ), h.one < T ∧ 1 ≤ C ∧ ∀ x : ℝ → E, IsLinearSolution A J x →
    ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C * ‖x s‖

/-- Definition `3` (`(3.2)`): uniform bounded `h`-decay on `ℐ ⊆ J`. -/
@[expose, nolint defsWithUnderscore] def HasUniformBoundedHDecay (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) : Prop :=
  ∃ (T : J) (C : ℝ), h.one < T ∧ 1 ≤ C ∧ ∀ x : ℝ → E, IsLinearSolution A J x →
    ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → h.mul s (h.inv T) ≤ t → t ≤ s → ‖x t‖ ≤ C * ‖x s‖

/-- Definition `4` (`(3.3)`): uniform bounded `h`-growth and `h`-decay on `ℐ ⊆ J`. -/
@[expose, nolint defsWithUnderscore] def HasUniformBoundedHGrowthDecay (J : Set ℝ)
    (h : GrowthRate J) (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) : Prop :=
  ∃ (T : J) (C : ℝ), h.one < T ∧ 1 ≤ C ∧ ∀ x : ℝ → E, IsLinearSolution A J x →
    ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → h.mul s (h.inv T) ≤ t → t ≤ h.mul s T →
      ‖x t‖ ≤ C * ‖x s‖

end Definitions

private lemma exists_two_step_window {J : Set ℝ} (h : GrowthRate J) {K₀ β : ℝ}
    (hK₀ : 1 ≤ K₀) (hβ : 0 ≤ β) :
    ∃ (T : J) (C : ℝ), h.one < T ∧ 1 ≤ C ∧ C = K₀ * h.val T ^ β := by
  let T : J := h.invReal 2 zero_lt_two
  have hT : h.one < T := by
    rw [← h.val_lt_iff, h.val_one, h.val_invReal zero_lt_two]
    norm_num
  have hT_ge1 : 1 ≤ h.val T := by
    rw [← h.val_one, h.val_le_iff]
    exact hT.le
  exact ⟨T, K₀ * h.val T ^ β, hT,
    one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_rpow hT_ge1 hβ), rfl⟩

/-! ### Section 3: Characterizations of Bounded `h`-Growth and `h`-Decay -/

section BoundedGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Stepanov-type integral bound `sup_{s ∈ ℐ} ∫_s^{s*T} ‖A(u)‖ du ≤ M` implies uniform bounded
`h`-growth on `ℐ` (Section 3, p. 6). -/
theorem hasUniformBoundedHGrowth_of_stepanovBound {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ}
    {T : J} (hT : h.one < T) {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ s : J, (s : ℝ) ∈ ℐ → ∫ u in (s : ℝ)..(h.mul s T : ℝ), ‖A u‖ ≤ M) :
    HasUniformBoundedHGrowth J h A ℐ := by
  refine ⟨T, Real.exp M, hT, Real.one_le_exp hM, ?_⟩
  intro x hx s t hs _ hst htT
  rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2]
  have hnorm := norm_transitionMatrix_le_exp_integral hJ hA s.2 t.2 hst
  have hint_mono : (∫ u in (s : ℝ)..(t : ℝ), ‖A u‖) ≤
      ∫ u in (s : ℝ)..(h.mul s T : ℝ), ‖A u‖ := by
    have hsub : Set.Icc (s : ℝ) (h.mul s T : ℝ) ⊆ J := by
      have h1 := hJ.ordConnected.uIcc_subset s.2 (h.mul s T).2
      rwa [Set.uIcc_of_le (a := (s : ℝ)) (b := (h.mul s T : ℝ)) (hst.trans htT)] at h1
    refine intervalIntegral.integral_mono_interval (le_rfl : (s : ℝ) ≤ s) hst htT
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    exact ((continuous_norm.comp_continuousOn hA).mono hsub).intervalIntegrable_of_Icc
      (hst.trans htT)
  calc ‖transitionMatrix J A t s (x s)‖
      ≤ ‖transitionMatrix J A t s‖ * ‖x s‖ := (transitionMatrix J A t s).le_opNorm _
    _ ≤ Real.exp (∫ u in (s : ℝ)..(t : ℝ), ‖A u‖) * ‖x s‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ Real.exp M * ‖x s‖ := by
          gcongr
          exact hint_mono.trans (hstep s hs)

/-- Lemma `3.1` (`(3.5)`): uniform bounded `h`-growth on an interval `ℐ ⊆ J` is equivalent to
`‖Φ(t, s)‖ ≤ K₀ (h(t)/h(s))^β` for all `t ≥ s` in `ℐ`. -/
theorem hasUniformBoundedHGrowth_iff {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ} (hℐ : ℐ.OrdConnected) :
    HasUniformBoundedHGrowth J h A ℐ ↔
      ∃ K₀ β : ℝ, 1 ≤ K₀ ∧ 0 ≤ β ∧ ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
        ‖transitionMatrix J A t s‖ ≤ K₀ * (h.val t / h.val s) ^ β := by
  constructor
  · rintro ⟨T, C, hT, hC, hbg⟩
    have hC_pos : 0 < C := by linarith
    have hT_gt1 : 1 < h.val T := by
      rw [← h.val_one, h.val_lt_iff]
      exact hT
    have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
    let β : ℝ := Real.log C / Real.log (h.val T)
    have hβ : 0 ≤ β := div_nonneg (Real.log_nonneg hC) hlogT.le
    refine ⟨C, β, hC, hβ, ?_⟩
    intro s t hs ht hst
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC_pos.le (Real.rpow_nonneg (div_nonneg (h.pos t).le (h.pos s).le) _)) fun ξ ↦ ?_
    obtain ⟨n, hn_lo, hn_hi⟩ := h.exists_zpow_partition hT hst
    let x : ℝ → E := fun r ↦ transitionMatrix J A r s ξ
    have hx_sol : IsLinearSolution A J x := isLinearSolution_transitionMatrix_apply hJ hA s.1 ξ
    have hxs : x s = ξ := by simp [x, transitionMatrix_self hJ hA s.1]
    have hstep : ∀ k : ℕ, k ≤ n → ‖x (h.mul s (h.zpow T k))‖ ≤ C ^ k * ‖ξ‖ := by
      intro k hk
      induction k with
      | zero =>
        simp [hxs]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        let u_k : J := h.mul s (h.zpow T k)
        let u_k1 : J := h.mul s (h.zpow T (k + 1))
        have hu_k_ge : s ≤ u_k := by
          rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
          exact le_mul_of_one_le_right (h.pos s).le (one_le_pow₀ hT_gt1.le)
        have hu_k1_le : u_k1 ≤ t := by
          have hk1_le : (k + 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
          have hpow : h.zpow T (k + 1) ≤ h.zpow T n := by
            rw [← h.val_le_iff, h.val_zpow, h.val_zpow]
            exact zpow_le_zpow_right₀ hT_gt1.le hk1_le
          exact ((h.mul_le_mul_left_iff s).mpr hpow).trans hn_lo
        have hu_rel : u_k1 = h.mul u_k T := by
          apply h.val_inj.mp
          simp [u_k, u_k1, zpow_add₀ (h.pos T).ne', _root_.mul_assoc]
        have hu_le : u_k ≤ u_k1 := by
          refine (h.mul_le_mul_left_iff s).mpr ?_
          rw [← h.val_le_iff, h.val_zpow, h.val_zpow]
          exact zpow_le_zpow_right₀ hT_gt1.le (by exact_mod_cast Nat.le_succ k)
        have hu_k_mem : (u_k : ℝ) ∈ ℐ := hℐ.out hs ht ⟨hu_k_ge, hu_le.trans hu_k1_le⟩
        have hu_k1_mem : (u_k1 : ℝ) ∈ ℐ := hℐ.out hs ht ⟨hu_k_ge.trans hu_le, hu_k1_le⟩
        calc ‖x u_k1‖ ≤ C * ‖x u_k‖ :=
              hbg x hx_sol u_k u_k1 hu_k_mem hu_k1_mem hu_le (by rw [hu_rel])
          _ ≤ C * (C ^ k * ‖ξ‖) := mul_le_mul_of_nonneg_left (ih hk_le) (by linarith)
          _ = C ^ (k + 1) * ‖ξ‖ := by ring
    let u_n : J := h.mul s (h.zpow T n)
    have hu_n_ge : s ≤ u_n := by
      rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
      exact le_mul_of_one_le_right (h.pos s).le (one_le_pow₀ hT_gt1.le)
    have hu_n_mem : (u_n : ℝ) ∈ ℐ := hℐ.out hs ht ⟨hu_n_ge, hn_lo⟩
    have ht_le_unT : t ≤ h.mul u_n T := by
      have : h.mul u_n T = h.mul s (h.zpow T (n + 1)) := by
        apply h.val_inj.mp
        simp [u_n, zpow_add₀ (h.pos T).ne', _root_.mul_assoc]
      rw [this]
      exact hn_hi.le
    have hxt_bound : ‖x t‖ ≤ C ^ (n + 1) * ‖ξ‖ := by
      calc ‖x t‖ ≤ C * ‖x u_n‖ := hbg x hx_sol u_n t hu_n_mem ht hn_lo ht_le_unT
        _ ≤ C * (C ^ n * ‖ξ‖) := mul_le_mul_of_nonneg_left (hstep n le_rfl) (by linarith)
        _ = C ^ (n + 1) * ‖ξ‖ := by ring
    have hpow_le : C ^ n ≤ (h.val t / h.val s) ^ β := by
      have hTn_le : h.val T ^ n ≤ h.val t / h.val s := by
        rw [← zpow_natCast, ← h.val_zpow]
        have := h.val_le_iff.mpr hn_lo
        rw [h.val_mul] at this
        exact (le_div_iff₀ (h.pos s)).mpr (by rwa [_root_.mul_comm])
      have hlog_n : (n : ℝ) ≤ Real.log (h.val t / h.val s) / Real.log (h.val T) := by
        rw [le_div_iff₀ hlogT]
        have h1 := Real.log_le_log (pow_pos (h.pos T) n) hTn_le
        rwa [Real.log_pow] at h1
      have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
      rw [Real.rpow_def_of_pos hratio_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hC_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hlog_n (Real.log_nonneg hC)
      dsimp only [β]
      linarith [show Real.log (h.val t / h.val s) / Real.log (h.val T) * Real.log C =
        Real.log (h.val t / h.val s) * (Real.log C / Real.log (h.val T)) by ring]
    calc ‖transitionMatrix J A t s ξ‖ = ‖x t‖ := rfl
      _ ≤ C ^ (n + 1) * ‖ξ‖ := hxt_bound
      _ = C * C ^ n * ‖ξ‖ := by ring
      _ ≤ C * (h.val t / h.val s) ^ β * ‖ξ‖ := by gcongr
  · rintro ⟨K₀, β, hK₀, hβ, hmat⟩
    have hK₀_pos : 0 < K₀ := by linarith
    obtain ⟨T, C, hT, hC, hC_eq⟩ := exists_two_step_window h hK₀ hβ
    refine ⟨T, C, hT, hC, ?_⟩
    intro x hx s t hs ht hst htT
    rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2]
    have hratio_le : h.val t / h.val s ≤ h.val T := by
      rw [div_le_iff₀ (h.pos s), _root_.mul_comm, ← h.val_mul, h.val_le_iff]
      exact htT
    have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
    calc ‖transitionMatrix J A t s (x s)‖
        ≤ ‖transitionMatrix J A t s‖ * ‖x s‖ := (transitionMatrix J A t s).le_opNorm _
      _ ≤ K₀ * (h.val t / h.val s) ^ β * ‖x s‖ :=
            mul_le_mul_of_nonneg_right (hmat s t hs ht hst) (norm_nonneg _)
      _ ≤ C * ‖x s‖ := by
            rw [hC_eq]
            gcongr

/-- Lemma `3.2` (`(3.6)`): uniform bounded `h`-decay on an interval `ℐ ⊆ J` is equivalent to
`‖Φ(t, s)‖ ≤ K₀ (h(s)/h(t))^β` for all `t ≤ s` in `ℐ`. -/
theorem hasUniformBoundedHDecay_iff {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ} (hℐ : ℐ.OrdConnected) :
    HasUniformBoundedHDecay J h A ℐ ↔
      ∃ K₀ β : ℝ, 1 ≤ K₀ ∧ 0 ≤ β ∧ ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
        ‖transitionMatrix J A t s‖ ≤ K₀ * (h.val s / h.val t) ^ β := by
  constructor
  · rintro ⟨T, C, hT, hC, hbd⟩
    have hC_pos : 0 < C := by linarith
    have hT_gt1 : 1 < h.val T := by
      rw [← h.val_one, h.val_lt_iff]
      exact hT
    have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
    let β : ℝ := Real.log C / Real.log (h.val T)
    have hβ : 0 ≤ β := div_nonneg (Real.log_nonneg hC) hlogT.le
    refine ⟨C, β, hC, hβ, ?_⟩
    intro s t hs ht hts
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC_pos.le (Real.rpow_nonneg (div_nonneg (h.pos s).le (h.pos t).le) _)) fun ξ ↦ ?_
    obtain ⟨n, hn_lo, hn_hi⟩ := h.exists_zpow_partition hT hts
    let x : ℝ → E := fun r ↦ transitionMatrix J A r s ξ
    have hx_sol : IsLinearSolution A J x := isLinearSolution_transitionMatrix_apply hJ hA s.1 ξ
    have hxs : x s = ξ := by simp [x, transitionMatrix_self hJ hA s.1]
    have hstep : ∀ k : ℕ, k ≤ n → ‖x (h.mul s (h.zpow T (-k)))‖ ≤ C ^ k * ‖ξ‖ := by
      intro k hk
      induction k with
      | zero =>
        simp [hxs]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        let u_k : J := h.mul s (h.zpow T (-k))
        let u_k1 : J := h.mul s (h.zpow T (-(k + 1 : ℕ)))
        have hzk : h.val (h.zpow T (-k)) ≤ 1 := by
          rw [h.val_zpow, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hT_gt1.le)
        have hu_k_le_s : u_k ≤ s := by
          rw [← h.val_le_iff, h.val_mul]
          exact mul_le_of_le_one_right (h.pos s).le hzk
        have ht_le_uk1 : t ≤ u_k1 := by
          have hk1_le : -(n : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by
            have hkn : (k + 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
            push_cast
            linarith
          have h1 := (h.mul_le_mul_right_iff (h.zpow T (-n))).mpr hn_lo
          have hcancel : h.mul (h.mul t (h.zpow T n)) (h.zpow T (-n)) = t := by
            rw [h.mul_assoc, ← h.zpow_add, add_neg_cancel, h.zpow_zero, h.mul_one]
          rw [hcancel] at h1
          have hpow : h.zpow T (-n) ≤ h.zpow T (-(k + 1 : ℕ)) := by
            rw [← h.val_le_iff, h.val_zpow, h.val_zpow]
            exact zpow_le_zpow_right₀ hT_gt1.le hk1_le
          exact h1.trans ((h.mul_le_mul_left_iff s).mpr hpow)
        have hu_k1_le_uk : u_k1 ≤ u_k := by
          rw [← h.val_le_iff, h.val_mul, h.val_mul, h.val_zpow, h.val_zpow,
            zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (h.pos s).le
          exact inv_anti₀ (pow_pos (h.pos T) k) (pow_le_pow_right₀ hT_gt1.le (Nat.le_succ k))
        have hu_k_mem : (u_k : ℝ) ∈ ℐ := hℐ.out ht hs ⟨ht_le_uk1.trans hu_k1_le_uk, hu_k_le_s⟩
        have hu_k1_mem : (u_k1 : ℝ) ∈ ℐ := hℐ.out ht hs ⟨ht_le_uk1, hu_k1_le_uk.trans hu_k_le_s⟩
        have hu_rel : u_k1 = h.mul u_k (h.inv T) := by
          apply h.val_inj.mp
          have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + -1 := by push_cast; ring
          simp only [u_k, u_k1, hexp, h.val_mul, h.val_zpow, h.val_inv,
            zpow_add₀ (h.pos T).ne', zpow_neg_one]
          ring
        calc ‖x u_k1‖ ≤ C * ‖x u_k‖ :=
              hbd x hx_sol u_k u_k1 hu_k_mem hu_k1_mem (by rw [hu_rel]) hu_k1_le_uk
          _ ≤ C * (C ^ k * ‖ξ‖) := mul_le_mul_of_nonneg_left (ih hk_le) (by linarith)
          _ = C ^ (k + 1) * ‖ξ‖ := by ring
    let u_n : J := h.mul s (h.zpow T (-n))
    have hu_n_le_s : u_n ≤ s := by
      rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_right (h.pos s).le (inv_le_one_of_one_le₀ (one_le_pow₀ hT_gt1.le))
    have ht_le_un : t ≤ u_n := by
      have h1 := (h.mul_le_mul_right_iff (h.zpow T (-n))).mpr hn_lo
      have h2 : h.mul (h.mul t (h.zpow T n)) (h.zpow T (-n)) = t := by
        rw [h.mul_assoc, ← h.zpow_add, add_neg_cancel, h.zpow_zero, h.mul_one]
      rwa [h2] at h1
    have hun_invT_le_t : h.mul u_n (h.inv T) ≤ t := by
      have h1 := (h.mul_le_mul_right_iff (h.zpow T (-(n + 1 : ℕ)))).mpr hn_hi.le
      have h2 : h.mul u_n (h.inv T) = h.mul s (h.zpow T (-(n + 1 : ℕ))) := by
        apply h.val_inj.mp
        have hexp : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 := by push_cast; ring
        simp only [u_n, hexp, h.val_mul, h.val_zpow, h.val_inv,
          zpow_add₀ (h.pos T).ne', zpow_neg_one]
        ring
      have h3 : h.mul (h.mul t (h.zpow T (n + 1))) (h.zpow T (-(n + 1 : ℕ))) = t := by
        rw [h.mul_assoc, ← h.zpow_add]
        have hexp0 : ((n : ℤ) + 1) + -((n + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
        rw [hexp0, h.zpow_zero, h.mul_one]
      rw [h2]
      rwa [h3] at h1
    have hu_n_mem : (u_n : ℝ) ∈ ℐ := hℐ.out ht hs ⟨ht_le_un, hu_n_le_s⟩
    have hxt_bound : ‖x t‖ ≤ C ^ (n + 1) * ‖ξ‖ := by
      calc ‖x t‖ ≤ C * ‖x u_n‖ := hbd x hx_sol u_n t hu_n_mem ht hun_invT_le_t ht_le_un
        _ ≤ C * (C ^ n * ‖ξ‖) := mul_le_mul_of_nonneg_left (hstep n le_rfl) (by linarith)
        _ = C ^ (n + 1) * ‖ξ‖ := by ring
    have hpow_le : C ^ n ≤ (h.val s / h.val t) ^ β := by
      have hTn_le : h.val T ^ n ≤ h.val s / h.val t := by
        rw [← zpow_natCast, ← h.val_zpow]
        have := h.val_le_iff.mpr hn_lo
        rw [h.val_mul] at this
        exact (le_div_iff₀ (h.pos t)).mpr (by rwa [_root_.mul_comm])
      have hlog_n : (n : ℝ) ≤ Real.log (h.val s / h.val t) / Real.log (h.val T) := by
        rw [le_div_iff₀ hlogT]
        have h1 := Real.log_le_log (pow_pos (h.pos T) n) hTn_le
        rwa [Real.log_pow] at h1
      have hratio_pos : 0 < h.val s / h.val t := div_pos (h.pos s) (h.pos t)
      rw [Real.rpow_def_of_pos hratio_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hC_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hlog_n (Real.log_nonneg hC)
      dsimp only [β]
      linarith [show Real.log (h.val s / h.val t) / Real.log (h.val T) * Real.log C =
        Real.log (h.val s / h.val t) * (Real.log C / Real.log (h.val T)) by ring]
    calc ‖transitionMatrix J A t s ξ‖ = ‖x t‖ := rfl
      _ ≤ C ^ (n + 1) * ‖ξ‖ := hxt_bound
      _ = C * C ^ n * ‖ξ‖ := by ring
      _ ≤ C * (h.val s / h.val t) ^ β * ‖ξ‖ := by gcongr
  · rintro ⟨K₀, β, hK₀, hβ, hmat⟩
    have hK₀_pos : 0 < K₀ := by linarith
    obtain ⟨T, C, hT, hC, hC_eq⟩ := exists_two_step_window h hK₀ hβ
    refine ⟨T, C, hT, hC, ?_⟩
    intro x hx s t hs ht hinvT hts
    rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2]
    have hratio_le : h.val s / h.val t ≤ h.val T := by
      rw [div_le_iff₀ (h.pos t)]
      have h1 := h.val_le_iff.mpr hinvT
      rw [h.val_mul, h.val_inv, ← div_eq_mul_inv, div_le_iff₀ (h.pos T)] at h1
      rwa [_root_.mul_comm] at h1
    have hratio_pos : 0 < h.val s / h.val t := div_pos (h.pos s) (h.pos t)
    calc ‖transitionMatrix J A t s (x s)‖
        ≤ ‖transitionMatrix J A t s‖ * ‖x s‖ := (transitionMatrix J A t s).le_opNorm _
      _ ≤ K₀ * (h.val s / h.val t) ^ β * ‖x s‖ :=
            mul_le_mul_of_nonneg_right (hmat s t hs ht hts) (norm_nonneg _)
      _ ≤ C * ‖x s‖ := by
            rw [hC_eq]
            gcongr

/-- Lemma `3.3` (`(3.8)`): uniform bounded `h`-growth and `h`-decay on an interval `ℐ ⊆ J`
is equivalent to `‖Φ(t, s)‖ ≤ K₀ h(|t * s^{*-1}|_*)^β` for all `t, s ∈ ℐ`. -/
theorem hasUniformBoundedHGrowthDecay_iff {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ} (hℐ : ℐ.OrdConnected) :
    HasUniformBoundedHGrowthDecay J h A ℐ ↔
      ∃ K₀ β : ℝ, 1 ≤ K₀ ∧ 0 ≤ β ∧ ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ →
        ‖transitionMatrix J A t s‖ ≤ K₀ * h.val (h.dist t s) ^ β := by
  constructor
  · intro hbgd
    have hbg : HasUniformBoundedHGrowth J h A ℐ := by
      rcases hbgd with ⟨T, C, hT, hC, hfor⟩
      refine ⟨T, C, hT, hC, fun x hx s t hs ht hst htT ↦ ?_⟩
      have h1 : h.mul s (h.inv T) ≤ s := by
        rw [← h.val_le_iff, h.val_mul, h.val_inv]
        have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
        exact mul_le_of_le_one_right (h.pos s).le (inv_le_one_of_one_le₀ hT1)
      exact hfor x hx s t hs ht (h1.trans hst) htT
    have hbd : HasUniformBoundedHDecay J h A ℐ := by
      rcases hbgd with ⟨T, C, hT, hC, hfor⟩
      refine ⟨T, C, hT, hC, fun x hx s t hs ht hinvT hts ↦ ?_⟩
      have h1 : s ≤ h.mul s T := by
        rw [← h.val_le_iff, h.val_mul]
        have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
        exact le_mul_of_one_le_right (h.pos s).le hT1
      exact hfor x hx s t hs ht hinvT (hts.trans h1)
    obtain ⟨K₁, β₁, hK₁, hβ₁, hmat1⟩ := (hasUniformBoundedHGrowth_iff hJ h hA hℐ).mp hbg
    obtain ⟨K₂, β₂, hK₂, hβ₂, hmat2⟩ := (hasUniformBoundedHDecay_iff hJ h hA hℐ).mp hbd
    let K₀ : ℝ := max K₁ K₂
    let β : ℝ := max β₁ β₂
    refine ⟨K₀, β, hK₁.trans (le_max_left _ _), hβ₁.trans (le_max_left _ _), ?_⟩
    intro s t hs ht
    rcases le_total s t with hst | hts
    · rw [h.dist_of_le hst, h.val_mul, h.val_inv, ← div_eq_mul_inv]
      have hratio_ge1 : 1 ≤ h.val t / h.val s :=
        (one_le_div (h.pos s)).mpr (h.val_le_iff.mpr hst)
      calc ‖transitionMatrix J A t s‖
          ≤ K₁ * (h.val t / h.val s) ^ β₁ := hmat1 s t hs ht hst
        _ ≤ K₀ * (h.val t / h.val s) ^ β :=
              mul_le_mul (le_max_left _ _)
                (Real.rpow_le_rpow_of_exponent_le hratio_ge1 (le_max_left _ _))
                (by positivity) (by positivity)
    · rw [h.dist_of_ge hts, h.val_mul, h.val_inv, ← div_eq_mul_inv]
      have hratio_ge1 : 1 ≤ h.val s / h.val t :=
        (one_le_div (h.pos t)).mpr (h.val_le_iff.mpr hts)
      calc ‖transitionMatrix J A t s‖
          ≤ K₂ * (h.val s / h.val t) ^ β₂ := hmat2 s t hs ht hts
        _ ≤ K₀ * (h.val s / h.val t) ^ β :=
              mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hratio_ge1 (le_max_right _ _))
                (by positivity) (by positivity)
  · rintro ⟨K₀, β, hK₀, hβ, hmat⟩
    have hK₀_pos : 0 < K₀ := by linarith
    obtain ⟨T, C, hT, hC, hC_eq⟩ := exists_two_step_window h hK₀ hβ
    refine ⟨T, C, hT, hC, ?_⟩
    intro x hx s t hs ht hinvT htT
    rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2]
    have hdist_le : h.dist t s ≤ T := h.dist_le_iff_between.mpr ⟨hinvT, htT⟩
    have hval_le : h.val (h.dist t s) ≤ h.val T := h.val_le_iff.mpr hdist_le
    have hdist_nn : 0 ≤ h.val (h.dist t s) := (h.pos _).le
    calc ‖transitionMatrix J A t s (x s)‖
        ≤ ‖transitionMatrix J A t s‖ * ‖x s‖ := (transitionMatrix J A t s).le_opNorm _
      _ ≤ K₀ * h.val (h.dist t s) ^ β * ‖x s‖ :=
            mul_le_mul_of_nonneg_right (hmat s t hs ht) (norm_nonneg _)
      _ ≤ C * ‖x s‖ := by
            rw [hC_eq]
            gcongr

omit [CompleteSpace E] in
/-- Remark `1` (forward direction): uniform bounded `h`-growth and `h`-decay implies uniform
continuity of solutions with respect to initial data on bounded `d_*`-strips
`L^{*-1} ≤ t * τ^{*-1} ≤ L`. -/
theorem uniformContinuous_initialData_of_boundedHGrowthDecay {J : Set ℝ}
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} {ℐ : Set ℝ} {K₀ β : ℝ}
    (hK₀ : 1 ≤ K₀) (hβ : 0 ≤ β)
    (hmat : ∀ τ t : J, (τ : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ →
      ‖transitionMatrix J A t τ‖ ≤ K₀ * h.val (h.dist t τ) ^ β)
    (L : J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ξ₁ ξ₂ : E) (t τ : J),
      (t : ℝ) ∈ ℐ → (τ : ℝ) ∈ ℐ →
      h.inv L ≤ h.mul t (h.inv τ) → h.mul t (h.inv τ) ≤ L →
      ‖ξ₁ - ξ₂‖ < δ → ‖transitionMatrix J A t τ ξ₁ - transitionMatrix J A t τ ξ₂‖ < ε := by
  have hL_pos : 0 < h.val L := h.pos L
  let M : ℝ := K₀ * h.val L ^ β
  have hM : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos hL_pos β)
  refine ⟨ε / M, div_pos hε hM, ?_⟩
  intro ξ₁ ξ₂ t τ ht hτ hlo hhi hξ
  have hdist_le : h.dist t τ ≤ L := h.dist_le_iff.mpr ⟨hlo, hhi⟩
  have hval_le : h.val (h.dist t τ) ≤ h.val L := h.val_le_iff.mpr hdist_le
  have hdist_nn : 0 ≤ h.val (h.dist t τ) := (h.pos _).le
  rw [← map_sub]
  calc ‖transitionMatrix J A t τ (ξ₁ - ξ₂)‖
      ≤ ‖transitionMatrix J A t τ‖ * ‖ξ₁ - ξ₂‖ := (transitionMatrix J A t τ).le_opNorm _
    _ ≤ K₀ * h.val (h.dist t τ) ^ β * ‖ξ₁ - ξ₂‖ :=
          mul_le_mul_of_nonneg_right (hmat τ t hτ ht) (norm_nonneg _)
    _ ≤ M * ‖ξ₁ - ξ₂‖ := by
          dsimp only [M]
          gcongr
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hξ hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Remark `1`: on an interval `ℐ ⊆ J`, uniform bounded `h`-growth and `h`-decay is equivalent
to uniform continuity of solutions with respect to initial data on bounded `d_*`-strips
`L^{*-1} ≤ t * τ^{*-1} ≤ L` for each `L > e_*` and `ε > 0`. -/
theorem hasUniformBoundedHGrowthDecay_iff_uniformContinuous_initialData {J : Set ℝ}
    (hJ : IsTimeDomain J) (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)}
    (hA : ContinuousOn A J) {ℐ : Set ℝ} (hℐ : ℐ.OrdConnected) :
    HasUniformBoundedHGrowthDecay J h A ℐ ↔
      ∀ (L : J), h.one < L → ∀ {ε : ℝ}, 0 < ε →
        ∃ δ > 0, ∀ (ξ₁ ξ₂ : E) (t τ : J),
          (t : ℝ) ∈ ℐ → (τ : ℝ) ∈ ℐ →
          h.inv L ≤ h.mul t (h.inv τ) → h.mul t (h.inv τ) ≤ L →
          ‖ξ₁ - ξ₂‖ < δ →
          ‖transitionMatrix J A t τ ξ₁ - transitionMatrix J A t τ ξ₂‖ < ε := by
  constructor
  · intro hbgd L _ ε hε
    obtain ⟨K₀, β, hK₀, hβ, hmat⟩ :=
      (hasUniformBoundedHGrowthDecay_iff hJ h hA hℐ).mp hbgd
    exact uniformContinuous_initialData_of_boundedHGrowthDecay h hK₀ hβ
      (fun τ t hτ ht ↦ hmat τ t hτ ht) L hε
  · intro huc
    let T : J := h.invReal 2 (by norm_num)
    have hT : h.one < T := by
      rw [← h.val_lt_iff, h.val_one, h.val_invReal]
      norm_num
    obtain ⟨δ, hδ_pos, hδ⟩ := huc T hT zero_lt_one
    refine ⟨T, max 1 (2 / δ), hT, le_max_left _ _, ?_⟩
    intro x hx s t hs ht hlo hhi
    obtain ⟨hlo', hhi'⟩ := h.dist_le_iff.mp (h.dist_le_iff_between.mpr ⟨hlo, hhi⟩)
    rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2]
    by_cases hxs : x s = 0
    · simp [hxs]
    · have hnorm_pos : 0 < ‖x s‖ := norm_pos_iff.mpr hxs
      let r : ℝ := δ / (2 * ‖x s‖)
      have hr_pos : 0 < r := div_pos hδ_pos (mul_pos two_pos hnorm_pos)
      have hdiff : ‖r • x s - 0‖ < δ := by
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hr_pos.le]
        have heq : r * ‖x s‖ = δ / 2 := by
          dsimp only [r]
          field_simp [hnorm_pos.ne']
        rw [heq]
        linarith
      have hbound := hδ (r • x s) 0 t s ht hs hlo' hhi' hdiff
      rw [map_smul, map_zero, sub_zero, norm_smul, Real.norm_of_nonneg hr_pos.le] at hbound
      have hlt : ‖transitionMatrix J A t s (x s)‖ < (2 / δ) * ‖x s‖ := by
        have hr_inv : r⁻¹ = (2 / δ) * ‖x s‖ := by
          dsimp only [r]
          field_simp [hδ_pos.ne', hnorm_pos.ne']
        calc ‖transitionMatrix J A t s (x s)‖
            = r⁻¹ * (r * ‖transitionMatrix J A t s (x s)‖) := by
                rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
          _ < r⁻¹ * 1 := mul_lt_mul_of_pos_left hbound (inv_pos.mpr hr_pos)
          _ = (2 / δ) * ‖x s‖ := by rw [mul_one, hr_inv]
      exact hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm_pos.le)

/-- Lemma `3.4`: if `E` is nontrivial, `ℐ ⊆ J` is unbounded above, and the system has both
uniform bounded `h`-growth and `h`-decay with exponent `β` and a uniform `h`-dichotomy on `ℐ`
with exponent `α`, then `α ≤ β`. -/
theorem alpha_le_beta_of_dichotomy_of_boundedGrowthDecay [Nontrivial E] {J : Set ℝ}
    (hJ : IsTimeDomain J) (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J)
    {ℐ : Set ℝ} (hunb : ∀ M : ℝ, ∃ t : J, (t : ℝ) ∈ ℐ ∧ M ≤ (t : ℝ))
    {K₀ β : ℝ} (hK₀ : 1 ≤ K₀)
    (hbgd : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ →
      ‖transitionMatrix J A t s‖ ≤ K₀ * h.val (h.dist t s) ^ β)
    {P : ℝ → (E →L[ℝ] E)} {K α : ℝ} (hK : 1 ≤ K)
    (hP : IsInvariantProjector J A ℐ P)
    (hdich1 : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
      ‖transitionMatrix J A t s * P s‖ ≤ K * (h.val t / h.val s) ^ (-α))
    (hdich2 : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
      ‖transitionMatrix J A t s * (1 - P s)‖ ≤ K * (h.val s / h.val t) ^ (-α)) :
    α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hK₀_pos : 0 < K₀ := by linarith
  have hK_pos : 0 < K := by linarith
  obtain ⟨s, hs, _⟩ := hunb 0
  have h1_bound : ∀ t : J, (t : ℝ) ∈ ℐ → s ≤ t →
      (1 : ℝ) ≤ 2 * K₀ * K * h.val s ^ (α - β) * h.val t ^ (β - α) := by
    intro t ht hst
    have hid_norm : ‖(1 : E →L[ℝ] E)‖ = 1 := norm_one
    have hsplit : (1 : E →L[ℝ] E) =
        transitionMatrix J A t s * P s * transitionMatrix J A s t +
          transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t)) := by
      have hinv_comp : (1 - P s) * transitionMatrix J A s t =
          transitionMatrix J A s t * (1 - P t) :=
        hP.complement_invariant hs ht
      calc (1 : E →L[ℝ] E) = transitionMatrix J A t s * transitionMatrix J A s t :=
            (transitionMatrix_mul_inv hJ hA t.1 s.1).symm
        _ = transitionMatrix J A t s * (P s + (1 - P s)) * transitionMatrix J A s t := by
            simp [add_sub_cancel]
        _ = transitionMatrix J A t s * P s * transitionMatrix J A s t +
              transitionMatrix J A t s * ((1 - P s) * transitionMatrix J A s t) := by
            noncomm_ring
        _ = transitionMatrix J A t s * P s * transitionMatrix J A s t +
              transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t)) := by
            rw [hinv_comp]
    have hdist_ts : h.val (h.dist t s) = h.val t / h.val s := by
      rw [h.dist_of_le hst, h.val_mul, h.val_inv, ← div_eq_mul_inv]
    have hdist_st : h.val (h.dist s t) = h.val t / h.val s := by
      rw [h.dist_comm, hdist_ts]
    have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
    have hterm1 : ‖transitionMatrix J A t s * P s * transitionMatrix J A s t‖ ≤
        K * K₀ * (h.val t / h.val s) ^ (β - α) := by
      calc ‖transitionMatrix J A t s * P s * transitionMatrix J A s t‖
          ≤ ‖transitionMatrix J A t s * P s‖ * ‖transitionMatrix J A s t‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K * (h.val t / h.val s) ^ (-α)) * (K₀ * h.val (h.dist s t) ^ β) :=
              mul_le_mul (hdich1 s t hs ht hst) (hbgd t s ht hs)
                (norm_nonneg _) (by positivity)
        _ = K * K₀ * ((h.val t / h.val s) ^ (-α) * (h.val t / h.val s) ^ β) := by
              rw [hdist_st]; ring
        _ = K * K₀ * (h.val t / h.val s) ^ (β - α) := by
              rw [← Real.rpow_add hratio_pos, neg_add_eq_sub]
    have hterm2 : ‖transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t))‖ ≤
        K₀ * K * (h.val t / h.val s) ^ (β - α) := by
      have hsub_eq : β + -α = β - α := (sub_eq_add_neg β α).symm
      calc ‖transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t))‖
          ≤ ‖transitionMatrix J A t s‖ * ‖transitionMatrix J A s t * (1 - P t)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₀ * h.val (h.dist t s) ^ β) * (K * (h.val t / h.val s) ^ (-α)) :=
              mul_le_mul (hbgd s t hs ht) (hdich2 t s ht hs hst)
                (norm_nonneg _) (mul_nonneg hK₀_pos.le (Real.rpow_nonneg (h.pos _).le _))
        _ = K₀ * K * ((h.val t / h.val s) ^ β * (h.val t / h.val s) ^ (-α)) := by
              rw [hdist_ts]; ring
        _ = K₀ * K * (h.val t / h.val s) ^ (β - α) := by
              rw [← Real.rpow_add hratio_pos, hsub_eq]
    have hrpow_split : (h.val t / h.val s) ^ (β - α) =
        h.val s ^ (α - β) * h.val t ^ (β - α) := by
      rw [Real.div_rpow (h.pos t).le (h.pos s).le, div_eq_mul_inv,
        ← Real.rpow_neg (h.pos s).le, neg_sub, _root_.mul_comm]
    calc (1 : ℝ) = ‖(1 : E →L[ℝ] E)‖ := hid_norm.symm
      _ = ‖transitionMatrix J A t s * P s * transitionMatrix J A s t +
            transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t))‖ :=
            congrArg norm hsplit
      _ ≤ ‖transitionMatrix J A t s * P s * transitionMatrix J A s t‖ +
            ‖transitionMatrix J A t s * (transitionMatrix J A s t * (1 - P t))‖ :=
            norm_add_le _ _
      _ ≤ K * K₀ * (h.val t / h.val s) ^ (β - α) +
            K₀ * K * (h.val t / h.val s) ^ (β - α) := add_le_add hterm1 hterm2
      _ = 2 * K₀ * K * (h.val t / h.val s) ^ (β - α) := by ring
      _ = 2 * K₀ * K * h.val s ^ (α - β) * h.val t ^ (β - α) := by
            rw [hrpow_split]; ring
  let C : ℝ := 2 * K₀ * K * h.val s ^ (α - β)
  have hC_pos : 0 < C := by
    have : 0 < h.val s ^ (α - β) := Real.rpow_pos_of_pos (h.pos s) _
    positivity
  have hneg_exp : β - α < 0 := sub_neg.mpr hlt
  have ht_lim : Tendsto (fun x : ℝ ↦ C * x ^ (β - α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).const_mul C
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (ht_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let r : ℝ := max (max B (h.val s)) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t₀ : J := h.invReal r hr
  obtain ⟨t, ht_mem, ht_ge⟩ := hunb (t₀ : ℝ)
  have ht_ge_t₀ : t₀ ≤ t := ht_ge
  have hs_le_t : s ≤ t := by
    have hs_le_t₀ : s ≤ t₀ := by
      rw [← h.val_le_iff, h.val_invReal hr]
      exact (le_max_right B (h.val s)).trans (le_max_left _ 1)
    exact hs_le_t₀.trans ht_ge_t₀
  have hB_le : B ≤ h.val t := by
    calc B ≤ max B (h.val s) := le_max_left B (h.val s)
      _ ≤ r := le_max_left _ 1
      _ = h.val t₀ := (h.val_invReal hr).symm
      _ ≤ h.val t := h.val_le_iff.mpr ht_ge_t₀
  have hlt1 : C * h.val t ^ (β - α) < 1 / 2 := hB (h.val t) hB_le
  have hge1 : 1 ≤ C * h.val t ^ (β - α) := h1_bound t ht_mem hs_le_t
  linarith

end BoundedGrowth

end Papers.arxiv_2411_05765
