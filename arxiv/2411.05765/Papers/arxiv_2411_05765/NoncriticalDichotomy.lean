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

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2411_05765.DichotomyAndGrowth

/-!
# Uniform `h`-Noncriticality, `h`-Expansiveness, and Asymptotic Solution Dichotomy

This module formalizes Definitions `5`–`6` and Lemmas `5.1`–`5.3` of Elorreaga, Peña, and
Robledo (`arXiv:2411.05765v1`, Section `5`):

- `Papers.arxiv_2411_05765.IsUniformlyHNoncritical`: Definition `5` (`(5.1)`), uniform
  `h`-noncriticality on `[e_*, +∞)`.
- `Papers.arxiv_2411_05765.IsHExpansive`: Definition `6` (`(5.2)`), `h`-expansiveness on `ℐ`.
- `Papers.arxiv_2411_05765.isUniformlyHNoncritical_of_hasUniformHDichotomy`: Lemma `5.1`,
  uniform `h`-dichotomy on `[e_*, +∞)` implies uniform `h`-noncriticality on `[e_*, +∞)`.
- `Papers.arxiv_2411_05765.norm_le_of_bounded_of_noncritical`: Lemma `5.2` (`(5.11)`),
  uniform `h`-contraction estimate for bounded solutions under `(5.9a)`–`(5.9b)`.
- `Papers.arxiv_2411_05765.norm_le_of_unbounded_of_noncritical`: Lemma `5.3` (`(5.13)`),
  uniform `h`-expansion estimate beyond the first hitting time `T₁ > e_*` for unbounded
  unit-initial-norm solutions under `(5.9a)`–`(5.9b)`.
- `Papers.arxiv_2411_05765.norm_le_of_unbounded_of_noncritical_unnormalized`: unnormalized
  corollary of Lemma `5.3` (`(5.13)`) dropping `‖x(e_*)‖ = 1` by rescaling by `‖x(e_*)‖⁻¹`.

## Source correspondence

- Section 5 (`arXiv:2411.05765`, `(5.1)`–`(5.2)`): `IsUniformlyHNoncritical`, `IsHExpansive`.
- Section 5.1 (Lemma `5.1`, `(5.3)`–`(5.8)`): `isUniformlyHNoncritical_of_hasUniformHDichotomy`.
- Section 5.1 (Lemmas `5.2`–`5.3`, `(5.9)`–`(5.19)`): `norm_le_of_bounded_of_noncritical`,
  `norm_le_of_unbounded_of_noncritical`, `norm_le_of_unbounded_of_noncritical_unnormalized`.

## Formalization Notes

- **Quantifier order in Lemma `5.3`**: The printed statement of Lemma `5.3` in
  `arXiv:2411.05765v1` quantifies `∃ K ≥ 1, α > 0, T₁ > e_*` outside `∀ x` unbounded on
  `[e_*, +∞)`. That literal universal-`T₁` order is false: on the paper's own Section `1.1`
  system `A(t) = diag(-1/t, 1/t)` on `(0, +∞)` with `h(t) = t` (which satisfies `(5.9a)`–`(5.9b)`),
  the unbounded solutions `x_ε(t) = (t⁻¹, ε t)` violate any fixed `(K, α, T₁)` bound for
  sufficiently small `ε > 0` and large `s / T₁` (formalized in
  `IllustrativeExamples.examplePower_counterexample_universal_T1`). The paper's proof actually
  constructs a solution-dependent `T₁ = t₁(x) > e_*` inside `∀ x`, with uniform `K = θ⁻¹ C_T`
  and `α = -ln θ / ln h(T)` (and Section `5.2` recovers a uniform `T₁` on the complementary
  subspace `V₂` via compactness of its unit sphere). Both `norm_le_of_unbounded_of_noncritical`
  and `norm_le_of_unbounded_of_noncritical_unnormalized` formalize this repaired per-solution
  statement.
- **Unit-initial-norm normalization in `norm_le_of_unbounded_of_noncritical`**: The headline
  hitting-time formulation `norm_le_of_unbounded_of_noncritical` retains the proof hypothesis
  `(hx1 : ‖x h.one‖ = 1)` because it is used to state and prove the exact hitting-time clauses
  `‖x(T₁)‖ = θ⁻¹ C_T` and `∀ u ∈ [e_*, T₁), ‖x(u)‖ < θ⁻¹ C_T` needed in Theorem `1`. The
  corollary `norm_le_of_unbounded_of_noncritical_unnormalized` drops `(hx1 : ‖x h.one‖ = 1)` by
  rescaling `x` by `‖x(e_*)‖⁻¹`, exposing the sharp unnormalized Lemma `5.3` expansion bound.
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_2411_05765

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Definition `5` (`(5.1)`): the system `x'(t) = A(t) x(t)` is *uniformly `h`-noncritical* on
`[e_*, +∞)` if there exist `T > e_*` and `θ ∈ (0, 1)` such that every solution `x` satisfies
`‖x(t)‖ ≤ θ * sup { ‖x(u)‖ | d_*(u, t) ≤ T }` for all `t ≥ T`. -/
@[expose, nolint defsWithUnderscore] def IsUniformlyHNoncritical (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) : Prop :=
  ∃ (T : J) (θ : ℝ), h.one < T ∧ 0 < θ ∧ θ < 1 ∧
    ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ t : J, T ≤ t →
        ‖x t‖ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ }

/-- Definition `6` (`(5.2)`): the system `x'(t) = A(t) x(t)` is *`h`-expansive* on `ℐ ⊆ J` if
there exist positive constants `L > 0` and `β > 0` such that for every solution `x` and every
`[a, b] ⊆ ℐ` with `a ≤ t ≤ b`,
`‖x(t)‖ ≤ L * (h(t * a^{*-1})^{-β} ‖x(a)‖ + h(b * t^{*-1})^{-β} ‖x(b)‖)`. -/
@[expose, nolint defsWithUnderscore] def IsHExpansive (J : Set ℝ) (h : GrowthRate J)
    (A : ℝ → (E →L[ℝ] E)) (ℐ : Set ℝ) : Prop :=
  ∃ L β : ℝ, 0 < L ∧ 0 < β ∧
    ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ a t b : J, Set.Icc (a : ℝ) (b : ℝ) ⊆ ℐ → a ≤ t → t ≤ b →
        ‖x t‖ ≤ L * (h.val (h.mul t (h.inv a)) ^ (-β) * ‖x a‖ +
          h.val (h.mul b (h.inv t)) ^ (-β) * ‖x b‖)

end Definitions

/-! ### Supremum Helpers on `d_*`-Balls -/

section SupHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma norm_solution_continuousOn {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) : ContinuousOn (fun u : ℝ ↦ ‖x u‖) J := by
  obtain ⟨t₀, _⟩ := hJ.unboundedAbove 0
  have heq : Set.EqOn (fun u : ℝ ↦ ‖x u‖)
      (fun u : ℝ ↦ ‖transitionMatrix J A u t₀ (x t₀)‖) J := by
    intro u hu
    dsimp only
    rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx t₀.2 hu]
  refine ContinuousOn.congr ?_ heq
  exact continuous_norm.comp_continuousOn fun u hu ↦
    (hasDerivAt_transitionMatrix_apply hJ hA hu t₀.1 (x t₀)).continuousAt.continuousWithinAt

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma norm_ball_eq_image {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    (x : ℝ → E) (t T : J) :
    { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } =
      (fun w : ℝ ↦ ‖x w‖) '' Set.Icc (h.mul t (h.inv T) : ℝ) (h.mul t T : ℝ) := by
  ext r
  constructor
  · rintro ⟨u, hdist, rfl⟩
    obtain ⟨hlo, hhi⟩ := h.dist_le_iff_between.mp hdist
    exact ⟨u.1, ⟨hlo, hhi⟩, rfl⟩
  · rintro ⟨w, ⟨hlo, hhi⟩, rfl⟩
    have hwJ : w ∈ J := hJ.ordConnected.out (h.mul t (h.inv T)).2 (h.mul t T).2 ⟨hlo, hhi⟩
    exact ⟨⟨w, hwJ⟩, h.dist_le_iff_between.mpr ⟨hlo, hhi⟩, rfl⟩

private lemma bddAbove_norm_ball {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) (t T : J) :
    BddAbove { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := by
  rw [norm_ball_eq_image hJ h x t T]
  have hsub : Set.Icc (h.mul t (h.inv T) : ℝ) (h.mul t T : ℝ) ⊆ J :=
    Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset (h.mul t (h.inv T)).2 (h.mul t T).2)
  exact (isCompact_Icc.image_of_continuousOn
    ((norm_solution_continuousOn hJ hA hx).mono hsub)).bddAbove

private lemma le_sSup_norm_ball {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) {u t T : J} (hdist : h.dist u t ≤ T) :
    ‖x u‖ ≤ sSup { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ } :=
  le_csSup (bddAbove_norm_ball hJ h hA hx t T) ⟨u, hdist, rfl⟩

private lemma exists_mem_norm_ball_eq_sSup {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) (t : J) {T : J} (hT : h.one ≤ T) :
    ∃ u : J, h.dist u t ≤ T ∧
      ‖x u‖ = sSup { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ } := by
  have hmem_t : h.dist t t ≤ T := by
    rw [h.dist_self]
    exact hT
  have hne : { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ }.Nonempty := ⟨‖x t‖, t, hmem_t, rfl⟩
  have hcomp : IsCompact { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ } := by
    rw [norm_ball_eq_image hJ h x t T]
    have hsub : Set.Icc (h.mul t (h.inv T) : ℝ) (h.mul t T : ℝ) ⊆ J :=
      Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset (h.mul t (h.inv T)).2 (h.mul t T).2)
    exact isCompact_Icc.image_of_continuousOn ((norm_solution_continuousOn hJ hA hx).mono hsub)
  obtain ⟨u, hdist, hu_eq⟩ := hcomp.sSup_mem hne
  exact ⟨u, hdist, hu_eq.symm⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma sSup_norm_ball_le {J : Set ℝ} (h : GrowthRate J)
    (x : ℝ → E) (t : J) {T : J} (hT : h.one ≤ T) {M : ℝ}
    (hM : ∀ u : J, h.dist u t ≤ T → ‖x u‖ ≤ M) :
    sSup { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ } ≤ M := by
  have hmem_t : h.dist t t ≤ T := by rw [h.dist_self]; exact hT
  have hne : { r : ℝ | ∃ v : J, h.dist v t ≤ T ∧ r = ‖x v‖ }.Nonempty := ⟨‖x t‖, t, hmem_t, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨u, hdist, rfl⟩
  exact hM u hdist

end SupHelpers

/-! ### Section 5.1: Lemma `5.1` (`Uniform h-Dichotomy ⇒ Uniform h-Noncriticality`) -/

section Lemma51

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Lemma `5.1`: if the system `x'(t) = A(t) x(t)` has a uniform `h`-dichotomy on `[e_*, +∞)`,
then it is uniformly `h`-noncritical on `[e_*, +∞)`. -/
theorem isUniformlyHNoncritical_of_hasUniformHDichotomy {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J)
    (hdich : HasUniformHDichotomy J h A (Set.Ici (h.one : ℝ))) :
    IsUniformlyHNoncritical J h A := by
  rcases hdich with ⟨P, K, α, hK, hα, hP, h1, h2⟩
  have hK_pos : 0 < K := by linarith
  let θ : ℝ := 1 / 2
  have hθ_pos : 0 < θ := by norm_num
  have hθ_lt1 : θ < 1 := by norm_num
  let r : ℝ := max 2 ((K * (2 / θ + K)) ^ (1 / α) + 1)
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  let T : J := h.invReal r hr_pos
  have hT_val : h.val T = r := h.val_invReal hr_pos
  have hT : h.one < T := by
    rw [← h.val_lt_iff, h.val_one, hT_val]
    exact hr_gt1
  have hΨ_T : 2 / θ ≤ K⁻¹ * h.val T ^ α - K * h.val T ^ (-α) := by
    rw [hT_val]
    have hbase_lt : (K * (2 / θ + K)) ^ (1 / α) < r := by
      have : (K * (2 / θ + K)) ^ (1 / α) < (K * (2 / θ + K)) ^ (1 / α) + 1 := by linarith
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hrα_gt : K * (2 / θ + K) < r ^ α := by
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hbase_lt hα
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hterm1 : 2 / θ + K ≤ K⁻¹ * r ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hrα_gt.le (inv_nonneg.mpr hK_pos.le)
      have hcancel : K⁻¹ * (K * (2 / θ + K)) = 2 / θ + K := by
        rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
      rwa [hcancel] at hmul
    have hterm2 : K * r ^ (-α) ≤ K := by
      have hle1 : r ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr_gt1.le (by linarith)
      exact mul_le_of_le_one_right hK_pos.le hle1
    linarith
  refine ⟨T, θ, hT, hθ_pos, hθ_lt1, ?_⟩
  intro x hx s hs_ge_T
  have hs_ge1 : (s : ℝ) ∈ Set.Ici (h.one : ℝ) := hT.le.trans hs_ge_T
  let x₁ : ℝ → E := fun u ↦ transitionMatrix J A u s (P s (x s))
  let x₂ : ℝ → E := fun u ↦ transitionMatrix J A u s ((1 - P s) (x s))
  have hx_split : ∀ u : J, x u = x₁ u + x₂ u :=
    fun u ↦ solution_splitting hJ hA hx P s u
  have hx1_s : x₁ s = P s (x s) := by simp [x₁, transitionMatrix_self hJ hA s.1]
  have hx2_s : x₂ s = (1 - P s) (x s) := by simp [x₂, transitionMatrix_self hJ hA s.1]
  have hΨ_mono : ∀ u : J, T ≤ u → 2 / θ ≤ K⁻¹ * h.val u ^ α - K * h.val u ^ (-α) := by
    intro u hu
    have hu_ge : h.val T ≤ h.val u := h.val_le_iff.mpr hu
    have hpow1 : h.val T ^ α ≤ h.val u ^ α := Real.rpow_le_rpow (h.pos T).le hu_ge hα.le
    have hpow2 : h.val u ^ (-α) ≤ h.val T ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (h.pos T) hu_ge (by linarith)
    have h1_le : K⁻¹ * h.val T ^ α ≤ K⁻¹ * h.val u ^ α :=
      mul_le_mul_of_nonneg_left hpow1 (inv_nonneg.mpr hK_pos.le)
    have h2_le : K * h.val u ^ (-α) ≤ K * h.val T ^ (-α) :=
      mul_le_mul_of_nonneg_left hpow2 hK_pos.le
    linarith
  have h_fwd : ∀ t : J, s ≤ t → T ≤ h.mul t (h.inv s) →
      ‖x₂ s‖ ≥ ‖x₁ s‖ → ‖x s‖ ≤ θ * ‖x t‖ := by
    intro t hst htsT hx2_ge
    have ht_ge1 : (t : ℝ) ∈ Set.Ici (h.one : ℝ) := hs_ge1.trans hst
    have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
    have hratio_eq : h.val (h.mul t (h.inv s)) = h.val t / h.val s := by
      rw [h.val_mul, h.val_inv, ← div_eq_mul_inv]
    have hx1_t : ‖x₁ t‖ ≤ K * (h.val t / h.val s) ^ (-α) * ‖x₁ s‖ := by
      have hidem : (transitionMatrix J A t s * P s) (P s (x s)) = x₁ t := by
        have hcomp : P s * P s = P s := hP.idempotent s.1 hs_ge1
        have hp : P s (P s (x s)) = P s (x s) := by
          simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) (x s)
        simpa [x₁, mul_apply_eq_comp] using congrArg (transitionMatrix J A t s) hp
      rw [← hidem, hx1_s]
      exact ((transitionMatrix J A t s * P s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h1 s t hs_ge1 ht_ge1 hst) (norm_nonneg _))
    have hx2_t : K⁻¹ * (h.val t / h.val s) ^ α * ‖x₂ s‖ ≤ ‖x₂ t‖ := by
      have hback : x₂ s = (transitionMatrix J A s t * (1 - P t)) (x₂ t) := by
        have hinv := hP.complement_invariant ht_ge1 hs_ge1
        calc x₂ s = (1 : E →L[ℝ] E) ((1 - P s) (x s)) := by simp [hx2_s]
          _ = (transitionMatrix J A s t * transitionMatrix J A t s) ((1 - P s) (x s)) := by
                rw [transitionMatrix_mul_inv hJ hA s.1 t.1]
          _ = transitionMatrix J A s t (transitionMatrix J A t s ((1 - P s) (x s))) := rfl
          _ = transitionMatrix J A s t
                ((1 - P t) (transitionMatrix J A t s ((1 - P s) (x s)))) := by
                have hQ_id : (1 - P t) * (1 - P t) = 1 - P t :=
                  hP.complement_idempotent ht_ge1
                have hstep1 : transitionMatrix J A t s * (1 - P s) =
                    (1 - P t) * (transitionMatrix J A t s * (1 - P s)) := by
                  rw [← hinv, ← mul_assoc, hQ_id]
                simpa [x₂, mul_apply_eq_comp] using
                  congrArg (transitionMatrix J A s t)
                    (congrFun (congrArg DFunLike.coe hstep1) (x s))
      have hle_s : ‖x₂ s‖ ≤ K * (h.val t / h.val s) ^ (-α) * ‖x₂ t‖ := by
        rw [hback]
        exact ((transitionMatrix J A s t * (1 - P t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (h2 t s ht_ge1 hs_ge1 hst) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hle_s
        (mul_nonneg (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg hratio_pos.le α))
      have hcancel : (K⁻¹ * (h.val t / h.val s) ^ α) * (K * (h.val t / h.val s) ^ (-α)) = 1 := by
        calc (K⁻¹ * (h.val t / h.val s) ^ α) * (K * (h.val t / h.val s) ^ (-α))
            = (K⁻¹ * K) * ((h.val t / h.val s) ^ α * (h.val t / h.val s) ^ (-α)) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ hK_pos.ne', one_mul, ← Real.rpow_add hratio_pos,
                add_neg_cancel, Real.rpow_zero]
      calc K⁻¹ * (h.val t / h.val s) ^ α * ‖x₂ s‖
          ≤ (K⁻¹ * (h.val t / h.val s) ^ α) * (K * (h.val t / h.val s) ^ (-α) * ‖x₂ t‖) := hmul
        _ = ((K⁻¹ * (h.val t / h.val s) ^ α) * (K * (h.val t / h.val s) ^ (-α))) * ‖x₂ t‖ := by
              ring
        _ = ‖x₂ t‖ := by rw [hcancel, one_mul]
    have hΨ_val : 2 / θ ≤ K⁻¹ * (h.val t / h.val s) ^ α - K * (h.val t / h.val s) ^ (-α) := by
      have := hΨ_mono (h.mul t (h.inv s)) htsT
      rwa [hratio_eq] at this
    have hxt_lower : (2 / θ) * ‖x₂ s‖ ≤ ‖x t‖ := by
      have htri : ‖x₂ t‖ - ‖x₁ t‖ ≤ ‖x t‖ := by
        rw [hx_split t]
        have hns := norm_sub_norm_le (x₂ t) (-x₁ t)
        rwa [norm_neg, sub_neg_eq_add, add_comm] at hns
      have hx1_le2 : K * (h.val t / h.val s) ^ (-α) * ‖x₁ s‖ ≤
          K * (h.val t / h.val s) ^ (-α) * ‖x₂ s‖ :=
        mul_le_mul_of_nonneg_left hx2_ge
          (mul_nonneg hK_pos.le (Real.rpow_nonneg hratio_pos.le _))
      calc (2 / θ) * ‖x₂ s‖
          ≤ (K⁻¹ * (h.val t / h.val s) ^ α - K * (h.val t / h.val s) ^ (-α)) * ‖x₂ s‖ :=
              mul_le_mul_of_nonneg_right hΨ_val (norm_nonneg _)
        _ = K⁻¹ * (h.val t / h.val s) ^ α * ‖x₂ s‖ - K * (h.val t / h.val s) ^ (-α) * ‖x₂ s‖ := by
              ring
        _ ≤ ‖x₂ t‖ - ‖x₁ t‖ := sub_le_sub hx2_t (hx1_t.trans hx1_le2)
        _ ≤ ‖x t‖ := htri
    have hxs_le : ‖x s‖ ≤ 2 * ‖x₂ s‖ := by
      rw [hx_split s]
      calc ‖x₁ s + x₂ s‖ ≤ ‖x₁ s‖ + ‖x₂ s‖ := norm_add_le _ _
        _ ≤ ‖x₂ s‖ + ‖x₂ s‖ := add_le_add_left hx2_ge _
        _ = 2 * ‖x₂ s‖ := by ring
    calc ‖x s‖ ≤ 2 * ‖x₂ s‖ := hxs_le
      _ = θ * ((2 / θ) * ‖x₂ s‖) := by field_simp [hθ_pos.ne']
      _ ≤ θ * ‖x t‖ := mul_le_mul_of_nonneg_left hxt_lower hθ_pos.le
  have h_bwd : ∀ t : J, t ≤ s → (t : ℝ) ∈ Set.Ici (h.one : ℝ) → T ≤ h.mul s (h.inv t) →
      ‖x₁ s‖ ≥ ‖x₂ s‖ → ‖x s‖ ≤ θ * ‖x t‖ := by
    intro t hts ht_ge1 hstT hx1_ge
    have hratio_pos : 0 < h.val s / h.val t := div_pos (h.pos s) (h.pos t)
    have hratio_eq : h.val (h.mul s (h.inv t)) = h.val s / h.val t := by
      rw [h.val_mul, h.val_inv, ← div_eq_mul_inv]
    have hx2_t : ‖x₂ t‖ ≤ K * (h.val s / h.val t) ^ (-α) * ‖x₂ s‖ := by
      have hidem : (transitionMatrix J A t s * (1 - P s)) ((1 - P s) (x s)) = x₂ t := by
        have hcomp : (1 - P s) * (1 - P s) = 1 - P s := hP.complement_idempotent hs_ge1
        have hq : (1 - P s) ((1 - P s) (x s)) = (1 - P s) (x s) := by
          simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) (x s)
        simpa [x₂, mul_apply_eq_comp] using congrArg (transitionMatrix J A t s) hq
      rw [← hidem, hx2_s]
      exact ((transitionMatrix J A t s * (1 - P s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h2 s t hs_ge1 ht_ge1 hts) (norm_nonneg _))
    have hx1_t : K⁻¹ * (h.val s / h.val t) ^ α * ‖x₁ s‖ ≤ ‖x₁ t‖ := by
      have hback : x₁ s = (transitionMatrix J A s t * P t) (x₁ t) := by
        have hinv := hP.invariant t.1 ht_ge1 s.1 hs_ge1
        calc x₁ s = (1 : E →L[ℝ] E) (P s (x s)) := by simp [hx1_s]
          _ = (transitionMatrix J A s t * transitionMatrix J A t s) (P s (x s)) := by
                rw [transitionMatrix_mul_inv hJ hA s.1 t.1]
          _ = transitionMatrix J A s t (transitionMatrix J A t s (P s (x s))) := rfl
          _ = transitionMatrix J A s t (P t (transitionMatrix J A t s (P s (x s)))) := by
                have hP_id : P t * P t = P t := hP.idempotent t.1 ht_ge1
                have hstep1 : transitionMatrix J A t s * P s =
                    P t * (transitionMatrix J A t s * P s) := by
                  rw [← hinv, ← mul_assoc, hP_id]
                simpa [x₁, mul_apply_eq_comp] using
                  congrArg (transitionMatrix J A s t)
                    (congrFun (congrArg DFunLike.coe hstep1) (x s))
      have hle_s : ‖x₁ s‖ ≤ K * (h.val s / h.val t) ^ (-α) * ‖x₁ t‖ := by
        rw [hback]
        exact ((transitionMatrix J A s t * P t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (h1 t s ht_ge1 hs_ge1 hts) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hle_s
        (mul_nonneg (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg hratio_pos.le α))
      have hcancel : (K⁻¹ * (h.val s / h.val t) ^ α) * (K * (h.val s / h.val t) ^ (-α)) = 1 := by
        calc (K⁻¹ * (h.val s / h.val t) ^ α) * (K * (h.val s / h.val t) ^ (-α))
            = (K⁻¹ * K) * ((h.val s / h.val t) ^ α * (h.val s / h.val t) ^ (-α)) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ hK_pos.ne', one_mul, ← Real.rpow_add hratio_pos,
                add_neg_cancel, Real.rpow_zero]
      calc K⁻¹ * (h.val s / h.val t) ^ α * ‖x₁ s‖
          ≤ (K⁻¹ * (h.val s / h.val t) ^ α) * (K * (h.val s / h.val t) ^ (-α) * ‖x₁ t‖) := hmul
        _ = ((K⁻¹ * (h.val s / h.val t) ^ α) * (K * (h.val s / h.val t) ^ (-α))) * ‖x₁ t‖ := by
              ring
        _ = ‖x₁ t‖ := by rw [hcancel, one_mul]
    have hΨ_val : 2 / θ ≤ K⁻¹ * (h.val s / h.val t) ^ α - K * (h.val s / h.val t) ^ (-α) := by
      have := hΨ_mono (h.mul s (h.inv t)) hstT
      rwa [hratio_eq] at this
    have hxt_lower : (2 / θ) * ‖x₁ s‖ ≤ ‖x t‖ := by
      have htri : ‖x₁ t‖ - ‖x₂ t‖ ≤ ‖x t‖ := by
        rw [hx_split t]
        have hns := norm_sub_norm_le (x₁ t) (-x₂ t)
        rwa [norm_neg, sub_neg_eq_add] at hns
      have hx2_le1 : K * (h.val s / h.val t) ^ (-α) * ‖x₂ s‖ ≤
          K * (h.val s / h.val t) ^ (-α) * ‖x₁ s‖ :=
        mul_le_mul_of_nonneg_left hx1_ge
          (mul_nonneg hK_pos.le (Real.rpow_nonneg hratio_pos.le _))
      calc (2 / θ) * ‖x₁ s‖
          ≤ (K⁻¹ * (h.val s / h.val t) ^ α - K * (h.val s / h.val t) ^ (-α)) * ‖x₁ s‖ :=
              mul_le_mul_of_nonneg_right hΨ_val (norm_nonneg _)
        _ = K⁻¹ * (h.val s / h.val t) ^ α * ‖x₁ s‖ - K * (h.val s / h.val t) ^ (-α) * ‖x₁ s‖ := by
              ring
        _ ≤ ‖x₁ t‖ - ‖x₂ t‖ := sub_le_sub hx1_t (hx2_t.trans hx2_le1)
        _ ≤ ‖x t‖ := htri
    have hxs_le : ‖x s‖ ≤ 2 * ‖x₁ s‖ := by
      rw [hx_split s]
      calc ‖x₁ s + x₂ s‖ ≤ ‖x₁ s‖ + ‖x₂ s‖ := norm_add_le _ _
        _ ≤ ‖x₁ s‖ + ‖x₁ s‖ := add_le_add_right hx1_ge _
        _ = 2 * ‖x₁ s‖ := by ring
    calc ‖x s‖ ≤ 2 * ‖x₁ s‖ := hxs_le
      _ = θ * ((2 / θ) * ‖x₁ s‖) := by field_simp [hθ_pos.ne']
      _ ≤ θ * ‖x t‖ := mul_le_mul_of_nonneg_left hxt_lower hθ_pos.le
  rcases le_total ‖x₁ s‖ ‖x₂ s‖ with h12 | h21
  · let t : J := h.mul s T
    have hst : s ≤ t := by
      rw [← h.val_le_iff, h.val_mul, hT_val]
      exact le_mul_of_one_le_right (h.pos s).le hr_gt1.le
    have hts_eq : h.mul t (h.inv s) = T := by
      apply h.val_inj.mp
      simp only [t, h.val_mul, h.val_inv]
      field_simp [(h.pos s).ne']
    have hdist_le : h.dist t s ≤ T := by
      rw [h.dist_of_le hst, hts_eq]
    calc ‖x s‖ ≤ θ * ‖x t‖ := h_fwd t hst (by rw [hts_eq]) h12
      _ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u s ≤ T ∧ r = ‖x u‖ } :=
            mul_le_mul_of_nonneg_left (le_sSup_norm_ball hJ h hA hx hdist_le) hθ_pos.le
  · let t : J := h.mul s (h.inv T)
    have hts : t ≤ s := by
      rw [← h.val_le_iff, h.val_mul, h.val_inv, hT_val]
      exact mul_le_of_le_one_right (h.pos s).le (inv_le_one_of_one_le₀ hr_gt1.le)
    have ht_ge1 : (t : ℝ) ∈ Set.Ici (h.one : ℝ) := by
      change h.one ≤ t
      rw [← h.val_le_iff, h.val_one, h.val_mul, h.val_inv, ← div_eq_mul_inv]
      exact (one_le_div (h.pos T)).mpr (h.val_le_iff.mpr hs_ge_T)
    have hst_eq : h.mul s (h.inv t) = T := by
      apply h.val_inj.mp
      simp only [t, h.val_mul, h.val_inv]
      field_simp [(h.pos s).ne', (h.pos T).ne']
    have hdist_le : h.dist t s ≤ T := by
      rw [h.dist_of_ge hts, hst_eq]
    calc ‖x s‖ ≤ θ * ‖x t‖ := h_bwd t hts ht_ge1 (by rw [hst_eq]) h21
      _ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u s ≤ T ∧ r = ‖x u‖ } :=
            mul_le_mul_of_nonneg_left (le_sSup_norm_ball hJ h hA hx hdist_le) hθ_pos.le

end Lemma51

/-! ### Section 5.1: Lemmas `5.2` and `5.3` (Bounded and Unbounded Solutions) -/

section BoundedUnboundedSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Lemma `5.2` (`(5.11)`): under uniform bounded `h`-growth `(5.9a)` and uniform
`h`-noncriticality `(5.9b)` with constants `T > e_*`, `C_T ≥ 1`, and `θ ∈ (0, 1)`, any solution
`x` bounded on `[e_*, +∞)` satisfies
`‖x(t)‖ ≤ θ⁻¹ C_T (h(t) / h(s))^{ln θ / ln h(T)} ‖x(s)‖` for all `t ≥ s ≥ e_*`. -/
theorem norm_le_of_bounded_of_noncritical {J : Set ℝ} (_hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (_hA : ContinuousOn A J) {T : J} (hT : h.one < T) {C_T θ : ℝ}
    (hCT : 1 ≤ C_T) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hbg : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖)
    (hnc : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ t : J, T ≤ t → ‖x t‖ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ })
    {x : ℝ → E} (hx : IsLinearSolution A J x)
    (hbdd : ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M)
    {s t : J} (hs : h.one ≤ s) (hst : s ≤ t) :
    ‖x t‖ ≤ (θ⁻¹ * C_T) * (h.val t / h.val s) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left _ _)
  let μ : J → ℝ := fun u ↦ sSup { r : ℝ | ∃ w : J, u ≤ w ∧ r = ‖x w‖ }
  have hμ_bdd : ∀ u : J, h.one ≤ u → BddAbove { r : ℝ | ∃ w : J, u ≤ w ∧ r = ‖x w‖ } := by
    intro u hu
    refine ⟨M, ?_⟩
    rintro r ⟨w, huw, rfl⟩
    exact hM w (hu.trans huw)
  have hμ_nonneg : ∀ u : J, h.one ≤ u → 0 ≤ μ u := by
    intro u hu
    exact (norm_nonneg (x u)).trans (le_csSup (hμ_bdd u hu) ⟨u, le_rfl, rfl⟩)
  have hμ_anti : ∀ u v : J, h.one ≤ u → u ≤ v → μ v ≤ μ u := by
    intro u v hu huv
    refine csSup_le ⟨‖x v‖, v, le_rfl, rfl⟩ ?_
    rintro r ⟨w, hvw, rfl⟩
    exact le_csSup (hμ_bdd u hu) ⟨w, huv.trans hvw, rfl⟩
  have h_tail : ∀ u w : J, h.one ≤ u → h.mul u T ≤ w → ‖x w‖ ≤ θ * μ u := by
    intro u w hu huw
    have hw_ge_T : T ≤ w := by
      calc T = h.mul h.one T := (h.one_mul T).symm
        _ ≤ h.mul u T := (h.mul_le_mul_right_iff T).mpr hu
        _ ≤ w := huw
    have hball_le : sSup { r : ℝ | ∃ v : J, h.dist v w ≤ T ∧ r = ‖x v‖ } ≤ μ u := by
      refine sSup_norm_ball_le h x w hT.le fun v hv ↦ ?_
      obtain ⟨hlo, _⟩ := h.dist_le_iff_between.mp hv
      have hu_le_v : u ≤ v := by
        have h1 := (h.mul_le_mul_right_iff (h.inv T)).mpr huw
        have hcancel : h.mul (h.mul u T) (h.inv T) = u := by
          apply h.val_inj.mp
          simp [h.val_mul, h.val_inv, mul_assoc, mul_inv_cancel₀ (h.pos T).ne']
        rw [hcancel] at h1
        exact h1.trans hlo
      exact le_csSup (hμ_bdd u hu) ⟨v, hu_le_v, rfl⟩
    exact (hnc x hx w hw_ge_T).trans (mul_le_mul_of_nonneg_left hball_le hθ_pos.le)
  have hμ_eq_seg : ∀ u : J, h.one ≤ u →
      μ u = sSup { r : ℝ | ∃ w : J, u ≤ w ∧ w ≤ h.mul u T ∧ r = ‖x w‖ } := by
    intro u hu
    let S_seg : Set ℝ := { r : ℝ | ∃ w : J, u ≤ w ∧ w ≤ h.mul u T ∧ r = ‖x w‖ }
    have hS_ne : S_seg.Nonempty := by
      refine ⟨‖x u‖, u, le_rfl, ?_, rfl⟩
      rw [← h.val_le_iff, h.val_mul]
      have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
      exact le_mul_of_one_le_right (h.pos u).le hT1
    have hS_bdd : BddAbove S_seg := by
      refine ⟨M, ?_⟩
      rintro r ⟨w, huw, _, rfl⟩
      exact hM w (hu.trans huw)
    apply le_antisymm
    · have hμ_le_max : μ u ≤ max (sSup S_seg) (θ * μ u) := by
        refine csSup_le ⟨‖x u‖, u, le_rfl, rfl⟩ ?_
        rintro r ⟨w, huw, rfl⟩
        rcases le_total w (h.mul u T) with hwT | hTw
        · exact (le_csSup hS_bdd ⟨w, huw, hwT, rfl⟩).trans (le_max_left _ _)
        · exact (h_tail u w hu hTw).trans (le_max_right _ _)
      rcases le_max_iff.mp hμ_le_max with h1 | h2
      · exact h1
      · have : (1 - θ) * μ u ≤ 0 := by linarith
        have hμ0 : μ u = 0 := le_antisymm
          (nonpos_of_mul_nonpos_right this (sub_pos.mpr hθ_lt1)) (hμ_nonneg u hu)
        rw [hμ0]
        refine (norm_nonneg (x u)).trans (le_csSup hS_bdd ⟨u, le_rfl, ?_, rfl⟩)
        rw [← h.val_le_iff, h.val_mul]
        have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
        exact le_mul_of_one_le_right (h.pos u).le hT1
    · refine csSup_le hS_ne ?_
      rintro r ⟨w, huw, _, rfl⟩
      exact le_csSup (hμ_bdd u hu) ⟨w, huw, rfl⟩
  have hμ_le_CT : ∀ u : J, h.one ≤ u → μ u ≤ C_T * ‖x u‖ := by
    intro u hu
    rw [hμ_eq_seg u hu]
    refine csSup_le ?_ ?_
    · refine ⟨‖x u‖, u, le_rfl, ?_, rfl⟩
      rw [← h.val_le_iff, h.val_mul]
      have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
      exact le_mul_of_one_le_right (h.pos u).le hT1
    · rintro r ⟨w, huw, hwT, rfl⟩
      exact hbg x hx u w hu huw hwT
  have hμ_step : ∀ k : ℕ, μ (h.mul s (h.zpow T k)) ≤ θ ^ k * μ s := by
    intro k
    have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
    induction k with
    | zero =>
      simp [h.zpow_zero, h.mul_one]
    | succ k ih =>
      let u_k : J := h.mul s (h.zpow T k)
      have hu_k_ge : s ≤ u_k := by
        rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
        exact le_mul_of_one_le_right (h.pos s).le (one_le_pow₀ hT1)
      have hu_k1_eq : h.mul s (h.zpow T ((k + 1 : ℕ) : ℤ)) = h.mul u_k T := by
        apply h.val_inj.mp
        simp only [u_k, h.val_mul, h.val_zpow, Nat.cast_add, Nat.cast_one,
          zpow_add₀ (h.pos T).ne', zpow_one]
        ring
      rw [hu_k1_eq]
      have hle_θ : μ (h.mul u_k T) ≤ θ * μ u_k := by
        refine csSup_le ⟨‖x (h.mul u_k T)‖, h.mul u_k T, le_rfl, rfl⟩ ?_
        rintro r ⟨w, hw, rfl⟩
        exact h_tail u_k w (hs.trans hu_k_ge) hw
      calc μ (h.mul u_k T) ≤ θ * μ u_k := hle_θ
        _ ≤ θ * (θ ^ k * μ s) := mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = θ ^ (k + 1) * μ s := by ring
  obtain ⟨n, hn_lo, hn_hi⟩ := h.exists_zpow_partition hT hst
  let u_n : J := h.mul s (h.zpow T n)
  have hT1 : 1 ≤ h.val T := by rw [← h.val_one, h.val_le_iff]; exact hT.le
  have hu_n_ge : s ≤ u_n := by
    rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
    exact le_mul_of_one_le_right (h.pos s).le (one_le_pow₀ hT1)
  have hxt_le : ‖x t‖ ≤ θ ^ n * (C_T * ‖x s‖) := by
    calc ‖x t‖ ≤ μ u_n := le_csSup (hμ_bdd u_n (hs.trans hu_n_ge)) ⟨t, hn_lo, rfl⟩
      _ ≤ θ ^ n * μ s := hμ_step n
      _ ≤ θ ^ n * (C_T * ‖x s‖) :=
            mul_le_mul_of_nonneg_left (hμ_le_CT s hs) (pow_nonneg hθ_pos.le n)
  have hT_gt1 : 1 < h.val T := by rw [← h.val_one, h.val_lt_iff]; exact hT
  have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
  have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
  have hlog_le : Real.log (h.val t / h.val s) / Real.log (h.val T) ≤ (n + 1 : ℝ) := by
    rw [div_le_iff₀ hlogT]
    have hle_Tn1 : h.val t / h.val s ≤ h.val T ^ (n + 1) := by
      rw [div_le_iff₀ (h.pos s), mul_comm]
      have h1 := h.val_le_iff.mpr hn_hi.le
      rw [h.val_mul, h.val_zpow, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast] at h1
      exact h1
    have hlog := Real.log_le_log hratio_pos hle_Tn1
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hθ_pow : θ ^ (n + 1) ≤
      (h.val t / h.val s) ^ (Real.log θ / Real.log (h.val T)) := by
    rw [Real.rpow_def_of_pos hratio_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonpos_right hlog_le (Real.log_nonpos hθ_pos.le hθ_lt1.le)
    have heq : (n + 1 : ℝ) * Real.log θ = ((n + 1 : ℕ) : ℝ) * Real.log θ := by push_cast; ring
    have heq2 : Real.log (h.val t / h.val s) / Real.log (h.val T) * Real.log θ =
        Real.log (h.val t / h.val s) * (Real.log θ / Real.log (h.val T)) := by ring
    linarith
  calc ‖x t‖ ≤ θ ^ n * (C_T * ‖x s‖) := hxt_le
    _ = (θ⁻¹ * C_T) * θ ^ (n + 1) * ‖x s‖ := by
          have : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ_pos.ne'
          calc θ ^ n * (C_T * ‖x s‖) = (θ⁻¹ * θ) * θ ^ n * C_T * ‖x s‖ := by rw [this]; ring
            _ = (θ⁻¹ * C_T) * θ ^ (n + 1) * ‖x s‖ := by ring
    _ ≤ (θ⁻¹ * C_T) * (h.val t / h.val s) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθ_pow (mul_nonneg (inv_nonneg.mpr hθ_pos.le) (by linarith)))
            (norm_nonneg _)

/-- Lemma `5.3` (`(5.13)`–`(5.15)`): under uniform bounded `h`-growth `(5.9a)` and uniform
`h`-noncriticality `(5.9b)` with constants `T > e_*`, `C_T ≥ 1`, and `θ ∈ (0, 1)`, any solution
`x` with `‖x(e_*)‖ = 1` that is unbounded on `[e_*, +∞)` has a first hitting time `T₁ > e_*`
where `‖x(T₁)‖ = θ⁻¹ C_T` and `‖x(u)‖ < θ⁻¹ C_T` on `[e_*, T₁)`, and satisfies
`‖x(t)‖ ≤ θ⁻¹ C_T (h(s) / h(t))^{ln θ / ln h(T)} ‖x(s)‖` for all `s ≥ t ≥ T₁`. -/
theorem norm_le_of_unbounded_of_noncritical {J : Set ℝ} (hJ : IsTimeDomain J) (h : GrowthRate J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T : J} (hT : h.one < T) {C_T θ : ℝ}
    (hCT : 1 ≤ C_T) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hbg : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖)
    (hnc : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ t : J, T ≤ t → ‖x t‖ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ })
    {x : ℝ → E} (hx : IsLinearSolution A J x) (hx1 : ‖x h.one‖ = 1)
    (hunb : ¬ ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M) :
    ∃ T₁ : J, h.one < T₁ ∧ ‖x T₁‖ = θ⁻¹ * C_T ∧
      (∀ u : J, h.one ≤ u → u < T₁ → ‖x u‖ < θ⁻¹ * C_T) ∧
      ∀ t s : J, T₁ ≤ t → t ≤ s →
        ‖x t‖ ≤ (θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ := by
  have hθ_inv_gt1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).mpr hθ_lt1
  have hlevel_gt1 : ∀ n : ℕ, 1 ≤ n → 1 < θ⁻¹ ^ n * C_T := by
    intro n hn
    have hpow_gt1 : 1 < θ⁻¹ ^ n := one_lt_pow₀ hθ_inv_gt1 (by omega)
    nlinarith
  have hcont_x : ContinuousOn (fun w : ℝ ↦ ‖x w‖) J := norm_solution_continuousOn hJ hA hx
  have hex_hit : ∀ n : ℕ, 1 ≤ n → ∃ t_n : J, h.one < t_n ∧ ‖x t_n‖ = θ⁻¹ ^ n * C_T ∧
      ∀ u : J, h.one ≤ u → u < t_n → ‖x u‖ < θ⁻¹ ^ n * C_T := by
    intro n hn
    have hnot_all : ¬ ∀ u : J, h.one ≤ u → ‖x u‖ ≤ θ⁻¹ ^ n * C_T :=
      fun hall ↦ hunb ⟨θ⁻¹ ^ n * C_T, hall⟩
    push Not at hnot_all
    obtain ⟨b, hb1, hb_gt⟩ := hnot_all
    let S_n : Set ℝ := { w ∈ Set.Icc (h.one : ℝ) (b : ℝ) | ‖x w‖ = θ⁻¹ ^ n * C_T }
    have hsub_Icc : Set.Icc (h.one : ℝ) (b : ℝ) ⊆ J :=
      Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset h.one.2 b.2)
    have hcont_Icc : ContinuousOn (fun w : ℝ ↦ ‖x w‖) (Set.Icc (h.one : ℝ) (b : ℝ)) :=
      hcont_x.mono hsub_Icc
    have hS_ne : S_n.Nonempty := by
      have hmem_Icc : θ⁻¹ ^ n * C_T ∈ Set.Icc ‖x h.one‖ ‖x b‖ := by
        rw [hx1]
        exact ⟨(hlevel_gt1 n hn).le, hb_gt.le⟩
      obtain ⟨w₀, hw₀_Icc, hw₀_eq⟩ := intermediate_value_Icc hb1 hcont_Icc hmem_Icc
      exact ⟨w₀, hw₀_Icc, hw₀_eq⟩
    have hS_closed : IsClosed S_n := by
      have hiff : S_n = Set.Icc (h.one : ℝ) (b : ℝ) ∩
          ((Set.Icc (h.one : ℝ) (b : ℝ)) ∩ { w : ℝ | ‖x w‖ = θ⁻¹ ^ n * C_T }) := by
        ext w; simp [S_n]
      rw [hiff]
      exact isClosed_Icc.inter
        (hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    have hS_compact : IsCompact S_n :=
      isCompact_Icc.of_isClosed_subset hS_closed (fun _ hw ↦ hw.1)
    obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := hS_compact.exists_isLeast hS_ne
    have hw_min_J : w_min ∈ J := hsub_Icc hw_min_mem.1
    let t_n : J := ⟨w_min, hw_min_J⟩
    have h1_lt_tn : h.one < t_n := by
      refine lt_of_le_of_ne hw_min_mem.1.1 fun heq ↦ ?_
      have : ‖x h.one‖ = θ⁻¹ ^ n * C_T := by
        have h1eq : (h.one : ℝ) = w_min := congrArg Subtype.val heq
        rw [h1eq]
        exact hw_min_mem.2
      linarith [hlevel_gt1 n hn]
    refine ⟨t_n, h1_lt_tn, hw_min_mem.2, ?_⟩
    intro u hu1 hut
    by_contra hge
    push Not at hge
    have hu_le_b : (u : ℝ) ≤ (b : ℝ) := (le_of_lt hut).trans hw_min_mem.1.2
    have hmem_Icc : θ⁻¹ ^ n * C_T ∈ Set.Icc ‖x h.one‖ ‖x u‖ := by
      rw [hx1]
      exact ⟨(hlevel_gt1 n hn).le, hge⟩
    have hsub_u : Set.Icc (h.one : ℝ) (u : ℝ) ⊆ J :=
      Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset h.one.2 u.2)
    obtain ⟨w', hw'_Icc, hw'_eq⟩ := intermediate_value_Icc hu1 (hcont_x.mono hsub_u) hmem_Icc
    have hw'_S : w' ∈ S_n := ⟨⟨hw'_Icc.1, hw'_Icc.2.trans hu_le_b⟩, hw'_eq⟩
    have hmin_le_w' : w_min ≤ w' := hw_min_le hw'_S
    have : (u : ℝ) < w_min := hut
    linarith [hw'_Icc.2]
  choose t_seq ht_gt1 ht_val ht_strict using fun n : ℕ ↦ hex_hit (n + 1) (Nat.succ_pos n)
  have ht_strictMono : StrictMono t_seq := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    by_contra hle
    have hpow : θ⁻¹ ^ (n + 1) < θ⁻¹ ^ (n + 1 + 1) :=
      pow_lt_pow_right₀ hθ_inv_gt1 (Nat.lt_succ_self (n + 1))
    have hmul_lt : θ⁻¹ ^ (n + 1) * C_T < θ⁻¹ ^ (n + 1 + 1) * C_T :=
      mul_lt_mul_of_pos_right hpow (by linarith)
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have hval_eq : ‖x (t_seq (n + 1))‖ = ‖x (t_seq n)‖ :=
        congrArg (fun u : J ↦ ‖x u‖) heq
      rw [ht_val (n + 1), ht_val n] at hval_eq
      linarith
    · have hlt_val := ht_strict n (t_seq (n + 1)) (ht_gt1 (n + 1)).le hlt
      rw [ht_val (n + 1)] at hlt_val
      linarith
  have hT_lt_t0 : T < t_seq 0 := by
    by_contra hle
    push Not at hle
    have hbound : ‖x (t_seq 0)‖ ≤ C_T := by
      have h1 := hbg x hx h.one (t_seq 0) le_rfl (ht_gt1 0).le
        (by rw [h.one_mul]; exact hle)
      rwa [hx1, mul_one] at h1
    have hval0 : ‖x (t_seq 0)‖ = θ⁻¹ * C_T := by simpa using ht_val 0
    have : C_T < θ⁻¹ * C_T := lt_mul_of_one_lt_left (by linarith) hθ_inv_gt1
    linarith
  have ht_step : ∀ n : ℕ, t_seq (n + 1) ≤ h.mul (t_seq n) T := by
    intro n
    by_contra hgt
    push Not at hgt
    have htn_ge_T : T ≤ t_seq n := hT_lt_t0.le.trans (ht_strictMono.monotone (Nat.zero_le n))
    have hnc_n := hnc x hx (t_seq n) htn_ge_T
    obtain ⟨u₀, hu₀_dist, hu₀_eq⟩ := exists_mem_norm_ball_eq_sSup hJ h hA hx (t_seq n) hT.le
    obtain ⟨hu₀_lo, hu₀_hi⟩ := h.dist_le_iff_between.mp hu₀_dist
    have hu₀_lt_tn1 : u₀ < t_seq (n + 1) := lt_of_le_of_lt hu₀_hi hgt
    have hu₀_ge1 : h.one ≤ u₀ := by
      have h1_le : h.one ≤ h.mul (t_seq n) (h.inv T) := by
        rw [← h.val_le_iff, h.val_one, h.val_mul, h.val_inv, ← div_eq_mul_inv]
        exact (one_le_div (h.pos T)).mpr (h.val_le_iff.mpr htn_ge_T)
      exact h1_le.trans hu₀_lo
    have hu₀_lt_val : ‖x u₀‖ < θ⁻¹ ^ (n + 2) * C_T :=
      ht_strict (n + 1) u₀ hu₀_ge1 hu₀_lt_tn1
    have hcontra : ‖x (t_seq n)‖ < ‖x (t_seq n)‖ := by
      calc ‖x (t_seq n)‖ ≤ θ * sSup { r : ℝ | ∃ v : J, h.dist v (t_seq n) ≤ T ∧ r = ‖x v‖ } :=
            hnc_n
        _ = θ * ‖x u₀‖ := by rw [← hu₀_eq]
        _ < θ * (θ⁻¹ ^ (n + 2) * C_T) := mul_lt_mul_of_pos_left hu₀_lt_val hθ_pos
        _ = θ⁻¹ ^ (n + 1) * C_T := by
              have hpow : θ⁻¹ ^ (n + 2) = θ⁻¹ * θ⁻¹ ^ (n + 1) := by ring
              rw [hpow, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul]
        _ = ‖x (t_seq n)‖ := (ht_val n).symm
    exact lt_irrefl _ hcontra
  have ht_iter : ∀ d m : ℕ, t_seq (m + d) ≤ h.mul (t_seq m) (h.zpow T d) := by
    intro d m
    induction d with
    | zero =>
      simp [h.zpow_zero, h.mul_one]
    | succ d ih =>
      have h1 : t_seq (m + (d + 1)) ≤ h.mul (t_seq (m + d)) T := by
        simpa [Nat.add_assoc] using ht_step (m + d)
      have h2 : h.mul (t_seq (m + d)) T ≤ h.mul (h.mul (t_seq m) (h.zpow T d)) T :=
        (h.mul_le_mul_right_iff T).mpr ih
      have h3 : h.mul (h.mul (t_seq m) (h.zpow T d)) T = h.mul (t_seq m) (h.zpow T (d + 1)) := by
        apply h.val_inj.mp
        simp only [h.val_mul, h.val_zpow, zpow_add₀ (h.pos T).ne', zpow_one]
        ring
      exact h1.trans (h2.trans_eq h3)
  have ht_unb : ∀ w : J, ∃ N : ℕ, w < t_seq N := by
    intro w
    by_contra hnot
    push Not at hnot
    have hle_all : ∀ N : ℕ, t_seq N ≤ w := hnot
    rcases le_total w h.one with hw1 | hw1
    · exact not_lt_of_ge ((hle_all 0).trans hw1) (ht_gt1 0)
    · have hsub : Set.Icc (h.one : ℝ) (w : ℝ) ⊆ J :=
        Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset h.one.2 w.2)
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
        (hcont_x.mono hsub)).bddAbove
      have hpow_unb : ∀ N : ℕ, θ⁻¹ ^ (N + 1) * C_T ≤ M := by
        intro N
        rw [← ht_val N]
        exact hM ⟨(t_seq N : ℝ), ⟨(ht_gt1 N).le, hle_all N⟩, rfl⟩
      have hlim : Tendsto (fun N : ℕ ↦ θ⁻¹ ^ (N + 1) * C_T) atTop atTop :=
        ((tendsto_pow_atTop_atTop_of_one_lt hθ_inv_gt1).comp
          (tendsto_add_atTop_nat 1)).atTop_mul_const (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop M)
      linarith [hN N le_rfl, hpow_unb N]
  refine ⟨t_seq 0, ht_gt1 0, by simpa using ht_val 0,
    fun u hu1 hut ↦ by simpa using ht_strict 0 u hu1 hut, ?_⟩
  intro t s ht_ge_t0 hts
  have hex_idx : ∀ u : J, t_seq 0 ≤ u → ∃ k : ℕ, t_seq k ≤ u ∧ u < t_seq (k + 1) := by
    intro u hu0
    obtain ⟨N, hN⟩ := ht_unb u
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      exact not_lt_of_ge hu0 hN
    let S_idx : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ t_seq k ≤ u
    have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), hu0⟩⟩
    let k : ℕ := S_idx.max' hS_ne
    have hk_mem := Finset.max'_mem S_idx hS_ne
    have hk_le : t_seq k ≤ u := (Finset.mem_filter.mp hk_mem).2
    have hk_lt_N : k < N := by
      by_contra hge
      have hle_N : t_seq N ≤ t_seq k := ht_strictMono.monotone (le_of_not_gt hge)
      exact not_lt_of_ge (hle_N.trans hk_le) hN
    refine ⟨k, hk_le, ?_⟩
    by_contra hge
    push Not at hge
    have hk1_mem : k + 1 ∈ S_idx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hge⟩
    have : k + 1 ≤ k := Finset.le_max' S_idx (k + 1) hk1_mem
    omega
  obtain ⟨m, htm_lo, htm_hi⟩ := hex_idx t ht_ge_t0
  obtain ⟨n, hsn_lo, hsn_hi⟩ := hex_idx s (ht_ge_t0.trans hts)
  have hm_le_n : m ≤ n := by
    by_contra hgt
    have hn1_le_m : n + 1 ≤ m := by omega
    have hle_m : t_seq (n + 1) ≤ t_seq m := ht_strictMono.monotone hn1_le_m
    exact not_lt_of_ge ((hle_m.trans htm_lo).trans hts) hsn_hi
  let d : ℕ := n - m
  have hmd : m + d = n := Nat.add_sub_of_le hm_le_n
  have hxt_le_m : ‖x t‖ ≤ θ⁻¹ ^ (m + 2) * C_T :=
    (ht_strict (m + 1) t ((ht_gt1 m).le.trans htm_lo) htm_hi).le
  have hsn1_le_s : ‖x (t_seq (n + 1))‖ ≤ C_T * ‖x s‖ :=
    hbg x hx s (t_seq (n + 1)) ((ht_gt1 n).le.trans hsn_lo) hsn_hi.le
      ((ht_step n).trans ((h.mul_le_mul_right_iff T).mpr hsn_lo))
  have hxt_vs_xs : ‖x t‖ ≤ (θ⁻¹ * C_T) * θ ^ (d + 1) * ‖x s‖ := by
    have hpow_rel : θ⁻¹ ^ (m + 2) * C_T = θ ^ d * (θ⁻¹ ^ (n + 2) * C_T) := by
      have hexp : n + 2 = (m + 2) + d := by omega
      have hcancel1 : θ ^ d * θ⁻¹ ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hθ_pos.ne', one_pow]
      calc θ⁻¹ ^ (m + 2) * C_T
          = (θ ^ d * θ⁻¹ ^ d) * (θ⁻¹ ^ (m + 2) * C_T) := by rw [hcancel1, one_mul]
        _ = θ ^ d * ((θ⁻¹ ^ (m + 2) * θ⁻¹ ^ d) * C_T) := by ring
        _ = θ ^ d * (θ⁻¹ ^ (n + 2) * C_T) := by rw [hexp, pow_add]; ring
    calc ‖x t‖ ≤ θ⁻¹ ^ (m + 2) * C_T := hxt_le_m
      _ = θ ^ d * ‖x (t_seq (n + 1))‖ := by
            rw [ht_val (n + 1)]
            exact hpow_rel
      _ ≤ θ ^ d * (C_T * ‖x s‖) :=
            mul_le_mul_of_nonneg_left hsn1_le_s (pow_nonneg hθ_pos.le _)
      _ = (θ⁻¹ * C_T) * θ ^ (d + 1) * ‖x s‖ := by
            have hcancel2 : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ_pos.ne'
            calc θ ^ d * (C_T * ‖x s‖)
                = (θ⁻¹ * θ) * (θ ^ d * (C_T * ‖x s‖)) := by rw [hcancel2, one_mul]
              _ = (θ⁻¹ * C_T) * θ ^ (d + 1) * ‖x s‖ := by ring
  have hT_gt1 : 1 < h.val T := by rw [← h.val_one, h.val_lt_iff]; exact hT
  have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
  have hratio_pos : 0 < h.val s / h.val t := div_pos (h.pos s) (h.pos t)
  have htn_iter : t_seq n ≤ h.mul (t_seq m) (h.zpow T d) := by
    simpa [hmd] using ht_iter d m
  have hratio_le_T : h.val s / h.val t ≤ h.val T ^ (d + 1) := by
    have hst_val : h.val s / h.val t ≤ h.val (t_seq (n + 1)) / h.val (t_seq m) :=
      div_le_div₀ (h.pos (t_seq (n + 1))).le (h.val_le_iff.mpr hsn_hi.le)
        (h.pos (t_seq m)) (h.val_le_iff.mpr htm_lo)
    have htn1_val : h.val (t_seq (n + 1)) ≤ h.val (t_seq m) * h.val T ^ (d + 1) := by
      have h1 := h.val_le_iff.mpr (ht_step n)
      have h2 := h.val_le_iff.mpr htn_iter
      rw [h.val_mul] at h1
      rw [h.val_mul, h.val_zpow, zpow_natCast] at h2
      calc h.val (t_seq (n + 1)) ≤ h.val (t_seq n) * h.val T := h1
        _ ≤ (h.val (t_seq m) * h.val T ^ d) * h.val T :=
              mul_le_mul_of_nonneg_right h2 (h.pos T).le
        _ = h.val (t_seq m) * h.val T ^ (d + 1) := by ring
    calc h.val s / h.val t ≤ h.val (t_seq (n + 1)) / h.val (t_seq m) := hst_val
      _ ≤ (h.val (t_seq m) * h.val T ^ (d + 1)) / h.val (t_seq m) :=
            div_le_div_of_nonneg_right htn1_val (h.pos (t_seq m)).le
      _ = h.val T ^ (d + 1) := mul_div_cancel_left₀ _ (h.pos (t_seq m)).ne'
  have hlog_le : Real.log (h.val s / h.val t) / Real.log (h.val T) ≤ ((d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlogT]
    have hlog := Real.log_le_log hratio_pos hratio_le_T
    rwa [Real.log_pow] at hlog
  have hθ_pow : θ ^ (d + 1) ≤
      (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) := by
    rw [Real.rpow_def_of_pos hratio_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonpos_right hlog_le (Real.log_nonpos hθ_pos.le hθ_lt1.le)
    have heq2 : Real.log (h.val s / h.val t) / Real.log (h.val T) * Real.log θ =
        Real.log (h.val s / h.val t) * (Real.log θ / Real.log (h.val T)) := by ring
    linarith
  calc ‖x t‖ ≤ (θ⁻¹ * C_T) * θ ^ (d + 1) * ‖x s‖ := hxt_vs_xs
    _ ≤ (θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθ_pow (mul_nonneg (inv_nonneg.mpr hθ_pos.le) (by linarith)))
            (norm_nonneg _)

/-- Unnormalized form of Lemma `5.3` (`(5.13)`): under uniform bounded `h`-growth `(5.9a)` and
uniform `h`-noncriticality `(5.9b)` with constants `T > e_*`, `C_T ≥ 1`, and `θ ∈ (0, 1)`, any
solution `x` that is unbounded on `[e_*, +∞)` (without assuming `‖x(e_*)‖ = 1`) admits a
solution-dependent threshold `T₁ > e_*` such that
`‖x(t)‖ ≤ θ⁻¹ C_T (h(s) / h(t))^{ln θ / ln h(T)} ‖x(s)‖` for all `s ≥ t ≥ T₁`. -/
theorem norm_le_of_unbounded_of_noncritical_unnormalized {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T : J} (hT : h.one < T)
    {C_T θ : ℝ} (hCT : 1 ≤ C_T) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hbg : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖)
    (hnc : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ t : J, T ≤ t → ‖x t‖ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ })
    {x : ℝ → E} (hx : IsLinearSolution A J x)
    (hunb : ¬ ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M) :
    ∃ T₁ : J, h.one < T₁ ∧
      ∀ t s : J, T₁ ≤ t → t ≤ s →
        ‖x t‖ ≤ (θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ := by
  have hx1_ne : x h.one ≠ 0 := by
    intro hx1_zero
    apply hunb
    refine ⟨0, fun u _ ↦ ?_⟩
    have heq := eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx h.one.2 u.2
    rw [heq, hx1_zero, map_zero, norm_zero]
  let c : ℝ := ‖x h.one‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hx1_ne
  let y : ℝ → E := fun t ↦ c⁻¹ • x t
  have hy : IsLinearSolution A J y := hx.smul c⁻¹
  have hy1 : ‖y h.one‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
  have hy_unb : ¬ ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖y u‖ ≤ M := by
    rintro ⟨M, hM⟩
    apply hunb
    refine ⟨c * M, fun u hu ↦ ?_⟩
    have hnorm_y : ‖y u‖ = c⁻¹ * ‖x u‖ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    have hx_eq : ‖x u‖ = c * ‖y u‖ := by
      rw [hnorm_y, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    rw [hx_eq]
    exact mul_le_mul_of_nonneg_left (hM u hu) hc_pos.le
  obtain ⟨T₁, hT₁, _, _, hbound⟩ := norm_le_of_unbounded_of_noncritical hJ h hA hT hCT hθ_pos
    hθ_lt1 hbg hnc hy hy1 hy_unb
  refine ⟨T₁, hT₁, fun t s ht hts ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hbound t s ht hts) hc_pos.le
  have hnorm_t : c * ‖y t‖ = ‖x t‖ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hnorm_s : c * ‖y s‖ = ‖x s‖ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hc_pos.ne', one_mul]
  calc ‖x t‖ = c * ‖y t‖ := hnorm_t.symm
    _ ≤ c * ((θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * ‖y s‖) :=
          hmul
    _ = (θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * (c * ‖y s‖) := by
          ring
    _ = (θ⁻¹ * C_T) * (h.val s / h.val t) ^ (Real.log θ / Real.log (h.val T)) * ‖x s‖ := by
          rw [hnorm_s]

end BoundedUnboundedSolutions

end Papers.arxiv_2411_05765
