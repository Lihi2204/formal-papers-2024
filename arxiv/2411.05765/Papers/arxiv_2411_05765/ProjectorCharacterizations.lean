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

public import Papers.arxiv_2411_05765.DichotomyAndGrowth

/-!
# Projector and Interval Characterizations of Uniform `h`-Dichotomy

This module formalizes Section 4 of Elorreaga, Peña, and Robledo (`arXiv:2411.05765`), giving
characterizations of uniform `h`-dichotomy in terms of constant projectors (Proposition `2`),
vector-norm bounds with uniformly bounded projections (Proposition `3`), automatic boundedness
of projections under uniform bounded `h`-growth (Lemma `4.1`), and extension of a uniform
`h`-dichotomy from `[T₁, +∞)` to `[e_*, +∞)` (Lemma `4.2`).

## Main declarations

- `Papers.arxiv_2411_05765.hasUniformHDichotomy_iff_constProjector`: Proposition `2` (`(4.1)`).
- `Papers.arxiv_2411_05765.hasUniformHDichotomy_iff_vectorBounds`: Proposition `3`
  (`(4.2a)`–`(4.2c)`).
- `Papers.arxiv_2411_05765.exists_bound_projector_of_vectorBounds`: Lemma `4.1`.
- `Papers.arxiv_2411_05765.hasUniformHDichotomy_Ici_starOne_of_Ici`,
  `Papers.arxiv_2411_05765.hasUniformHDichotomyWith_Ici_starOne_of_invariant`: Lemma `4.2`.

## Source correspondence

- Section 4 (`arXiv:2411.05765`, Propositions `2`–`3`, Lemmas `4.1`–`4.2`, `(4.1)`–`(4.6)`):
  `hasUniformHDichotomy_iff_constProjector`, `hasUniformHDichotomy_iff_vectorBounds`,
  `exists_bound_projector_of_vectorBounds`, `hasUniformHDichotomy_Ici_starOne_of_Ici`,
  `hasUniformHDichotomyWith_Ici_starOne_of_invariant`.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Real Set Topology

namespace Papers.arxiv_2411_05765

section Projectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Proposition `4.1` (`(4.1)`): uniform `h`-dichotomy on `ℐ ⊆ J` is equivalent to the existence
of a constant projector `P` (`P^2 = P`) and `K ≥ 1`, `α > 0` satisfying `(4.1)` for a given
fundamental matrix pair `(Φ, Φinv)`. -/
theorem hasUniformHDichotomy_iff_constProjector {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ}
    (hℐ : ℐ ⊆ J) {Φ Φinv : ℝ → (E →L[ℝ] E)} (hΦ : IsFundamentalMatrix A J Φ Φinv) :
    HasUniformHDichotomy J h A ℐ ↔
      ∃ (P : E →L[ℝ] E) (K α : ℝ), P * P = P ∧ 1 ≤ K ∧ 0 < α ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
          ‖Φ t * P * Φinv s‖ ≤ K * (h.val t / h.val s) ^ (-α)) ∧
        (∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
          ‖Φ t * (1 - P) * Φinv s‖ ≤ K * (h.val s / h.val t) ^ (-α)) := by
  constructor
  · rintro ⟨Pvar, K, α, hK, hα, hPvar, h1, h2⟩
    rcases ℐ.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, K, α, by simp, hK, hα, fun _ _ h' ↦ False.elim h', fun _ _ h' ↦ False.elim h'⟩
    let P : E →L[ℝ] E := Φinv t₀ * Pvar t₀ * Φ t₀
    have hP_idem : P * P = P := by
      calc (Φinv t₀ * Pvar t₀ * Φ t₀) * (Φinv t₀ * Pvar t₀ * Φ t₀)
          = Φinv t₀ * (Pvar t₀ * ((Φ t₀ * Φinv t₀) * Pvar t₀)) * Φ t₀ := by
              simp only [mul_assoc]
        _ = Φinv t₀ * Pvar t₀ * Φ t₀ := by
              rw [hΦ.mul_inv t₀ (hℐ ht₀), one_mul, hPvar.idempotent t₀ ht₀]
    have hP_eq : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ →
        Φ t * P * Φinv s = transitionMatrix J A t s * Pvar s := by
      intro s t hs ht
      have htt0_eq := transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ t.2 (hℐ ht₀)
      have ht0s_eq := transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ (hℐ ht₀) s.2
      calc Φ t * (Φinv t₀ * Pvar t₀ * Φ t₀) * Φinv s
          = (Φ t * Φinv t₀) * Pvar t₀ * (Φ t₀ * Φinv s) := by simp only [mul_assoc]
        _ = transitionMatrix J A t t₀ * Pvar t₀ * transitionMatrix J A t₀ s := by
              rw [htt0_eq, ht0s_eq]
        _ = transitionMatrix J A t t₀ * (Pvar t₀ * transitionMatrix J A t₀ s) := by
              simp only [mul_assoc]
        _ = (transitionMatrix J A t t₀ * transitionMatrix J A t₀ s) * Pvar s := by
              rw [hPvar.invariant t₀ ht₀ s.1 hs, ← mul_assoc]
        _ = transitionMatrix J A t s * Pvar s := by
              rw [transitionMatrix_comp hJ hA (t : ℝ) t₀ (s : ℝ)]
    have hQ_eq : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ →
        Φ t * (1 - P) * Φinv s = transitionMatrix J A t s * (1 - Pvar s) := by
      intro s t hs ht
      have hts_eq := transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ t.2 s.2
      calc Φ t * (1 - P) * Φinv s
          = Φ t * Φinv s - Φ t * P * Φinv s := by noncomm_ring
        _ = transitionMatrix J A t s - transitionMatrix J A t s * Pvar s := by
              rw [← hts_eq, hP_eq s t hs ht]
        _ = transitionMatrix J A t s * (1 - Pvar s) := by noncomm_ring
    refine ⟨P, K, α, hP_idem, hK, hα, ?_, ?_⟩
    · intro s t hs ht hst
      rw [hP_eq s t hs ht]
      exact h1 s t hs ht hst
    · intro s t hs ht hts
      rw [hQ_eq s t hs ht]
      exact h2 s t hs ht hts
  · rintro ⟨P, K, α, hP_idem, hK, hα, h1, h2⟩
    let Pvar : ℝ → (E →L[ℝ] E) := fun t ↦ Φ t * P * Φinv t
    have hP_eq : ∀ s t : J,
        transitionMatrix J A t s * Pvar s = Φ t * P * Φinv s := by
      intro s t
      rw [transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ t.2 s.2]
      calc (Φ t * Φinv s) * (Φ s * P * Φinv s)
          = Φ t * ((Φinv s * Φ s) * P) * Φinv s := by simp only [mul_assoc]
        _ = Φ t * P * Φinv s := by rw [hΦ.inv_mul s.1 s.2, one_mul]
    have hQ_eq : ∀ s t : J,
        transitionMatrix J A t s * (1 - Pvar s) = Φ t * (1 - P) * Φinv s := by
      intro s t
      rw [transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ t.2 s.2]
      calc (Φ t * Φinv s) * (1 - Φ s * P * Φinv s)
          = Φ t * Φinv s - Φ t * ((Φinv s * Φ s) * P) * Φinv s := by noncomm_ring
        _ = Φ t * Φinv s - Φ t * P * Φinv s := by rw [hΦ.inv_mul s.1 s.2, one_mul]
        _ = Φ t * (1 - P) * Φinv s := by noncomm_ring
    have hPvar : IsInvariantProjector J A ℐ Pvar := by
      refine ⟨?_, ?_⟩
      · intro t ht
        calc (Φ t * P * Φinv t) * (Φ t * P * Φinv t)
            = Φ t * (P * ((Φinv t * Φ t) * P)) * Φinv t := by simp only [mul_assoc]
          _ = Φ t * P * Φinv t := by rw [hΦ.inv_mul t (hℐ ht), one_mul, hP_idem]
      · intro t ht s hs
        have hts_eq := transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ (hℐ ht) (hℐ hs)
        rw [hts_eq]
        calc (Φ t * P * Φinv t) * (Φ t * Φinv s)
            = Φ t * (P * (Φinv t * Φ t)) * Φinv s := by simp only [mul_assoc]
          _ = Φ t * P * Φinv s := by rw [hΦ.inv_mul t (hℐ ht), mul_one]
          _ = Φ t * ((Φinv s * Φ s) * P) * Φinv s := by rw [hΦ.inv_mul s (hℐ hs), one_mul]
          _ = (Φ t * Φinv s) * (Φ s * P * Φinv s) := by simp only [mul_assoc]
    refine ⟨Pvar, K, α, hK, hα, hPvar, ?_, ?_⟩
    · intro s t hs ht hst
      rw [hP_eq s t]
      exact h1 s t hs ht hst
    · intro s t hs ht hts
      rw [hQ_eq s t]
      exact h2 s t hs ht hts

/-- Proposition `4.2` (`(4.2a)`–`(4.2c)`): uniform `h`-dichotomy on `ℐ ⊆ J` is equivalent to
the existence of a constant projector `P` and constants `K₁, K₂, M, α > 0` satisfying the
vector-norm estimates `(4.2a)`–`(4.2b)` together with uniform boundedness `(4.2c)` of
`Φ(t) P Φ(t)⁻¹` on `ℐ`. -/
theorem hasUniformHDichotomy_iff_vectorBounds {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ}
    (hℐ : ℐ ⊆ J) {Φ Φinv : ℝ → (E →L[ℝ] E)} (hΦ : IsFundamentalMatrix A J Φ Φinv) :
    HasUniformHDichotomy J h A ℐ ↔
      ∃ (P : E →L[ℝ] E) (K₁ K₂ M α : ℝ), P * P = P ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < M ∧ 0 < α ∧
        (∀ (s t : J) (ξ : E), (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
          ‖(Φ t * P) ξ‖ ≤ K₁ * (h.val t / h.val s) ^ (-α) * ‖(Φ s * P) ξ‖) ∧
        (∀ (s t : J) (ξ : E), (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
          ‖(Φ t * (1 - P)) ξ‖ ≤ K₂ * (h.val s / h.val t) ^ (-α) * ‖(Φ s * (1 - P)) ξ‖) ∧
        (∀ t : J, (t : ℝ) ∈ ℐ → ‖Φ t * P * Φinv t‖ ≤ M) := by
  rw [hasUniformHDichotomy_iff_constProjector hJ h hA hℐ hΦ]
  constructor
  · rintro ⟨P, K, α, hP_idem, hK, hα, h1, h2⟩
    refine ⟨P, K, K, K, α, hP_idem, by linarith, by linarith, by linarith, hα, ?_, ?_, ?_⟩
    · intro s t ξ hs ht hst
      have hvec : (Φ t * P) ξ = (Φ t * P * Φinv s) ((Φ s * P) ξ) := by
        have hcomp : Φ t * P * Φinv s * (Φ s * P) = Φ t * P := by
          calc Φ t * P * Φinv s * (Φ s * P)
              = Φ t * (P * ((Φinv s * Φ s) * P)) := by simp only [mul_assoc]
            _ = Φ t * P := by rw [hΦ.inv_mul s.1 s.2, one_mul, hP_idem]
        simpa [mul_apply_eq_comp] using (congrFun (congrArg DFunLike.coe hcomp) ξ).symm
      rw [hvec]
      calc ‖(Φ t * P * Φinv s) ((Φ s * P) ξ)‖
          ≤ ‖Φ t * P * Φinv s‖ * ‖(Φ s * P) ξ‖ := (Φ t * P * Φinv s).le_opNorm _
        _ ≤ K * (h.val t / h.val s) ^ (-α) * ‖(Φ s * P) ξ‖ :=
              mul_le_mul_of_nonneg_right (h1 s t hs ht hst) (norm_nonneg _)
    · intro s t ξ hs ht hts
      have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hP_idem]; abel
      have hvec : (Φ t * (1 - P)) ξ = (Φ t * (1 - P) * Φinv s) ((Φ s * (1 - P)) ξ) := by
        have hcomp : Φ t * (1 - P) * Φinv s * (Φ s * (1 - P)) = Φ t * (1 - P) := by
          calc Φ t * (1 - P) * Φinv s * (Φ s * (1 - P))
              = Φ t * ((1 - P) * ((Φinv s * Φ s) * (1 - P))) := by simp only [mul_assoc]
            _ = Φ t * (1 - P) := by rw [hΦ.inv_mul s.1 s.2, one_mul, hQ_idem]
        simpa [mul_apply_eq_comp] using (congrFun (congrArg DFunLike.coe hcomp) ξ).symm
      rw [hvec]
      calc ‖(Φ t * (1 - P) * Φinv s) ((Φ s * (1 - P)) ξ)‖
          ≤ ‖Φ t * (1 - P) * Φinv s‖ * ‖(Φ s * (1 - P)) ξ‖ :=
              (Φ t * (1 - P) * Φinv s).le_opNorm _
        _ ≤ K * (h.val s / h.val t) ^ (-α) * ‖(Φ s * (1 - P)) ξ‖ :=
              mul_le_mul_of_nonneg_right (h2 s t hs ht hts) (norm_nonneg _)
    · intro t ht
      have hst := h1 t t ht ht le_rfl
      have h1_eq : (h.val t / h.val t) ^ (-α) = 1 := by
        rw [div_self (h.pos t).ne', Real.one_rpow]
      rwa [h1_eq, mul_one] at hst
  · rintro ⟨P, K₁, K₂, M, α, hP_idem, hK₁, hK₂, hM, hα, h1, h2, h3⟩
    let K : ℝ := max 1 (max (M * K₁) ((1 + M) * K₂))
    have hK_ge1 : 1 ≤ K := le_max_left _ _
    have hK_pos : 0 < K := by linarith
    have hMK1_le : M * K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hMK2_le : (1 + M) * K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨P, K, α, hP_idem, hK_ge1, hα, ?_, ?_⟩
    · intro s t hs ht hst
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hK_pos.le (Real.rpow_nonneg (div_nonneg (h.pos t).le (h.pos s).le) _))
        fun ν ↦ ?_
      let ξ : E := (P * Φinv s) ν
      have hLHS : (Φ t * P) ξ = (Φ t * P * Φinv s) ν := by
        have hcomp : (Φ t * P) * (P * Φinv s) = Φ t * P * Φinv s := by
          calc (Φ t * P) * (P * Φinv s) = Φ t * (P * P) * Φinv s := by simp only [mul_assoc]
            _ = Φ t * P * Φinv s := by rw [hP_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) ν
      have hRHS : (Φ s * P) ξ = (Φ s * P * Φinv s) ν := by
        have hcomp : (Φ s * P) * (P * Φinv s) = Φ s * P * Φinv s := by
          calc (Φ s * P) * (P * Φinv s) = Φ s * (P * P) * Φinv s := by simp only [mul_assoc]
            _ = Φ s * P * Φinv s := by rw [hP_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) ν
      have hstep := h1 s t ξ hs ht hst
      rw [hLHS, hRHS] at hstep
      have hP_s : ‖(Φ s * P * Φinv s) ν‖ ≤ M * ‖ν‖ :=
        ((Φ s * P * Φinv s).le_opNorm ν).trans
          (mul_le_mul_of_nonneg_right (h3 s hs) (norm_nonneg ν))
      have hrpow_nn : 0 ≤ (h.val t / h.val s) ^ (-α) :=
        Real.rpow_nonneg (div_pos (h.pos t) (h.pos s)).le _
      calc ‖(Φ t * P * Φinv s) ν‖
          ≤ K₁ * (h.val t / h.val s) ^ (-α) * ‖(Φ s * P * Φinv s) ν‖ := hstep
        _ ≤ K₁ * (h.val t / h.val s) ^ (-α) * (M * ‖ν‖) :=
              mul_le_mul_of_nonneg_left hP_s (by positivity)
        _ = (M * K₁) * ((h.val t / h.val s) ^ (-α) * ‖ν‖) := by ring
        _ ≤ K * ((h.val t / h.val s) ^ (-α) * ‖ν‖) :=
              mul_le_mul_of_nonneg_right hMK1_le (mul_nonneg hrpow_nn (norm_nonneg ν))
        _ = K * (h.val t / h.val s) ^ (-α) * ‖ν‖ := by ring
    · intro s t hs ht hts
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hK_pos.le (Real.rpow_nonneg (div_nonneg (h.pos s).le (h.pos t).le) _))
        fun ν ↦ ?_
      have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hP_idem]; abel
      let ξ : E := ((1 - P) * Φinv s) ν
      have hLHS : (Φ t * (1 - P)) ξ = (Φ t * (1 - P) * Φinv s) ν := by
        have hcomp : (Φ t * (1 - P)) * ((1 - P) * Φinv s) = Φ t * (1 - P) * Φinv s := by
          calc (Φ t * (1 - P)) * ((1 - P) * Φinv s)
              = Φ t * ((1 - P) * (1 - P)) * Φinv s := by simp only [mul_assoc]
            _ = Φ t * (1 - P) * Φinv s := by rw [hQ_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) ν
      have hRHS : (Φ s * (1 - P)) ξ = (Φ s * (1 - P) * Φinv s) ν := by
        have hcomp : (Φ s * (1 - P)) * ((1 - P) * Φinv s) = Φ s * (1 - P) * Φinv s := by
          calc (Φ s * (1 - P)) * ((1 - P) * Φinv s)
              = Φ s * ((1 - P) * (1 - P)) * Φinv s := by simp only [mul_assoc]
            _ = Φ s * (1 - P) * Φinv s := by rw [hQ_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) ν
      have hstep := h2 s t ξ hs ht hts
      rw [hLHS, hRHS] at hstep
      have hQ_split : Φ s * (1 - P) * Φinv s = 1 - Φ s * P * Φinv s := by
        calc Φ s * (1 - P) * Φinv s = Φ s * Φinv s - Φ s * P * Φinv s := by noncomm_ring
          _ = 1 - Φ s * P * Φinv s := by rw [hΦ.mul_inv s.1 s.2]
      have hQ_s : ‖(Φ s * (1 - P) * Φinv s) ν‖ ≤ (1 + M) * ‖ν‖ := by
        rw [hQ_split, sub_apply, one_apply_eq_self]
        have h1_le : ‖ν‖ ≤ 1 * ‖ν‖ := by ring_nf; exact le_rfl
        have hP_le : ‖(Φ s * P * Φinv s) ν‖ ≤ M * ‖ν‖ :=
          ((Φ s * P * Φinv s).le_opNorm ν).trans
            (mul_le_mul_of_nonneg_right (h3 s hs) (norm_nonneg ν))
        calc ‖ν - (Φ s * P * Φinv s) ν‖
            ≤ ‖ν‖ + ‖(Φ s * P * Φinv s) ν‖ := norm_sub_le _ _
          _ ≤ 1 * ‖ν‖ + M * ‖ν‖ := add_le_add h1_le hP_le
          _ = (1 + M) * ‖ν‖ := by ring
      have hrpow_nn : 0 ≤ (h.val s / h.val t) ^ (-α) :=
        Real.rpow_nonneg (div_pos (h.pos s) (h.pos t)).le _
      calc ‖(Φ t * (1 - P) * Φinv s) ν‖
          ≤ K₂ * (h.val s / h.val t) ^ (-α) * ‖(Φ s * (1 - P) * Φinv s) ν‖ := hstep
        _ ≤ K₂ * (h.val s / h.val t) ^ (-α) * ((1 + M) * ‖ν‖) :=
              mul_le_mul_of_nonneg_left hQ_s (by positivity)
        _ = ((1 + M) * K₂) * ((h.val s / h.val t) ^ (-α) * ‖ν‖) := by ring
        _ ≤ K * ((h.val s / h.val t) ^ (-α) * ‖ν‖) :=
              mul_le_mul_of_nonneg_right hMK2_le (mul_nonneg hrpow_nn (norm_nonneg ν))
        _ = K * (h.val s / h.val t) ^ (-α) * ‖ν‖ := by ring

/-- Lemma `4.1`: under uniform bounded `h`-growth on `ℐ ⊆ J` (closed under right translation
by `T > e_*`), the vector-norm bounds `(4.2a)`–`(4.2b)` for a projector `P` imply uniform
boundedness `(4.2c)` of `Φ(t) P Φ(t)⁻¹` on `ℐ`. -/
theorem exists_bound_projector_of_vectorBounds {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ}
    (hℐ_mul : ∀ t : J, (t : ℝ) ∈ ℐ → ∀ T : J, h.one < T → (h.mul t T : ℝ) ∈ ℐ)
    {Φ Φinv : ℝ → (E →L[ℝ] E)} (hΦ : IsFundamentalMatrix A J Φ Φinv)
    {K₀ β : ℝ} (hK₀ : 1 ≤ K₀)
    (hbg : ∀ s t : J, (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
      ‖transitionMatrix J A t s‖ ≤ K₀ * (h.val t / h.val s) ^ β)
    {P : E →L[ℝ] E} (hP_idem : P * P = P) {K₁ K₂ α : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hα : 0 < α)
    (h1 : ∀ (s t : J) (ξ : E), (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → s ≤ t →
      ‖(Φ t * P) ξ‖ ≤ K₁ * (h.val t / h.val s) ^ (-α) * ‖(Φ s * P) ξ‖)
    (h2 : ∀ (s t : J) (ξ : E), (s : ℝ) ∈ ℐ → (t : ℝ) ∈ ℐ → t ≤ s →
      ‖(Φ t * (1 - P)) ξ‖ ≤ K₂ * (h.val s / h.val t) ^ (-α) * ‖(Φ s * (1 - P)) ξ‖) :
    ∃ M > 0, ∀ t : J, (t : ℝ) ∈ ℐ → ‖Φ t * P * Φinv t‖ ≤ M := by
  by_cases hP0 : P = 0
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    simp [hP0]
  by_cases hP1 : P = 1
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    rw [hP1, mul_one, hΦ.mul_inv t.1 t.2]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  let B : ℝ := (K₁ * K₂ + 1) ^ (1 / (2 * α)) + 1
  let r : ℝ := max 2 B
  have hr_ge2 : 2 ≤ r := le_max_left 2 B
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  let T : J := h.invReal r hr_pos
  have hT_val : h.val T = r := h.val_invReal hr_pos
  have hT : h.one < T := by
    rw [← h.val_lt_iff, h.val_one, hT_val]
    exact hr_gt1
  have hB_lt_r : (K₁ * K₂ + 1) ^ (1 / (2 * α)) < r := by
    have : (K₁ * K₂ + 1) ^ (1 / (2 * α)) < B := by dsimp only [B]; linarith
    exact lt_of_lt_of_le this (le_max_right 2 B)
  have hK12_lt : K₁ * K₂ < r ^ (2 * α) := by
    have h2α : 0 < 2 * α := by positivity
    have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hB_lt_r h2α
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one] at hrpow
    linarith
  let γ : ℝ := K₂⁻¹ * r ^ α - K₁ * r ^ (-α)
  have hγ_pos : 0 < γ := by
    have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
    have hneg_eq : r ^ (-α) = (r ^ α)⁻¹ := Real.rpow_neg hr_pos.le α
    have hmul_pos : 0 < K₂ * r ^ α := mul_pos hK₂ hrα_pos
    have h1 : K₁ * K₂ < r ^ α * r ^ α := by
      rw [← Real.rpow_add hr_pos]
      convert hK12_lt using 2
      ring
    have h2 : K₁ * (r ^ α)⁻¹ < K₂⁻¹ * r ^ α := by
      have h3 : K₁ * (r ^ α)⁻¹ * (K₂ * r ^ α) = K₁ * K₂ := by
        calc K₁ * (r ^ α)⁻¹ * (K₂ * r ^ α)
            = (K₁ * K₂) * ((r ^ α)⁻¹ * r ^ α) := by ring
          _ = K₁ * K₂ := by rw [inv_mul_cancel₀ hrα_pos.ne', mul_one]
      have h4 : (K₂⁻¹ * r ^ α) * (K₂ * r ^ α) = r ^ α * r ^ α := by
        calc (K₂⁻¹ * r ^ α) * (K₂ * r ^ α)
            = (K₂⁻¹ * K₂) * (r ^ α * r ^ α) := by ring
          _ = r ^ α * r ^ α := by rw [inv_mul_cancel₀ hK₂.ne', one_mul]
      exact lt_of_mul_lt_mul_right (by linarith) hmul_pos.le
    dsimp only [γ]
    rw [hneg_eq]
    linarith
  let M : ℝ := 1 + 2 * K₀ * r ^ β / γ
  refine ⟨M, by positivity, ?_⟩
  intro t ht
  let tT : J := h.mul t T
  have htT_mem : (tT : ℝ) ∈ ℐ := hℐ_mul t ht T hT
  have ht_le_tT : t ≤ tT := by
    rw [← h.val_le_iff, h.val_mul, hT_val]
    exact le_mul_of_one_le_right (h.pos t).le hr_gt1.le
  have hratio_tT : h.val tT / h.val t = r := by
    rw [h.val_mul, mul_div_cancel_left₀ _ (h.pos t).ne', hT_val]
  let Pt : E →L[ℝ] E := Φ t * P * Φinv t
  let Qt : E →L[ℝ] E := Φ t * (1 - P) * Φinv t
  let σ : ℝ := ‖Pt‖
  let ρ : ℝ := ‖Qt‖
  have hPt_add_Qt : Pt + Qt = 1 := by
    dsimp only [Pt, Qt]
    calc Φ t * P * Φinv t + Φ t * (1 - P) * Φinv t
        = Φ t * Φinv t := by noncomm_ring
      _ = 1 := hΦ.mul_inv t.1 t.2
  have hσ_pos : 0 < σ := by
    refine norm_pos_iff.mpr fun hzero ↦ hP0 ?_
    calc P = (Φinv t * Φ t) * P * (Φinv t * Φ t) := by
          rw [hΦ.inv_mul t.1 t.2, one_mul, mul_one]
      _ = Φinv t * Pt * Φ t := by simp only [Pt, mul_assoc]
      _ = 0 := by rw [hzero]; simp
  have hρ_pos : 0 < ρ := by
    refine norm_pos_iff.mpr fun hzero ↦ hP1 ?_
    have hQ0 : 1 - P = 0 := by
      calc 1 - P = (Φinv t * Φ t) * (1 - P) * (Φinv t * Φ t) := by
            rw [hΦ.inv_mul t.1 t.2, one_mul, mul_one]
        _ = Φinv t * Qt * Φ t := by simp only [Qt, mul_assoc]
        _ = 0 := by rw [hzero]; simp
    exact (sub_eq_zero.mp hQ0).symm
  have h1_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hdiff_le1 : |ρ - σ| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hsub : Pt = 1 - Qt := eq_sub_of_add_eq hPt_add_Qt
      have hnorm : σ ≤ 1 + ρ := by
        calc σ = ‖1 - Qt‖ := by rw [← hsub]
          _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖Qt‖ := norm_sub_le _ _
          _ ≤ 1 + ρ := add_le_add_left h1_le ρ
      linarith
    · have hsub : Qt = 1 - Pt := eq_sub_of_add_eq' hPt_add_Qt
      have hnorm : ρ ≤ 1 + σ := by
        calc ρ = ‖1 - Pt‖ := by rw [← hsub]
          _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖Pt‖ := norm_sub_le _ _
          _ ≤ 1 + σ := add_le_add_left h1_le σ
      linarith
  have hPM3 : ‖Φ tT * P * Φinv t‖ ≤ K₁ * r ^ (-α) * σ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    let ξ : E := (P * Φinv t) η
    have hLHS : (Φ tT * P) ξ = (Φ tT * P * Φinv t) η := by
      have hcomp : (Φ tT * P) * (P * Φinv t) = Φ tT * P * Φinv t := by
        calc (Φ tT * P) * (P * Φinv t) = Φ tT * (P * P) * Φinv t := by simp only [mul_assoc]
          _ = Φ tT * P * Φinv t := by rw [hP_idem]
      simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) η
    have hRHS : (Φ t * P) ξ = Pt η := by
      have hcomp : (Φ t * P) * (P * Φinv t) = Pt := by
        calc (Φ t * P) * (P * Φinv t) = Φ t * (P * P) * Φinv t := by simp only [mul_assoc]
          _ = Pt := by rw [hP_idem]
      simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) η
    have hstep := h1 t tT ξ ht htT_mem ht_le_tT
    rw [hLHS, hRHS, hratio_tT] at hstep
    calc ‖(Φ tT * P * Φinv t) η‖
        ≤ K₁ * r ^ (-α) * ‖Pt η‖ := hstep
      _ ≤ K₁ * r ^ (-α) * (σ * ‖η‖) :=
            mul_le_mul_of_nonneg_left (Pt.le_opNorm η) (by positivity)
      _ = K₁ * r ^ (-α) * σ * ‖η‖ := by ring
  have hPM4 : K₂⁻¹ * r ^ α * ρ ≤ ‖Φ tT * (1 - P) * Φinv t‖ := by
    have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP_idem]; abel
    have hle : ρ ≤ K₂ * r ^ (-α) * ‖Φ tT * (1 - P) * Φinv t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
      let ξ : E := ((1 - P) * Φinv t) η
      have hLHS : (Φ t * (1 - P)) ξ = Qt η := by
        have hcomp : (Φ t * (1 - P)) * ((1 - P) * Φinv t) = Qt := by
          calc (Φ t * (1 - P)) * ((1 - P) * Φinv t)
              = Φ t * ((1 - P) * (1 - P)) * Φinv t := by simp only [mul_assoc]
            _ = Qt := by rw [hQ_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) η
      have hRHS : (Φ tT * (1 - P)) ξ = (Φ tT * (1 - P) * Φinv t) η := by
        have hcomp : (Φ tT * (1 - P)) * ((1 - P) * Φinv t) = Φ tT * (1 - P) * Φinv t := by
          calc (Φ tT * (1 - P)) * ((1 - P) * Φinv t)
              = Φ tT * ((1 - P) * (1 - P)) * Φinv t := by simp only [mul_assoc]
            _ = Φ tT * (1 - P) * Φinv t := by rw [hQ_idem]
        simpa [ξ, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) η
      have hstep := h2 tT t ξ htT_mem ht ht_le_tT
      rw [hLHS, hRHS, hratio_tT] at hstep
      calc ‖Qt η‖
          ≤ K₂ * r ^ (-α) * ‖(Φ tT * (1 - P) * Φinv t) η‖ := hstep
        _ ≤ K₂ * r ^ (-α) * (‖Φ tT * (1 - P) * Φinv t‖ * ‖η‖) :=
              mul_le_mul_of_nonneg_left ((Φ tT * (1 - P) * Φinv t).le_opNorm η) (by positivity)
        _ = K₂ * r ^ (-α) * ‖Φ tT * (1 - P) * Φinv t‖ * ‖η‖ := by ring
    have hmul := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (inv_nonneg.mpr hK₂.le) (Real.rpow_nonneg hr_pos.le α))
    have hcancel : (K₂⁻¹ * r ^ α) * (K₂ * r ^ (-α)) = 1 := by
      calc (K₂⁻¹ * r ^ α) * (K₂ * r ^ (-α))
          = (K₂⁻¹ * K₂) * (r ^ α * r ^ (-α)) := by ring
        _ = 1 := by
            rw [inv_mul_cancel₀ hK₂.ne', one_mul, ← Real.rpow_add hr_pos,
              add_neg_cancel, Real.rpow_zero]
    calc K₂⁻¹ * r ^ α * ρ
        ≤ (K₂⁻¹ * r ^ α) * (K₂ * r ^ (-α) * ‖Φ tT * (1 - P) * Φinv t‖) := hmul
      _ = ((K₂⁻¹ * r ^ α) * (K₂ * r ^ (-α))) * ‖Φ tT * (1 - P) * Φinv t‖ := by ring
      _ = ‖Φ tT * (1 - P) * Φinv t‖ := by rw [hcancel, one_mul]
  let W : E →L[ℝ] E := ρ⁻¹ • Qt + σ⁻¹ • Pt
  have htrans_W : transitionMatrix J A tT t * W =
      ρ⁻¹ • (Φ tT * (1 - P) * Φinv t) + σ⁻¹ • (Φ tT * P * Φinv t) := by
    rw [transitionMatrix_eq_of_isFundamentalMatrix hJ hA hΦ tT.2 t.2]
    have h1_op : (Φ tT * Φinv t) * Qt = Φ tT * (1 - P) * Φinv t := by
      calc (Φ tT * Φinv t) * (Φ t * (1 - P) * Φinv t)
          = Φ tT * ((Φinv t * Φ t) * (1 - P)) * Φinv t := by simp only [mul_assoc]
        _ = Φ tT * (1 - P) * Φinv t := by rw [hΦ.inv_mul t.1 t.2, one_mul]
    have h2_op : (Φ tT * Φinv t) * Pt = Φ tT * P * Φinv t := by
      calc (Φ tT * Φinv t) * (Φ t * P * Φinv t)
          = Φ tT * ((Φinv t * Φ t) * P) * Φinv t := by simp only [mul_assoc]
        _ = Φ tT * P * Φinv t := by rw [hΦ.inv_mul t.1 t.2, one_mul]
    dsimp only [W]
    rw [mul_add, mul_smul_comm, mul_smul_comm, h1_op, h2_op]
  have hW_norm : ‖W‖ ≤ 2 * ρ⁻¹ := by
    have hQt_eq : Qt = 1 - Pt := eq_sub_of_add_eq' hPt_add_Qt
    have hW_eq : W = ρ⁻¹ • (1 : E →L[ℝ] E) + (σ⁻¹ - ρ⁻¹) • Pt := by
      dsimp only [W]
      rw [hQt_eq, smul_sub, sub_smul]
      abel
    have habs_inv : |σ⁻¹ - ρ⁻¹| * σ = |ρ - σ| * ρ⁻¹ := by
      have heq : σ⁻¹ - ρ⁻¹ = (ρ - σ) * (σ⁻¹ * ρ⁻¹) := by
        field_simp [hσ_pos.ne', hρ_pos.ne']
      rw [heq, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hσ_pos) (inv_pos.mpr hρ_pos))]
      calc |ρ - σ| * (σ⁻¹ * ρ⁻¹) * σ = |ρ - σ| * (σ⁻¹ * σ) * ρ⁻¹ := by ring
        _ = |ρ - σ| * ρ⁻¹ := by rw [inv_mul_cancel₀ hσ_pos.ne', mul_one]
    calc ‖W‖ = ‖ρ⁻¹ • (1 : E →L[ℝ] E) + (σ⁻¹ - ρ⁻¹) • Pt‖ := by rw [hW_eq]
      _ ≤ ‖ρ⁻¹ • (1 : E →L[ℝ] E)‖ + ‖(σ⁻¹ - ρ⁻¹) • Pt‖ := norm_add_le _ _
      _ = ρ⁻¹ * ‖(1 : E →L[ℝ] E)‖ + |σ⁻¹ - ρ⁻¹| * σ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
              Real.norm_eq_abs]
      _ ≤ ρ⁻¹ * 1 + |ρ - σ| * ρ⁻¹ := by
            rw [habs_inv]
            gcongr
      _ ≤ ρ⁻¹ * 1 + 1 * ρ⁻¹ := by gcongr
      _ = 2 * ρ⁻¹ := by ring
  have hγ_le : γ ≤ (K₀ * r ^ β) * (2 * ρ⁻¹) := by
    have hterm_Q : K₂⁻¹ * r ^ α ≤ ‖ρ⁻¹ • (Φ tT * (1 - P) * Φinv t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have hmul := mul_le_mul_of_nonneg_left hPM4 (inv_nonneg.mpr hρ_pos.le)
      have hcancel : ρ⁻¹ * (K₂⁻¹ * r ^ α * ρ) = K₂⁻¹ * r ^ α := by
        rw [mul_comm, mul_assoc, mul_inv_cancel₀ hρ_pos.ne', mul_one]
      rwa [hcancel] at hmul
    have hterm_P : ‖σ⁻¹ • (Φ tT * P * Φinv t)‖ ≤ K₁ * r ^ (-α) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
      have hmul := mul_le_mul_of_nonneg_left hPM3 (inv_nonneg.mpr hσ_pos.le)
      have hcancel : σ⁻¹ * (K₁ * r ^ (-α) * σ) = K₁ * r ^ (-α) := by
        rw [mul_comm, mul_assoc, mul_inv_cancel₀ hσ_pos.ne', mul_one]
      rwa [hcancel] at hmul
    have hbg_tT : ‖transitionMatrix J A tT t‖ ≤ K₀ * r ^ β := by
      have := hbg t tT ht htT_mem ht_le_tT
      rwa [hratio_tT] at this
    calc γ = K₂⁻¹ * r ^ α - K₁ * r ^ (-α) := rfl
      _ ≤ ‖ρ⁻¹ • (Φ tT * (1 - P) * Φinv t)‖ - ‖σ⁻¹ • (Φ tT * P * Φinv t)‖ :=
            sub_le_sub hterm_Q hterm_P
      _ ≤ ‖ρ⁻¹ • (Φ tT * (1 - P) * Φinv t) + σ⁻¹ • (Φ tT * P * Φinv t)‖ := by
            have hns := norm_sub_norm_le (ρ⁻¹ • (Φ tT * (1 - P) * Φinv t))
              (-(σ⁻¹ • (Φ tT * P * Φinv t)))
            rwa [norm_neg, sub_neg_eq_add] at hns
      _ = ‖transitionMatrix J A tT t * W‖ := by rw [htrans_W]
      _ ≤ ‖transitionMatrix J A tT t‖ * ‖W‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K₀ * r ^ β) * (2 * ρ⁻¹) := mul_le_mul hbg_tT hW_norm (norm_nonneg _) (by positivity)
  have hρ_le : ρ ≤ 2 * K₀ * r ^ β / γ := by
    have h1 : γ * ρ ≤ 2 * K₀ * r ^ β := by
      have hmul := mul_le_mul_of_nonneg_right hγ_le hρ_pos.le
      have hcancel : (K₀ * r ^ β) * (2 * ρ⁻¹) * ρ = 2 * K₀ * r ^ β := by
        calc (K₀ * r ^ β) * (2 * ρ⁻¹) * ρ = 2 * K₀ * r ^ β * (ρ⁻¹ * ρ) := by ring
          _ = 2 * K₀ * r ^ β := by rw [inv_mul_cancel₀ hρ_pos.ne', mul_one]
      linarith
    exact (le_div_iff₀' hγ_pos).mpr h1
  have hσ_le_ρ : σ ≤ 1 + ρ := by
    have := (abs_le.mp hdiff_le1).1
    linarith
  change σ ≤ M
  dsimp only [M]
  linarith

/-- Lemma `4.2`: if the system has a uniform `h`-dichotomy on `[T₁, +∞)` with `T₁ > e_*`,
invariant projector `P(t)`, and constants `K ≥ 1`, `α > 0`, then it has a uniform `h`-dichotomy on
`[e_*, +∞)` with the same constant `α > 0` and an invariant projector `Pext(t)` extending `P(t)`
(`Pext t = P t` on `[T₁, +∞)`). -/
theorem hasUniformHDichotomy_Ici_starOne_of_Ici {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T₁ : J}
    (hT₁ : h.one < T₁) {P : ℝ → (E →L[ℝ] E)} {K α : ℝ}
    (hdich : HasUniformHDichotomyWith J h A (Set.Ici (T₁ : ℝ)) P K α) :
    ∃ (Pext : ℝ → (E →L[ℝ] E)) (K' : ℝ),
      (∀ t ∈ Set.Ici (T₁ : ℝ), Pext t = P t) ∧
      HasUniformHDichotomyWith J h A (Set.Ici (h.one : ℝ)) Pext K' α := by
  rcases hdich with ⟨hK, hα, hP, h1, h2⟩
  let Pext : ℝ → (E →L[ℝ] E) := fun t ↦
    transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ t
  have hPext_eq : ∀ t ∈ Set.Ici (T₁ : ℝ), Pext t = P t := by
    intro t ht
    dsimp only [Pext]
    rw [← hP.invariant t ht T₁.1 le_rfl, mul_assoc,
      transitionMatrix_mul_inv hJ hA t T₁.1, mul_one]
  have hPext : IsInvariantProjector J A (Set.Ici (h.one : ℝ)) Pext := by
    refine ⟨?_, ?_⟩
    · intro t _
      dsimp only [Pext]
      calc (transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ t) *
              (transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ t)
          = transitionMatrix J A t T₁ *
              (P T₁ * ((transitionMatrix J A T₁ t * transitionMatrix J A t T₁) * P T₁)) *
              transitionMatrix J A T₁ t := by simp only [mul_assoc]
        _ = transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ t := by
              rw [transitionMatrix_mul_inv hJ hA T₁.1 t, one_mul, hP.idempotent T₁.1 le_rfl]
    · intro t _ s _
      dsimp only [Pext]
      calc (transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ t) *
              transitionMatrix J A t s
          = transitionMatrix J A t T₁ * P T₁ *
              (transitionMatrix J A T₁ t * transitionMatrix J A t s) := by simp only [mul_assoc]
        _ = transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ s := by
              rw [transitionMatrix_comp hJ hA (T₁ : ℝ) t s]
        _ = (transitionMatrix J A t s * transitionMatrix J A s T₁) * P T₁ *
              transitionMatrix J A T₁ s := by
              rw [← transitionMatrix_comp hJ hA t s (T₁ : ℝ)]
        _ = transitionMatrix J A t s *
              (transitionMatrix J A s T₁ * P T₁ * transitionMatrix J A T₁ s) := by
              simp only [mul_assoc]
  have hsub_Icc : Set.Icc (h.one : ℝ) (T₁ : ℝ) ⊆ J :=
    fun _ hu ↦ hJ.ici_subset h.one.2 hu.1
  have hint_A : IntervalIntegrable (fun u ↦ ‖A u‖) volume (h.one : ℝ) (T₁ : ℝ) :=
    ((continuous_norm.comp_continuousOn hA).mono hsub_Icc).intervalIntegrable_of_Icc hT₁.le
  let I_val : ℝ := ∫ u in (h.one : ℝ)..(T₁ : ℝ), ‖A u‖
  have hI_nonneg : 0 ≤ I_val :=
    intervalIntegral.integral_nonneg hT₁.le fun _ _ ↦ norm_nonneg _
  let N : ℝ := Real.exp I_val
  have hN_ge1 : 1 ≤ N := Real.one_le_exp hI_nonneg
  have hN_pos : 0 < N := Real.exp_pos I_val
  have hN_bound : ∀ u v : J, h.one ≤ u → u ≤ T₁ → h.one ≤ v → v ≤ T₁ →
      ‖transitionMatrix J A v u‖ ≤ N := by
    intro u v hu1 hu2 hv1 hv2
    rcases le_total u v with huv | hvu
    · have hint_sub : (∫ w in (u : ℝ)..(v : ℝ), ‖A w‖) ≤ I_val :=
        intervalIntegral.integral_mono_interval hu1 huv hv2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_A
      exact (norm_transitionMatrix_le_exp_integral hJ hA u.2 v.2 huv).trans
        (Real.exp_le_exp.mpr hint_sub)
    · have hint_sub : (∫ w in (v : ℝ)..(u : ℝ), ‖A w‖) ≤ I_val :=
        intervalIntegral.integral_mono_interval hv1 hvu hu2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_A
      exact (norm_transitionMatrix_le_exp_integral_of_le hJ hA u.2 v.2 hvu).trans
        (Real.exp_le_exp.mpr hint_sub)
  have hT1_ge1 : 1 ≤ h.val T₁ := by
    rw [← h.val_one, h.val_le_iff]
    exact hT₁.le
  have hT1α_ge1 : 1 ≤ h.val T₁ ^ α := Real.one_le_rpow hT1_ge1 hα.le
  have hK_pos : 0 < K := by linarith
  let K' : ℝ := N ^ 2 * K * h.val T₁ ^ α
  have hK'_ge1 : 1 ≤ K' := by
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN2 hK) hT1α_ge1
  refine ⟨Pext, K', hPext_eq, hK'_ge1, hα, hPext, ?_, ?_⟩
  · intro s t hs ht hst
    have hs_ge1 : 1 ≤ h.val s := by rw [← h.val_one, h.val_le_iff]; exact hs
    have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
    have hratio_nn : 0 ≤ (h.val t / h.val s) ^ (-α) := Real.rpow_nonneg hratio_pos.le _
    by_cases hT1_le_s : T₁ ≤ s
    · have hT1_le_t : T₁ ≤ t := hT1_le_s.trans hst
      rw [hPext_eq s.1 hT1_le_s]
      have hfactor : 1 ≤ N ^ 2 * h.val T₁ ^ α :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN_ge1) hT1α_ge1
      calc ‖transitionMatrix J A t s * P s‖
          ≤ K * (h.val t / h.val s) ^ (-α) := h1 s t hT1_le_s hT1_le_t hst
        _ = 1 * (K * (h.val t / h.val s) ^ (-α)) := by ring
        _ ≤ (N ^ 2 * h.val T₁ ^ α) * (K * (h.val t / h.val s) ^ (-α)) :=
              mul_le_mul_of_nonneg_right hfactor (mul_nonneg hK_pos.le hratio_nn)
        _ = K' * (h.val t / h.val s) ^ (-α) := by dsimp only [K']; ring
    · push Not at hT1_le_s
      by_cases hT1_le_t : T₁ ≤ t
      · have hsplit : transitionMatrix J A t s * Pext s =
            (transitionMatrix J A t T₁ * P T₁) * transitionMatrix J A T₁ s := by
          have hinv : Pext T₁ * transitionMatrix J A T₁ s =
              transitionMatrix J A T₁ s * Pext s :=
            hPext.invariant T₁.1 hT₁.le s.1 hs
          rw [hPext_eq T₁.1 le_rfl] at hinv
          calc transitionMatrix J A t s * Pext s
              = (transitionMatrix J A t T₁ * transitionMatrix J A T₁ s) * Pext s := by
                  rw [transitionMatrix_comp hJ hA (t : ℝ) (T₁ : ℝ) (s : ℝ)]
            _ = transitionMatrix J A t T₁ * (transitionMatrix J A T₁ s * Pext s) := by
                  simp only [mul_assoc]
            _ = (transitionMatrix J A t T₁ * P T₁) * transitionMatrix J A T₁ s := by
                  rw [← hinv, mul_assoc]
        have hsα_ge1 : 1 ≤ h.val s ^ α := Real.one_le_rpow hs_ge1 hα.le
        have ht_neg_nn : 0 ≤ h.val t ^ (-α) := Real.rpow_nonneg (h.pos t).le _
        have hT1α_nn : 0 ≤ h.val T₁ ^ α := Real.rpow_nonneg (h.pos T₁).le _
        have hpow_cmp : (h.val t / h.val T₁) ^ (-α) ≤
            h.val T₁ ^ α * (h.val t / h.val s) ^ (-α) := by
          rw [Real.div_rpow (h.pos t).le (h.pos T₁).le,
            Real.div_rpow (h.pos t).le (h.pos s).le,
            div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (h.pos T₁).le,
            ← Real.rpow_neg (h.pos s).le, neg_neg]
          calc h.val t ^ (-α) * h.val T₁ ^ α
              = h.val T₁ ^ α * (h.val t ^ (-α) * 1) := by ring
            _ ≤ h.val T₁ ^ α * (h.val t ^ (-α) * h.val s ^ α) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hsα_ge1 ht_neg_nn) hT1α_nn
        have h1_step : ‖transitionMatrix J A t T₁ * P T₁‖ ≤ K * (h.val t / h.val T₁) ^ (-α) :=
          h1 T₁ t le_rfl hT1_le_t hT1_le_t
        have h1_rhs_nn : 0 ≤ K * (h.val t / h.val T₁) ^ (-α) :=
          mul_nonneg hK_pos.le (Real.rpow_nonneg (div_pos (h.pos t) (h.pos T₁)).le _)
        calc ‖transitionMatrix J A t s * Pext s‖
            = ‖(transitionMatrix J A t T₁ * P T₁) * transitionMatrix J A T₁ s‖ := by
                rw [hsplit]
          _ ≤ ‖transitionMatrix J A t T₁ * P T₁‖ * ‖transitionMatrix J A T₁ s‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K * (h.val t / h.val T₁) ^ (-α)) * N :=
                mul_le_mul h1_step
                  (hN_bound s T₁ hs hT1_le_s.le hT₁.le le_rfl)
                  (norm_nonneg _) h1_rhs_nn
          _ ≤ (K * (h.val T₁ ^ α * (h.val t / h.val s) ^ (-α))) * N :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_cmp hK_pos.le) hN_pos.le
          _ = (1 * N) * K * h.val T₁ ^ α * (h.val t / h.val s) ^ (-α) := by ring
          _ ≤ (N * N) * K * h.val T₁ ^ α * (h.val t / h.val s) ^ (-α) := by
                have h1N : 1 * N ≤ N * N := mul_le_mul_of_nonneg_right hN_ge1 hN_pos.le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1N hK_pos.le) hT1α_nn) hratio_nn
          _ = K' * (h.val t / h.val s) ^ (-α) := by dsimp only [K']; ring
      · push Not at hT1_le_t
        have hsplit : transitionMatrix J A t s * Pext s =
            transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * P T₁) *
              transitionMatrix J A T₁ s := by
          have hinv : Pext T₁ * transitionMatrix J A T₁ s =
              transitionMatrix J A T₁ s * Pext s :=
            hPext.invariant T₁.1 hT₁.le s.1 hs
          rw [hPext_eq T₁.1 le_rfl] at hinv
          rw [transitionMatrix_self hJ hA T₁.1, one_mul]
          calc transitionMatrix J A t s * Pext s
              = (transitionMatrix J A t T₁ * transitionMatrix J A T₁ s) * Pext s := by
                  rw [transitionMatrix_comp hJ hA (t : ℝ) (T₁ : ℝ) (s : ℝ)]
            _ = transitionMatrix J A t T₁ * (transitionMatrix J A T₁ s * Pext s) := by
                  simp only [mul_assoc]
            _ = transitionMatrix J A t T₁ * P T₁ * transitionMatrix J A T₁ s := by
                  rw [← hinv, mul_assoc]
        have hsα_ge1 : 1 ≤ h.val s ^ α := Real.one_le_rpow hs_ge1 hα.le
        have ht_le_T1α : h.val t ^ α ≤ h.val T₁ ^ α :=
          Real.rpow_le_rpow (h.pos t).le (h.val_le_iff.mpr hT1_le_t.le) hα.le
        have hprod_nn : 0 ≤ h.val t ^ (-α) * h.val s ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.pos t).le _) (Real.rpow_nonneg (h.pos s).le _)
        have h1_le_rpow : 1 ≤ h.val T₁ ^ α * (h.val t / h.val s) ^ (-α) := by
          rw [Real.div_rpow (h.pos t).le (h.pos s).le, div_eq_mul_inv,
            ← Real.rpow_neg (h.pos s).le, neg_neg]
          have hmul_ge : h.val t ^ α * (h.val t ^ (-α) * h.val s ^ α) = h.val s ^ α := by
            rw [← mul_assoc, ← Real.rpow_add (h.pos t), add_neg_cancel, Real.rpow_zero, one_mul]
          calc (1 : ℝ) ≤ h.val s ^ α := hsα_ge1
            _ = h.val t ^ α * (h.val t ^ (-α) * h.val s ^ α) := hmul_ge.symm
            _ ≤ h.val T₁ ^ α * (h.val t ^ (-α) * h.val s ^ α) :=
                  mul_le_mul_of_nonneg_right ht_le_T1α hprod_nn
        have h1_T1 : ‖transitionMatrix J A T₁ T₁ * P T₁‖ ≤ K * (h.val T₁ / h.val T₁) ^ (-α) :=
          h1 T₁ T₁ le_rfl le_rfl le_rfl
        have h1_T1_nn : 0 ≤ K * (h.val T₁ / h.val T₁) ^ (-α) :=
          mul_nonneg hK_pos.le (Real.rpow_nonneg (div_pos (h.pos T₁) (h.pos T₁)).le _)
        calc ‖transitionMatrix J A t s * Pext s‖
            = ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * P T₁) *
                transitionMatrix J A T₁ s‖ := by rw [hsplit]
          _ ≤ ‖transitionMatrix J A t T₁‖ * ‖transitionMatrix J A T₁ T₁ * P T₁‖ *
                ‖transitionMatrix J A T₁ s‖ := by
                calc ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * P T₁) *
                        transitionMatrix J A T₁ s‖
                    ≤ ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * P T₁)‖ *
                        ‖transitionMatrix J A T₁ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
                  _ ≤ (‖transitionMatrix J A t T₁‖ * ‖transitionMatrix J A T₁ T₁ * P T₁‖) *
                        ‖transitionMatrix J A T₁ s‖ :=
                        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                          (norm_nonneg _)
          _ ≤ N * (K * (h.val T₁ / h.val T₁) ^ (-α)) * N :=
                mul_le_mul
                  (mul_le_mul (hN_bound T₁ t hT₁.le le_rfl ht hT1_le_t.le) h1_T1
                    (norm_nonneg _) hN_pos.le)
                  (hN_bound s T₁ hs hT1_le_s.le hT₁.le le_rfl)
                  (norm_nonneg _) (mul_nonneg hN_pos.le h1_T1_nn)
          _ = (N ^ 2 * K) * 1 := by
                rw [div_self (h.pos T₁).ne', Real.one_rpow]
                ring
          _ ≤ (N ^ 2 * K) * (h.val T₁ ^ α * (h.val t / h.val s) ^ (-α)) :=
                mul_le_mul_of_nonneg_left h1_le_rpow (mul_nonneg (sq_nonneg N) hK_pos.le)
          _ = K' * (h.val t / h.val s) ^ (-α) := by dsimp only [K']; ring
  · intro s t hs ht hts
    have ht_ge1 : 1 ≤ h.val t := by rw [← h.val_one, h.val_le_iff]; exact ht
    have hratio_pos : 0 < h.val s / h.val t := div_pos (h.pos s) (h.pos t)
    have hratio_nn : 0 ≤ (h.val s / h.val t) ^ (-α) := Real.rpow_nonneg hratio_pos.le _
    by_cases hT1_le_t : T₁ ≤ t
    · have hT1_le_s : T₁ ≤ s := hT1_le_t.trans hts
      rw [hPext_eq s.1 hT1_le_s]
      have hfactor : 1 ≤ N ^ 2 * h.val T₁ ^ α :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN_ge1) hT1α_ge1
      calc ‖transitionMatrix J A t s * (1 - P s)‖
          ≤ K * (h.val s / h.val t) ^ (-α) := h2 s t hT1_le_s hT1_le_t hts
        _ = 1 * (K * (h.val s / h.val t) ^ (-α)) := by ring
        _ ≤ (N ^ 2 * h.val T₁ ^ α) * (K * (h.val s / h.val t) ^ (-α)) :=
              mul_le_mul_of_nonneg_right hfactor (mul_nonneg hK_pos.le hratio_nn)
        _ = K' * (h.val s / h.val t) ^ (-α) := by dsimp only [K']; ring
    · push Not at hT1_le_t
      by_cases hT1_le_s : T₁ ≤ s
      · have hsplit : transitionMatrix J A t s * (1 - Pext s) =
            transitionMatrix J A t T₁ * (transitionMatrix J A T₁ s * (1 - P s)) := by
          rw [← hPext_eq s.1 hT1_le_s, ← mul_assoc,
            transitionMatrix_comp hJ hA (t : ℝ) (T₁ : ℝ) (s : ℝ)]
        have htα_ge1 : 1 ≤ h.val t ^ α := Real.one_le_rpow ht_ge1 hα.le
        have hs_neg_nn : 0 ≤ h.val s ^ (-α) := Real.rpow_nonneg (h.pos s).le _
        have hT1α_nn : 0 ≤ h.val T₁ ^ α := Real.rpow_nonneg (h.pos T₁).le _
        have hpow_cmp : (h.val s / h.val T₁) ^ (-α) ≤
            h.val T₁ ^ α * (h.val s / h.val t) ^ (-α) := by
          rw [Real.div_rpow (h.pos s).le (h.pos T₁).le,
            Real.div_rpow (h.pos s).le (h.pos t).le,
            div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (h.pos T₁).le,
            ← Real.rpow_neg (h.pos t).le, neg_neg]
          calc h.val s ^ (-α) * h.val T₁ ^ α
              = h.val T₁ ^ α * (h.val s ^ (-α) * 1) := by ring
            _ ≤ h.val T₁ ^ α * (h.val s ^ (-α) * h.val t ^ α) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left htα_ge1 hs_neg_nn) hT1α_nn
        have h2_step : ‖transitionMatrix J A T₁ s * (1 - P s)‖ ≤
            K * (h.val s / h.val T₁) ^ (-α) :=
          h2 s T₁ hT1_le_s le_rfl hT1_le_s
        calc ‖transitionMatrix J A t s * (1 - Pext s)‖
            = ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ s * (1 - P s))‖ := by
                rw [hsplit]
          _ ≤ ‖transitionMatrix J A t T₁‖ * ‖transitionMatrix J A T₁ s * (1 - P s)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ N * (K * (h.val s / h.val T₁) ^ (-α)) :=
                mul_le_mul (hN_bound T₁ t hT₁.le le_rfl ht hT1_le_t.le)
                  h2_step (norm_nonneg _) hN_pos.le
          _ ≤ N * (K * (h.val T₁ ^ α * (h.val s / h.val t) ^ (-α))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_cmp hK_pos.le) hN_pos.le
          _ = (1 * N) * K * h.val T₁ ^ α * (h.val s / h.val t) ^ (-α) := by ring
          _ ≤ (N * N) * K * h.val T₁ ^ α * (h.val s / h.val t) ^ (-α) := by
                have h1N : 1 * N ≤ N * N := mul_le_mul_of_nonneg_right hN_ge1 hN_pos.le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1N hK_pos.le) hT1α_nn) hratio_nn
          _ = K' * (h.val s / h.val t) ^ (-α) := by dsimp only [K']; ring
      · push Not at hT1_le_s
        have hsplit : transitionMatrix J A t s * (1 - Pext s) =
            transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * (1 - P T₁)) *
              transitionMatrix J A T₁ s := by
          have hinv := hPext.complement_invariant hT₁.le hs
          rw [hPext_eq T₁.1 le_rfl] at hinv
          rw [transitionMatrix_self hJ hA T₁.1, one_mul]
          calc transitionMatrix J A t s * (1 - Pext s)
              = (transitionMatrix J A t T₁ * transitionMatrix J A T₁ s) * (1 - Pext s) := by
                  rw [transitionMatrix_comp hJ hA (t : ℝ) (T₁ : ℝ) (s : ℝ)]
            _ = transitionMatrix J A t T₁ * (transitionMatrix J A T₁ s * (1 - Pext s)) := by
                  simp only [mul_assoc]
            _ = transitionMatrix J A t T₁ * (1 - P T₁) * transitionMatrix J A T₁ s := by
                  rw [← hinv, mul_assoc]
        have htα_ge1 : 1 ≤ h.val t ^ α := Real.one_le_rpow ht_ge1 hα.le
        have hs_le_T1α : h.val s ^ α ≤ h.val T₁ ^ α :=
          Real.rpow_le_rpow (h.pos s).le (h.val_le_iff.mpr hT1_le_s.le) hα.le
        have hprod_nn : 0 ≤ h.val s ^ (-α) * h.val t ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.pos s).le _) (Real.rpow_nonneg (h.pos t).le _)
        have h1_le_rpow : 1 ≤ h.val T₁ ^ α * (h.val s / h.val t) ^ (-α) := by
          rw [Real.div_rpow (h.pos s).le (h.pos t).le, div_eq_mul_inv,
            ← Real.rpow_neg (h.pos t).le, neg_neg]
          have hmul_ge : h.val s ^ α * (h.val s ^ (-α) * h.val t ^ α) = h.val t ^ α := by
            rw [← mul_assoc, ← Real.rpow_add (h.pos s), add_neg_cancel, Real.rpow_zero, one_mul]
          calc (1 : ℝ) ≤ h.val t ^ α := htα_ge1
            _ = h.val s ^ α * (h.val s ^ (-α) * h.val t ^ α) := hmul_ge.symm
            _ ≤ h.val T₁ ^ α * (h.val s ^ (-α) * h.val t ^ α) :=
                  mul_le_mul_of_nonneg_right hs_le_T1α hprod_nn
        have h2_T1 : ‖transitionMatrix J A T₁ T₁ * (1 - P T₁)‖ ≤
            K * (h.val T₁ / h.val T₁) ^ (-α) :=
          h2 T₁ T₁ le_rfl le_rfl le_rfl
        have h2_T1_nn : 0 ≤ K * (h.val T₁ / h.val T₁) ^ (-α) :=
          mul_nonneg hK_pos.le (Real.rpow_nonneg (div_pos (h.pos T₁) (h.pos T₁)).le _)
        calc ‖transitionMatrix J A t s * (1 - Pext s)‖
            = ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * (1 - P T₁)) *
                transitionMatrix J A T₁ s‖ := by rw [hsplit]
          _ ≤ ‖transitionMatrix J A t T₁‖ * ‖transitionMatrix J A T₁ T₁ * (1 - P T₁)‖ *
                ‖transitionMatrix J A T₁ s‖ := by
                calc ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * (1 - P T₁)) *
                        transitionMatrix J A T₁ s‖
                    ≤ ‖transitionMatrix J A t T₁ * (transitionMatrix J A T₁ T₁ * (1 - P T₁))‖ *
                        ‖transitionMatrix J A T₁ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
                  _ ≤ (‖transitionMatrix J A t T₁‖ * ‖transitionMatrix J A T₁ T₁ * (1 - P T₁)‖) *
                        ‖transitionMatrix J A T₁ s‖ :=
                        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                          (norm_nonneg _)
          _ ≤ N * (K * (h.val T₁ / h.val T₁) ^ (-α)) * N :=
                mul_le_mul
                  (mul_le_mul (hN_bound T₁ t hT₁.le le_rfl ht hT1_le_t.le) h2_T1
                    (norm_nonneg _) hN_pos.le)
                  (hN_bound s T₁ hs hT1_le_s.le hT₁.le le_rfl)
                  (norm_nonneg _) (mul_nonneg hN_pos.le h2_T1_nn)
          _ = (N ^ 2 * K) * 1 := by
                rw [div_self (h.pos T₁).ne', Real.one_rpow]
                ring
          _ ≤ (N ^ 2 * K) * (h.val T₁ ^ α * (h.val s / h.val t) ^ (-α)) :=
                mul_le_mul_of_nonneg_left h1_le_rpow (mul_nonneg (sq_nonneg N) hK_pos.le)
          _ = K' * (h.val s / h.val t) ^ (-α) := by dsimp only [K']; ring

/-- Corollary of Lemma `4.2`: when `P` is already an invariant projector on `[e_*, +∞)`,
the extended uniform `h`-dichotomy holds with literally the same `P` and `α`. -/
theorem hasUniformHDichotomyWith_Ici_starOne_of_invariant {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T₁ : J}
    (hT₁ : h.one < T₁) {P : ℝ → (E →L[ℝ] E)} {K α : ℝ}
    (hP_full : IsInvariantProjector J A (Set.Ici (h.one : ℝ)) P)
    (hdich : HasUniformHDichotomyWith J h A (Set.Ici (T₁ : ℝ)) P K α) :
    ∃ K' : ℝ, HasUniformHDichotomyWith J h A (Set.Ici (h.one : ℝ)) P K' α := by
  obtain ⟨Pext, K', hPext_eq, hK', hα', hPext, h1, h2⟩ :=
    hasUniformHDichotomy_Ici_starOne_of_Ici hJ h hA hT₁ hdich
  have hP_eq : ∀ t ∈ Set.Ici (h.one : ℝ), Pext t = P t := by
    intro t ht
    calc Pext t
        = Pext t * (transitionMatrix J A t T₁ * transitionMatrix J A T₁ t) := by
            rw [transitionMatrix_mul_inv hJ hA t T₁.1, mul_one]
      _ = (Pext t * transitionMatrix J A t T₁) * transitionMatrix J A T₁ t := by
            simp only [mul_assoc]
      _ = (transitionMatrix J A t T₁ * Pext T₁) * transitionMatrix J A T₁ t := by
            rw [hPext.invariant t ht T₁.1 hT₁.le]
      _ = (transitionMatrix J A t T₁ * P T₁) * transitionMatrix J A T₁ t := by
            rw [hPext_eq T₁.1 le_rfl]
      _ = (P t * transitionMatrix J A t T₁) * transitionMatrix J A T₁ t := by
            rw [← hP_full.invariant t ht T₁.1 hT₁.le]
      _ = P t := by
            rw [mul_assoc, transitionMatrix_mul_inv hJ hA t T₁.1, mul_one]
  refine ⟨K', hK', hα', hP_full, ?_, ?_⟩
  · intro s t hs ht hst
    rw [← hP_eq s.1 hs]
    exact h1 s t hs ht hst
  · intro s t hs ht hts
    rw [← hP_eq s.1 hs]
    exact h2 s t hs ht hts

end Projectors

end Papers.arxiv_2411_05765
