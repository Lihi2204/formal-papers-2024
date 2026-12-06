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

public import Papers.arxiv_2411_05765.ProjectorCharacterizations
public import Papers.arxiv_2411_05765.NoncriticalDichotomy

import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Equivalence of Uniform `h`-Dichotomy, Uniform `h`-Noncriticality, and `h`-Expansiveness

This module formalizes Sections `5.2` and `5.3` of Elorreaga, Peña, and Robledo
(`arXiv:2411.05765v1`, Theorems `1` and `2`):

- `Papers.arxiv_2411_05765.hasUniformHDichotomy_of_noncritical_of_boundedGrowth`: Theorem `1`,
  if the linear system `x'(t) = A(t) x(t)` on a finite-dimensional normed space satisfies both
  uniform bounded `h`-growth `(5.9a)` and uniform `h`-noncriticality `(5.9b)` on `[e_*, +∞)` with
  constants `T > e_*`, `C_T ≥ 1`, and `θ ∈ (0, 1)`, then it has a uniform `h`-dichotomy on
  `[e_*, +∞)`.
- `Papers.arxiv_2411_05765.isHExpansive_of_hasUniformHDichotomy`: Theorem `2` `(i) ⇒ (ii)`,
  uniform `h`-dichotomy on `ℐ` implies `h`-expansiveness on `ℐ` without bounded growth.
- `Papers.arxiv_2411_05765.isUniformlyHNoncritical_of_isHExpansive`: Theorem `2` `(ii) ⇒ (iii)`,
  `h`-expansiveness on `[e_*, +∞)` implies uniform `h`-noncriticality on `[e_*, +∞)` without
  bounded growth.
- `Papers.arxiv_2411_05765.uniform_h_dichotomy_tfae`: Theorem `2`, under uniform bounded
  `h`-growth on `[e_*, +∞)`, uniform `h`-dichotomy on `[e_*, +∞)`, `h`-expansiveness on
  `[e_*, +∞)`, and uniform `h`-noncriticality on `[e_*, +∞)` are equivalent (`List.TFAE`).

## Source correspondence

- Section 5.2 (Theorem `1`, `(5.20)`): `hasUniformHDichotomy_of_noncritical_of_boundedGrowth`.
- Section 5.3 (Theorem `2`, `(5.21)`–`(5.22)`): `isHExpansive_of_hasUniformHDichotomy`,
  `isUniformlyHNoncritical_of_isHExpansive`, `uniform_h_dichotomy_tfae`.

## Formalization Notes

None.
-/

public section

open ContinuousLinearMap Filter Real Set Topology

namespace Papers.arxiv_2411_05765

/-! ### Local vs. Global Bounded `h`-Growth on `[e_*, +∞)` -/

section BoundedGrowthBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma transitionMatrix_boundedGrowth_of_local {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T : J} (hT : h.one < T)
    {C_T : ℝ} (hCT : 1 ≤ C_T)
    (hbg : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖) :
    ∃ K₀ β : ℝ, 1 ≤ K₀ ∧ 0 ≤ β ∧
      ∀ s t : J, h.one ≤ s → s ≤ t →
        ‖transitionMatrix J A t s‖ ≤ K₀ * (h.val t / h.val s) ^ β := by
  have hT_gt1 : 1 < h.val T := by rw [← h.val_one, h.val_lt_iff]; exact hT
  have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
  let β : ℝ := Real.log C_T / Real.log (h.val T)
  have hβ_nonneg : 0 ≤ β := div_nonneg (Real.log_nonneg hCT) hlogT.le
  refine ⟨C_T, β, hCT, hβ_nonneg, fun s t hs hst ↦ ?_⟩
  obtain ⟨n, hn_lo, hn_hi⟩ := h.exists_zpow_partition hT hst
  have hT1 : 1 ≤ h.val T := hT_gt1.le
  have hpow_ge1 : ∀ k : ℕ, 1 ≤ h.val T ^ k := fun k ↦ one_le_pow₀ hT1
  have hstep_k : ∀ k : ℕ, s ≤ h.mul s (h.zpow T k) := by
    intro k
    rw [← h.val_le_iff, h.val_mul, h.val_zpow, zpow_natCast]
    exact le_mul_of_one_le_right (h.pos s).le (hpow_ge1 k)
  refine opNorm_le_bound _
    (mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (h.pos t).le (h.pos s).le) _))
    fun v ↦ ?_
  let x : ℝ → E := fun u ↦ transitionMatrix J A u s v
  have hx : IsLinearSolution A J x := isLinearSolution_transitionMatrix_apply hJ hA s.1 v
  have hxs : x s = v := by simp [x, transitionMatrix_self hJ hA s.1]
  have hiter : ∀ k : ℕ, ‖x (h.mul s (h.zpow T k))‖ ≤ C_T ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero =>
      have h0 : h.mul s (h.zpow T (0 : ℕ)) = s := by
        simp [h.zpow_zero, h.mul_one]
      rw [h0, hxs, pow_zero, one_mul]
    | succ k ih =>
      let u_k : J := h.mul s (h.zpow T k)
      have huk_eq : h.mul s (h.zpow T ((k + 1 : ℕ) : ℤ)) = h.mul u_k T := by
        apply h.val_inj.mp
        simp only [u_k, h.val_mul, h.val_zpow, Nat.cast_add, Nat.cast_one,
          zpow_add₀ (h.pos T).ne', zpow_one]
        ring
      have huk_le : u_k ≤ h.mul u_k T := by
        rw [← h.val_le_iff]
        simpa [h.val_mul] using le_mul_of_one_le_right (h.pos u_k).le hT1
      rw [huk_eq]
      calc ‖x (h.mul u_k T)‖ ≤ C_T * ‖x u_k‖ :=
            hbg x hx u_k (h.mul u_k T) (hs.trans (hstep_k k)) huk_le le_rfl
        _ ≤ C_T * (C_T ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C_T ^ (k + 1) * ‖v‖ := by ring
  let u_n : J := h.mul s (h.zpow T n)
  have ht_le_unT : t ≤ h.mul u_n T := by
    have heq : h.mul u_n T = h.mul s (h.zpow T ((n + 1 : ℕ) : ℤ)) := by
      apply h.val_inj.mp
      simp only [u_n, h.val_mul, h.val_zpow, Nat.cast_add, Nat.cast_one,
        zpow_add₀ (h.pos T).ne', zpow_one]
      ring
    rw [heq]
    exact hn_hi.le
  have hxt_le : ‖x t‖ ≤ C_T ^ (n + 1) * ‖v‖ := by
    calc ‖x t‖ ≤ C_T * ‖x u_n‖ := hbg x hx u_n t (hs.trans (hstep_k n)) hn_lo ht_le_unT
      _ ≤ C_T * (C_T ^ n * ‖v‖) := mul_le_mul_of_nonneg_left (hiter n) (by linarith)
      _ = C_T ^ (n + 1) * ‖v‖ := by ring
  have hratio_pos : 0 < h.val t / h.val s := div_pos (h.pos t) (h.pos s)
  have hTn_le : h.val T ^ n ≤ h.val t / h.val s := by
    rw [le_div_iff₀ (h.pos s), mul_comm]
    have h1 := h.val_le_iff.mpr hn_lo
    rwa [h.val_mul, h.val_zpow, zpow_natCast] at h1
  have hn_le_log : (n : ℝ) ≤ Real.log (h.val t / h.val s) / Real.log (h.val T) := by
    rw [le_div_iff₀ hlogT]
    have hlog := Real.log_le_log (pow_pos (h.pos T) n) hTn_le
    rwa [Real.log_pow] at hlog
  have hCT_pow : C_T ^ n ≤ (h.val t / h.val s) ^ β := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hratio_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hn_le_log (Real.log_nonneg hCT)
    have heq : (Real.log (h.val t / h.val s) / Real.log (h.val T)) * Real.log C_T =
        Real.log (h.val t / h.val s) * β := by dsimp only [β]; ring
    linarith
  calc ‖transitionMatrix J A t s v‖ = ‖x t‖ := rfl
    _ ≤ C_T ^ (n + 1) * ‖v‖ := hxt_le
    _ = C_T * (C_T ^ n * ‖v‖) := by ring
    _ ≤ C_T * ((h.val t / h.val s) ^ β * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCT_pow (norm_nonneg v))
            (by linarith)
    _ = C_T * (h.val t / h.val s) ^ β * ‖v‖ := by ring

private lemma localGrowthBound_of_hasUniformBoundedHGrowth {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J)
    (hbg : HasUniformBoundedHGrowth J h A (Set.Ici (h.one : ℝ))) (T : J) (hT : h.one < T) :
    ∃ C_T : ℝ, 1 ≤ C_T ∧
      ∀ x : ℝ → E, IsLinearSolution A J x →
        ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖ := by
  rcases (hasUniformBoundedHGrowth_iff hJ h hA ordConnected_Ici).mp hbg with
    ⟨K₀, β, hK₀, hβ, hnorm⟩
  have hT_gt1 : 1 < h.val T := by rw [← h.val_one, h.val_lt_iff]; exact hT
  have hTβ_ge1 : 1 ≤ h.val T ^ β := Real.one_le_rpow hT_gt1.le hβ
  refine ⟨K₀ * h.val T ^ β, one_le_mul_of_one_le_of_one_le hK₀ hTβ_ge1, ?_⟩
  intro x hx s t hs hst htsT
  have hratio_le : h.val t / h.val s ≤ h.val T := by
    rw [div_le_iff₀ (h.pos s), mul_comm]
    have h1 := h.val_le_iff.mpr htsT
    rwa [h.val_mul] at h1
  have hrpow_le : (h.val t / h.val s) ^ β ≤ h.val T ^ β :=
    Real.rpow_le_rpow (div_nonneg (h.pos t).le (h.pos s).le) hratio_le hβ
  have hts_norm : ‖transitionMatrix J A t s‖ ≤ K₀ * h.val T ^ β :=
    (hnorm s t hs (hs.trans hst) hst).trans
      (mul_le_mul_of_nonneg_left hrpow_le (by linarith))
  have hx_eq : x t = transitionMatrix J A t s (x s) :=
    eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2
  calc ‖x t‖ = ‖transitionMatrix J A t s (x s)‖ := by rw [hx_eq]
    _ ≤ ‖transitionMatrix J A t s‖ * ‖x s‖ := (transitionMatrix J A t s).le_opNorm _
    _ ≤ (K₀ * h.val T ^ β) * ‖x s‖ := mul_le_mul_of_nonneg_right hts_norm (norm_nonneg _)

end BoundedGrowthBridge

/-! ### Section 5.2: Theorem `5.1` (`Noncritical + Bounded Growth ⇒ Uniform h-Dichotomy`) -/

section Theorem51

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem `5.1`: if `x'(t) = A(t) x(t)` on a finite-dimensional normed space satisfies both
uniform bounded `h`-growth `(5.9a)` and uniform `h`-noncriticality `(5.9b)` on `[e_*, +∞)` with
constants `T > e_*`, `C_T ≥ 1`, and `θ ∈ (0, 1)`, then it has a uniform `h`-dichotomy on
`[e_*, +∞)`. -/
theorem hasUniformHDichotomy_of_noncritical_of_boundedGrowth {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {T : J} (hT : h.one < T)
    {C_T θ : ℝ} (hCT : 1 ≤ C_T) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hbg : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ C_T * ‖x s‖)
    (hnc : ∀ x : ℝ → E, IsLinearSolution A J x →
      ∀ t : J, T ≤ t → ‖x t‖ ≤ θ * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ }) :
    HasUniformHDichotomy J h A (Set.Ici (h.one : ℝ)) := by
  let V₁ : Submodule ℝ E :=
    { carrier := { ξ : E | ∃ M : ℝ, ∀ t : J, h.one ≤ t →
        ‖transitionMatrix J A t h.one ξ‖ ≤ M }
      zero_mem' := ⟨0, fun t _ ↦ by simp⟩
      add_mem' := by
        rintro ξ η ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
        refine ⟨M₁ + M₂, fun t ht ↦ ?_⟩
        rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht))
      smul_mem' := by
        rintro c ξ ⟨M, hM⟩
        refine ⟨|c| * max M 0, fun t ht ↦ ?_⟩
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((hM t ht).trans (le_max_left _ _)) (abs_nonneg c) }
  obtain ⟨V₂, hV₁₂⟩ := Submodule.exists_isCompl V₁
  let P₀ : E →L[ℝ] E := (V₁.projection V₂ hV₁₂).toContinuousLinearMap
  have hP₀_idem : P₀ * P₀ = P₀ := by
    ext ξ
    change (V₁.projection V₂ hV₁₂) ((V₁.projection V₂ hV₁₂) ξ) = (V₁.projection V₂ hV₁₂) ξ
    exact LinearMap.congr_fun (Submodule.isIdempotentElem_projection hV₁₂) ξ
  have hP₀_mem : ∀ ξ : E, P₀ ξ ∈ V₁ := fun ξ ↦ Submodule.projection_apply_mem hV₁₂ ξ
  have hQ₀_mem : ∀ ξ : E, (1 - P₀) ξ ∈ V₂ := fun ξ ↦ Submodule.sub_projection_mem hV₁₂ ξ
  have hV₂_unb : ∀ η ∈ V₂, η ≠ 0 →
      ¬ ∃ M : ℝ, ∀ t : J, h.one ≤ t → ‖transitionMatrix J A t h.one η‖ ≤ M := by
    intro η hηV₂ hη0 hbdd
    have hη_bot : η ∈ V₁ ⊓ V₂ := ⟨hbdd, hηV₂⟩
    rw [hV₁₂.inf_eq_bot, Submodule.mem_bot] at hη_bot
    exact hη0 hη_bot
  let K : ℝ := θ⁻¹ * C_T
  let α : ℝ := -(Real.log θ / Real.log (h.val T))
  have hθ_inv_gt1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).mpr hθ_lt1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  have hT_gt1 : 1 < h.val T := by rw [← h.val_one, h.val_lt_iff]; exact hT
  have hlogT : 0 < Real.log (h.val T) := Real.log_pos hT_gt1
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
  have hα_pos : 0 < α := by dsimp only [α]; exact neg_pos.mpr (div_neg_of_neg_of_pos hlogθ hlogT)
  have hα_neg : -α = Real.log θ / Real.log (h.val T) := neg_neg _
  let S₂ : Set E := Metric.sphere (0 : E) 1 ∩ (V₂ : Set E)
  have hV₂_unif : ∃ T₁ : J, h.one < T₁ ∧
      ∀ η ∈ V₂, ∀ t s : J, T₁ ≤ t → t ≤ s →
        ‖transitionMatrix J A t h.one η‖ ≤
          K * (h.val s / h.val t) ^ (-α) * ‖transitionMatrix J A s h.one η‖ := by
    rcases S₂.eq_empty_or_nonempty with hS₂_empty | hS₂_ne
    · obtain ⟨T₁, hT₁_ge⟩ := hJ.unboundedAbove ((h.one : ℝ) + 1)
      have hT₁ : h.one < T₁ := by change (h.one : ℝ) < (T₁ : ℝ); linarith
      refine ⟨T₁, hT₁, fun η hηV₂ t s _ _ ↦ ?_⟩
      by_cases hη0 : η = 0
      · simp [hη0]
      · exfalso
        have hnorm_ne : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη0
        have hu_mem : ‖η‖⁻¹ • η ∈ S₂ := by
          refine ⟨?_, V₂.smul_mem ‖η‖⁻¹ hηV₂⟩
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg η)), inv_mul_cancel₀ hnorm_ne]
        rw [hS₂_empty] at hu_mem
        exact hu_mem
    · have hex_hit : ∀ ξ : S₂, ∃ t₁ : J, h.one < t₁ ∧
          ‖transitionMatrix J A t₁ h.one ξ.1‖ = K ∧
          (∀ u : J, h.one ≤ u → u < t₁ → ‖transitionMatrix J A u h.one ξ.1‖ < K) ∧
          ∀ t s : J, t₁ ≤ t → t ≤ s →
            ‖transitionMatrix J A t h.one ξ.1‖ ≤
              K * (h.val s / h.val t) ^ (-α) * ‖transitionMatrix J A s h.one ξ.1‖ := by
        intro ξ
        have hξ1 : ‖(ξ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2.1
        have hξ_ne : (ξ : E) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hξ1; norm_num at hξ1
        have hx1 : ‖transitionMatrix J A h.one h.one ξ.1‖ = 1 := by
          simpa [transitionMatrix_self hJ hA h.one.1] using hξ1
        simpa [K, hα_neg] using norm_le_of_unbounded_of_noncritical hJ h hA hT hCT hθ_pos hθ_lt1
          hbg hnc (isLinearSolution_transitionMatrix_apply hJ hA h.one.1 ξ.1) hx1
          (hV₂_unb ξ.1 ξ.2.2 hξ_ne)
      choose t₁ ht₁_gt1 ht₁_eq ht₁_strict ht₁_bound using hex_hit
      have hb_bdd : ∃ B : ℝ, ∀ ξ : S₂, (t₁ ξ : ℝ) ≤ B := by
        by_contra hnot
        push Not at hnot
        choose ξ_seq hξ_gt using fun n : ℕ ↦ hnot (n : ℝ)
        have hS₂_comp : IsCompact S₂ :=
          (isCompact_sphere (0 : E) 1).inter_right V₂.isClosed_of_finiteDimensional
        obtain ⟨ξ₀, hξ₀_mem, φ, hφ, hlim⟩ := hS₂_comp.tendsto_subseq fun n ↦ (ξ_seq n).2
        have hξ₀_V₁ : ξ₀ ∈ V₁ := by
          refine ⟨K, fun t ht ↦ ?_⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
          have hcont_t : Continuous fun η : E ↦ ‖transitionMatrix J A t h.one η‖ :=
            continuous_norm.comp (transitionMatrix J A t h.one).continuous
          have htend : Tendsto (fun k : ℕ ↦ ‖transitionMatrix J A t h.one (ξ_seq (φ k) : E)‖)
              atTop (𝓝 ‖transitionMatrix J A t h.one ξ₀‖) :=
            (hcont_t.tendsto ξ₀).comp hlim
          have hev : ∀ᶠ k : ℕ in atTop,
              ‖transitionMatrix J A t h.one (ξ_seq (φ k) : E)‖ ∈ Set.Iic K := by
            refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
            have ht_lt : t < t₁ (ξ_seq (φ k)) := by
              change (t : ℝ) < (t₁ (ξ_seq (φ k)) : ℝ)
              have hk_le : (N : ℝ) ≤ (φ k : ℝ) :=
                Nat.cast_le.mpr (hk.trans (hφ.id_le k))
              linarith [hξ_gt (φ k)]
            exact (ht₁_strict (ξ_seq (φ k)) t ht ht_lt).le
          exact isClosed_Iic.mem_of_tendsto htend hev
        have hξ₀_bot : ξ₀ ∈ V₁ ⊓ V₂ := ⟨hξ₀_V₁, hξ₀_mem.2⟩
        rw [hV₁₂.inf_eq_bot, Submodule.mem_bot] at hξ₀_bot
        have hξ₀_norm : ‖ξ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₀_mem.1
        rw [hξ₀_bot, norm_zero] at hξ₀_norm
        norm_num at hξ₀_norm
      obtain ⟨B, hB⟩ := hb_bdd
      obtain ⟨T₁, hT₁_ge⟩ := hJ.unboundedAbove (max ((h.one : ℝ) + 1) B)
      have hT₁ : h.one < T₁ := by
        change (h.one : ℝ) < (T₁ : ℝ)
        linarith [le_max_left ((h.one : ℝ) + 1) B]
      refine ⟨T₁, hT₁, fun η hηV₂ t s ht_ge_T₁ hts ↦ ?_⟩
      by_cases hη0 : η = 0
      · simp [hη0]
      · have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
        let u : S₂ := ⟨‖η‖⁻¹ • η, by
          refine ⟨?_, V₂.smul_mem ‖η‖⁻¹ hηV₂⟩
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']⟩
        have htu_ge : t₁ u ≤ t := by
          have hu_le_T₁ : t₁ u ≤ T₁ := by
            change (t₁ u : ℝ) ≤ (T₁ : ℝ)
            exact (hB u).trans ((le_max_right ((h.one : ℝ) + 1) B).trans hT₁_ge)
          exact hu_le_T₁.trans ht_ge_T₁
        have hbound_u := ht₁_bound u t s htu_ge hts
        have hmul := mul_le_mul_of_nonneg_left hbound_u hnorm_pos.le
        have hsmul_t : ‖η‖ * ‖transitionMatrix J A t h.one u.1‖ =
            ‖transitionMatrix J A t h.one η‖ := by
          simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        have hsmul_s : ‖η‖ * ‖transitionMatrix J A s h.one u.1‖ =
            ‖transitionMatrix J A s h.one η‖ := by
          simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        calc ‖transitionMatrix J A t h.one η‖
            = ‖η‖ * ‖transitionMatrix J A t h.one u.1‖ := hsmul_t.symm
          _ ≤ ‖η‖ * (K * (h.val s / h.val t) ^ (-α) * ‖transitionMatrix J A s h.one u.1‖) := hmul
          _ = K * (h.val s / h.val t) ^ (-α) * (‖η‖ * ‖transitionMatrix J A s h.one u.1‖) := by
                ring
          _ = K * (h.val s / h.val t) ^ (-α) * ‖transitionMatrix J A s h.one η‖ := by
                rw [hsmul_s]
  obtain ⟨T₁, hT₁, hV₂_bound⟩ := hV₂_unif
  let Φ : ℝ → (E →L[ℝ] E) := fun t ↦ transitionMatrix J A t h.one
  let Φinv : ℝ → (E →L[ℝ] E) := fun t ↦ transitionMatrix J A h.one t
  have hΦ : IsFundamentalMatrix A J Φ Φinv :=
    { hasDerivAt := fun t ht ↦ hasDerivAt_transitionMatrix_left hJ hA ht h.one.1
      mul_inv := fun t _ ↦ transitionMatrix_mul_inv hJ hA t h.one.1
      inv_mul := fun t _ ↦ transitionMatrix_mul_inv hJ hA h.one.1 t }
  have hIci_sub : Set.Ici (T₁ : ℝ) ⊆ J := fun _ hu ↦ hJ.ici_subset T₁.2 hu
  have h1_vec : ∀ (s t : J) (ξ : E), (s : ℝ) ∈ Set.Ici (T₁ : ℝ) → (t : ℝ) ∈ Set.Ici (T₁ : ℝ) →
      s ≤ t → ‖(Φ t * P₀) ξ‖ ≤ K * (h.val t / h.val s) ^ (-α) * ‖(Φ s * P₀) ξ‖ := by
    intro s t ξ hs _ hst
    have hs_ge1 : h.one ≤ s := hT₁.le.trans hs
    simpa [Φ, mul_apply_eq_comp, hα_neg] using
      norm_le_of_bounded_of_noncritical hJ h hA hT hCT hθ_pos hθ_lt1 hbg hnc
        (isLinearSolution_transitionMatrix_apply hJ hA h.one.1 (P₀ ξ))
        (hP₀_mem ξ) hs_ge1 hst
  have h2_vec : ∀ (s t : J) (ξ : E), (s : ℝ) ∈ Set.Ici (T₁ : ℝ) → (t : ℝ) ∈ Set.Ici (T₁ : ℝ) →
      t ≤ s → ‖(Φ t * (1 - P₀)) ξ‖ ≤ K * (h.val s / h.val t) ^ (-α) * ‖(Φ s * (1 - P₀)) ξ‖ := by
    intro s t ξ _ ht hts
    simpa [Φ, mul_apply_eq_comp] using hV₂_bound ((1 - P₀) ξ) (hQ₀_mem ξ) t s ht hts
  obtain ⟨K₀, β, hK₀, _, hbg_norm⟩ :=
    transitionMatrix_boundedGrowth_of_local hJ h hA hT hCT hbg
  have hIci_mul : ∀ t : J, (t : ℝ) ∈ Set.Ici (T₁ : ℝ) →
      ∀ T' : J, h.one < T' → (h.mul t T' : ℝ) ∈ Set.Ici (T₁ : ℝ) := by
    intro t ht T' hT'
    change T₁ ≤ h.mul t T'
    have ht_le : t ≤ h.mul t T' := by
      rw [← h.val_le_iff, h.val_mul]
      exact le_mul_of_one_le_right (h.pos t).le
        (by rw [← h.val_one, h.val_le_iff]; exact hT'.le)
    exact (show T₁ ≤ t from ht).trans ht_le
  obtain ⟨M, hM_pos, hP_bdd⟩ :=
    exists_bound_projector_of_vectorBounds hJ h hA hIci_mul hΦ hK₀
      (fun s t hs _ hst ↦ hbg_norm s t (hT₁.le.trans hs) hst)
      hP₀_idem hK_pos hK_pos hα_pos h1_vec h2_vec
  have hdich_T₁ : HasUniformHDichotomy J h A (Set.Ici (T₁ : ℝ)) :=
    (hasUniformHDichotomy_iff_vectorBounds hJ h hA hIci_sub hΦ).mpr
      ⟨P₀, K, K, M, α, hP₀_idem, hK_pos, hK_pos, hM_pos, hα_pos, h1_vec, h2_vec, hP_bdd⟩
  rcases hdich_T₁ with ⟨P_T₁, K_T₁, α_T₁, hK_T₁, hα_T₁, hP_T₁, h1_T₁, h2_T₁⟩
  obtain ⟨Pext, K', _, hK', hα', hPext, h1', h2'⟩ :=
    hasUniformHDichotomy_Ici_starOne_of_Ici hJ h hA hT₁ ⟨hK_T₁, hα_T₁, hP_T₁, h1_T₁, h2_T₁⟩
  exact ⟨Pext, K', α_T₁, hK', hα', hPext, h1', h2'⟩

end Theorem51

/-! ### Section 5.3: Theorem `5.2` (Three-Way Equivalence with `h`-Expansiveness) -/

section Theorem52

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Theorem `5.2` `(i) ⇒ (ii)`: uniform `h`-dichotomy on `ℐ ⊆ J` implies `h`-expansiveness on
`ℐ` with constants `L = K` and `β = α`, without assuming uniform bounded `h`-growth. -/
theorem isHExpansive_of_hasUniformHDichotomy {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {ℐ : Set ℝ}
    (hdich : HasUniformHDichotomy J h A ℐ) :
    IsHExpansive J h A ℐ := by
  rcases hdich with ⟨P, K, α, hK, hα, hP, h1, h2⟩
  refine ⟨K, α, by linarith, hα, fun x hx a t b hab hat htb ↦ ?_⟩
  have ha : (a : ℝ) ∈ ℐ := hab ⟨le_rfl, hat.trans htb⟩
  have ht : (t : ℝ) ∈ ℐ := hab ⟨hat, htb⟩
  have hb : (b : ℝ) ∈ ℐ := hab ⟨hat.trans htb, le_rfl⟩
  have hsplit : x t = transitionMatrix J A t a (P a (x a)) +
      transitionMatrix J A t a ((1 - P a) (x a)) :=
    solution_splitting hJ hA hx P a t
  have hsecond : transitionMatrix J A t a ((1 - P a) (x a)) =
      (transitionMatrix J A t b * (1 - P b)) (x b) := by
    have hxa : x a = transitionMatrix J A a b (x b) :=
      eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx b.2 a.2
    have hcomp : transitionMatrix J A t a * ((1 - P a) * transitionMatrix J A a b) =
        transitionMatrix J A t b * (1 - P b) := by
      calc transitionMatrix J A t a * ((1 - P a) * transitionMatrix J A a b)
          = (transitionMatrix J A t a * transitionMatrix J A a b) * (1 - P b) := by
              rw [hP.complement_invariant ha hb, ← mul_assoc]
        _ = transitionMatrix J A t b * (1 - P b) := by
              rw [transitionMatrix_comp hJ hA (t : ℝ) (a : ℝ) (b : ℝ)]
    rw [hxa]
    simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hcomp) (x b)
  have hterm1 : ‖transitionMatrix J A t a (P a (x a))‖ ≤
      K * h.val (h.mul t (h.inv a)) ^ (-α) * ‖x a‖ := by
    have hratio : h.val (h.mul t (h.inv a)) = h.val t / h.val a := by
      rw [h.val_mul, h.val_inv, ← div_eq_mul_inv]
    rw [hratio]
    simpa [mul_apply_eq_comp] using
      ((transitionMatrix J A t a * P a).le_opNorm (x a)).trans
        (mul_le_mul_of_nonneg_right (h1 a t ha ht hat) (norm_nonneg (x a)))
  have hterm2 : ‖(transitionMatrix J A t b * (1 - P b)) (x b)‖ ≤
      K * h.val (h.mul b (h.inv t)) ^ (-α) * ‖x b‖ := by
    have hratio : h.val (h.mul b (h.inv t)) = h.val b / h.val t := by
      rw [h.val_mul, h.val_inv, ← div_eq_mul_inv]
    rw [hratio]
    exact ((transitionMatrix J A t b * (1 - P b)).le_opNorm (x b)).trans
      (mul_le_mul_of_nonneg_right (h2 b t hb ht htb) (norm_nonneg (x b)))
  calc ‖x t‖ = ‖transitionMatrix J A t a (P a (x a)) +
          (transitionMatrix J A t b * (1 - P b)) (x b)‖ := by rw [hsplit, hsecond]
    _ ≤ ‖transitionMatrix J A t a (P a (x a))‖ +
          ‖(transitionMatrix J A t b * (1 - P b)) (x b)‖ := norm_add_le _ _
    _ ≤ K * h.val (h.mul t (h.inv a)) ^ (-α) * ‖x a‖ +
          K * h.val (h.mul b (h.inv t)) ^ (-α) * ‖x b‖ := add_le_add hterm1 hterm2
    _ = K * (h.val (h.mul t (h.inv a)) ^ (-α) * ‖x a‖ +
          h.val (h.mul b (h.inv t)) ^ (-α) * ‖x b‖) := by ring

/-- Theorem `5.2` `(ii) ⇒ (iii)`: `h`-expansiveness on `[e_*, +∞)` implies uniform
`h`-noncriticality on `[e_*, +∞)` without assuming uniform bounded `h`-growth. -/
theorem isUniformlyHNoncritical_of_isHExpansive {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J)
    (hexp : IsHExpansive J h A (Set.Ici (h.one : ℝ))) :
    IsUniformlyHNoncritical J h A := by
  rcases hexp with ⟨L, β, hL, hβ, hbound⟩
  let r : ℝ := max 2 ((4 * L) ^ (1 / β) + 1)
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  let T : J := h.invReal r hr_pos
  have hT_val : h.val T = r := h.val_invReal hr_pos
  have hT : h.one < T := by
    rw [← h.val_lt_iff, h.val_one, hT_val]
    exact hr_gt1
  let θ : ℝ := 2 * L * h.val T ^ (-β)
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (h.pos T) _)
  have hθ_lt1 : θ < 1 := by
    have hbase_lt : (4 * L) ^ (1 / β) < r := by
      have : (4 * L) ^ (1 / β) < (4 * L) ^ (1 / β) + 1 := by linarith
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hrβ_gt : 4 * L < h.val T ^ β := by
      rw [hT_val]
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hbase_lt hβ
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hTβ_pos : 0 < h.val T ^ β := Real.rpow_pos_of_pos (h.pos T) β
    have hneg_eq : h.val T ^ (-β) = (h.val T ^ β)⁻¹ := Real.rpow_neg (h.pos T).le β
    dsimp only [θ]
    rw [hneg_eq, ← div_eq_mul_inv, div_lt_one hTβ_pos]
    linarith
  refine ⟨T, θ, hT, hθ_pos, hθ_lt1, fun x hx t ht_ge_T ↦ ?_⟩
  let a : J := h.mul t (h.inv T)
  let b : J := h.mul t T
  have ha_ge1 : h.one ≤ a := by
    rw [← h.val_le_iff, h.val_one, h.val_mul, h.val_inv, ← div_eq_mul_inv]
    exact (one_le_div (h.pos T)).mpr (h.val_le_iff.mpr ht_ge_T)
  have hat : a ≤ t := by
    rw [← h.val_le_iff, h.val_mul, h.val_inv, hT_val]
    exact mul_le_of_le_one_right (h.pos t).le (inv_le_one_of_one_le₀ hr_gt1.le)
  have htb : t ≤ b := by
    rw [← h.val_le_iff, h.val_mul, hT_val]
    exact le_mul_of_one_le_right (h.pos t).le hr_gt1.le
  have hab_sub : Set.Icc (a : ℝ) (b : ℝ) ⊆ Set.Ici (h.one : ℝ) :=
    fun _ hw ↦ (show (h.one : ℝ) ≤ a from ha_ge1).trans hw.1
  have hta_eq : h.mul t (h.inv a) = T := by
    apply h.val_inj.mp
    simp only [a, h.val_mul, h.val_inv]
    field_simp [(h.pos t).ne', (h.pos T).ne']
  have hbt_eq : h.mul b (h.inv t) = T := by
    apply h.val_inj.mp
    simp only [b, h.val_mul, h.val_inv]
    field_simp [(h.pos t).ne']
  have hdist_a : h.dist a t ≤ T := by rw [h.dist_of_ge hat, hta_eq]
  have hdist_b : h.dist b t ≤ T := by rw [h.dist_of_le htb, hbt_eq]
  let S_ball : Set ℝ := { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ }
  have hS_bdd : BddAbove S_ball := by
    have hsub : Set.Icc (h.mul t (h.inv T) : ℝ) (h.mul t T : ℝ) ⊆ J :=
      Set.Icc_subset_uIcc.trans (hJ.ordConnected.uIcc_subset (h.mul t (h.inv T)).2 (h.mul t T).2)
    have hcont : ContinuousOn (fun w : ℝ ↦ ‖x w‖) J := by
      have heq : Set.EqOn (fun w : ℝ ↦ ‖x w‖)
          (fun w : ℝ ↦ ‖transitionMatrix J A w t (x t)‖) J := by
        intro w hw
        dsimp only
        rw [eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx t.2 hw]
      refine ContinuousOn.congr ?_ heq
      exact continuous_norm.comp_continuousOn fun w hw ↦
        (hasDerivAt_transitionMatrix_apply hJ hA hw t.1 (x t)).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hcont.mono hsub)).bddAbove
    refine ⟨M, ?_⟩
    rintro r ⟨u, hdist, rfl⟩
    obtain ⟨hlo, hhi⟩ := h.dist_le_iff_between.mp hdist
    exact hM ⟨u.1, ⟨hlo, hhi⟩, rfl⟩
  have hxa_le : ‖x a‖ ≤ sSup S_ball := le_csSup hS_bdd ⟨a, hdist_a, rfl⟩
  have hxb_le : ‖x b‖ ≤ sSup S_ball := le_csSup hS_bdd ⟨b, hdist_b, rfl⟩
  have hexp_t := hbound x hx a t b hab_sub hat htb
  rw [hta_eq, hbt_eq] at hexp_t
  have hrpow_nn : 0 ≤ h.val T ^ (-β) := Real.rpow_nonneg (h.pos T).le _
  calc ‖x t‖ ≤ L * (h.val T ^ (-β) * ‖x a‖ + h.val T ^ (-β) * ‖x b‖) := hexp_t
    _ ≤ L * (h.val T ^ (-β) * sSup S_ball + h.val T ^ (-β) * sSup S_ball) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hxa_le hrpow_nn)
              (mul_le_mul_of_nonneg_left hxb_le hrpow_nn)) hL.le
    _ = θ * sSup S_ball := by dsimp only [θ]; ring

omit [CompleteSpace E] in
/-- Theorem `5.2`: under uniform bounded `h`-growth on `[e_*, +∞)`, the properties of uniform
`h`-dichotomy on `[e_*, +∞)`, `h`-expansiveness on `[e_*, +∞)`, and uniform `h`-noncriticality
on `[e_*, +∞)` are mutually equivalent. -/
theorem uniform_h_dichotomy_tfae [FiniteDimensional ℝ E] {J : Set ℝ} (hJ : IsTimeDomain J)
    (h : GrowthRate J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J)
    (hbg : HasUniformBoundedHGrowth J h A (Set.Ici (h.one : ℝ))) :
    List.TFAE
      [ HasUniformHDichotomy J h A (Set.Ici (h.one : ℝ)),
        IsHExpansive J h A (Set.Ici (h.one : ℝ)),
        IsUniformlyHNoncritical J h A ] := by
  tfae_have 1 → 2 := isHExpansive_of_hasUniformHDichotomy hJ h hA
  tfae_have 2 → 3 := isUniformlyHNoncritical_of_isHExpansive hJ h hA
  tfae_have 3 → 1 := by
    intro hnc
    rcases hnc with ⟨T, θ, hT, hθ_pos, hθ_lt1, hnc_bound⟩
    obtain ⟨C_T, hCT, hbg_local⟩ :=
      localGrowthBound_of_hasUniformBoundedHGrowth hJ h hA hbg T hT
    exact hasUniformHDichotomy_of_noncritical_of_boundedGrowth hJ h hA hT hCT hθ_pos hθ_lt1
      hbg_local hnc_bound
  tfae_finish

end Theorem52

end Papers.arxiv_2411_05765
