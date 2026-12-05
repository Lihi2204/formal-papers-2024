module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.AMatrix
public import Papers.arxiv_2407_19276.Defs
public import Papers.arxiv_2407_19276.FiniteL1

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite-Dimensional `ℓ_∞` Subspace Parallelism and Invertibility Lemmas

Auxiliary results for the finite-dimensional `ℓ_∞` classification on
`PiLp ∞ (fun _ : Fin n ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **One-dimensionality of pairwise parallel subspaces**
   (`PiLp.finrank_le_one_of_pairwise_isNormParallel_top`,
   Lemma 2.2 `\label{lem:par-1dim-F}`).
2. **Invertibility of nonzero TEA / rank-`≥ 2` parallel preservers**
   (`PiLp.bijective_of_preservesTEAPairs_top`,
   `PiLp.bijective_of_preservesNormParallel_top_of_one_lt_finrank`,
   Lemma 2.3 `\label{lemma:tea-para-not-inv-F}`) and the sharp rank-`1` counterexample on `ℝ²`
   (`PiLp.exists_rankOne_preservesTEAPairs_and_normParallel_top_real_two`).

## Main declarations

- `PiLp.finrank_le_one_of_pairwise_isNormParallel_top`
- `PiLp.bijective_of_preservesTEAPairs_top`
- `PiLp.bijective_of_preservesNormParallel_top_of_one_lt_finrank`
- `PiLp.exists_rankOne_preservesTEAPairs_and_normParallel_top_real_two`

## Source correspondence

- Section 2 (`arXiv:2407.19276v1`):
  - `\label{lem:par-1dim-F}` (Lemma 2.2): `PiLp.finrank_le_one_of_pairwise_isNormParallel_top`.
  - `\label{lemma:tea-para-not-inv-F}` (Lemma 2.3): `PiLp.bijective_of_preservesTEAPairs_top`,
    `PiLp.bijective_of_preservesNormParallel_top_of_one_lt_finrank`,
    `PiLp.exists_rankOne_preservesTEAPairs_and_normParallel_top_real_two`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2407_19276

namespace PiLp

section Helpers

private lemma norm_top_apply_le' {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) (k : Fin n) : ‖x k‖ ≤ ‖x‖ := by
  rw [← PiLp.norm_ofLp]
  exact norm_le_pi_norm (WithLp.ofLp x) k

private lemma exists_norm_top_eq' {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) : ∃ k : Fin n, ‖x‖ = ‖x k‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖x i‖)
    Finset.univ_nonempty
  refine ⟨k, le_antisymm ?_ (norm_top_apply_le' x k)⟩
  rw [← PiLp.norm_ofLp]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x k))).mpr fun i ↦ hk i (Finset.mem_univ i)

private lemma norm_top_eq_of_le_of_apply_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} {r : ℝ} (hr : 0 ≤ r)
    (hall : ∀ i : Fin n, ‖x i‖ ≤ r) {k : Fin n} (hk : ‖x k‖ = r) : ‖x‖ = r := by
  refine le_antisymm ?_ (hk ▸ norm_top_apply_le' x k)
  rw [← PiLp.norm_ofLp]
  exact (pi_norm_le_iff_of_nonneg hr).mpr hall

private lemma eq_of_norm_eq_one_of_norm_add_eq_two {𝕜 : Type*} [RCLike 𝕜] {a b : 𝕜}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a + b‖ = 2) : a = b := by
  have hadd : ‖a + b‖ = ‖a‖ + ‖b‖ := by rw [hab, ha, hb]; norm_num
  obtain ⟨r, hr, hst⟩ :=
    RCLike.isNonnegReal_iff.mp (RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp hadd)
  have hr1 : r = 1 := by
    have h := congrArg norm hst
    rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg hr, ha, hb, one_mul] at h
    exact h.symm
  have h1 : star a * b = 1 := by rw [hst, hr1, RCLike.ofReal_one]
  have ha_mul : a * star a = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, ha, RCLike.ofReal_one, one_pow]
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (star a * b) := by rw [h1]
    _ = (a * star a) * b := by ring
    _ = b := by rw [ha_mul, one_mul]

private lemma linearDependent_of_pairwise_isNormParallel_top {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜))}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v)
    {u v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} (huV : u ∈ V) (hvV : v ∈ V) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : 𝕜, v = c • u := by
  cases n with
  | zero => exact False.elim (hu (Subsingleton.elim u 0))
  | succ m =>
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u' : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := (((‖u‖ : ℝ) : 𝕜)⁻¹) • u
    let v' : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
    have hu'V : u' ∈ V := V.smul_mem _ huV
    have hv'V : v' ∈ V := V.smul_mem _ hvV
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨k₀, hk₀u, hk₀v⟩ := (PiLp.isNormParallel_top_iff).mp (hpar u' hu'V v' hv'V)
    rw [hu'_norm] at hk₀u
    rw [hv'_norm] at hk₀v
    obtain ⟨α, hα_norm, hα_eq⟩ := RCLike.exists_unimodular_mul_eq_norm (u' k₀)
    obtain ⟨β, hβ_norm, hβ_eq⟩ := RCLike.exists_unimodular_mul_eq_norm (v' k₀)
    let u₁ : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := α • u'
    let v₁ : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := β • v'
    have hu₁V : u₁ ∈ V := V.smul_mem α hu'V
    have hv₁V : v₁ ∈ V := V.smul_mem β hv'V
    have hu₁_norm : ‖u₁‖ = 1 := by rw [norm_smul, hα_norm, hu'_norm, mul_one]
    have hv₁_norm : ‖v₁‖ = 1 := by rw [norm_smul, hβ_norm, hv'_norm, mul_one]
    have hu₁_k₀ : u₁ k₀ = 1 := by
      rw [PiLp.smul_apply, smul_eq_mul, hα_eq, ← hk₀u, RCLike.ofReal_one]
    have hv₁_k₀ : v₁ k₀ = 1 := by
      rw [PiLp.smul_apply, smul_eq_mul, hβ_eq, ← hk₀v, RCLike.ofReal_one]
    have hadd_norm : ‖u₁ + v₁‖ = 2 := by
      refine norm_top_eq_of_le_of_apply_eq (by norm_num) (fun i ↦ ?_) (k := k₀) ?_
      · calc
          ‖(u₁ + v₁) i‖ = ‖u₁ i + v₁ i‖ := rfl
          _ ≤ ‖u₁ i‖ + ‖v₁ i‖ := norm_add_le _ _
          _ ≤ ‖u₁‖ + ‖v₁‖ := add_le_add (norm_top_apply_le' u₁ i) (norm_top_apply_le' v₁ i)
          _ = 2 := by rw [hu₁_norm, hv₁_norm]; norm_num
      · simp only [PiLp.add_apply, hu₁_k₀, hv₁_k₀]
        rw [← RCLike.ofReal_one, ← RCLike.ofReal_add, RCLike.norm_ofReal,
          abs_of_nonneg (by norm_num)]
        norm_num
    obtain ⟨i, hadd_i, hsub_i⟩ := (PiLp.isNormParallel_top_iff).mp
      (hpar (u₁ + v₁) (V.add_mem hu₁V hv₁V) (u₁ - v₁) (V.sub_mem hu₁V hv₁V))
    have hadd_i' : ‖u₁ i + v₁ i‖ = 2 := by
      simpa only [PiLp.add_apply, hadd_norm] using hadd_i.symm
    have hui_le : ‖u₁ i‖ ≤ 1 := hu₁_norm ▸ norm_top_apply_le' u₁ i
    have hvi_le : ‖v₁ i‖ ≤ 1 := hv₁_norm ▸ norm_top_apply_le' v₁ i
    have htri_i : ‖u₁ i + v₁ i‖ ≤ ‖u₁ i‖ + ‖v₁ i‖ := norm_add_le _ _
    have hui_eq : ‖u₁ i‖ = 1 := by linarith
    have hvi_eq : ‖v₁ i‖ = 1 := by linarith
    have heq_i : u₁ i = v₁ i := eq_of_norm_eq_one_of_norm_add_eq_two hui_eq hvi_eq hadd_i'
    have hsub_zero : ‖u₁ - v₁‖ = 0 := by
      rw [hsub_i, PiLp.sub_apply, heq_i, sub_self, norm_zero]
    have hu₁_eq_v₁ : u₁ = v₁ := sub_eq_zero.mp (norm_eq_zero.mp hsub_zero)
    have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ_norm]; exact one_ne_zero)
    let c : 𝕜 := ((‖v‖ : ℝ) : 𝕜) * β⁻¹ * α * (((‖u‖ : ℝ) : 𝕜)⁻¹)
    refine ⟨c, ?_⟩
    have hv_eq : v = ((‖v‖ : ℝ) : 𝕜) • (β⁻¹ • u₁) := by
      have h1 : β⁻¹ • v₁ = v' := inv_smul_smul₀ hβ_ne v'
      rw [hu₁_eq_v₁, h1]
      dsimp [v']
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
    rw [hv_eq]
    dsimp [u₁, u', c]
    rw [smul_smul, smul_smul, smul_smul]

end Helpers

/-! ### Lemma 2.2: Subspaces of Pairwise Norm-Parallel Vectors in `ℓ_∞^n` -/

section SubspaceDim

/-- **Lemma 2.2**: if `V` is a subspace of `PiLp ∞ (fun _ : Fin n ↦ 𝕜)`
such that every two vectors in `V` are norm-parallel, then `Module.finrank 𝕜 V ≤ 1`. -/
theorem finrank_le_one_of_pairwise_isNormParallel_top {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜))}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v) :
    Module.finrank 𝕜 V ≤ 1 := by
  rw [finrank_le_one_iff]
  by_cases hbot : V = ⊥
  · refine ⟨0, fun ⟨w, hw⟩ ↦ ⟨0, ?_⟩⟩
    rw [hbot, Submodule.mem_bot] at hw
    ext
    simp [hw]
  · rw [← ne_eq, Submodule.ne_bot_iff] at hbot
    obtain ⟨u₀, hu₀V, hu₀_ne⟩ := hbot
    refine ⟨⟨u₀, hu₀V⟩, fun ⟨w, hwV⟩ ↦ ?_⟩
    by_cases hw_ne : w = 0
    · exact ⟨0, Subtype.ext (by simp [hw_ne])⟩
    · obtain ⟨c, hc⟩ := linearDependent_of_pairwise_isNormParallel_top hpar hu₀V hwV hu₀_ne hw_ne
      exact ⟨c, Subtype.ext hc.symm⟩

end SubspaceDim

/-! ### Lemma 2.3: Invertibility of Nonzero TEA and Rank-`≥ 2` Parallel Preservers -/

section Invertibility

private lemma apply_single_eq_zero_of_norm_lt_one_of_preservesTEAPairs {n : ℕ} [NeZero n]
    {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesTEAPairs T) {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hv_norm : ‖v‖ = 1) (hv_ker : T v = 0) {j : Fin n} (hj : ‖v j‖ < 1) :
    T (PiLp.single ∞ j 1) = 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_norm_top_eq' v
  rw [hv_norm] at hk₀
  have hjk₀ : j ≠ k₀ := fun h ↦ by rw [h, ← hk₀] at hj; exact lt_irrefl 1 hj
  have hden : 0 < 1 - ‖v j‖ := sub_pos.mpr hj
  let r : ℝ := 2 / (1 - ‖v j‖) + 1
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_j : r * ‖v j‖ + 1 < r := by
    have hmul : (2 / (1 - ‖v j‖)) * (1 - ‖v j‖) = 2 := div_mul_cancel₀ _ hden.ne'
    dsimp [r]
    nlinarith
  let eⱼ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := PiLp.single ∞ j 1
  let x : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := ((r : ℝ) : 𝕜) • v + eⱼ
  let y : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := ((r : ℝ) : 𝕜) • v - eⱼ
  have hx_norm : ‖x‖ = r := by
    refine norm_top_eq_of_le_of_apply_eq hr_pos.le (fun i ↦ ?_) (k := k₀) ?_
    · by_cases hij : i = j
      · subst hij
        have hxi : x i = r • v i + 1 := by simp [x, eⱼ]
        calc
          ‖x i‖ = ‖r • v i + 1‖ := by rw [hxi]
          _ ≤ ‖r • v i‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
          _ = r * ‖v i‖ + 1 := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_one]
          _ ≤ r := hr_j.le
      · have hxi : x i = r • v i := by simp [x, eⱼ, hij]
        calc
          ‖x i‖ = ‖r • v i‖ := by rw [hxi]
          _ = r * ‖v i‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hv_norm ▸ norm_top_apply_le' v i) hr_pos.le
          _ = r := mul_one r
    · have hxk₀ : x k₀ = r • v k₀ := by simp [x, eⱼ, hjk₀.symm]
      rw [hxk₀, norm_smul, Real.norm_of_nonneg hr_pos.le, ← hk₀, mul_one]
  have hy_norm : ‖y‖ = r := by
    refine norm_top_eq_of_le_of_apply_eq hr_pos.le (fun i ↦ ?_) (k := k₀) ?_
    · by_cases hij : i = j
      · subst hij
        have hyi : y i = r • v i - 1 := by simp [y, eⱼ]
        calc
          ‖y i‖ = ‖r • v i - 1‖ := by rw [hyi]
          _ ≤ ‖r • v i‖ + ‖(1 : 𝕜)‖ := norm_sub_le _ _
          _ = r * ‖v i‖ + 1 := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_one]
          _ ≤ r := hr_j.le
      · have hyi : y i = r • v i := by simp [y, eⱼ, hij]
        calc
          ‖y i‖ = ‖r • v i‖ := by rw [hyi]
          _ = r * ‖v i‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hv_norm ▸ norm_top_apply_le' v i) hr_pos.le
          _ = r := mul_one r
    · have hyk₀ : y k₀ = r • v k₀ := by simp [y, eⱼ, hjk₀.symm]
      rw [hyk₀, norm_smul, Real.norm_of_nonneg hr_pos.le, ← hk₀, mul_one]
  have hxy_tea : NormedSpace.IsTEAPair x y := by
    rw [NormedSpace.isTEAPair_iff, hx_norm, hy_norm]
    have hsum : x + y = (((2 * r : ℝ) : 𝕜)) • v := by
      dsimp [x, y]
      rw [RCLike.ofReal_mul, RCLike.ofReal_ofNat, mul_smul, two_smul]
      abel
    rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_pos (by linarith), hv_norm, mul_one, two_mul]
  have hTxy := hT x y hxy_tea
  have hTx : T x = T eⱼ := by simp [x, map_add, hv_ker]
  have hTy : T y = -T eⱼ := by simp [y, map_sub, hv_ker]
  rw [NormedSpace.isTEAPair_iff, hTx, hTy, add_neg_cancel, norm_zero, norm_neg] at hTxy
  exact norm_eq_zero.mp (by linarith [norm_nonneg (T eⱼ)])

private lemma eq_zero_of_all_single_eq_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (h : ∀ j : Fin n, T (PiLp.single ∞ j 1) = 0) : T = 0 := by
  ext x i
  have hx : x = ∑ j : Fin n, x j • PiLp.single ∞ j 1 := by
    ext k
    simp [Pi.single_apply]
  rw [hx, map_sum]
  simp [map_smul, h]

private lemma eq_zero_of_ker_eq_one_unit_complex_two {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.I ≠ (0 : 𝕜))
    {T : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    (hT : NormedSpace.PreservesTEAPairs T) {v : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    (hv_ker : T v = 0) (hv0 : ‖v 0‖ = 1) (hv1 : ‖v 1‖ = 1) : T = 0 := by
  have hI_norm : ‖(RCLike.I : 𝕜)‖ = 1 := RCLike.norm_I_of_ne_zero hI
  have hI_im_sq : RCLike.im (RCLike.I : 𝕜) ^ 2 = 1 := by
    have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [hI_norm, one_pow]
    rw [RCLike.norm_sq_eq_def, RCLike.I_re] at hsq
    nlinarith
  let ω₁ : 𝕜 := RCLike.ofReal (1 / 2) + (Real.sqrt 3 / 2 : ℝ) • RCLike.I
  let ω₂ : 𝕜 := RCLike.ofReal (1 / 2) - (Real.sqrt 3 / 2 : ℝ) • RCLike.I
  have hω₁_re : RCLike.re ω₁ = 1 / 2 := by
    dsimp [ω₁]
    rw [map_add, RCLike.ofReal_re, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.I_re, mul_zero, add_zero]
  have hω₁_im : RCLike.im ω₁ = Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜) := by
    dsimp [ω₁]
    rw [map_add, RCLike.ofReal_im, RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul, zero_add]
  have hω₁_norm : ‖ω₁‖ = 1 := by
    have hsq : ‖ω₁‖ ^ 2 = 1 := by
      rw [RCLike.norm_sq_eq_def, hω₁_re, hω₁_im]
      calc
        1 / 2 * (1 / 2) +
            Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜) *
              (Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜))
            = 1 / 4 + (Real.sqrt 3 ^ 2 / 4) * RCLike.im (RCLike.I : 𝕜) ^ 2 := by ring
        _ = 1 / 4 + (3 / 4) * 1 := by
              rw [hI_im_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        _ = 1 := by norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ω₁])
  have hω₂_re : RCLike.re ω₂ = 1 / 2 := by
    dsimp [ω₂]
    rw [map_sub, RCLike.ofReal_re, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.I_re, mul_zero, sub_zero]
  have hω₂_im : RCLike.im ω₂ = -(Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜)) := by
    dsimp [ω₂]
    rw [map_sub, RCLike.ofReal_im, RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul, zero_sub]
  have hω₂_norm : ‖ω₂‖ = 1 := by
    have hsq : ‖ω₂‖ ^ 2 = 1 := by
      rw [RCLike.norm_sq_eq_def, hω₂_re, hω₂_im]
      calc
        1 / 2 * (1 / 2) +
            -(Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜)) *
              -(Real.sqrt 3 / 2 * RCLike.im (RCLike.I : 𝕜))
            = 1 / 4 + (Real.sqrt 3 ^ 2 / 4) * RCLike.im (RCLike.I : 𝕜) ^ 2 := by ring
        _ = 1 / 4 + (3 / 4) * 1 := by
              rw [hI_im_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        _ = 1 := by norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ω₂])
  have h1ω₁_norm : ‖1 - ω₁‖ = 1 := by
    have h1 : 1 - ω₁ = ω₂ := by
      rw [RCLike.ext_iff]
      simp [hω₁_re, hω₁_im, hω₂_re, hω₂_im]; norm_num
    rw [h1, hω₂_norm]
  have h1ω₂_norm : ‖1 - ω₂‖ = 1 := by
    have h1 : 1 - ω₂ = ω₁ := by
      rw [RCLike.ext_iff]
      simp [hω₁_re, hω₁_im, hω₂_re, hω₂_im]; norm_num
    rw [h1, hω₁_norm]
  let e₀ : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1
  let e₁ : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 1 1
  let x : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := v - (ω₁ * v 0) • e₀
  let y : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := v - (ω₂ * v 0) • e₀
  have hx_norm : ‖x‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun i ↦ ?_) (k := 1) ?_
    · fin_cases i
      · change ‖x 0‖ ≤ 1
        have hx0 : x 0 = (1 - ω₁) * v 0 := by simp [x, e₀]; ring
        rw [hx0, norm_mul, h1ω₁_norm, hv0, mul_one]
      · change ‖x 1‖ ≤ 1; simp [x, e₀, hv1]
    · simp [x, e₀, hv1]
  have hy_norm : ‖y‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun i ↦ ?_) (k := 1) ?_
    · fin_cases i
      · change ‖y 0‖ ≤ 1
        have hy0 : y 0 = (1 - ω₂) * v 0 := by simp [y, e₀]; ring
        rw [hy0, norm_mul, h1ω₂_norm, hv0, mul_one]
      · change ‖y 1‖ ≤ 1; simp [y, e₀, hv1]
    · simp [y, e₀, hv1]
  have hxy_tea : NormedSpace.IsTEAPair x y := by
    rw [NormedSpace.isTEAPair_iff, hx_norm, hy_norm]
    refine norm_top_eq_of_le_of_apply_eq (by norm_num) (fun i ↦ ?_) (k := 1) ?_
    · calc
        ‖(x + y) i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖y‖ := add_le_add (norm_top_apply_le' x i) (norm_top_apply_le' y i)
        _ ≤ 1 + 1 := by linarith
    · simp [x, y, e₀, ← two_mul, norm_mul, hv1]
  have hTxy := hT x y hxy_tea
  have hTx : T x = (-ω₁ * v 0) • T e₀ := by simp [x, map_sub, map_smul, hv_ker]
  have hTy : T y = (-ω₂ * v 0) • T e₀ := by simp [y, map_sub, map_smul, hv_ker]
  have hsum_ω : -ω₁ * v 0 + -ω₂ * v 0 = -v 0 := by
    have h1 : -ω₁ + -ω₂ = -1 := by
      rw [RCLike.ext_iff]
      simp [hω₁_re, hω₁_im, hω₂_re, hω₂_im]; norm_num
    calc
      -ω₁ * v 0 + -ω₂ * v 0 = (-ω₁ + -ω₂) * v 0 := by ring
      _ = -v 0 := by rw [h1]; ring
  rw [NormedSpace.isTEAPair_iff, hTx, hTy, ← add_smul, hsum_ω, norm_smul, norm_smul, norm_smul,
    norm_neg, norm_mul, norm_neg, norm_mul, norm_neg, hω₁_norm, hω₂_norm, hv0,
    one_mul, one_mul, one_mul] at hTxy
  have hTe₀ : T e₀ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (T e₀)])
  have hv_decomp : v = v 0 • e₀ + v 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hTe₁ : T e₁ = 0 := by
    have hv1_ne : v 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; exact one_ne_zero)
    have h0 : v 1 • T e₁ = 0 := by
      have h1 := congrArg T hv_decomp
      rw [hv_ker, map_add, map_smul, map_smul, hTe₀, smul_zero, zero_add] at h1
      exact h1.symm
    exact (smul_eq_zero.mp h0).resolve_left hv1_ne
  exact eq_zero_of_all_single_eq_zero fun j ↦ by fin_cases j <;> assumption

private lemma eq_zero_of_ker_all_unit_three_le {n : ℕ} (hn : 3 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesTEAPairs T) {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hv_ker : T v = 0) (hv_all : ∀ j : Fin n, ‖v j‖ = 1) : T = 0 := by
  let w (j : Fin n) : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v j • PiLp.single ∞ j 1
  have hsum_subset (j : Fin n) (F : Finset (Fin n)) (hjF : j ∉ F) :
      ‖∑ k ∈ F, T (w k)‖ = ∑ k ∈ F, ‖T (w k)‖ := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hja : j ≠ a := fun h ↦ hjF (h ▸ Finset.mem_insert_self a s)
      have hjs : j ∉ s := fun h ↦ hjF (Finset.mem_insert_of_mem h)
      let x : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v - ∑ k ∈ s, w k
      let y : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v - w a
      have hx_norm : ‖x‖ = 1 := by
        refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun i ↦ ?_) (k := j) ?_
        · by_cases his : i ∈ s
          · have hsum_i : (∑ k ∈ s, w k) i = v i := by
              rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
              · simp [w]
              · intro k _ hki; simp [w, hki]
              · intro h; exact (h his).elim
            simp [x, hsum_i]
          · have hsum_i : (∑ k ∈ s, w k) i = 0 := by
              rw [WithLp.ofLp_sum, Finset.sum_apply]
              exact Finset.sum_eq_zero fun k hk ↦ by
                have hki : k ≠ i := fun h ↦ his (h ▸ hk)
                simp [w, hki]
            simp [x, hsum_i, hv_all i]
        · have hsum_j : (∑ k ∈ s, w k) j = 0 := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun k hk ↦ by
              have hkj : k ≠ j := fun h ↦ hjs (h ▸ hk)
              simp [w, hkj]
          simp [x, hsum_j, hv_all j]
      have hy_norm : ‖y‖ = 1 := by
        refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun i ↦ ?_) (k := j) ?_
        · by_cases hia : i = a
          · subst hia; simp [y, w]
          · simp [y, w, Ne.symm hia, hv_all i]
        · simp [y, w, Ne.symm hja, hv_all j]
      have hxy_tea : NormedSpace.IsTEAPair x y := by
        rw [NormedSpace.isTEAPair_iff, hx_norm, hy_norm]
        refine norm_top_eq_of_le_of_apply_eq (by norm_num) (fun i ↦ ?_) (k := j) ?_
        · calc
            ‖(x + y) i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
            _ ≤ ‖x‖ + ‖y‖ := add_le_add (norm_top_apply_le' x i) (norm_top_apply_le' y i)
            _ ≤ 1 + 1 := by linarith
        · have hsum_j : (∑ k ∈ s, w k) j = 0 := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun k hk ↦ by
              have hkj : k ≠ j := fun h ↦ hjs (h ▸ hk)
              simp [w, hkj]
          simp [x, y, w, hsum_j, Ne.symm hja, ← two_mul, norm_mul, hv_all j]
      have hTxy := hT x y hxy_tea
      have hTx : T x = -(∑ k ∈ s, T (w k)) := by
        simp [x, map_sub, map_sum, hv_ker]
      have hTy : T y = -T (w a) := by
        simp [y, map_sub, hv_ker]
      rw [NormedSpace.isTEAPair_iff, hTx, hTy, ← neg_add, norm_neg, norm_neg, norm_neg] at hTxy
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (T (w a)), hTxy,
        add_comm ‖T (w a)‖, ih hjs]
  have hall_w_zero : ∀ j : Fin n, T (w j) = 0 := by
    have hv_sum : ∑ k : Fin n, T (w k) = 0 := by
      have hv_eq : v = ∑ k : Fin n, w k := by
        ext i
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · simp [w]
        · intro k _ hki; simp [w, hki]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [← map_sum, ← hv_eq, hv_ker]
    have heach (j : Fin n) : ‖T (w j)‖ = ∑ k ∈ Finset.univ.erase j, ‖T (w k)‖ := by
      have hj_eq : T (w j) = -(∑ k ∈ Finset.univ.erase j, T (w k)) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ T (w k)) (Finset.mem_univ j)
        rw [hv_sum] at h1
        exact eq_neg_of_add_eq_zero_left h1
      rw [hj_eq, norm_neg, hsum_subset j _ (Finset.notMem_erase j _)]
    have htotal :
        ∑ j : Fin n, ‖T (w j)‖ = (n - 1 : ℕ) • ∑ j : Fin n, ‖T (w j)‖ := by
      calc
        ∑ j : Fin n, ‖T (w j)‖
            = ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ‖T (w k)‖ :=
              Finset.sum_congr rfl fun j _ ↦ heach j
        _ = ∑ j : Fin n, ∑ k : Fin n, if k = j then 0 else ‖T (w k)‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl,
                add_zero]
              exact Finset.sum_congr rfl fun k hk ↦ by
                rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
        _ = ∑ k : Fin n, ∑ j : Fin n, if k = j then 0 else ‖T (w k)‖ := Finset.sum_comm
        _ = ∑ k : Fin n, (n - 1 : ℕ) • ‖T (w k)‖ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hcard : (Finset.univ.erase k : Finset (Fin n)).card = n - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
              rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl,
                add_zero]
              have hconst : ∑ j ∈ Finset.univ.erase k, (if k = j then (0 : ℝ) else ‖T (w k)‖) =
                  ∑ _ ∈ Finset.univ.erase k, ‖T (w k)‖ :=
                Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
              rw [hconst, Finset.sum_const, hcard]
        _ = (n - 1 : ℕ) • ∑ k : Fin n, ‖T (w k)‖ := Finset.smul_sum.symm
    rw [nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at htotal
    have hsum_nonneg : (0 : ℝ) ≤ ∑ j : Fin n, ‖T (w j)‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg (T (w j))
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul_le : 2 * ∑ j : Fin n, ‖T (w j)‖ ≤ ((n : ℝ) - 1) * ∑ j : Fin n, ‖T (w j)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
    have hsum_zero : ∑ j : Fin n, ‖T (w j)‖ = 0 := by linarith
    intro j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ norm_nonneg (T (w i))).mp hsum_zero j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp h0
  refine eq_zero_of_all_single_eq_zero fun j ↦ ?_
  have hvj_ne : v j ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_all j]; exact one_ne_zero)
  have h0 : v j • T (PiLp.single ∞ j 1) = 0 := by
    simpa [w, map_smul] using hall_w_zero j
  exact (smul_eq_zero.mp h0).resolve_left hvj_ne

/-- **Lemma 2.3(a)**: unless `𝕜` is real (`RCLike.I = 0`) and
`n = 2`, every nonzero linear TEA-pair preserver on `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` is bijective. -/
theorem bijective_of_preservesTEAPairs_top {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT_ne : T ≠ 0) (hn_not : ¬ (RCLike.I = (0 : 𝕜) ∧ n = 2))
    (hT : NormedSpace.PreservesTEAPairs T) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    cases n with
    | zero => exact hv_ne (Subsingleton.elim v 0)
    | succ m =>
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let v₁ : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
      have hv₁_norm : ‖v₁‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
      by_cases hex : ∃ j₀ : Fin (m + 1), ‖v₁ j₀‖ < 1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hj₀_zero : T (PiLp.single ∞ j₀ 1) = 0 :=
          apply_single_eq_zero_of_norm_lt_one_of_preservesTEAPairs hT hv₁_norm hv₁_ker hj₀
        apply hT_ne
        refine eq_zero_of_all_single_eq_zero fun j ↦ ?_
        by_cases hjj₀ : j = j₀
        · exact hjj₀ ▸ hj₀_zero
        · apply apply_single_eq_zero_of_norm_lt_one_of_preservesTEAPairs hT
            (v := PiLp.single ∞ j₀ 1) (by simp) hj₀_zero
          simp [hjj₀]
      · push Not at hex
        have hall : ∀ j : Fin (m + 1), ‖v₁ j‖ = 1 := fun j ↦
          le_antisymm (hv₁_norm ▸ norm_top_apply_le' v₁ j) (hex j)
        rcases lt_trichotomy (m + 1) 2 with hlt | heq | hgt
        · have hm0 : m = 0 := by omega
          subst hm0
          apply hT_ne
          refine eq_zero_of_all_single_eq_zero fun j ↦ ?_
          have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          have hv0_ne : v₁ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hall 0]; exact one_ne_zero)
          have h0 : v₁ 0 • T (PiLp.single ∞ 0 1) = 0 := by
            have hv_eq : v₁ = v₁ 0 • PiLp.single ∞ 0 1 := by
              ext k; rw [Fin.eq_zero k]; simp
            rw [← map_smul, ← hv_eq, hv₁_ker]
          exact (smul_eq_zero.mp h0).resolve_left hv0_ne
        · have hm1 : m = 1 := by omega
          subst hm1
          have hI : RCLike.I ≠ (0 : 𝕜) := fun hI0 ↦ hn_not ⟨hI0, rfl⟩
          exact hT_ne (eq_zero_of_ker_eq_one_unit_complex_two hI hT hv₁_ker (hall 0) (hall 1))
        · exact hT_ne (eq_zero_of_ker_all_unit_three_le (by omega) hT hv₁_ker hall)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma finrank_range_le_one_of_ker_unique_max {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hv_ker : T v = 0) {j₀ : Fin n} (hj₀ : ‖v j₀‖ = 1) (hother : ∀ i : Fin n, i ≠ j₀ → ‖v i‖ < 1) :
    Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  let S : Finset (Fin n) := Finset.univ.erase j₀
  let M : ℝ := if hS : S.Nonempty then S.sup' hS (fun i ↦ ‖v i‖) else 0
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]; split_ifs with hS
    · obtain ⟨i, hi⟩ := hS
      exact le_trans (norm_nonneg (v i)) (Finset.le_sup' (fun k ↦ ‖v k‖) hi)
    · exact le_rfl
  have hM_lt : M < 1 := by
    dsimp [M]; split_ifs with hS
    · rw [Finset.sup'_lt_iff]
      intro i hi
      exact hother i (Finset.ne_of_mem_erase hi)
    · exact zero_lt_one
  have hother_le_M : ∀ i : Fin n, i ≠ j₀ → ‖v i‖ ≤ M := by
    intro i hij
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hS : S.Nonempty := ⟨i, hiS⟩
    dsimp [M]
    split_ifs
    exact Finset.le_sup' (fun k ↦ ‖v k‖) hiS
  let E : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) :=
    { carrier := {x | x j₀ = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) j₀ = 0
        rw [PiLp.add_apply, show a j₀ = 0 from ha, show b j₀ = 0 from hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        change (c • a) j₀ = 0
        rw [PiLp.smul_apply, show a j₀ = 0 from ha, smul_zero] }
  have hE_par : ∀ u ∈ Submodule.map T E, ∀ w ∈ Submodule.map T E,
      NormedSpace.IsNormParallel 𝕜 u w := by
    rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
    have h1M : 0 < 1 - M := sub_pos.mpr hM_lt
    let r : ℝ := (‖x‖ + ‖y‖ + 1) / (1 - M) + 1
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_bound : ∀ z : PiLp ∞ (fun _ : Fin n ↦ 𝕜), ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ∀ i : Fin n, i ≠ j₀ → r * ‖v i‖ + ‖z‖ ≤ r := by
      intro z hz i hij
      have hmul : ((‖x‖ + ‖y‖ + 1) / (1 - M)) * (1 - M) = ‖x‖ + ‖y‖ + 1 :=
        div_mul_cancel₀ _ h1M.ne'
      have hvi : ‖v i‖ ≤ M := hother_le_M i hij
      have h1 : r * ‖v i‖ ≤ r * M := mul_le_mul_of_nonneg_left hvi hr_pos.le
      dsimp [r] at h1 ⊢
      nlinarith
    have hnorm_rvz : ∀ z : PiLp ∞ (fun _ : Fin n ↦ 𝕜), z j₀ = 0 → ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ‖((r : ℝ) : 𝕜) • v + z‖ = r ∧ ‖(((r : ℝ) : 𝕜) • v + z) j₀‖ = r := by
      intro z hz0 hzle
      have hj₀_eq : ‖(((r : ℝ) : 𝕜) • v + z) j₀‖ = r := by
        simp only [PiLp.add_apply, PiLp.smul_apply, hz0, add_zero, norm_smul,
          RCLike.norm_ofReal, abs_of_nonneg hr_pos.le, hj₀, mul_one]
      refine ⟨norm_top_eq_of_le_of_apply_eq hr_pos.le (fun i ↦ ?_) (k := j₀) hj₀_eq, hj₀_eq⟩
      by_cases hij : i = j₀
      · subst hij; exact hj₀_eq.le
      · calc
          ‖(((r : ℝ) : 𝕜) • v + z) i‖ ≤ ‖(((r : ℝ) : 𝕜) • v) i‖ + ‖z i‖ := norm_add_le _ _
          _ ≤ r * ‖v i‖ + ‖z‖ := by
            rw [PiLp.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hr_pos.le]
            exact add_le_add le_rfl (norm_top_apply_le' z i)
          _ ≤ r := hr_bound z hzle i hij
    obtain ⟨hx_norm, hx_j₀⟩ := hnorm_rvz x hxE (le_add_of_nonneg_right (norm_nonneg y))
    obtain ⟨hy_norm, hy_j₀⟩ := hnorm_rvz y hyE (le_add_of_nonneg_left (norm_nonneg x))
    have hpar_rv : NormedSpace.IsNormParallel 𝕜
        (((r : ℝ) : 𝕜) • v + x) (((r : ℝ) : 𝕜) • v + y) :=
      (PiLp.isNormParallel_top_iff).mpr ⟨j₀, hx_norm.trans hx_j₀.symm, hy_norm.trans hy_j₀.symm⟩
    have hTx : T (((r : ℝ) : 𝕜) • v + x) = T x := by simp [map_add, hv_ker]
    have hTy : T (((r : ℝ) : 𝕜) • v + y) = T y := by simp [map_add, hv_ker]
    simpa only [hTx, hTy] using hT _ _ hpar_rv
  have hrange_le : LinearMap.range T ≤ Submodule.map T E := by
    rintro _ ⟨z, rfl⟩
    have hvj₀_ne : v j₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₀]; exact one_ne_zero)
    let c : 𝕜 := z j₀ * (v j₀)⁻¹
    refine ⟨z - c • v, ?_, ?_⟩
    · change (z - c • v) j₀ = 0
      simp [c, mul_assoc, inv_mul_cancel₀ hvj₀_ne]
    · simp [map_sub, map_smul, hv_ker]
  exact le_trans (Submodule.finrank_mono hrange_le)
    (finrank_le_one_of_pairwise_isNormParallel_top hE_par)

private lemma finrank_range_le_one_of_ker_two_unit {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hv_ker : T v = 0) {j₁ j₂ : Fin n} (hj₁₂ : j₁ ≠ j₂)
    (hj₁ : ‖v j₁‖ = 1) (hj₂ : ‖v j₂‖ = 1) (hzero : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → v i = 0) :
    Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  let w₁ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v j₁ • PiLp.single ∞ j₁ 1
  let w₂ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v j₂ • PiLp.single ∞ j₂ 1
  have hv_eq_w : v = w₁ + w₂ := by
    ext i
    by_cases hi1 : i = j₁
    · subst hi1; simp [w₁, w₂, hj₁₂]
    · by_cases hi2 : i = j₂
      · subst hi2; simp [w₁, w₂, hj₁₂.symm]
      · simp [w₁, w₂, hi1, hi2, hzero i hi1 hi2]
  have hTw₂ : T w₂ = -T w₁ := by
    have h1 : T w₁ + T w₂ = 0 := by rw [← map_add, ← hv_eq_w, hv_ker]
    exact eq_neg_of_add_eq_zero_right h1
  have hspan_dep : ∀ u : PiLp ∞ (fun _ : Fin n ↦ 𝕜), ‖u‖ = 1 → u j₁ = 0 → u j₂ = 0 →
      Module.finrank 𝕜 (Submodule.map T (Submodule.span 𝕜 ({w₁, u} : Set _))) ≤ 1 := by
    intro u hu_norm huj1 huj2
    let W : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) := Submodule.span 𝕜 ({w₁, u} : Set _)
    have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
        NormedSpace.IsNormParallel 𝕜 p q := by
      rintro _ ⟨x, hxW, rfl⟩ _ ⟨y, hyW, rfl⟩
      change x ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hxW
      change y ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hyW
      rw [Submodule.mem_span_pair] at hxW hyW
      obtain ⟨α, β, rfl⟩ := hxW
      obtain ⟨γ, δ, rfl⟩ := hyW
      obtain ⟨k₀, hk₀⟩ := exists_norm_top_eq' u
      rw [hu_norm] at hk₀
      have hk₀j1 : k₀ ≠ j₁ := fun h ↦ by rw [h, huj1, norm_zero] at hk₀; norm_num at hk₀
      have hcombo_norm : ∀ a b : 𝕜, ‖a • w₁ + b • u‖ = max ‖a‖ ‖b‖ := by
        intro a b
        by_cases hba : ‖b‖ ≤ ‖a‖
        · rw [max_eq_left hba]
          refine norm_top_eq_of_le_of_apply_eq (norm_nonneg a) (fun i ↦ ?_) (k := j₁) ?_
          · by_cases hi1 : i = j₁
            · subst hi1; simp [w₁, huj1, norm_mul, hj₁]
            · simp only [w₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hi1, ↓reduceIte,
                mul_zero, zero_add, smul_eq_mul, norm_mul]
              exact le_trans (mul_le_of_le_one_right (norm_nonneg b)
                (hu_norm ▸ norm_top_apply_le' u i)) hba
          · simp [w₁, huj1, norm_mul, hj₁]
        · push Not at hba
          rw [max_eq_right hba.le]
          refine norm_top_eq_of_le_of_apply_eq (norm_nonneg b) (fun i ↦ ?_) (k := k₀) ?_
          · by_cases hi1 : i = j₁
            · subst hi1; simp [w₁, huj1, norm_mul, hj₁, hba.le]
            · simp only [w₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hi1, ↓reduceIte,
                mul_zero, zero_add, smul_eq_mul, norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg b) (hu_norm ▸ norm_top_apply_le' u i)
          · simp [w₁, hk₀j1, norm_mul, ← hk₀]
      have hcombo_j1 : ∀ a b : 𝕜, ‖b‖ ≤ ‖a‖ → ‖(a • w₁ + b • u) j₁‖ = ‖a • w₁ + b • u‖ := by
        intro a b hba
        rw [hcombo_norm, max_eq_left hba]
        simp [w₁, huj1, norm_mul, hj₁]
      have hcombo_k₀ : ∀ a b : 𝕜, ‖a‖ ≤ ‖b‖ →
          ‖(a • w₁ + b • u) k₀‖ = ‖a • w₁ + b • u‖ := by
        intro a b hab
        rw [hcombo_norm, max_eq_right hab]
        simp [w₁, hk₀j1, norm_mul, ← hk₀]
      have par_of_lt_gt : ∀ a b c d : 𝕜, ‖b‖ < ‖a‖ → ‖c‖ < ‖d‖ →
          NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • u)) (T (c • w₁ + d • u)) := by
        intro a b c d hba hcd
        have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg b) hba))
        have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg c) hcd))
        let b' : 𝕜 := a⁻¹ * b
        let c' : 𝕜 := d⁻¹ * c
        have hb'_lt : ‖b'‖ < 1 := by
          dsimp [b']; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha_ne), mul_one]
          exact hba
        have hc'_lt : ‖c'‖ < 1 := by
          dsimp [c']; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hd_ne), mul_one]
          exact hcd
        have hx_smul : a⁻¹ • (a • w₁ + b • u) = w₁ + b' • u := by
          dsimp [b']; rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul]
        have hy_smul : d⁻¹ • (c • w₁ + d • u) = c' • w₁ + u := by
          dsimp [c']; rw [smul_add, smul_smul, inv_smul_smul₀ hd_ne]
        suffices hmain : NormedSpace.IsNormParallel 𝕜 (T (w₁ + b' • u)) (T (c' • w₁ + u)) by
          have h1 : T (w₁ + b' • u) = a⁻¹ • T (a • w₁ + b • u) := by rw [← map_smul, hx_smul]
          have h2 : T (c' • w₁ + u) = d⁻¹ • T (c • w₁ + d • u) := by rw [← map_smul, hy_smul]
          rw [h1, h2] at hmain
          have h3 := (hmain.smul_left a).smul_right d
          rwa [smul_inv_smul₀ ha_ne, smul_inv_smul₀ hd_ne] at h3
        have hnonzero_case : ∀ g : 𝕜, g ≠ 0 → ‖g‖ < 1 →
            NormedSpace.IsNormParallel 𝕜 (T (w₁ + b' • u)) (T (g • w₁ + u)) := by
          intro g hg_ne hg_lt
          have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
          let s : ℝ := 1 / ‖g‖ - 1
          have hs_pos : 0 < s := sub_pos.mpr ((one_lt_div hg_pos).mpr hg_lt)
          let z : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := (((s : ℝ) : 𝕜) * g) • v + (g • w₁ + u)
          have hz_j1 : ‖z j₁‖ = 1 := by
            have h1 : z j₁ = ((((s : ℝ) : 𝕜) + 1) * g) * v j₁ := by
              simp [z, w₁, huj1]; ring
            rw [h1, norm_mul, norm_mul, hj₁, mul_one, ← RCLike.ofReal_one, ← RCLike.ofReal_add,
              RCLike.norm_ofReal, abs_of_pos (by linarith)]
            dsimp [s]
            have hmul : (1 / ‖g‖) * ‖g‖ = 1 := one_div_mul_cancel hg_pos.ne'
            linarith
          have hz_norm : ‖z‖ = 1 := by
            refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun i ↦ ?_) (k := j₁) hz_j1
            by_cases hi1 : i = j₁
            · subst hi1; exact hz_j1.le
            · by_cases hi2 : i = j₂
              · subst hi2
                have h2 : z i = (((s : ℝ) : 𝕜) * g) * v i := by simp [z, w₁, hj₁₂.symm, huj2]
                rw [h2, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hs_pos, hj₂, mul_one]
                dsimp [s]
                have hmul : (1 / ‖g‖) * ‖g‖ = 1 := one_div_mul_cancel hg_pos.ne'
                linarith
              · have h3 : z i = u i := by simp [z, w₁, hi1, hzero i hi1 hi2]
                rw [h3]
                exact hu_norm ▸ norm_top_apply_le' u i
          have hx'_j1 : ‖(w₁ + b' • u) j₁‖ = 1 := by simp [w₁, huj1, hj₁]
          have hx'_norm : ‖w₁ + b' • u‖ = 1 := by
            simpa [max_eq_left hb'_lt.le] using hcombo_norm 1 b'
          have hpar_xz : NormedSpace.IsNormParallel 𝕜 (w₁ + b' • u) z :=
            (PiLp.isNormParallel_top_iff).mpr
              ⟨j₁, hx'_norm.trans hx'_j1.symm, hz_norm.trans hz_j1.symm⟩
          have hTz : T z = T (g • w₁ + u) := by simp [z, map_add, map_smul, hv_ker]
          simpa only [hTz] using hT _ _ hpar_xz
        by_cases hc'_ne : c' = 0
        · rw [hc'_ne, zero_smul, zero_add]
          have hseq : ∀ m : ℕ, ∃ μ : 𝕜, ‖μ‖ = 1 ∧
              ‖T (w₁ + b' • u) + μ • T ((((1 / ((m : ℝ) + 2) : ℝ) : 𝕜)) • w₁ + u)‖ =
                ‖T (w₁ + b' • u)‖ + ‖T ((((1 / ((m : ℝ) + 2) : ℝ) : 𝕜)) • w₁ + u)‖ := by
            intro m
            let ε : 𝕜 := ((1 / ((m : ℝ) + 2) : ℝ) : 𝕜)
            have hε_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            have hε_ne : ε ≠ 0 := RCLike.ofReal_ne_zero.mpr hε_pos.ne'
            have hε_lt : ‖ε‖ < 1 := by
              rw [RCLike.norm_ofReal, abs_of_pos hε_pos, div_lt_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) m]
            exact hnonzero_case ε hε_ne hε_lt
          choose μ hμ_norm hμ_eq using hseq
          have hmem : ∀ m : ℕ, μ m ∈ Metric.sphere (0 : 𝕜) 1 := fun m ↦ by
            simp [hμ_norm m]
          obtain ⟨μ₀, hμ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
            (isCompact_sphere (0 : 𝕜) 1).tendsto_subseq hmem
          have hμ₀_norm : ‖μ₀‖ = 1 := by simpa [Metric.mem_sphere] using hμ₀_mem
          refine ⟨μ₀, hμ₀_norm, ?_⟩
          have hε_lim : Filter.Tendsto
              (fun m : ℕ ↦ (((1 / (((φ m : ℝ) + 2) : ℝ) : ℝ) : 𝕜)) • w₁ + u)
              Filter.atTop (nhds u) := by
            have hreal : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 2))
                Filter.atTop (nhds 0) := by
              have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2))
                  Filter.atTop (nhds 0) := by
                have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                  (Filter.tendsto_add_atTop_nat 1)
                refine h2.congr fun k ↦ ?_
                dsimp [Function.comp_def]
                push_cast
                ring
              exact h1.comp hφ_mono.tendsto_atTop
            have hfield : Filter.Tendsto (fun m : ℕ ↦ ((1 / ((φ m : ℝ) + 2) : ℝ) : 𝕜))
                Filter.atTop (nhds (0 : 𝕜)) := by
              have h3 := (RCLike.continuous_ofReal (K := 𝕜) |>.tendsto 0).comp hreal
              simpa [Function.comp_def] using h3
            simpa using (hfield.smul_const w₁).add tendsto_const_nhds
          have hT_lim : Filter.Tendsto
              (fun m : ℕ ↦ T ((((1 / ((φ m : ℝ) + 2) : ℝ) : 𝕜)) • w₁ + u))
              Filter.atTop (nhds (T u)) :=
            (T.continuous_of_finiteDimensional.tendsto u).comp hε_lim
          have hlhs : Filter.Tendsto
              (fun m : ℕ ↦ ‖T (w₁ + b' • u) + μ (φ m) •
                T ((((1 / ((φ m : ℝ) + 2) : ℝ) : 𝕜)) • w₁ + u)‖)
              Filter.atTop (nhds ‖T (w₁ + b' • u) + μ₀ • T u‖) :=
            (tendsto_const_nhds.add (hφ_lim.smul hT_lim)).norm
          have hrhs : Filter.Tendsto
              (fun m : ℕ ↦ ‖T (w₁ + b' • u)‖ +
                ‖T ((((1 / ((φ m : ℝ) + 2) : ℝ) : 𝕜)) • w₁ + u)‖)
              Filter.atTop (nhds (‖T (w₁ + b' • u)‖ + ‖T u‖)) :=
            tendsto_const_nhds.add hT_lim.norm
          exact tendsto_nhds_unique hlhs (hrhs.congr fun m ↦ (hμ_eq (φ m)).symm)
        · exact hnonzero_case c' hc'_ne hc'_lt
      by_cases hba : ‖β‖ ≤ ‖α‖
      · by_cases hdc : ‖δ‖ ≤ ‖γ‖
        · exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
            ⟨j₁, (hcombo_j1 α β hba).symm, (hcombo_j1 γ δ hdc).symm⟩)
        · push Not at hdc
          by_cases hab_lt : ‖β‖ < ‖α‖
          · exact par_of_lt_gt α β γ δ hab_lt hdc
          · have heq : ‖β‖ = ‖α‖ := le_antisymm hba (not_lt.mp hab_lt)
            exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
              ⟨k₀, (hcombo_k₀ α β heq.symm.le).symm, (hcombo_k₀ γ δ hdc.le).symm⟩)
      · push Not at hba
        by_cases hcd : ‖γ‖ ≤ ‖δ‖
        · exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
            ⟨k₀, (hcombo_k₀ α β hba.le).symm, (hcombo_k₀ γ δ hcd).symm⟩)
        · push Not at hcd
          exact (par_of_lt_gt γ δ α β hcd hba).symm
    exact finrank_le_one_of_pairwise_isNormParallel_top hW_par
  by_cases hTw1 : T w₁ = 0
  · refine finrank_range_le_one_of_ker_unique_max hT hTw1 (j₀ := j₁)
      (by dsimp [w₁]; simp [hj₁]) (fun i hi ↦ by dsimp [w₁]; simp [hi])
  · have hrange_le : LinearMap.range T ≤ Submodule.span 𝕜 ({T w₁} : Set _) := by
      rintro _ ⟨x, rfl⟩
      have hvj1_ne : v j₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₁]; exact one_ne_zero)
      have hvj2_ne : v j₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₂]; exact one_ne_zero)
      let u' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := x - (x j₁ * (v j₁)⁻¹) • w₁ - (x j₂ * (v j₂)⁻¹) • w₂
      have hx_decomp : x = (x j₁ * (v j₁)⁻¹) • w₁ + (x j₂ * (v j₂)⁻¹) • w₂ + u' := by
        dsimp [u']; abel
      have hu'1 : u' j₁ = 0 := by simp [u', w₁, w₂, hj₁₂, mul_assoc, inv_mul_cancel₀ hvj1_ne]
      have hu'2 : u' j₂ = 0 := by simp [u', w₁, w₂, hj₁₂.symm, mul_assoc, inv_mul_cancel₀ hvj2_ne]
      have hTu'_mem : T u' ∈ Submodule.span 𝕜 ({T w₁} : Set _) := by
        by_cases hu'0 : u' = 0
        · simp [hu'0]
        · have hu'_pos : 0 < ‖u'‖ := norm_pos_iff.mpr hu'0
          let u₁ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := (((‖u'‖ : ℝ) : 𝕜)⁻¹) • u'
          have hu₁_norm : ‖u₁‖ = 1 := by
            rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu'_pos,
              inv_mul_cancel₀ hu'_pos.ne']
          have hfin := hspan_dep u₁ hu₁_norm (by simp [u₁, hu'1]) (by simp [u₁, hu'2])
          have hsub : Submodule.span 𝕜 ({T w₁} : Set _) ≤
              Submodule.map T (Submodule.span 𝕜 ({w₁, u₁} : Set _)) := by
            rw [Submodule.span_singleton_le_iff_mem]
            exact ⟨w₁, Submodule.subset_span (by simp), rfl⟩
          have hfin1 : Module.finrank 𝕜 (Submodule.span 𝕜 ({T w₁} : Set _)) = 1 :=
            finrank_span_singleton hTw1
          have heq_sub := Submodule.eq_of_le_of_finrank_eq hsub
            (le_antisymm (hfin1 ▸ Submodule.finrank_mono hsub) (hfin1 ▸ hfin))
          have hTu₁_mem : T u₁ ∈ Submodule.span 𝕜 ({T w₁} : Set _) := by
            rw [heq_sub]
            exact ⟨u₁, Submodule.subset_span (by simp), rfl⟩
          have hu'_eq : u' = ((‖u'‖ : ℝ) : 𝕜) • u₁ := by
            dsimp [u₁]
            rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hu'_pos.ne'), one_smul]
          rw [hu'_eq]
          simp only [map_smul]
          exact Submodule.smul_mem _ _ hTu₁_mem
      rw [hx_decomp]
      simp only [map_add, map_smul]
      rw [hTw₂]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))))
        hTu'_mem
    exact le_trans (Submodule.finrank_mono hrange_le) ((finrank_span_singleton hTw1).le)

private lemma finrank_range_le_one_of_ker_two_unit_and_third {n : ℕ} [NeZero n] {𝕜 : Type*}
    [RCLike 𝕜] {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hv_ker : T v = 0) {j₁ j₂ j₃ : Fin n} (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (hj₁ : ‖v j₁‖ = 1) (hj₂ : ‖v j₂‖ = 1) (hj₃_pos : 0 < ‖v j₃‖)
    (hother : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → ‖v i‖ ≤ ‖v j₃‖) :
    Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  let w₁ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v j₁ • PiLp.single ∞ j₁ 1
  let w₂ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := v j₂ • PiLp.single ∞ j₂ 1
  let a₃ : ℝ := ‖v j₃‖
  let W : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) := Submodule.span 𝕜 ({w₁, w₂} : Set _)
  have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
      NormedSpace.IsNormParallel 𝕜 p q := by
    rintro _ ⟨x, hxW, rfl⟩ _ ⟨y, hyW, rfl⟩
    change x ∈ Submodule.span 𝕜 ({w₁, w₂} : Set _) at hxW
    change y ∈ Submodule.span 𝕜 ({w₁, w₂} : Set _) at hyW
    rw [Submodule.mem_span_pair] at hxW hyW
    obtain ⟨α, β, rfl⟩ := hxW
    obtain ⟨γ, δ, rfl⟩ := hyW
    have hcombo_norm : ∀ a b : 𝕜, ‖a • w₁ + b • w₂‖ = max ‖a‖ ‖b‖ := by
      intro a b
      by_cases hba : ‖b‖ ≤ ‖a‖
      · rw [max_eq_left hba]
        refine norm_top_eq_of_le_of_apply_eq (norm_nonneg a) (fun i ↦ ?_) (k := j₁) ?_
        · by_cases hi1 : i = j₁
          · subst hi1; simp [w₁, w₂, hj₁₂, norm_mul, hj₁]
          · by_cases hi2 : i = j₂
            · subst hi2; simp [w₁, w₂, hj₁₂.symm, norm_mul, hj₂, hba]
            · simp [w₁, w₂, hi1, hi2, norm_nonneg a]
        · simp [w₁, w₂, hj₁₂, norm_mul, hj₁]
      · push Not at hba
        rw [max_eq_right hba.le]
        refine norm_top_eq_of_le_of_apply_eq (norm_nonneg b) (fun i ↦ ?_) (k := j₂) ?_
        · by_cases hi1 : i = j₁
          · subst hi1; simp [w₁, w₂, hj₁₂, norm_mul, hj₁, hba.le]
          · by_cases hi2 : i = j₂
            · subst hi2; simp [w₁, w₂, hj₁₂.symm, norm_mul, hj₂]
            · simp [w₁, w₂, hi1, hi2, norm_nonneg b]
        · simp [w₁, w₂, hj₁₂.symm, norm_mul, hj₂]
    have hcombo_j1 : ∀ a b : 𝕜, ‖b‖ ≤ ‖a‖ → ‖(a • w₁ + b • w₂) j₁‖ = ‖a • w₁ + b • w₂‖ := by
      intro a b hba; rw [hcombo_norm, max_eq_left hba]; simp [w₁, w₂, hj₁₂, norm_mul, hj₁]
    have hcombo_j2 : ∀ a b : 𝕜, ‖a‖ ≤ ‖b‖ → ‖(a • w₁ + b • w₂) j₂‖ = ‖a • w₁ + b • w₂‖ := by
      intro a b hab; rw [hcombo_norm, max_eq_right hab]; simp [w₁, w₂, hj₁₂.symm, norm_mul, hj₂]
    have par_of_lt_gt : ∀ a b c d : 𝕜, ‖b‖ < ‖a‖ → ‖c‖ < ‖d‖ →
        NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • w₂)) (T (c • w₁ + d • w₂)) := by
      intro a b c d hba hcd
      have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg b) hba))
      have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg c) hcd))
      let μ : 𝕜 := a⁻¹ * b
      let ν : 𝕜 := d⁻¹ * c
      have hμ_lt : ‖μ‖ < 1 := by
        dsimp [μ]; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha_ne), mul_one]
        exact hba
      have hν_lt : ‖ν‖ < 1 := by
        dsimp [ν]; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hd_ne), mul_one]
        exact hcd
      have hx_smul : a⁻¹ • (a • w₁ + b • w₂) = w₁ + μ • w₂ := by
        dsimp [μ]; rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul]
      have hy_smul : d⁻¹ • (c • w₁ + d • w₂) = ν • w₁ + w₂ := by
        dsimp [ν]; rw [smul_add, smul_smul, inv_smul_smul₀ hd_ne]
      suffices hmain : NormedSpace.IsNormParallel 𝕜 (T (w₁ + μ • w₂)) (T (ν • w₁ + w₂)) by
        have h1 : T (w₁ + μ • w₂) = a⁻¹ • T (a • w₁ + b • w₂) := by rw [← map_smul, hx_smul]
        have h2 : T (ν • w₁ + w₂) = d⁻¹ • T (c • w₁ + d • w₂) := by rw [← map_smul, hy_smul]
        rw [h1, h2] at hmain
        have h3 := (hmain.smul_left a).smul_right d
        rwa [smul_inv_smul₀ ha_ne, smul_inv_smul₀ hd_ne] at h3
      let x' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := w₁ + μ • w₂
      let y' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := ν • w₁ + w₂
      let cx : 𝕜 := (1 + μ) / 2
      let cy : 𝕜 := (1 + ν) / 2
      let zx : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := x' - cx • v
      let zy : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := y' - cy • v
      have h2_norm : ‖(2 : 𝕜)‖ = 2 := by
        rw [← RCLike.ofReal_ofNat, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
      have hzx_j1 : ‖zx j₁‖ = ‖1 - μ‖ / 2 := by
        have h1 : zx j₁ = ((1 - μ) / 2) * v j₁ := by
          simp [zx, x', cx, w₁, w₂, hj₁₂]; ring
        rw [h1, norm_mul, norm_div, h2_norm, hj₁, mul_one]
      have hzx_j2 : ‖zx j₂‖ = ‖1 - μ‖ / 2 := by
        have h1 : zx j₂ = ((-(1 - μ)) / 2) * v j₂ := by
          simp [zx, x', cx, w₁, w₂, hj₁₂.symm]; ring
        rw [h1, norm_mul, norm_div, norm_neg, h2_norm, hj₂, mul_one]
      have hzx_other : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → ‖zx i‖ = (‖1 + μ‖ / 2) * ‖v i‖ := by
        intro i hi1 hi2
        have h1 : zx i = (-((1 + μ) / 2)) * v i := by simp [zx, x', cx, w₁, w₂, hi1, hi2]
        rw [h1, norm_mul, norm_neg, norm_div, h2_norm]
      have hzy_j1 : ‖zy j₁‖ = ‖1 - ν‖ / 2 := by
        have h1 : zy j₁ = ((-(1 - ν)) / 2) * v j₁ := by
          simp [zy, y', cy, w₁, w₂, hj₁₂]; ring
        rw [h1, norm_mul, norm_div, norm_neg, h2_norm, hj₁, mul_one]
      have hzy_j2 : ‖zy j₂‖ = ‖1 - ν‖ / 2 := by
        have h1 : zy j₂ = ((1 - ν) / 2) * v j₂ := by
          simp [zy, y', cy, w₁, w₂, hj₁₂.symm]; ring
        rw [h1, norm_mul, norm_div, h2_norm, hj₂, mul_one]
      have hzy_other : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → ‖zy i‖ = (‖1 + ν‖ / 2) * ‖v i‖ := by
        intro i hi1 hi2
        have h1 : zy i = (-((1 + ν) / 2)) * v i := by simp [zy, y', cy, w₁, w₂, hi1, hi2]
        rw [h1, norm_mul, norm_neg, norm_div, h2_norm]
      have hy'_j2 : ‖y' j₂‖ = 1 := by simp [y', w₁, w₂, hj₁₂.symm, hj₂]
      have hy'_norm : ‖y'‖ = 1 := by simpa [max_eq_right hν_lt.le] using hcombo_norm ν 1
      have hx'_j1 : ‖x' j₁‖ = 1 := by simp [x', w₁, w₂, hj₁₂, hj₁]
      have hx'_norm : ‖x'‖ = 1 := by simpa [max_eq_left hμ_lt.le] using hcombo_norm 1 μ
      by_cases hcase1 : ‖1 + μ‖ * a₃ ≤ ‖1 - μ‖
      · have hzx_norm : ‖zx‖ = ‖1 - μ‖ / 2 := by
          refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun i ↦ ?_) (k := j₂) hzx_j2
          by_cases hi1 : i = j₁
          · subst hi1; exact hzx_j1.le
          · by_cases hi2 : i = j₂
            · subst hi2; exact hzx_j2.le
            · rw [hzx_other i hi1 hi2]
              have hle : (‖1 + μ‖ / 2) * ‖v i‖ ≤ (‖1 + μ‖ / 2) * a₃ :=
                mul_le_mul_of_nonneg_left (hother i hi1 hi2) (by positivity)
              linarith
        have hpar : NormedSpace.IsNormParallel 𝕜 zx y' :=
          (PiLp.isNormParallel_top_iff).mpr
            ⟨j₂, hzx_norm.trans hzx_j2.symm, hy'_norm.trans hy'_j2.symm⟩
        have hTzx : T zx = T x' := by simp [zx, map_sub, map_smul, hv_ker]
        simpa only [hTzx] using hT _ _ hpar
      · push Not at hcase1
        by_cases hcase2 : ‖1 + ν‖ * a₃ ≤ ‖1 - ν‖
        · have hzy_norm : ‖zy‖ = ‖1 - ν‖ / 2 := by
            refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun i ↦ ?_) (k := j₁) hzy_j1
            by_cases hi1 : i = j₁
            · subst hi1; exact hzy_j1.le
            · by_cases hi2 : i = j₂
              · subst hi2; exact hzy_j2.le
              · rw [hzy_other i hi1 hi2]
                have hle : (‖1 + ν‖ / 2) * ‖v i‖ ≤ (‖1 + ν‖ / 2) * a₃ :=
                  mul_le_mul_of_nonneg_left (hother i hi1 hi2) (by positivity)
                linarith
          have hpar : NormedSpace.IsNormParallel 𝕜 x' zy :=
            (PiLp.isNormParallel_top_iff).mpr
              ⟨j₁, hx'_norm.trans hx'_j1.symm, hzy_norm.trans hzy_j1.symm⟩
          have hTzy : T zy = T y' := by simp [zy, map_sub, map_smul, hv_ker]
          simpa only [hTzy] using hT _ _ hpar
        · push Not at hcase2
          have hzx_j3 : ‖zx j₃‖ = (‖1 + μ‖ / 2) * a₃ := hzx_other j₃ hj₁₃.symm hj₂₃.symm
          have hzy_j3 : ‖zy j₃‖ = (‖1 + ν‖ / 2) * a₃ := hzy_other j₃ hj₁₃.symm hj₂₃.symm
          have hzx_norm : ‖zx‖ = (‖1 + μ‖ / 2) * a₃ := by
            refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun i ↦ ?_) (k := j₃) hzx_j3
            by_cases hi1 : i = j₁
            · subst hi1; rw [hzx_j1]; linarith
            · by_cases hi2 : i = j₂
              · subst hi2; rw [hzx_j2]; linarith
              · rw [hzx_other i hi1 hi2]
                exact mul_le_mul_of_nonneg_left (hother i hi1 hi2) (by positivity)
          have hzy_norm : ‖zy‖ = (‖1 + ν‖ / 2) * a₃ := by
            refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun i ↦ ?_) (k := j₃) hzy_j3
            by_cases hi1 : i = j₁
            · subst hi1; rw [hzy_j1]; linarith
            · by_cases hi2 : i = j₂
              · subst hi2; rw [hzy_j2]; linarith
              · rw [hzy_other i hi1 hi2]
                exact mul_le_mul_of_nonneg_left (hother i hi1 hi2) (by positivity)
          have hpar : NormedSpace.IsNormParallel 𝕜 zx zy :=
            (PiLp.isNormParallel_top_iff).mpr
              ⟨j₃, hzx_norm.trans hzx_j3.symm, hzy_norm.trans hzy_j3.symm⟩
          have hTzx : T zx = T x' := by simp [zx, map_sub, map_smul, hv_ker]
          have hTzy : T zy = T y' := by simp [zy, map_sub, map_smul, hv_ker]
          simpa only [hTzx, hTzy] using hT _ _ hpar
    by_cases hba : ‖β‖ ≤ ‖α‖
    · by_cases hdc : ‖δ‖ ≤ ‖γ‖
      · exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
          ⟨j₁, (hcombo_j1 α β hba).symm, (hcombo_j1 γ δ hdc).symm⟩)
      · push Not at hdc
        by_cases hab_lt : ‖β‖ < ‖α‖
        · exact par_of_lt_gt α β γ δ hab_lt hdc
        · have heq : ‖β‖ = ‖α‖ := le_antisymm hba (not_lt.mp hab_lt)
          exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
            ⟨j₂, (hcombo_j2 α β heq.symm.le).symm, (hcombo_j2 γ δ hdc.le).symm⟩)
    · push Not at hba
      by_cases hcd : ‖γ‖ ≤ ‖δ‖
      · exact hT _ _ ((PiLp.isNormParallel_top_iff).mpr
          ⟨j₂, (hcombo_j2 α β hba.le).symm, (hcombo_j2 γ δ hcd).symm⟩)
      · push Not at hcd
        exact (par_of_lt_gt γ δ α β hcd hba).symm
  have hW_fin : Module.finrank 𝕜 (Submodule.map T W) ≤ 1 :=
    finrank_le_one_of_pairwise_isNormParallel_top hW_par
  have hdep : ¬ LinearIndependent 𝕜 ![T w₁, T w₂] := by
    intro hli
    have hcard : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ![T w₁, T w₂])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsub : Submodule.span 𝕜 (Set.range ![T w₁, T w₂]) ≤ Submodule.map T W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨w₁, Submodule.subset_span (by simp), rfl⟩
      · exact ⟨w₂, Submodule.subset_span (by simp), rfl⟩
    have hle := Submodule.finrank_mono hsub
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg_sum, i₀, hgi₀⟩ := hdep
  rw [Fin.sum_univ_two] at hg_sum
  let ξ : 𝕜 := g 0
  let η : 𝕜 := g 1
  have hξη_ne : ξ ≠ 0 ∨ η ≠ 0 := by
    fin_cases i₀
    · exact Or.inl hgi₀
    · exact Or.inr hgi₀
  let vtilde : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := ξ • w₁ + η • w₂
  have hTvtilde : T vtilde = 0 := by
    simpa [vtilde, ξ, η, map_add, map_smul] using hg_sum
  have hvtilde_j1 : ‖vtilde j₁‖ = ‖ξ‖ := by simp [vtilde, w₁, w₂, hj₁₂, norm_mul, hj₁]
  have hvtilde_j2 : ‖vtilde j₂‖ = ‖η‖ := by simp [vtilde, w₁, w₂, hj₁₂.symm, norm_mul, hj₂]
  have hvtilde_other : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → vtilde i = 0 := by
    intro i hi1 hi2; simp [vtilde, w₁, w₂, hi1, hi2]
  by_cases hnorm_eq : ‖ξ‖ = ‖η‖
  · have hξ_ne : ξ ≠ 0 := by
      rcases hξη_ne with h | h
      · exact h
      · exact norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr h)
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let v' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := (((‖ξ‖ : ℝ) : 𝕜)⁻¹) • vtilde
    have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
    have hv'1 : ‖v' j₁‖ = 1 := by
      rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hξ_pos,
        hvtilde_j1, inv_mul_cancel₀ hξ_pos.ne']
    have hv'2 : ‖v' j₂‖ = 1 := by
      rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hξ_pos,
        hvtilde_j2, ← hnorm_eq, inv_mul_cancel₀ hξ_pos.ne']
    exact finrank_range_le_one_of_ker_two_unit hT hTv' hj₁₂ hv'1 hv'2
      (fun i hi1 hi2 ↦ by simp [v', hvtilde_other i hi1 hi2])
  · rcases lt_or_gt_of_ne hnorm_eq with hlt | hgt
    · have hη_pos : 0 < ‖η‖ := lt_of_le_of_lt (norm_nonneg ξ) hlt
      let v' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := (((‖η‖ : ℝ) : 𝕜)⁻¹) • vtilde
      have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
      have hv'2 : ‖v' j₂‖ = 1 := by
        rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hη_pos,
          hvtilde_j2, inv_mul_cancel₀ hη_pos.ne']
      refine finrank_range_le_one_of_ker_unique_max hT hTv' hv'2 (fun i hi2 ↦ ?_)
      by_cases hi1 : i = j₁
      · subst hi1
        rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hη_pos,
          hvtilde_j1, inv_mul_lt_iff₀ hη_pos, mul_one]
        exact hlt
      · simp [v', hvtilde_other i hi1 hi2]
    · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_lt (norm_nonneg η) hgt
      let v' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := (((‖ξ‖ : ℝ) : 𝕜)⁻¹) • vtilde
      have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
      have hv'1 : ‖v' j₁‖ = 1 := by
        rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hξ_pos,
          hvtilde_j1, inv_mul_cancel₀ hξ_pos.ne']
      refine finrank_range_le_one_of_ker_unique_max hT hTv' hv'1 (fun i hi1 ↦ ?_)
      by_cases hi2 : i = j₂
      · subst hi2
        rw [PiLp.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hξ_pos,
          hvtilde_j2, inv_mul_lt_iff₀ hξ_pos, mul_one]
        exact hgt
      · simp [v', hvtilde_other i hi1 hi2]

/-- **Lemma 2.3(b)**: if `T` preserves norm-parallel pairs on
`PiLp ∞ (fun _ : Fin n ↦ 𝕜)` and `1 < Module.finrank 𝕜 (LinearMap.range T)`, then `T` is
bijective. -/
theorem bijective_of_preservesNormParallel_top_of_one_lt_finrank {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T)
    (hrank : 1 < Module.finrank 𝕜 (LinearMap.range T)) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hle_one : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
      cases n with
      | zero => exact False.elim (hv_ne (Subsingleton.elim v 0))
      | succ m =>
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let v₁ : PiLp ∞ (fun _ : Fin (m + 1) ↦ 𝕜) := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
        have hv₁_norm : ‖v₁‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos,
            inv_mul_cancel₀ hv_pos.ne']
        have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
        let K : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ ‖v₁ i‖ = 1)
        obtain ⟨k₀, hk₀⟩ := exists_norm_top_eq' v₁
        rw [hv₁_norm] at hk₀
        have hk₀K : k₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀.symm⟩
        have hK_nonempty : K.Nonempty := ⟨k₀, hk₀K⟩
        by_cases hcard1 : K.card = 1
        · obtain ⟨j₀, hK_eq⟩ := Finset.card_eq_one.mp hcard1
          have hj₀_norm : ‖v₁ j₀‖ = 1 := by
            have hmem : j₀ ∈ K := hK_eq ▸ Finset.mem_singleton_self j₀
            exact (Finset.mem_filter.mp hmem).2
          refine finrank_range_le_one_of_ker_unique_max hT hv₁_ker hj₀_norm (fun i hij ↦ ?_)
          have hiK : i ∉ K := by rw [hK_eq]; exact Finset.notMem_singleton.mpr hij
          have hne1 : ‖v₁ i‖ ≠ 1 := fun h1 ↦ hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          exact lt_of_le_of_ne (hv₁_norm ▸ norm_top_apply_le' v₁ i) hne1
        · have hcard2 : 2 ≤ K.card := by
            have hpos := Finset.card_pos.mpr hK_nonempty
            omega
          obtain ⟨j₁, hj₁K, j₂, hj₂K, hj₁₂⟩ := Finset.one_lt_card.mp hcard2
          have hj₁_norm : ‖v₁ j₁‖ = 1 := (Finset.mem_filter.mp hj₁K).2
          have hj₂_norm : ‖v₁ j₂‖ = 1 := (Finset.mem_filter.mp hj₂K).2
          let R : Finset (Fin (m + 1)) :=
            (Finset.univ.erase j₁ |>.erase j₂).filter (fun i ↦ v₁ i ≠ 0)
          by_cases hR : R.Nonempty
          · obtain ⟨j₃, hj₃R, hj₃_max⟩ := Finset.exists_max_image R (fun i ↦ ‖v₁ i‖) hR
            have hj₃_mem := Finset.mem_filter.mp hj₃R
            have hj₃_er := Finset.mem_erase.mp hj₃_mem.1
            have hj₂₃ : j₂ ≠ j₃ := hj₃_er.1.symm
            have hj₁₃ : j₁ ≠ j₃ := (Finset.mem_erase.mp hj₃_er.2).1.symm
            have hj₃_pos : 0 < ‖v₁ j₃‖ := norm_pos_iff.mpr hj₃_mem.2
            refine finrank_range_le_one_of_ker_two_unit_and_third hT hv₁_ker hj₁₂ hj₁₃ hj₂₃
              hj₁_norm hj₂_norm hj₃_pos (fun i hi1 hi2 ↦ ?_)
            by_cases hvi0 : v₁ i = 0
            · simp [hvi0, hj₃_pos.le]
            · have hiR : i ∈ R := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩⟩, hvi0⟩
              exact hj₃_max i hiR
          · rw [Finset.not_nonempty_iff_eq_empty] at hR
            refine finrank_range_le_one_of_ker_two_unit hT hv₁_ker hj₁₂ hj₁_norm hj₂_norm
              (fun i hi1 hi2 ↦ ?_)
            by_contra hvi0
            have hiR : i ∈ R := Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩⟩, hvi0⟩
            rw [hR] at hiR
            exact Finset.notMem_empty i hiR
    omega
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Sharpness example for **Lemma 2.3** (`\label{lemma:tea-para-not-inv-F}`,
`main.tex:612-615`): the rank-`1` linear operator `T : ℝ² → ℝ²`, `(x, y) ↦ (x - y, 0)` on
`(ℝ², ‖·‖_∞)` has one-dimensional range and preserves both TEA pairs and norm-parallel pairs, yet
is not invertible. -/
theorem exists_rankOne_preservesTEAPairs_and_normParallel_top_real_two :
    ∃ T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
      Module.finrank ℝ (LinearMap.range T) = 1 ∧
      NormedSpace.PreservesTEAPairs T ∧
      NormedSpace.PreservesNormParallel T ∧
      ¬ Function.Bijective T := by
  let e₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := PiLp.single ∞ 0 1
  let f : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) -
      PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
    LinearMap.smulRight f e₀
  have hf_apply : ∀ u : PiLp ∞ (fun _ : Fin 2 ↦ ℝ), f u = u 0 - u 1 := fun _ ↦ rfl
  have habs_add : ∀ a b : ℝ, 0 ≤ a * b → |a + b| = |a| + |b| := by
    intro a b hab
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hb : b ≤ 0 := by by_contra hlt; push Not at hlt; nlinarith
      rw [abs_of_nonpos (add_nonpos ha.le hb), abs_of_nonpos ha.le, abs_of_nonpos hb, neg_add]
    · simp
    · have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hab ha
      rw [abs_of_nonneg (add_nonneg ha.le hb), abs_of_nonneg ha.le, abs_of_nonneg hb]
  have hT_tea : NormedSpace.PreservesTEAPairs T := by
    intro x y hxy
    rw [NormedSpace.isTEAPair_iff] at hxy ⊢
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    by_cases hxs : x 0 - x 1 = 0
    · have hTx : T x = 0 := by dsimp [T]; rw [hf_apply, hxs, zero_smul]
      simp [hTx]
    · by_cases hys : y 0 - y 1 = 0
      · have hTy : T y = 0 := by dsimp [T]; rw [hf_apply, hys, zero_smul]
        simp [hTy]
      · have hprod : 0 ≤ (x 0 - x 1) * (y 0 - y 1) := by
          obtain ⟨k, hkx, hky, hk_nonneg⟩ := (PiLp.isTEAPair_top_iff).mp
            ((NormedSpace.isTEAPair_iff).mpr hxy)
          rw [star_trivial, RCLike.isNonnegReal_iff] at hk_nonneg
          obtain ⟨r, hr, hxyk⟩ := hk_nonneg
          simp only [RCLike.ofReal_real_eq_id, id_eq] at hxyk
          fin_cases k
          · simp only [Fin.zero_eta] at hxyk
            have h0 : ‖x‖ = |x 0| := hkx
            have h1 : ‖y‖ = |y 0| := hky
            have hx1 : |x 1| ≤ |x 0| := h0 ▸ norm_top_apply_le' x 1
            have hy1 : |y 1| ≤ |y 0| := h1 ▸ norm_top_apply_le' y 1
            obtain ⟨hx1_lo, hx1_hi⟩ := abs_le.mp hx1
            obtain ⟨hy1_lo, hy1_hi⟩ := abs_le.mp hy1
            rcases le_total 0 (x 0) with hx0_pos | hx0_neg
            · rw [abs_of_nonneg hx0_pos] at hx1_lo hx1_hi
              have hy0_nonneg : 0 ≤ y 0 := by
                by_contra hlt
                push Not at hlt
                have hx0_zero : x 0 = 0 := by nlinarith
                have hx1_zero : x 1 = 0 := abs_nonpos_iff.mp (by simpa [hx0_zero] using hx1)
                exact hxs (by simp [hx0_zero, hx1_zero])
              rw [abs_of_nonneg hy0_nonneg] at hy1_lo hy1_hi
              nlinarith
            · rw [abs_of_nonpos hx0_neg] at hx1_lo hx1_hi
              have hy0_nonpos : y 0 ≤ 0 := by
                by_contra hlt
                push Not at hlt
                have hx0_zero : x 0 = 0 := by nlinarith
                have hx1_zero : x 1 = 0 := abs_nonpos_iff.mp (by simpa [hx0_zero] using hx1)
                exact hxs (by simp [hx0_zero, hx1_zero])
              rw [abs_of_nonpos hy0_nonpos] at hy1_lo hy1_hi
              nlinarith
          · simp only [Fin.mk_one] at hxyk
            have h0 : ‖x‖ = |x 1| := hkx
            have h1 : ‖y‖ = |y 1| := hky
            have hx0 : |x 0| ≤ |x 1| := h0 ▸ norm_top_apply_le' x 0
            have hy0 : |y 0| ≤ |y 1| := h1 ▸ norm_top_apply_le' y 0
            obtain ⟨hx0_lo, hx0_hi⟩ := abs_le.mp hx0
            obtain ⟨hy0_lo, hy0_hi⟩ := abs_le.mp hy0
            rcases le_total 0 (x 1) with hx1_pos | hx1_neg
            · rw [abs_of_nonneg hx1_pos] at hx0_lo hx0_hi
              have hy1_nonneg : 0 ≤ y 1 := by
                by_contra hlt
                push Not at hlt
                have hx1_zero : x 1 = 0 := by nlinarith
                have hx0_zero : x 0 = 0 := abs_nonpos_iff.mp (by simpa [hx1_zero] using hx0)
                exact hxs (by simp [hx0_zero, hx1_zero])
              rw [abs_of_nonneg hy1_nonneg] at hy0_lo hy0_hi
              nlinarith
            · rw [abs_of_nonpos hx1_neg] at hx0_lo hx0_hi
              have hy1_nonpos : y 1 ≤ 0 := by
                by_contra hlt
                push Not at hlt
                have hx1_zero : x 1 = 0 := by nlinarith
                have hx0_zero : x 0 = 0 := abs_nonpos_iff.mp (by simpa [hx1_zero] using hx0)
                exact hxs (by simp [hx0_zero, hx1_zero])
              rw [abs_of_nonpos hy1_nonpos] at hy0_lo hy0_hi
              nlinarith
        dsimp [T]
        rw [← add_smul, norm_smul, norm_smul, norm_smul, he₀, mul_one, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hf_apply, hf_apply]
        exact habs_add _ _ hprod
  have hT_par : NormedSpace.PreservesNormParallel T := by
    intro x y _
    rw [NormedSpace.isNormParallel_iff]
    rcases le_total 0 ((x 0 - x 1) * (y 0 - y 1)) with hpos | hneg
    · refine ⟨1, by simp, ?_⟩
      dsimp [T]
      rw [one_smul, ← add_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul, hf_apply, hf_apply]
      congr 1
      exact habs_add _ _ hpos
    · refine ⟨-1, by simp, ?_⟩
      dsimp [T]
      rw [neg_one_smul, ← sub_eq_add_neg, ← sub_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul, hf_apply, hf_apply]
      congr 1
      have hpos' : 0 ≤ (x 0 - x 1) * (-(y 0 - y 1)) := by linarith
      have h2 := habs_add (x 0 - x 1) (-(y 0 - y 1)) hpos'
      rw [← sub_eq_add_neg, abs_neg] at h2
      exact h2
  have hrange_eq : LinearMap.range T = Submodule.span ℝ ({e₀} : Set _) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨PiLp.single ∞ 0 1, ?_⟩
      change ((PiLp.single ∞ 0 1 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 0 -
        (PiLp.single ∞ 0 1 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 1) • e₀ = e₀
      simp
  have hfin : Module.finrank ℝ (LinearMap.range T) = 1 := by
    rw [hrange_eq]
    exact finrank_span_singleton (by simp [e₀])
  have hnot_bij : ¬ Function.Bijective T := by
    intro hbij
    have hinj := hbij.1
    let z : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := PiLp.single ∞ 0 1 + PiLp.single ∞ 1 1
    have h0 : T z = T 0 := by
      change (z 0 - z 1) • e₀ = ((0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 0 -
        (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 1) • e₀
      simp [z]
    have h1 := hinj h0
    have h2 : z 0 = (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 0 := congrFun (congrArg WithLp.ofLp h1) 0
    simp [z] at h2
  exact ⟨T, hfin, hT_tea, hT_par, hnot_bij⟩

end Invertibility

end PiLp

end Papers.arxiv_2407_19276
