module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.LinearBlowup

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness

/-!
# Rescaled Weak-Limit Vanishing for Proposition `P.linear` (Step 3)

Proof of Step 3 of Proposition `\ref{P.linear}` (`\tilde{ψ}_n ⇀ 0` in `\dot{H}^1(ℝ³)` for the
rescaled blow-up sequence around `ξ_{t,0}`) for Fernández–Medina–Pistoia (*Blowing-up solutions
to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.step3_rescaled_tendsto_toWeakSpace_zero`:
  any weak `\dot{H}^1(ℝ³)` limit `ψ₀` of the rescaled sequence
  `\tilde{ψ}_n = √(t_n δ_{β_n}) ψ_n(ξ_{t_n,0} + t_n δ_{β_n} ·)` with `ψ_n ∈ \mathcal{K}_{k,t_n}^⊥`
  and `‖L₂* ψ_n‖ → 0` vanishes identically (`ψ₀ = 0`).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.linear}`, Step 3 (L1049–1117):
    `step3_rescaled_tendsto_toWeakSpace_zero`.

## Formalization Notes

None in this module (uses the repaired projection `\mathcal{K}_{k,t}^⊥`; see
`SymmetryAndProjections.lean` and `Errata.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Ball and Exterior Interaction Estimates for Rescaled Test Functions -/

/-- Integrability of `V⁴ * embVal u * embVal v` on `ℝ³`. -/
theorem integrable_V_pow_four_mul_mul {k : ℕ} {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (u v : DotH1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ V k t β x ^ 4 * embVal u x * embVal v x)
      volume :=
  ((integrable_mul_embVal (memLp_five_V4_embVal ht hβ u) v).const_mul (1 / 5 : ℝ)).congr
    (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Integrability of `U_{t,0}⁴ * embVal u * embVal v` on `ℝ³`. -/
theorem integrable_Utj0_pow_four_mul_mul {k : ℕ} [NeZero k] {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (u v : DotH1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Utj k t β 0 x ^ 4 * embVal u x * embVal v x) volume := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hb : MemLp (Utj k t β 0) 6 volume := by
    have heq : Utj k t β 0 = bubble (t * deltaBeta β) (xi k t β 0) :=
      funext fun x ↦ Utj_def k t β 0 x
    rw [heq]
    exact memLp_bubble htd (xi k t β 0)
  have h5 : MemLp (fun x ↦ Utj k t β 0 x ^ 4 * embVal u x) (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hb hb hb hb (memLp_embVal u)).ae_eq
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  exact integrable_mul_embVal h5 v

private lemma integral_Utj0_pow_four_mul_eq {k : ℕ} [NeZero k] {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (ψ v : DotH1) :
    let d : ℝ := t * deltaBeta β
    let hd : 0 < d := mul_pos ht (deltaBeta_pos hβ)
    let L := rescaleD1p0 d hd (xi k t β 0)
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Utj k t β 0 x ^ 4 * embVal ψ x * embVal (L.symm v) x =
      ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal (L ψ) y * embVal v y := by
  intro d hd L
  let ξ₀ : EuclideanSpace ℝ (Fin 3) := xi k t β 0
  have hψ_ae : embVal ψ =ᵐ[volume]
      fun x ↦ d ^ (-(1 / 2 : ℝ)) * embVal (L ψ) (d⁻¹ • (x - ξ₀)) := by
    have h := embVal_rescaleD1p0_symm_ae hd ξ₀ (L ψ)
    dsimp only [L] at h ⊢
    rwa [LinearIsometryEquiv.symm_apply_apply] at h
  have hv_ae : embVal (L.symm v) =ᵐ[volume]
      fun x ↦ d ^ (-(1 / 2 : ℝ)) * embVal v (d⁻¹ • (x - ξ₀)) :=
    embVal_rescaleD1p0_symm_ae hd ξ₀ v
  have hd_pow : (d ^ (-(1 / 2 : ℝ))) ^ 4 * d ^ (-(1 / 2 : ℝ)) * d ^ (-(1 / 2 : ℝ)) =
      d ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hd.le, ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1; norm_num
  have hcongr : ∫ x : EuclideanSpace ℝ (Fin 3),
        Utj k t β 0 x ^ 4 * embVal ψ x * embVal (L.symm v) x =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        d ^ (-3 : ℝ) * (U (d⁻¹ • (x - ξ₀)) ^ 4 * embVal (L ψ) (d⁻¹ • (x - ξ₀)) *
          embVal v (d⁻¹ • (x - ξ₀))) := by
    refine integral_congr_ae ?_
    filter_upwards [hψ_ae, hv_ae] with x hx1 hx2
    rw [hx1, hx2, Utj_def, bubble_def, mul_pow]
    calc (d ^ (-(1 / 2 : ℝ))) ^ 4 * U (d⁻¹ • (x - ξ₀)) ^ 4 *
          (d ^ (-(1 / 2 : ℝ)) * embVal (L ψ) (d⁻¹ • (x - ξ₀))) *
          (d ^ (-(1 / 2 : ℝ)) * embVal v (d⁻¹ • (x - ξ₀)))
        = ((d ^ (-(1 / 2 : ℝ))) ^ 4 * d ^ (-(1 / 2 : ℝ)) * d ^ (-(1 / 2 : ℝ))) *
            (U (d⁻¹ • (x - ξ₀)) ^ 4 * embVal (L ψ) (d⁻¹ • (x - ξ₀)) *
              embVal v (d⁻¹ • (x - ξ₀))) := by ring
      _ = _ := by rw [hd_pow]
  rw [hcongr, integral_const_mul, TauCeti.integral_comp_inv_smul_sub hd ξ₀
    (fun y ↦ U y ^ 4 * embVal (L ψ) y * embVal v y), ← mul_assoc, ← Real.rpow_add hd]
  norm_num

private lemma rpow_three_halves_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (3 / 2 : ℝ) ≤ 3 * (x ^ (3 / 2 : ℝ) + y ^ (3 / 2 : ℝ)) := by
  have h2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rcases le_total x y with hxy | hyx
  · calc (x + y) ^ (3 / 2 : ℝ)
        ≤ (2 * y) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hy
      _ ≤ 3 * y ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ 3 * (x ^ (3 / 2 : ℝ) + y ^ (3 / 2 : ℝ)) := by
          gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · calc (x + y) ^ (3 / 2 : ℝ)
        ≤ (2 * x) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx
      _ ≤ 3 * x ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ 3 * (x ^ (3 / 2 : ℝ) + y ^ (3 / 2 : ℝ)) := by
          gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private lemma sum_rpow_three_halves_le {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (k : ℕ) (hs : s.card ≤ k) :
    (∑ i ∈ s, u i) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) * ∑ i ∈ s, u i ^ (3 / 2 : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_mem_eq_sup' hne u
    have hsum_le : ∑ i ∈ s, u i ≤ (k : ℝ) * u i₀ := by
      calc ∑ i ∈ s, u i ≤ ∑ _i ∈ s, u i₀ :=
            Finset.sum_le_sum fun i hi ↦ (Finset.le_sup' u hi).trans_eq hi₀_max
        _ = (s.card : ℝ) * u i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * u i₀ := by
            gcongr; exact (hu i₀ hi₀_mem).trans_eq' rfl
    have hi₀_nn : 0 ≤ u i₀ := hu i₀ hi₀_mem
    have hterm : u i₀ ^ (3 / 2 : ℝ) ≤ ∑ i ∈ s, u i ^ (3 / 2 : ℝ) :=
      Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (hu i hi) _) hi₀_mem
    calc (∑ i ∈ s, u i) ^ (3 / 2 : ℝ)
        ≤ ((k : ℝ) * u i₀) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg hu) hsum_le (by norm_num)
      _ = (k : ℝ) ^ (3 / 2 : ℝ) * u i₀ ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (Nat.cast_nonneg k) hi₀_nn
      _ ≤ (k : ℝ) ^ (3 / 2 : ℝ) * ∑ i ∈ s, u i ^ (3 / 2 : ℝ) := by gcongr

private lemma integrable_Utj_pair_nine_halves {k : ℕ} {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (i j : Fin k) :
    Integrable (fun x ↦ Utj k t β i x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)) volume := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hr6 (l : Fin k) : Integrable (fun x ↦ Utj k t β l x ^ (6 : ℝ)) volume := by
    have heq : (fun x ↦ Utj k t β l x ^ (6 : ℝ)) =
        fun x ↦ ‖bubble (t * deltaBeta β) (xi k t β l) x‖ ^ ENNReal.toReal 6 := by
      funext x
      rw [ENNReal.toReal_ofNat, Utj_def, Real.norm_of_nonneg (bubble_nonneg htd.le _ x)]
    rw [heq]
    exact (memLp_bubble htd (xi k t β l)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      Utj k t β i x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ) ≤
        Utj k t β i x ^ (6 : ℝ) + Utj k t β j x ^ (6 : ℝ) := by
    have hi0 := Utj_nonneg ht.le hβ i x
    have hj0 := Utj_nonneg ht.le hβ j x
    rcases le_total (Utj k t β i x) (Utj k t β j x) with hle | hle
    · have hp : Utj k t β i x ^ (9 / 2 : ℝ) ≤ Utj k t β j x ^ (9 / 2 : ℝ) :=
        Real.rpow_le_rpow hi0 hle (by norm_num)
      have hj_pos : 0 < Utj k t β j x := by rw [Utj_def]; exact bubble_pos htd _ _
      calc Utj k t β i x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)
          ≤ Utj k t β j x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ) := by gcongr
        _ = Utj k t β j x ^ (6 : ℝ) := by rw [← Real.rpow_add hj_pos]; norm_num
        _ ≤ Utj k t β i x ^ (6 : ℝ) + Utj k t β j x ^ (6 : ℝ) :=
            le_add_of_nonneg_left (Real.rpow_nonneg hi0 _)
    · have hq : Utj k t β j x ^ (3 / 2 : ℝ) ≤ Utj k t β i x ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hj0 hle (by norm_num)
      have hi_pos : 0 < Utj k t β i x := by rw [Utj_def]; exact bubble_pos htd _ _
      calc Utj k t β i x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)
          ≤ Utj k t β i x ^ (9 / 2 : ℝ) * Utj k t β i x ^ (3 / 2 : ℝ) := by gcongr
        _ = Utj k t β i x ^ (6 : ℝ) := by rw [← Real.rpow_add hi_pos]; norm_num
        _ ≤ Utj k t β i x ^ (6 : ℝ) + Utj k t β j x ^ (6 : ℝ) :=
            le_add_of_nonneg_right (Real.rpow_nonneg hj0 _)
  refine ((hr6 i).add (hr6 j)).mono'
    ((((measurable_Utj k t β i).pow_const _).mul
      ((measurable_Utj k t β j).pow_const _)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht.le hβ i x) _)
    (Real.rpow_nonneg (Utj_nonneg ht.le hβ j x) _))]
  exact hpt x

private lemma lintegral_finset_sum_enn {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫⁻ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma step3_ball_l32_bound (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ C_B > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      t * deltaBeta β ≤ 1 / 2 →
      (∫⁻ x in ball (xi k t β 0) (Real.sqrt 3 / k),
          ENNReal.ofReal ((V k t β x ^ 4 - Utj k t β 0 x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) ≤
        ENNReal.ofReal (C_B * Real.sqrt (deltaBeta β)) := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let r₀ : ℝ := Real.sqrt 3 / (k : ℝ)
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  obtain ⟨Cp, hCp, hp_le⟩ := integral_Utj_pair_le k hk (p := 9 / 2)
    (by norm_num) (by norm_num) ha hab
  let M_S : ℝ := (k : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀)
  let C_raw : ℝ :=
    192 * ((k : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) * Cp) +
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * M_S ^ 6) + 1
  refine ⟨C_raw ^ (2 / 3 : ℝ), by positivity, fun {β} hβ {t} ht htδ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hδ1 : deltaBeta β ≤ 1 := (deltaBeta_lt_exp_neg_two hβ).le.trans
    (Real.exp_le_one_iff.mpr (by norm_num))
  let S : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ ∑ j ∈ Finset.univ.erase 0, Utj k t β j x
  have hS_nn (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ S x :=
    Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ measurable_Utj k t β j
  have hpt_rpow (x : EuclideanSpace ℝ (Fin 3)) :
      (V k t β x ^ 4 - Utj k t β 0 x ^ 4) ^ (3 / 2 : ℝ) ≤
        192 * (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ) + S x ^ (6 : ℝ)) := by
    let u := Utj k t β 0 x
    let s := S x
    have hu0 : 0 ≤ u := Utj_nonneg ht0.le hβ 0 x
    have hs0 : 0 ≤ s := hS_nn x
    have hV_eq : V k t β x = u + s := V_eq_Utj_zero_add_sum t β x
    have hpoly : (u + s) ^ 4 - u ^ 4 ≤ 16 * (u ^ 3 * s + s ^ 4) := by
      rcases le_total u s with hus | hsu
      · have h1 : (u + s) ^ 4 - u ^ 4 ≤ (s + s) ^ 4 := by
          have : u + s ≤ s + s := by linarith
          linarith [pow_le_pow_left₀ (by positivity) this 4, pow_nonneg hu0 4]
        nlinarith [mul_nonneg (pow_nonneg hu0 3) hs0]
      · have hfact :
            (u + s) ^ 4 - u ^ 4 = s * (4 * u ^ 3 + 6 * u ^ 2 * s + 4 * u * s ^ 2 + s ^ 3) := by
          ring
        have h1 : u ^ 2 * s ≤ u ^ 3 := by calc u ^ 2 * s ≤ u ^ 2 * u := by gcongr
          _ = u ^ 3 := by ring
        have h2 : u * s ^ 2 ≤ u ^ 3 := by calc u * s ^ 2 ≤ u * u ^ 2 := by gcongr
          _ = u ^ 3 := by ring
        have h3 : s ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hs0 hsu 3
        have hsum : 4 * u ^ 3 + 6 * u ^ 2 * s + 4 * u * s ^ 2 + s ^ 3 ≤ 15 * u ^ 3 := by linarith
        calc (u + s) ^ 4 - u ^ 4
            = s * (4 * u ^ 3 + 6 * u ^ 2 * s + 4 * u * s ^ 2 + s ^ 3) := hfact
          _ ≤ s * (15 * u ^ 3) := mul_le_mul_of_nonneg_left hsum hs0
          _ ≤ 16 * (u ^ 3 * s + s ^ 4) := by
              nlinarith [pow_nonneg hs0 4, mul_nonneg (pow_nonneg hu0 3) hs0]
    have h16 : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 4 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hu_pow : (u ^ 3 * s) ^ (3 / 2 : ℝ) = u ^ (9 / 2 : ℝ) * s ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (pow_nonneg hu0 3) hs0, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu0]
      norm_num
    have hs_pow : (s ^ 4) ^ (3 / 2 : ℝ) = s ^ (6 : ℝ) := by
      rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hs0]
      norm_num
    have hV_ge : 0 ≤ (u + s) ^ 4 - u ^ 4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hu0 (by linarith) 4)
    calc (V k t β x ^ 4 - Utj k t β 0 x ^ 4) ^ (3 / 2 : ℝ)
        = ((u + s) ^ 4 - u ^ 4) ^ (3 / 2 : ℝ) := by rw [hV_eq]
      _ ≤ (16 * (u ^ 3 * s + s ^ 4)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hV_ge hpoly (by norm_num)
      _ = 64 * (u ^ 3 * s + s ^ 4) ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), h16]
      _ ≤ 64 * (3 * ((u ^ 3 * s) ^ (3 / 2 : ℝ) + (s ^ 4) ^ (3 / 2 : ℝ))) := by
          gcongr; exact rpow_three_halves_add_le (by positivity) (by positivity)
      _ = 192 * (u ^ (9 / 2 : ℝ) * s ^ (3 / 2 : ℝ) + s ^ (6 : ℝ)) := by
          rw [hu_pow, hs_pow]; ring
  have hterm1 : ∫⁻ x in ball (xi k t β 0) r₀,
        ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) * Cp) * deltaBeta β ^ (3 / 4 : ℝ)) := by
    have hS32 (x : EuclideanSpace ℝ (Fin 3)) :
        S x ^ (3 / 2 : ℝ) ≤
          (k : ℝ) ^ (3 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ (3 / 2 : ℝ) :=
      sum_rpow_three_halves_le _ _ (fun j _ ↦ Utj_nonneg ht0.le hβ j x) k
        ((Finset.card_erase_le).trans (by simp))
    have hf2_eq : f2 (deltaBeta β) k (9 / 2 : ℝ) 0 = deltaBeta β ^ (3 / 4 : ℝ) := by
      rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
      congr 1; norm_num
    have h_j (j : Fin k) (hj : j ≠ 0) :
        ∫⁻ x, ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (Cp * deltaBeta β ^ (3 / 4 : ℝ)) := by
      have hint := integrable_Utj_pair_nine_halves ht0 hβ 0 j
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
        mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp1 := hp_le hβ ht 0 j hj.symm
      rw [show (6 : ℝ) - 9 / 2 = 3 / 2 by norm_num, hf2_eq] at hp1
      exact hp1
    have hmeas_j (j : Fin k) : Measurable fun x ↦
        ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)) :=
      (((measurable_Utj k t β 0).pow_const _).mul
        ((measurable_Utj k t β j).pow_const _)).ennreal_ofReal
    calc ∫⁻ x in ball (xi k t β 0) r₀,
          ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ))
        ≤ ∫⁻ x, ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ)) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x, ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ j ∈ Finset.univ.erase 0,
              ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg
            (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)
            (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ)
              ≤ Utj k t β 0 x ^ (9 / 2 : ℝ) *
                  ((k : ℝ) ^ (3 / 2 : ℝ) *
                    ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hS32 x)
                  (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)
            _ = (k : ℝ) ^ (3 / 2 : ℝ) *
                  (Utj k t β 0 x ^ (9 / 2 : ℝ) *
                    ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ (3 / 2 : ℝ)) := by ring
            _ = (k : ℝ) ^ (3 / 2 : ℝ) *
                  ∑ j ∈ Finset.univ.erase 0,
                    Utj k t β 0 x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ) := by
                rw [Finset.mul_sum]
      _ = ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ j ∈ Finset.univ.erase 0,
              ∫⁻ x, ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * Utj k t β j x ^ (3 / 2 : ℝ)) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hmeas_j j),
            lintegral_finset_sum_enn _ _ fun j _ ↦ hmeas_j j]
      _ ≤ ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ _j ∈ (Finset.univ : Finset (Fin k)).erase 0,
              ENNReal.ofReal (Cp * deltaBeta β ^ (3 / 4 : ℝ)) := by
          gcongr with j hj
          exact h_j j (Finset.ne_of_mem_erase hj)
      _ ≤ ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal ((k : ℝ) * (Cp * deltaBeta β ^ (3 / 4 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hcard : ((Finset.univ.erase (0 : Fin k)).card : ℝ) ≤ (k : ℝ) := by
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := 0)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) * Cp) * deltaBeta β ^ (3 / 4 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hterm2 : ∫⁻ x in ball (xi k t β 0) r₀, ENNReal.ofReal (S x ^ (6 : ℝ)) ≤
      ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * M_S ^ 6 *
        deltaBeta β ^ (3 / 4 : ℝ)) := by
    have hpt_S : ∀ x ∈ ball (xi k t β 0) r₀,
        S x ^ (6 : ℝ) ≤ M_S ^ 6 * deltaBeta β ^ (3 : ℝ) := fun x hx ↦ by
      have hx0 : ‖x - xi k t β 0‖ < r₀ := Metric.mem_ball.mp hx
      have htd_pos : 0 < t * deltaBeta β := mul_pos ht0 hδ
      have hUtj_le : ∀ j ∈ Finset.univ.erase (0 : Fin k),
          Utj k t β j x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀ * Real.sqrt (deltaBeta β) := by
        intro j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hsep := xi_dist_ge_two_sqrt_three_div (k := k) (t := t) (β := β)
          (by rw [abs_of_pos htd_pos]; exact htδ) hj0
        have hsep' : 2 * r₀ ≤ ‖xi k t β j - xi k t β 0‖ := by
          calc 2 * r₀ = 2 * Real.sqrt 3 / (k : ℝ) := by dsimp only [r₀]; ring
            _ ≤ ‖xi k t β j - xi k t β 0‖ := hsep
        have hdist : r₀ ≤ ‖x - xi k t β j‖ := by
          have htr : ‖xi k t β j - xi k t β 0‖ ≤ ‖x - xi k t β 0‖ + ‖x - xi k t β j‖ := by
            simpa only [sub_sub_sub_cancel_left] using norm_sub_le (x - xi k t β 0) (x - xi k t β j)
          linarith
        have hrpow : r₀ ≤ ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hr₀.le]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t * deltaBeta β)])
        have hinv : ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ r₀⁻¹ := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_anti₀ hr₀ hrpow
        have hsq_t : Real.sqrt (t * deltaBeta β) ≤ Real.sqrt b * Real.sqrt (deltaBeta β) := by
          rw [Real.sqrt_mul ht0.le]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)
        rw [Utj_def, bubble_eq_sqrt_div htd_pos]
        calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (t * deltaBeta β) *
              ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt b * Real.sqrt (deltaBeta β)) * r₀⁻¹ := by
              gcongr
          _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀ * Real.sqrt (deltaBeta β) := by ring
      have hS_le : S x ≤ M_S * Real.sqrt (deltaBeta β) := by
        calc S x ≤ ∑ _j ∈ Finset.univ.erase 0,
              ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀ * Real.sqrt (deltaBeta β)) :=
            Finset.sum_le_sum hUtj_le
          _ = ((Finset.univ.erase (0 : Fin k)).card : ℝ) *
              ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀ * Real.sqrt (deltaBeta β)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b / r₀ * Real.sqrt (deltaBeta β)) := by
            gcongr
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := 0)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          _ = M_S * Real.sqrt (deltaBeta β) := by dsimp only [M_S]; ring
      have hpow6 := Real.rpow_le_rpow (hS_nn x) hS_le (by norm_num : (0 : ℝ) ≤ 6)
      refine hpow6.trans_eq ?_
      rw [Real.mul_rpow (by dsimp only [M_S]; positivity) (Real.sqrt_nonneg _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le,
        show (1 / 2 : ℝ) * (6 : ℕ) = 3 by norm_num,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hvol : volume (ball (xi k t β 0) r₀) =
        ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀)) := by
      have hpre : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - xi k t β 0) ⁻¹'
          ball (0 : EuclideanSpace ℝ (Fin 3)) r₀ = ball (xi k t β 0) r₀ := by
        ext x; simp [Metric.mem_ball, dist_eq_norm]
      have hvol_eq : volume (ball (xi k t β 0) r₀) =
          volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) := by
        rw [← hpre, (measurePreserving_sub_right volume (xi k t β 0)).measure_preimage
          measurableSet_ball.nullMeasurableSet]
      rw [hvol_eq]
      exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hδ_pow : deltaBeta β ^ (3 : ℝ) ≤ deltaBeta β ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
    calc ∫⁻ x in ball (xi k t β 0) r₀, ENNReal.ofReal (S x ^ (6 : ℝ))
        ≤ ∫⁻ _x in ball (xi k t β 0) r₀, ENNReal.ofReal (M_S ^ 6 * deltaBeta β ^ (3 : ℝ)) :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt_S x hx)
      _ = ENNReal.ofReal (M_S ^ 6 * deltaBeta β ^ (3 : ℝ)) * volume (ball (xi k t β 0) r₀) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * M_S ^ 6 *
            deltaBeta β ^ (3 : ℝ)) := by
          rw [hvol, ← ENNReal.ofReal_mul (by dsimp only [M_S]; positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * M_S ^ 6 *
            deltaBeta β ^ (3 / 4 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_; gcongr
  have hcomb : ∫⁻ x in ball (xi k t β 0) r₀,
        ENNReal.ofReal ((V k t β x ^ 4 - Utj k t β 0 x ^ 4) ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (C_raw * deltaBeta β ^ (3 / 4 : ℝ)) := by
    have hm1 : Measurable fun x ↦
        ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ)) :=
      (((measurable_Utj k t β 0).pow_const _).mul (hS_meas.pow_const _)).ennreal_ofReal
    calc ∫⁻ x in ball (xi k t β 0) r₀,
          ENNReal.ofReal ((V k t β x ^ 4 - Utj k t β 0 x ^ 4) ^ (3 / 2 : ℝ))
        ≤ ∫⁻ x in ball (xi k t β 0) r₀, ENNReal.ofReal 192 *
            (ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ)) +
              ENNReal.ofReal (S x ^ (6 : ℝ))) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_add
              (mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)
                (Real.rpow_nonneg (hS_nn x) _))
              (Real.rpow_nonneg (hS_nn x) _),
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hpt_rpow x)
      _ = ENNReal.ofReal 192 *
            ((∫⁻ x in ball (xi k t β 0) r₀,
                ENNReal.ofReal (Utj k t β 0 x ^ (9 / 2 : ℝ) * S x ^ (3 / 2 : ℝ))) +
              (∫⁻ x in ball (xi k t β 0) r₀, ENNReal.ofReal (S x ^ (6 : ℝ)))) := by
          rw [lintegral_const_mul' (ENNReal.ofReal 192) _ ENNReal.ofReal_ne_top,
            lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal 192 *
            (ENNReal.ofReal ((k : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) * Cp) * deltaBeta β ^ (3 / 4 : ℝ)) +
              ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * M_S ^ 6 *
                deltaBeta β ^ (3 / 4 : ℝ))) := by
          gcongr
      _ ≤ ENNReal.ofReal (C_raw * deltaBeta β ^ (3 / 4 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [M_S]; positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : 0 ≤ deltaBeta β ^ (3 / 4 : ℝ) := Real.rpow_nonneg hδ.le _
          dsimp only [C_raw]
          nlinarith
  have hfin := ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 2 / 3)
  refine hfin.trans_eq ?_
  have hC_nn : 0 ≤ C_raw := by dsimp only [C_raw, M_S]; positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg hδ.le _)) (by norm_num),
    Real.mul_rpow hC_nn (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
    show (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma step3_compl_ball_tendsto_zero {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β t : ℕ → ℝ} (hβ_lim : Tendsto β atTop atBot)
    (ht_mem : ∀ n, t n ∈ Icc a b) (hβ_lt : ∀ n, β n < -Real.sqrt 2)
    {ψ : ℕ → DotH1} (hψ_bd : ∀ n, ‖ψ n‖ ≤ 1) (v : DotH1) :
    let d (n : ℕ) : ℝ := t n * deltaBeta (β n)
    let hd (n : ℕ) : 0 < d n := mul_pos (ha.trans_le (ht_mem n).1) (deltaBeta_pos (hβ_lt n))
    let v_n (n : ℕ) : DotH1 :=
      (rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) ⟨0, by omega⟩)).symm v
    Tendsto (fun n ↦ ∫ x in (ball (xi k (t n) (β n) ⟨0, by omega⟩) (Real.sqrt 3 / k))ᶜ,
        |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) ⟨0, by omega⟩ x ^ 4) * embVal (ψ n) x *
          embVal (v_n n) x|)
      atTop (𝓝 0) := by
  intro d hd v_n
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  dsimp only [v_n]
  simp only [h0_fin]
  have hb : 0 < b := ha.trans hab
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let r₀ : ℝ := Real.sqrt 3 / (k : ℝ)
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hS : 0 ≤ TauCeti.sharpSobolevConst 3 2 :=
    (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)).le
  let M_V : ℝ := (TauCeti.sharpSobolevConst 3 2 * ((k : ℝ) * ‖U_D1p0‖)) ^ 4 + 1
  let M_ψ : ℝ := TauCeti.sharpSobolevConst 3 2 + 1
  have hM_V : 0 < M_V := by positivity
  have hM_ψ : 0 < M_ψ := by positivity
  let tail : ℕ → ℝ := fun n ↦
    ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ, |embVal v y| ^ (6 : ℝ)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hv6_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ |embVal v y| ^ (6 : ℝ))
        volume := integrable_embVal_rpow_six v
    have hv6_tail := tendsto_setIntegral_compl_closedBall_zero hv6_int
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      have hδ_lim : Tendsto (fun n ↦ deltaBeta (β n)) atTop (𝓝 0) :=
        tendsto_deltaBeta_atBot.comp hβ_lim
      refine squeeze_zero (fun n ↦ (hd n).le) (fun n ↦ mul_le_mul_of_nonneg_right
        (ht_mem n).2 (deltaBeta_pos (hβ_lt n)).le) ?_
      simpa only [mul_zero] using hδ_lim.const_mul b
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hv6_tail.eventually (Iio_mem_nhds hε))
    have hN_int :
        ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ, |embVal v y| ^ (6 : ℝ) < ε :=
      hN N le_rfl
    have hev_d : ∀ᶠ n in atTop, d n < r₀ / ((N : ℝ) + 1) :=
      (Metric.tendsto_nhds.mp hd_lim) (r₀ / ((N : ℝ) + 1)) (by positivity) |>.mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hd n)] at hn
    filter_upwards [hev_d] with n hdn
    have hsub : (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ ⊆
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hy
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      have hN_lt : (N : ℝ) < r₀ / d n := by
        have h1 : ((N : ℝ) + 1) * d n < r₀ := (lt_div_iff₀' (by positivity)).mp hdn
        have h2 : (N : ℝ) * d n < r₀ := by nlinarith [hd n]
        exact (lt_div_iff₀ (hd n)).mpr h2
      exact hN_lt.trans_le hy
    have hnn : 0 ≤ tail n := setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _
    have hmono : tail n ≤ ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ,
        |embVal v y| ^ (6 : ℝ) :=
      setIntegral_mono_set hv6_int.integrableOn
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hmono.trans_lt hN_int
  have htail_rpow : Tendsto (fun n ↦ M_V * M_ψ * tail n ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ tail n ^ (1 / 6 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (1 / 6 : ℝ))) :=
      Filter.Tendsto.rpow htail_lim tendsto_const_nhds (Or.inr (by norm_num : (0 : ℝ) < 1 / 6))
    rw [Real.zero_rpow (by norm_num)] at h1
    simpa only [mul_zero] using h1.const_mul (M_V * M_ψ)
  refine squeeze_zero (fun n ↦ setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ abs_nonneg _)
    (fun n ↦ ?_) htail_rpow
  have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
  let B : Set (EuclideanSpace ℝ (Fin 3)) := ball (xi k (t n) (β n) 0) r₀
  have hB : MeasurableSet B := measurableSet_ball
  let vn : DotH1 := (rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) 0)).symm v
  change ∫ x in Bᶜ,
      |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
        embVal vn x| ≤ _
  have hint_full : Integrable (fun x ↦
      |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
        embVal vn x|) volume :=
    ((integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) vn).sub
      (integrable_Utj0_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) vn)).norm.congr
      (ae_of_all _ fun x ↦ by
        simp only [Pi.sub_apply, Real.norm_eq_abs]; congr 1; ring)
  have hpt_le (x : EuclideanSpace ℝ (Fin 3)) :
      |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
          embVal vn x| ≤
        V k (t n) (β n) x ^ 4 * |embVal (ψ n) x| * |embVal vn x| := by
    have hU_nn := Utj_nonneg (k := k) ht0.le (hβ_lt n) 0 x
    have hS_nn : 0 ≤ ∑ j ∈ Finset.univ.erase 0, Utj k (t n) (β n) j x :=
      Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le (hβ_lt n) j x
    have hV_ge : Utj k (t n) (β n) 0 x ≤ V k (t n) (β n) x := by
      rw [V_eq_Utj_zero_add_sum]; linarith
    have hdiff_nn : 0 ≤ V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hU_nn hV_ge 4)
    have hdiff_le : V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4 ≤ V k (t n) (β n) x ^ 4 :=
      sub_le_self _ (pow_nonneg hU_nn 4)
    rw [abs_mul, abs_mul, abs_of_nonneg hdiff_nn]
    gcongr
  have hf_meas : AEMeasurable (fun x ↦ V k (t n) (β n) x ^ 4) (volume.restrict Bᶜ) :=
    ((measurable_V k (t n) (β n)).pow_const 4).aemeasurable
  have hg_meas : AEMeasurable (fun x ↦ |embVal (ψ n) x|) (volume.restrict Bᶜ) :=
    (continuous_abs.measurable.comp_aemeasurable
      (aestronglyMeasurable_embVal (ψ n)).aemeasurable).restrict
  have hh_meas : AEMeasurable (fun x ↦ |embVal vn x|) (volume.restrict Bᶜ) :=
    (continuous_abs.measurable.comp_aemeasurable
      (aestronglyMeasurable_embVal vn).aemeasurable).restrict
  have hhol := lintegral_ofReal_three_holder (s := Bᶜ) hf_meas hg_meas hh_meas
    (fun x ↦ pow_nonneg (V_nonneg ht0.le (hβ_lt n) x) 4) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _)
  have hV_bd : (∫⁻ x in Bᶜ, ENNReal.ofReal ((V k (t n) (β n) x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal M_V := by
    have hV_norm : ‖VD1p0 k (t n) (β n)‖ ≤ (k : ℝ) * ‖U_D1p0‖ := by
      rw [VD1p0_def]
      calc ‖∑ j : Fin k, UtjD1p0 k (t n) (β n) j‖
          ≤ ∑ j : Fin k, ‖UtjD1p0 k (t n) (β n) j‖ := norm_sum_le _ _
        _ = ∑ _j : Fin k, ‖U_D1p0‖ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [UtjD1p0_def, norm_bubbleD1p0 (hd n)]
        _ = (k : ℝ) * ‖U_D1p0‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hV6_int : Integrable (fun x ↦ |embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ)) volume :=
      integrable_embVal_rpow_six (VD1p0 k (t n) (β n))
    have hV6_nn : 0 ≤ ∫ x, |embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hV_eq : (fun x ↦ ENNReal.ofReal ((V k (t n) (β n) x ^ 4) ^ (3 / 2 : ℝ))) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (|embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ)) := by
      filter_upwards [embVal_VD1p0_ae ht0 (hβ_lt n)] with x hx
      rw [hx, abs_of_nonneg (V_nonneg ht0.le (hβ_lt n) x),
        ← Real.rpow_natCast (V k (t n) (β n) x) 4,
        ← Real.rpow_mul (V_nonneg ht0.le (hβ_lt n) x)]
      norm_num
    have hV_real : (∫ x, |embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ)) ^ (2 / 3 : ℝ) ≤ M_V := by
      have h1 := integral_abs_embVal_pow_six_le (VD1p0 k (t n) (β n))
      have h2 : ∫ x, |embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ) ≤
          (TauCeti.sharpSobolevConst 3 2 * ((k : ℝ) * ‖U_D1p0‖)) ^ (6 : ℝ) :=
        h1.trans (Real.rpow_le_rpow (mul_nonneg hS (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV_norm hS) (by norm_num))
      have h3 := Real.rpow_le_rpow hV6_nn h2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by positivity), show (6 : ℝ) * (2 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] at h3
      exact h3.trans (by dsimp only [M_V]; linarith)
    calc (∫⁻ x in Bᶜ, ENNReal.ofReal ((V k (t n) (β n) x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)
        ≤ (∫⁻ x, ENNReal.ofReal ((V k (t n) (β n) x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
      _ = (∫⁻ x, ENNReal.ofReal (|embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ))) ^ (2 / 3 : ℝ) := by
          rw [lintegral_congr_ae hV_eq]
      _ = ENNReal.ofReal ((∫ x, |embVal (VD1p0 k (t n) (β n)) x| ^ (6 : ℝ)) ^ (2 / 3 : ℝ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hV6_int
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg hV6_nn (by norm_num)]
      _ ≤ ENNReal.ofReal M_V := ENNReal.ofReal_le_ofReal hV_real
  have hψ_bd' : (∫⁻ x in Bᶜ, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal M_ψ := by
    have hψ_nn : 0 ≤ ∫ x, |embVal (ψ n) x| ^ (6 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hψ_real : (∫ x, |embVal (ψ n) x| ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ M_ψ := by
      have h1 := integral_abs_embVal_pow_six_le (ψ n)
      have h2 : ∫ x, |embVal (ψ n) x| ^ (6 : ℝ) ≤ (TauCeti.sharpSobolevConst 3 2) ^ (6 : ℝ) :=
        h1.trans (by
          refine Real.rpow_le_rpow (mul_nonneg hS (norm_nonneg _)) ?_ (by norm_num)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hψ_bd n) hS)
      have h3 := Real.rpow_le_rpow hψ_nn h2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul hS, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
      exact h3.trans (by dsimp only [M_ψ]; linarith)
    calc (∫⁻ x in Bᶜ, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ)
        ≤ (∫⁻ x, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) :=
          ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
      _ = ENNReal.ofReal ((∫ x, |embVal (ψ n) x| ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_embVal_rpow_six (ψ n))
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg hψ_nn (by norm_num)]
      _ ≤ ENNReal.ofReal M_ψ := ENNReal.ofReal_le_ofReal hψ_real
  have hv_eq : ∫ x in Bᶜ, |embVal vn x| ^ (6 : ℝ) = tail n := by
    let ξ₀ := xi k (t n) (β n) 0
    have hv_ae : embVal vn =ᵐ[volume]
        fun x ↦ d n ^ (-(1 / 2 : ℝ)) * embVal v ((d n)⁻¹ • (x - ξ₀)) :=
      embVal_rescaleD1p0_symm_ae (hd n) ξ₀ v
    have hset_iff (x : EuclideanSpace ℝ (Fin 3)) :
        x ∈ Bᶜ ↔ (d n)⁻¹ • (x - ξ₀) ∈ (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ := by
      simp only [B, mem_compl_iff, mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hd n)), not_lt]
      rw [div_le_iff₀ (hd n), mul_comm, ← mul_assoc, mul_inv_cancel₀ (hd n).ne', one_mul]
    have hd_pow : |d n ^ (-(1 / 2 : ℝ))| ^ (6 : ℝ) = d n ^ (-3 : ℝ) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hd n) _), ← Real.rpow_mul (hd n).le]
      norm_num
    have hind_ae : Bᶜ.indicator (fun x ↦ |embVal vn x| ^ (6 : ℝ)) =ᵐ[volume]
        fun x ↦ d n ^ (-3 : ℝ) *
          ((ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ.indicator
            (fun y ↦ |embVal v y| ^ (6 : ℝ)) ((d n)⁻¹ • (x - ξ₀))) := by
      filter_upwards [hv_ae] with x hx
      by_cases hxB : x ∈ Bᶜ
      · have hxB' := (hset_iff x).mp hxB
        rw [indicator_of_mem hxB, indicator_of_mem hxB', hx, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hd_pow]
      · have hxB' : (d n)⁻¹ • (x - ξ₀) ∉ (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ :=
          fun h ↦ hxB ((hset_iff x).mpr h)
        rw [indicator_of_notMem hxB, indicator_of_notMem hxB', mul_zero]
    rw [← integral_indicator hB.compl, integral_congr_ae hind_ae, integral_const_mul,
      TauCeti.integral_comp_inv_smul_sub (hd n) ξ₀
        (fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / d n))ᶜ.indicator
          (fun y ↦ |embVal v y| ^ (6 : ℝ)) y),
      ← mul_assoc, ← Real.rpow_add (hd n),
      show (-3 : ℝ) + ((3 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero,
      one_mul, integral_indicator measurableSet_ball.compl]
  have hv_bd : (∫⁻ x in Bᶜ, ENNReal.ofReal (|embVal vn x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) =
      ENNReal.ofReal (tail n ^ (1 / 6 : ℝ)) := by
    have hv_nn : 0 ≤ tail n := setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_embVal_rpow_six vn).integrableOn
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hv_eq,
      ENNReal.ofReal_rpow_of_nonneg hv_nn (by norm_num)]
  have htail_nn : 0 ≤ M_V * M_ψ * tail n ^ (1 / 6 : ℝ) := by
    have hv_nn : 0 ≤ tail n := setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _
    exact mul_nonneg (mul_nonneg hM_V.le hM_ψ.le) (Real.rpow_nonneg hv_nn _)
  rw [← ENNReal.ofReal_le_ofReal_iff htail_nn,
    ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)]
  calc ∫⁻ x in Bᶜ, ENNReal.ofReal
        (|(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
          embVal vn x|)
      ≤ ∫⁻ x in Bᶜ, ENNReal.ofReal
          (V k (t n) (β n) x ^ 4 * |embVal (ψ n) x| * |embVal vn x|) :=
        setLIntegral_mono' hB.compl fun x _ ↦ ENNReal.ofReal_le_ofReal (hpt_le x)
    _ ≤ (∫⁻ x in Bᶜ, ENNReal.ofReal ((V k (t n) (β n) x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
          ((∫⁻ x in Bᶜ, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) *
            (∫⁻ x in Bᶜ, ENNReal.ofReal (|embVal vn x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ)) := hhol
    _ ≤ ENNReal.ofReal M_V * (ENNReal.ofReal M_ψ * ENNReal.ofReal (tail n ^ (1 / 6 : ℝ))) := by
        rw [hv_bd]; gcongr
    _ = ENNReal.ofReal (M_V * M_ψ * tail n ^ (1 / 6 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hM_ψ.le, ← ENNReal.ofReal_mul hM_V.le, mul_assoc]

/-! ### 2. Orthogonality of the Rescaled Weak Limit (`ψ₀ = 0`) -/

private lemma step3_partA_isLinearizedTalentiKernel {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β t : ℕ → ℝ} (hβ_lim : Tendsto β atTop atBot)
    (ht_mem : ∀ n, t n ∈ Icc a b) (hβ_lt : ∀ n, β n < -Real.sqrt 2)
    (htδ : ∀ n, t n * deltaBeta (β n) ≤ 1 / 2) {ψ : ℕ → DotH1} (hψ_bd : ∀ n, ‖ψ n‖ ≤ 1)
    (hL2 : Tendsto (fun n ↦ ‖L2StarDotH1 k (t n) (β n) (ψ n)‖) atTop (𝓝 0)) {ψ₀ : DotH1}
    (hweak : ∀ (hd : ∀ n, 0 < t n * deltaBeta (β n)),
      Tendsto (fun n ↦ toWeakSpace ℝ DotH1
        (rescaleD1p0 (t n * deltaBeta (β n)) (hd n)
          (xi k (t n) (β n) ⟨0, by omega⟩) (ψ n)))
        atTop (𝓝 (toWeakSpace ℝ DotH1 ψ₀))) :
    Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) ψ₀ := by
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  simp only [h0_fin] at hweak
  rw [isLinearizedTalentiKernel_iff_forall_inner_eq]
  intro v
  let d (n : ℕ) : ℝ := t n * deltaBeta (β n)
  let hd (n : ℕ) : 0 < d n := mul_pos (ha.trans_le (ht_mem n).1) (deltaBeta_pos (hβ_lt n))
  let L (n : ℕ) := rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) 0)
  let ψ_tilde (n : ℕ) : DotH1 := L n (ψ n)
  let v_n (n : ℕ) : DotH1 := (L n).symm v
  have hS : 0 ≤ TauCeti.sharpSobolevConst 3 2 :=
    (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)).le
  have hweak' := hweak hd
  have hψt_bd : ∀ n, ‖ψ_tilde n‖ ≤ 1 := fun n ↦ by
    rw [show ‖ψ_tilde n‖ = ‖ψ n‖ from (L n).norm_map (ψ n)]; exact hψ_bd n
  have h_in_lim : Tendsto (fun n ↦ ⟪ψ_tilde n, v⟫_ℝ) atTop (𝓝 ⟪ψ₀, v⟫_ℝ) :=
    tendsto_inner_of_tendsto_toWeakSpace hweak' v
  have h_U4_lim : Tendsto (fun n ↦ ∫ y, U y ^ 4 * embVal (ψ_tilde n) y * embVal v y)
      atTop (𝓝 (∫ y, U y ^ 4 * embVal ψ₀ y * embVal v y)) :=
    step3_U4_sub_tendsto_zero hψt_bd hweak' v
  obtain ⟨C_B, hCB, hball_bd⟩ := step3_ball_l32_bound k hk ha hab
  let r₀ : ℝ := Real.sqrt 3 / (k : ℝ)
  have h_ball_lim : Tendsto (fun n ↦ ∫ x in ball (xi k (t n) (β n) 0) r₀,
        |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
          embVal (v_n n) x|) atTop (𝓝 0) := by
    let M_ψ : ℝ := TauCeti.sharpSobolevConst 3 2 + 1
    let M_v : ℝ := TauCeti.sharpSobolevConst 3 2 * ‖v‖ + 1
    have hMψ : 0 < M_ψ := by positivity
    have hMv : 0 < M_v := by positivity
    have hδ_sqrt : Tendsto (fun n ↦ C_B * Real.sqrt (deltaBeta (β n)) * (M_ψ * M_v))
        atTop (𝓝 0) := by
      have h1 := (tendsto_deltaBeta_atBot.comp hβ_lim).sqrt
      have h2 := (h1.const_mul C_B).mul_const (M_ψ * M_v)
      simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul] using h2
    refine squeeze_zero (fun n ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)
      (fun n ↦ ?_) hδ_sqrt
    have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
    let B := ball (xi k (t n) (β n) 0) r₀
    have hint_full : Integrable (fun x ↦
        |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
          embVal (v_n n) x|) volume :=
      ((integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n)).sub
        (integrable_Utj0_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n))).norm.congr
        (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs]; congr 1; ring)
    have hV_ge (x : EuclideanSpace ℝ (Fin 3)) :
        Utj k (t n) (β n) 0 x ≤ V k (t n) (β n) x := by
      rw [V_eq_Utj_zero_add_sum]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le (hβ_lt n) j x)
    have hdiff_nn (x : EuclideanSpace ℝ (Fin 3)) :
        0 ≤ V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (Utj_nonneg ht0.le (hβ_lt n) 0 x) (hV_ge x) 4)
    have hdiff_meas : Measurable (fun x ↦ V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) :=
      ((measurable_V k (t n) (β n)).pow_const 4).sub ((measurable_Utj k (t n) (β n) 0).pow_const 4)
    have hhol := lintegral_ofReal_three_holder (s := B) hdiff_meas.aemeasurable
      (continuous_abs.measurable.comp_aemeasurable
        (aestronglyMeasurable_embVal (ψ n)).aemeasurable).restrict
      (continuous_abs.measurable.comp_aemeasurable
        (aestronglyMeasurable_embVal (v_n n)).aemeasurable).restrict
      hdiff_nn (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    have h6_bd (w : DotH1) (C : ℝ) (hC : 0 < C) (hw : TauCeti.sharpSobolevConst 3 2 * ‖w‖ ≤ C) :
        (∫⁻ x in B, ENNReal.ofReal (|embVal w x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) ≤
          ENNReal.ofReal C := by
      have hnn : 0 ≤ ∫ x, |embVal w x| ^ (6 : ℝ) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hreal : (∫ x, |embVal w x| ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ C := by
        have h1 := integral_abs_embVal_pow_six_le w
        have h2 := Real.rpow_le_rpow hnn h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← Real.rpow_mul (mul_nonneg hS (norm_nonneg w)),
          show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
        exact h2.trans hw
      calc (∫⁻ x in B, ENNReal.ofReal (|embVal w x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ)
          ≤ (∫⁻ x, ENNReal.ofReal (|embVal w x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) :=
            ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
        _ = ENNReal.ofReal ((∫ x, |embVal w x| ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (integrable_embVal_rpow_six w)
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hreal
    have hψ_b := h6_bd (ψ n) M_ψ hMψ (by
      have := mul_le_mul_of_nonneg_left (hψ_bd n) hS; dsimp only [M_ψ]; linarith)
    have hv_b := h6_bd (v_n n) M_v hMv (by
      have hn : ‖v_n n‖ = ‖v‖ := (L n).symm.norm_map v
      dsimp only [M_v]; rw [hn]; linarith)
    have hB_b := hball_bd (hβ_lt n) (ht_mem n) (htδ n)
    have h_rhs_nn : 0 ≤ C_B * Real.sqrt (deltaBeta (β n)) * (M_ψ * M_v) := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff h_rhs_nn,
      ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
    calc ∫⁻ x in B, ENNReal.ofReal
          (|(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
            embVal (v_n n) x|)
        = ∫⁻ x in B, ENNReal.ofReal
            ((V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * |embVal (ψ n) x| *
              |embVal (v_n n) x|) :=
          lintegral_congr fun x ↦ by rw [abs_mul, abs_mul, abs_of_nonneg (hdiff_nn x)]
      _ ≤ (∫⁻ x in B, ENNReal.ofReal
            ((V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
            ((∫⁻ x in B, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) *
              (∫⁻ x in B, ENNReal.ofReal (|embVal (v_n n) x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ)) := hhol
      _ ≤ ENNReal.ofReal (C_B * Real.sqrt (deltaBeta (β n))) *
            (ENNReal.ofReal M_ψ * ENNReal.ofReal M_v) := by
          gcongr
      _ = ENNReal.ofReal (C_B * Real.sqrt (deltaBeta (β n)) * (M_ψ * M_v)) := by
          rw [← ENNReal.ofReal_mul hMψ.le, ← ENNReal.ofReal_mul (by positivity)]
  have h_compl_lim := step3_compl_ball_tendsto_zero hk ha hab hβ_lim ht_mem hβ_lt hψ_bd v
  dsimp only at h_compl_lim
  simp only [h0_fin] at h_compl_lim
  have h_rem_lim : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        (V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x * embVal (v_n n) x)
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦
        (∫ x in ball (xi k (t n) (β n) 0) r₀,
          |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
            embVal (v_n n) x|) +
        (∫ x in (ball (xi k (t n) (β n) 0) r₀)ᶜ,
          |(V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
            embVal (v_n n) x|)) atTop (𝓝 0) := by
      simpa only [add_zero] using h_ball_lim.add h_compl_lim
    refine squeeze_zero_norm (fun n ↦ ?_) hsum_lim
    have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
    have hint : Integrable (fun x ↦
        (V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
          embVal (v_n n) x) volume :=
      ((integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n)).sub
        (integrable_Utj0_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans_eq
      (integral_add_compl measurableSet_ball hint.abs).symm
  have hV_lim : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        V k (t n) (β n) x ^ 4 * embVal (ψ n) x * embVal (v_n n) x)
      atTop (𝓝 (∫ y, U y ^ 4 * embVal ψ₀ y * embVal v y)) := by
    have heq (n : ℕ) : ∫ x : EuclideanSpace ℝ (Fin 3),
          V k (t n) (β n) x ^ 4 * embVal (ψ n) x * embVal (v_n n) x =
        (∫ x : EuclideanSpace ℝ (Fin 3),
          (V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
            embVal (v_n n) x) +
        (∫ y, U y ^ 4 * embVal (ψ_tilde n) y * embVal v y) := by
      have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
      have hsub : ∫ x, (V k (t n) (β n) x ^ 4 - Utj k (t n) (β n) 0 x ^ 4) * embVal (ψ n) x *
            embVal (v_n n) x =
          (∫ x, V k (t n) (β n) x ^ 4 * embVal (ψ n) x * embVal (v_n n) x) -
          (∫ x, Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x * embVal (v_n n) x) := by
        rw [← integral_sub (integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n))
          (integrable_Utj0_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (v_n n))]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hsub, ← integral_Utj0_pow_four_mul_eq ht0 (hβ_lt n) (ψ n) v]
      ring
    simp_rw [heq]
    simpa only [zero_add] using h_rem_lim.add h_U4_lim
  have hL2_pair : Tendsto (fun n ↦ ⟪L2StarDotH1 k (t n) (β n) (ψ n), v_n n⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [zero_mul] using hL2.mul_const ‖v‖)
    rw [Real.norm_eq_abs]
    calc |⟪L2StarDotH1 k (t n) (β n) (ψ n), v_n n⟫_ℝ|
        ≤ ‖L2StarDotH1 k (t n) (β n) (ψ n)‖ * ‖v_n n‖ := abs_real_inner_le_norm _ _
      _ = ‖L2StarDotH1 k (t n) (β n) (ψ n)‖ * ‖v‖ := by rw [(L n).symm.norm_map v]
  have hL2_eq (n : ℕ) : ⟪L2StarDotH1 k (t n) (β n) (ψ n), v_n n⟫_ℝ =
      ⟪ψ_tilde n, v⟫_ℝ - 5 * ∫ x, V k (t n) (β n) x ^ 4 * embVal (ψ n) x * embVal (v_n n) x := by
    have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
    have hin : ⟪ψ_tilde n, v⟫_ℝ = ⟪ψ n, v_n n⟫_ℝ := by
      dsimp only [ψ_tilde, v_n]
      rw [← (L n).inner_map_map (ψ n) ((L n).symm v), (L n).apply_symm_apply]
    rw [hin, inner_L2StarDotH1 ht0 (hβ_lt n)]
  have hL2_lim2 : Tendsto (fun n ↦ ⟪L2StarDotH1 k (t n) (β n) (ψ n), v_n n⟫_ℝ) atTop
      (𝓝 (⟪ψ₀, v⟫_ℝ - 5 * ∫ y, U y ^ 4 * embVal ψ₀ y * embVal v y)) :=
    (h_in_lim.sub (hV_lim.const_mul 5)).congr fun n ↦ (hL2_eq n).symm
  have h0 : ⟪ψ₀, v⟫_ℝ - 5 * ∫ y, U y ^ 4 * embVal ψ₀ y * embVal v y = 0 :=
    tendsto_nhds_unique hL2_lim2 hL2_pair
  exact sub_eq_zero.mp h0

private lemma step3_partC_inner_Z0 {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) {ψ : DotH1} (hψ : ψ ∈ KktPerp k t β) :
    let d : ℝ := t * deltaBeta β
    let hd : 0 < d := mul_pos ht (deltaBeta_pos hβ)
    ⟪rescaleD1p0 d hd (xi k t β ⟨0, by omega⟩) ψ, Z0_D1p0⟫_ℝ = 0 := by
  intro d hd
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  rw [h0_fin]
  have hψ_mem := mem_KktPerp_iff.mp hψ
  have hrot : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k)) ψ = ψ :=
    (mem_Xk_iff.mp hψ_mem.1).2.2.1
  let R := Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k))
  have hstep (j : Fin k) : ⟪ψ, Z0tjD1p0 k t β j⟫_ℝ = ⟪ψ, Z0tjD1p0 k t β (j - 1)⟫_ℝ := by
    have hR_Z : R (Z0tjD1p0 k t β j) = Z0tjD1p0 k t β (j - 1) := by
      dsimp only [R]
      rw [Z0tjD1p0_def, Z0tjD1p0_def, d1p0Comp_Z0BubbleD1p0 _ hd]
      congr 1
      apply (rot (2 * Real.pi / (k : ℝ))).injective
      rw [LinearIsometryEquiv.apply_symm_apply, rot_two_pi_div_xi, sub_add_cancel]
    calc ⟪ψ, Z0tjD1p0 k t β j⟫_ℝ
        = ⟪R ψ, R (Z0tjD1p0 k t β j)⟫_ℝ := (R.inner_map_map _ _).symm
      _ = ⟪ψ, Z0tjD1p0 k t β (j - 1)⟫_ℝ := by rw [hrot, hR_Z]
  have hconst_nat (m : ℕ) (hm : m < k) :
      ⟪ψ, Z0tjD1p0 k t β ⟨m, hm⟩⟫_ℝ = ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ := by
    induction m with
    | zero => exact congrArg (fun j ↦ ⟪ψ, Z0tjD1p0 k t β j⟫_ℝ) h0_fin
    | succ m ih =>
      have hm0 : m < k := by omega
      have hsucc : (⟨m + 1, hm⟩ : Fin k) - 1 = ⟨m, hm0⟩ := by
        refine sub_eq_of_eq_add ?_
        have h1 : (1 : Fin k).val = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        ext
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hm]
      rw [hstep ⟨m + 1, hm⟩, hsucc]
      exact ih hm0
  have hconst (j : Fin k) : ⟪ψ, Z0tjD1p0 k t β j⟫_ℝ = ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ :=
    hconst_nat j.val j.isLt
  have hsum_eq : (0 : ℝ) = (k : ℝ) * ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ := by
    calc (0 : ℝ) = ⟪ψ, ZktD1p0 k t β⟫_ℝ := hψ_mem.2.symm
      _ = ∑ j : Fin k, ⟪ψ, Z0tjD1p0 k t β j⟫_ℝ := by rw [ZktD1p0_def, inner_sum]
      _ = ∑ _j : Fin k, ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ := Finset.sum_congr rfl fun j _ ↦ hconst j
      _ = (k : ℝ) * ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ = 0 := (mul_eq_zero.mp hsum_eq.symm).resolve_left hk_ne
  let L := rescaleD1p0 d hd (xi k t β 0)
  calc ⟪L ψ, Z0_D1p0⟫_ℝ
      = ⟪L ψ, L (Z0tjD1p0 k t β 0)⟫_ℝ := by
        rw [Z0tjD1p0_def, rescaleD1p0_Z0BubbleD1p0 hd (xi k t β 0)]
    _ = ⟪ψ, Z0tjD1p0 k t β 0⟫_ℝ := L.inner_map_map _ _
    _ = 0 := h0

private lemma step3_partD_integral_Ztrans0_eq_zero {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1 / 2) {ψ : DotH1} (hψ : ψ ∈ Xk k)
    (hZ0 : ⟪rescaleD1p0 (t * deltaBeta β) (mul_pos ht (deltaBeta_pos hβ))
        (xi k t β ⟨0, by omega⟩) ψ, Z0_D1p0⟫_ℝ = 0) :
    let d : ℝ := t * deltaBeta β
    let hd : 0 < d := mul_pos ht (deltaBeta_pos hβ)
    ∫ y : EuclideanSpace ℝ (Fin 3),
      U y ^ 4 * Ztrans 0 y * embVal (rescaleD1p0 d hd (xi k t β ⟨0, by omega⟩) ψ) y = 0 := by
  intro d hd
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  rw [h0_fin] at hZ0 ⊢
  let ξ₀ : EuclideanSpace ℝ (Fin 3) := xi k t β 0
  let L := rescaleD1p0 d hd ξ₀
  let ψ_tilde : DotH1 := L ψ
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hd_sq : d ^ 2 ≤ 1 / 4 := by nlinarith [hd]
  have hr_sq : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hnorm_xi : d ^ 2 + ‖ξ₀‖ ^ 2 = 1 := by
    have htδ2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
      have : (t * deltaBeta β) ^ 2 ≤ 1 := by linarith
      linarith [mul_pow t (deltaBeta β) 2]
    rw [norm_sq_xi htδ2 0]; ring
  have hξ₀_0 : ξ₀ 0 = r := by
    dsimp only [ξ₀, r, d]; rw [xi_apply_zero]; simp [mul_pow]
  have hξ₀_1 : ξ₀ 1 = 0 := by
    dsimp only [ξ₀]; simp [xi_apply_one]
  have hξ₀_2 : ξ₀ 2 = 0 := by
    dsimp only [ξ₀]; simp [xi_apply_two]
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    d ^ (-(5 / 2 : ℝ)) * (U (d⁻¹ • (x - ξ₀)) ^ 4 * Ztrans 0 (d⁻¹ • (x - ξ₀)))
  have hh_mem : MemLp h (Sobolev.sobolevDualExp 3) volume := by
    have hz_ae : embVal (L.symm (Ztrans_D1p0 0)) =ᵐ[volume]
        fun x ↦ d ^ (-(1 / 2 : ℝ)) * Ztrans 0 (d⁻¹ • (x - ξ₀)) := by
      have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ d⁻¹ • (x - ξ₀))
          volume volume :=
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')).comp
          (measurePreserving_sub_right volume ξ₀).quasiMeasurePreserving
      filter_upwards [embVal_rescaleD1p0_symm_ae hd ξ₀ (Ztrans_D1p0 0),
        hqmp.ae_eq_comp (embVal_Ztrans_D1p0_ae 0)] with x hx1 hx2
      simp only [Function.comp_apply] at hx2
      rw [hx1, hx2]
    have hz_mem : MemLp (fun x ↦ d ^ (-(1 / 2 : ℝ)) * Ztrans 0 (d⁻¹ • (x - ξ₀))) 6 volume :=
      (memLp_embVal (L.symm (Ztrans_D1p0 0))).ae_eq hz_ae
    have hb_mem : MemLp (bubble d ξ₀) 6 volume := memLp_bubble hd ξ₀
    have hm := memLp_dual_of_five_memLp_six hb_mem hb_mem hb_mem hb_mem hz_mem
    refine hm.ae_eq (ae_of_all _ fun x ↦ ?_)
    dsimp only [h]
    rw [bubble_def]
    have hd_exp : (d ^ (-(1 / 2 : ℝ))) ^ 4 * d ^ (-(1 / 2 : ℝ)) = d ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
      norm_num
    calc d ^ (-(1 / 2 : ℝ)) * U (d⁻¹ • (x - ξ₀)) * (d ^ (-(1 / 2 : ℝ)) * U (d⁻¹ • (x - ξ₀))) *
          (d ^ (-(1 / 2 : ℝ)) * U (d⁻¹ • (x - ξ₀))) * (d ^ (-(1 / 2 : ℝ)) * U (d⁻¹ • (x - ξ₀))) *
          (d ^ (-(1 / 2 : ℝ)) * Ztrans 0 (d⁻¹ • (x - ξ₀)))
        = ((d ^ (-(1 / 2 : ℝ))) ^ 4 * d ^ (-(1 / 2 : ℝ))) *
            (U (d⁻¹ • (x - ξ₀)) ^ 4 * Ztrans 0 (d⁻¹ • (x - ξ₀))) := by ring
      _ = _ := by rw [hd_exp]
  have hint_h : Integrable (fun x ↦ h x * embVal ψ x) volume := integrable_mul_embVal hh_mem ψ
  have hψ_kelvin : kelvinTransform (embVal ψ) =ᵐ[volume] embVal ψ :=
    (mem_Xk_iff_embVal_ae.mp hψ).2.2.2
  have hint_hK : Integrable (fun x ↦ h x * kelvinTransform (embVal ψ) x) volume :=
    hint_h.congr (hψ_kelvin.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_Kh : Integrable (fun z ↦ Sobolev.kelvinDualTransform h z * embVal ψ z) volume :=
    (Sobolev.integrable_mul_kelvinTransform_iff h (embVal ψ)).mp hint_hK
  have h_eq0 : ∫ z, (Sobolev.kelvinDualTransform h z - h z) * embVal ψ z = 0 := by
    have hK_eq : ∫ z, Sobolev.kelvinDualTransform h z * embVal ψ z =
        ∫ x, h x * embVal ψ x := by
      rw [← Sobolev.integral_mul_kelvinTransform h (embVal ψ)]
      exact integral_congr_ae (hψ_kelvin.mono fun x hx ↦ by dsimp only; rw [hx])
    have heq_sub : ∫ z, (Sobolev.kelvinDualTransform h z - h z) * embVal ψ z =
        (∫ z, Sobolev.kelvinDualTransform h z * embVal ψ z) - ∫ z, h z * embVal ψ z := by
      rw [← integral_sub hint_Kh hint_h]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    rw [heq_sub, hK_eq, sub_self]
  have hU4Z_formula (y : EuclideanSpace ℝ (Fin 3)) :
      U y ^ 4 * Ztrans 0 y = (3 : ℝ) ^ (5 / 4 : ℝ) * y 0 / (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by
    have hb : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [U_def, Ztrans_def, mul_pow]
    have h3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (3 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    have h4 : ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 4 = ((1 + ‖y‖ ^ 2) ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hb.le,
        show -(1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hb.le]
    have h7 : (1 + ‖y‖ ^ 2) ^ (2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) =
        (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_add hb]; norm_num
    rw [h4]
    calc ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((1 + ‖y‖ ^ 2) ^ (2 : ℝ))⁻¹ *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * y 0 / (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))
        = (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (3 : ℝ) ^ (1 / 4 : ℝ)) * y 0 /
            ((1 + ‖y‖ ^ 2) ^ (2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ)) := by ring
      _ = (3 : ℝ) ^ (5 / 4 : ℝ) * y 0 / (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by rw [h3, h7]
  have hh_formula (x : EuclideanSpace ℝ (Fin 3)) :
      h x = (3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * (x 0 - r) /
        (d ^ 2 + ‖x - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) := by
    have hden : 0 < d ^ 2 + ‖x - ξ₀‖ ^ 2 := by positivity
    dsimp only [h]
    rw [hU4Z_formula, PiLp.smul_apply, PiLp.sub_apply, hξ₀_0, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow,
      show 1 + (d⁻¹) ^ 2 * ‖x - ξ₀‖ ^ 2 = (d ^ 2 + ‖x - ξ₀‖ ^ 2) * (d ^ 2)⁻¹ by
        field_simp [hd.ne'],
      Real.mul_rpow hden.le (inv_nonneg.mpr (sq_nonneg d)),
      show (d ^ 2)⁻¹ ^ (7 / 2 : ℝ) = d ^ (-7 : ℝ) by
        rw [Real.inv_rpow (sq_nonneg d), ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le,
          show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = 7 by norm_num, Real.rpow_neg hd.le]]
    have hdp : d ^ (-(5 / 2 : ℝ)) * d⁻¹ / d ^ (-7 : ℝ) = d ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one d, ← Real.rpow_add hd, div_eq_mul_inv, ← Real.rpow_neg hd.le,
        neg_neg, ← Real.rpow_add hd]
      norm_num
    rw [← hdp]
    ring
  have hKh_sub (z : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0) :
      Sobolev.kelvinDualTransform h z - h z =
        (3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * r * (1 - ‖z‖ ^ 2) /
          (d ^ 2 + ‖z - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) := by
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hι : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 z =
        (‖z‖ ^ 2)⁻¹ • z := by
      simp [EuclideanGeometry.inversion, dist_zero_right, inv_pow]
    have hinv_sq :
        d ^ 2 + ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 z - ξ₀‖ ^ 2 =
          (d ^ 2 + ‖z - ξ₀‖ ^ 2) / ‖z‖ ^ 2 := by
      rw [hι, norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖)), real_inner_smul_left,
        show ((‖z‖ ^ 2)⁻¹ * ‖z‖) ^ 2 = (‖z‖ ^ 2)⁻¹ by field_simp [hz0]]
      field_simp [hz0]; linear_combination (‖z‖ ^ 2 - 1) * hnorm_xi
    have hden_z : 0 < d ^ 2 + ‖z - ξ₀‖ ^ 2 := by positivity
    have hinv_pow : (d ^ 2 +
          ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 z - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) =
        (d ^ 2 + ‖z - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) / ‖z‖ ^ 7 := by
      rw [hinv_sq, Real.div_rpow hden_z.le (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2,
        ← Real.rpow_mul hzpos.le, show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hKh : Sobolev.kelvinDualTransform h z =
        (3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * (z 0 - r * ‖z‖ ^ 2) /
          (d ^ 2 + ‖z - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) := by
      rw [Sobolev.kelvinDualTransform_of_ne_zero _ hz, finrank_euclideanSpace_fin,
        show -((3 : ℕ) : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hzpos.le,
        Real.rpow_natCast, hh_formula, hinv_pow, hι, PiLp.smul_apply, smul_eq_mul]
      field_simp [hz0, (Real.rpow_pos_of_pos hden_z _).ne']
    rw [hKh, hh_formula z]
    field_simp [(Real.rpow_pos_of_pos hden_z _).ne']
    ring
  have hψ_ae : embVal ψ =ᵐ[volume]
      fun z ↦ d ^ (-(1 / 2 : ℝ)) * embVal ψ_tilde (d⁻¹ • (z - ξ₀)) := by
    have h1 := embVal_rescaleD1p0_symm_ae hd ξ₀ ψ_tilde
    simpa only [ψ_tilde, L, LinearIsometryEquiv.symm_apply_apply] using h1
  have hne0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), z ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
  have hint_sub : ∫ z, (Sobolev.kelvinDualTransform h z - h z) * embVal ψ z =
      ∫ y : EuclideanSpace ℝ (Fin 3),
        ((-2 * r * d) * (U y ^ 4 * Z0 y * embVal ψ_tilde y) -
          (2 * r ^ 2) * (U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y)) := by
    have hcongr1 : ∫ z, (Sobolev.kelvinDualTransform h z - h z) * embVal ψ z =
        ∫ z, (3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * r *
            (1 - ‖ξ₀ + d • (d⁻¹ • (z - ξ₀))‖ ^ 2) /
          (d ^ 2 + ‖(ξ₀ + d • (d⁻¹ • (z - ξ₀))) - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) *
          (d ^ (-(1 / 2 : ℝ)) * embVal ψ_tilde (d⁻¹ • (z - ξ₀))) := by
      refine integral_congr_ae ?_
      filter_upwards [hne0, hψ_ae] with z hz0 hzψ
      rw [hKh_sub z hz0, hzψ, smul_inv_smul₀ hd.ne', add_sub_cancel]
    rw [hcongr1, TauCeti.integral_comp_inv_smul_sub hd ξ₀ (fun y ↦
      (3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * r * (1 - ‖ξ₀ + d • y‖ ^ 2) /
        (d ^ 2 + ‖(ξ₀ + d • y) - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) *
        (d ^ (-(1 / 2 : ℝ)) * embVal ψ_tilde y)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hb_y : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hden_y : (d ^ 2 + ‖(ξ₀ + d • y) - ξ₀‖ ^ 2) ^ (7 / 2 : ℝ) =
        d ^ 7 * (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by
      have hfac : d ^ 2 + (d * ‖y‖) ^ 2 = d ^ 2 * (1 + ‖y‖ ^ 2) := by ring
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hfac,
        Real.mul_rpow (sq_nonneg d) hb_y.le, ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le,
        show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnum_y : 1 - ‖ξ₀ + d • y‖ ^ 2 = d ^ 2 * (1 - ‖y‖ ^ 2) - 2 * d * r * y 0 := by
      have hin_y : ⟪ξ₀, y⟫_ℝ = r * y 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [hξ₀_0, hξ₀_1, hξ₀_2, mul_comm]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hd, real_inner_smul_right,
        hin_y]
      linear_combination -hnorm_xi
    have hU4Z0 : U y ^ 4 * Z0 y =
        -(1 / 2 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ) * (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by
      rw [U_def, Z0_def, mul_pow]
      have h3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (3 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        norm_num
      have h4 : ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 4 = ((1 + ‖y‖ ^ 2) ^ (2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hb_y.le,
          show -(1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hb_y.le]
      have h7 : (1 + ‖y‖ ^ 2) ^ (2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) =
          (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_add hb_y]; norm_num
      rw [h4]
      calc ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((1 + ‖y‖ ^ 2) ^ (2 : ℝ))⁻¹ *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * (‖y‖ ^ 2 - 1) / (2 * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ)))
          = -(1 / 2 : ℝ) * (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (3 : ℝ) ^ (1 / 4 : ℝ)) *
              (1 - ‖y‖ ^ 2) / ((1 + ‖y‖ ^ 2) ^ (2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ)) := by ring
        _ = _ := by rw [h3, h7]
    have hd_comb : d ^ ((3 : ℕ) : ℝ) * (d ^ (7 / 2 : ℝ) * d ^ (-(1 / 2 : ℝ))) / d ^ 7 = d⁻¹ := by
      rw [Real.rpow_natCast, ← Real.rpow_add hd, show (7 / 2 : ℝ) + -(1 / 2 : ℝ) = 3 by norm_num,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hd.ne']
    rw [hden_y, hnum_y, hU4Z0, hU4Z_formula y]
    calc d ^ ((3 : ℕ) : ℝ) * ((3 : ℝ) ^ (5 / 4 : ℝ) * d ^ (7 / 2 : ℝ) * r *
            (d ^ 2 * (1 - ‖y‖ ^ 2) - 2 * d * r * y 0) / (d ^ 7 * (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ)) *
            (d ^ (-(1 / 2 : ℝ)) * embVal ψ_tilde y))
        = (d ^ ((3 : ℕ) : ℝ) * (d ^ (7 / 2 : ℝ) * d ^ (-(1 / 2 : ℝ))) / d ^ 7) *
            ((3 : ℝ) ^ (5 / 4 : ℝ) * r * (d ^ 2 * (1 - ‖y‖ ^ 2) - 2 * d * r * y 0) /
              (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) * embVal ψ_tilde y) := by ring
      _ = d⁻¹ * ((3 : ℝ) ^ (5 / 4 : ℝ) * r * (d ^ 2 * (1 - ‖y‖ ^ 2) - 2 * d * r * y 0) /
              (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) * embVal ψ_tilde y) := by rw [hd_comb]
      _ = -2 * r * d * (-(1 / 2 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ) * (1 - ‖y‖ ^ 2) /
              (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) * embVal ψ_tilde y) -
            2 * r ^ 2 * ((3 : ℝ) ^ (5 / 4 : ℝ) * y 0 / (1 + ‖y‖ ^ 2) ^ (7 / 2 : ℝ) *
              embVal ψ_tilde y) := by
          field_simp [hd.ne', (Real.rpow_pos_of_pos hb_y _).ne']
  have hint_Z0 : Integrable (fun y ↦ U y ^ 4 * Z0 y * embVal ψ_tilde y) volume := by
    have h5 : MemLp (fun y ↦ U y ^ 4 * Z0 y) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U memLp_U
        ((memLp_embVal Z0_D1p0).ae_eq embVal_Z0_D1p0_ae)).ae_eq (ae_of_all _ fun _ ↦ by ring)
    exact integrable_mul_embVal h5 ψ_tilde
  have hint_Zt : Integrable (fun y ↦ U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y) volume := by
    have h5 : MemLp (fun y ↦ U y ^ 4 * Ztrans 0 y) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U memLp_U
        ((memLp_embVal (Ztrans_D1p0 0)).ae_eq (embVal_Ztrans_D1p0_ae 0))).ae_eq
        (ae_of_all _ fun _ ↦ by ring)
    exact integrable_mul_embVal h5 ψ_tilde
  have hZ0_int : ∫ y, U y ^ 4 * Z0 y * embVal ψ_tilde y = 0 := by
    have h1 : 5 * ∫ y, U y ^ 4 * Z0 y * embVal ψ_tilde y = ⟪Z0_D1p0, ψ_tilde⟫_ℝ :=
      (inner_Z0_D1p0 ψ_tilde).symm
    rw [real_inner_comm] at h1
    change 5 * ∫ y, U y ^ 4 * Z0 y * embVal ψ_tilde y = ⟪L ψ, Z0_D1p0⟫_ℝ at h1
    rw [hZ0] at h1
    linarith
  have h_split : (0 : ℝ) = (-2 * r * d) * (∫ y, U y ^ 4 * Z0 y * embVal ψ_tilde y) -
      (2 * r ^ 2) * (∫ y, U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y) := by
    calc (0 : ℝ) = ∫ z, (Sobolev.kelvinDualTransform h z - h z) * embVal ψ z := h_eq0.symm
      _ = ∫ y, ((-2 * r * d) * (U y ^ 4 * Z0 y * embVal ψ_tilde y) -
            (2 * r ^ 2) * (U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y)) := hint_sub
      _ = (-2 * r * d) * (∫ y, U y ^ 4 * Z0 y * embVal ψ_tilde y) -
            (2 * r ^ 2) * (∫ y, U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y) := by
          rw [integral_sub (hint_Z0.const_mul _) (hint_Zt.const_mul _),
            integral_const_mul, integral_const_mul]
  rw [hZ0_int, mul_zero, zero_sub] at h_split
  have h0 : 2 * r ^ 2 * ∫ y, U y ^ 4 * Ztrans 0 y * embVal ψ_tilde y = 0 :=
    neg_eq_zero.mp h_split.symm
  exact (mul_eq_zero.mp h0).resolve_left (by positivity)

/-- Step 3 of Proposition `P.linear`: any weak `\dot{H}^1(ℝ³)` limit `ψ₀` of the rescaled sequence
`\tilde{ψ}_n = √(t_n δ_{β_n}) ψ_n(ξ_{t_n,0} + t_n δ_{β_n} ·)` with `ψ_n ∈ \mathcal{K}_{k,t_n}^⊥`
and `‖L₂* ψ_n‖ → 0` vanishes (`ψ₀ = 0`). -/
theorem step3_rescaled_tendsto_toWeakSpace_zero {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {β t : ℕ → ℝ} (hβ_lim : Tendsto β atTop atBot)
    (ht_mem : ∀ n, t n ∈ Icc a b) (hβ_lt : ∀ n, β n < -Real.sqrt 2)
    (htδ : ∀ n, t n * deltaBeta (β n) ≤ 1 / 2) {ψ : ℕ → DotH1}
    (hψ_mem : ∀ n, ψ n ∈ KktPerp k (t n) (β n)) (hψ_bd : ∀ n, ‖ψ n‖ ≤ 1) {ψ₀ : DotH1}
    (hL2 : Tendsto (fun n ↦ ‖L2StarDotH1 k (t n) (β n) (ψ n)‖) atTop (𝓝 0))
    (hweak : ∀ (hd : ∀ n, 0 < t n * deltaBeta (β n)),
      Tendsto (fun n ↦ toWeakSpace ℝ DotH1
        (rescaleD1p0 (t n * deltaBeta (β n)) (hd n)
          (xi k (t n) (β n) ⟨0, by omega⟩) (ψ n)))
        atTop (𝓝 (toWeakSpace ℝ DotH1 ψ₀))) :
    ψ₀ = 0 := by
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  have hweak_orig := hweak
  simp only [h0_fin] at hweak
  let d (n : ℕ) : ℝ := t n * deltaBeta (β n)
  let hd (n : ℕ) : 0 < d n := mul_pos (ha.trans_le (ht_mem n).1) (deltaBeta_pos (hβ_lt n))
  let L (n : ℕ) := rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) 0)
  let ψ_tilde (n : ℕ) : DotH1 := L n (ψ n)
  have hweak' := hweak hd
  have hker : Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) ψ₀ :=
    step3_partA_isLinearizedTalentiKernel hk ha hab hβ_lim ht_mem hβ_lt htδ hψ_bd hL2
      hweak_orig
  have ht1 : ⟪ψ₀, Ztrans_D1p0 1⟫_ℝ = 0 := by
    refine inner_Ztrans_one_eq_zero_of_reflX2 (fixed_of_tendsto_toWeakSpace hweak' _ fun n ↦ ?_)
    exact d1p0Comp_rescaleD1p0_fix (hd n) reflX2 (by simpa using reflX2_xi k (t n) (β n) 0)
      (mem_Xk_iff.mp (KktPerp_le_Xk k (t n) (β n) (hψ_mem n))).1
  have ht2 : ⟪ψ₀, Ztrans_D1p0 2⟫_ℝ = 0 := by
    refine inner_Ztrans_two_eq_zero_of_reflX3 (fixed_of_tendsto_toWeakSpace hweak' _ fun n ↦ ?_)
    exact d1p0Comp_rescaleD1p0_fix (hd n) reflX3 (reflX3_xi k (t n) (β n) 0)
      (mem_Xk_iff.mp (KktPerp_le_Xk k (t n) (β n) (hψ_mem n))).2.1
  have h0_seq (n : ℕ) : ⟪ψ_tilde n, Z0_D1p0⟫_ℝ = 0 := by
    have h := step3_partC_inner_Z0 hk (ha.trans_le (ht_mem n).1) (hβ_lt n) (hψ_mem n)
    rwa [h0_fin] at h
  have h0 : ⟪ψ₀, Z0_D1p0⟫_ℝ = 0 := by
    have hl := tendsto_inner_of_tendsto_toWeakSpace hweak' Z0_D1p0
    have hl0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 ⟪ψ₀, Z0_D1p0⟫_ℝ) :=
      hl.congr fun n ↦ h0_seq n
    exact tendsto_nhds_unique hl0 tendsto_const_nhds
  have ht0 : ⟪ψ₀, Ztrans_D1p0 0⟫_ℝ = 0 := by
    have hψt_bd : ∀ n, ‖ψ_tilde n‖ ≤ 1 := fun n ↦ by
      rw [show ‖ψ_tilde n‖ = ‖ψ n‖ from (L n).norm_map (ψ n)]; exact hψ_bd n
    have hseq (n : ℕ) :
        ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * Ztrans 0 y * embVal (ψ_tilde n) y = 0 := by
      have hz0 : ⟪rescaleD1p0 (t n * deltaBeta (β n))
          (mul_pos (ha.trans_le (ht_mem n).1) (deltaBeta_pos (hβ_lt n)))
          (xi k (t n) (β n) ⟨0, by omega⟩) (ψ n), Z0_D1p0⟫_ℝ = 0 := by
        rw [h0_fin]; exact h0_seq n
      have h := step3_partD_integral_Ztrans0_eq_zero hk (ha.trans_le (ht_mem n).1) (hβ_lt n)
        (htδ n) (KktPerp_le_Xk k (t n) (β n) (hψ_mem n)) hz0
      rwa [h0_fin] at h
    have hl := step3_U4_sub_tendsto_zero hψt_bd hweak' (Ztrans_D1p0 0)
    have hint0 : ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * Ztrans 0 y * embVal ψ₀ y = 0 := by
      have h1 :
          Tendsto (fun n ↦ ∫ y, U y ^ 4 * embVal (ψ_tilde n) y * embVal (Ztrans_D1p0 0) y)
            atTop (𝓝 (∫ y, U y ^ 4 * embVal ψ₀ y * embVal (Ztrans_D1p0 0) y)) := hl
      have heq0 (n : ℕ) :
          ∫ y, U y ^ 4 * embVal (ψ_tilde n) y * embVal (Ztrans_D1p0 0) y = 0 := by
        rw [← hseq n]
        exact integral_congr_ae ((embVal_Ztrans_D1p0_ae 0).mono fun y hy ↦ by
          dsimp only; rw [hy]; ring)
      have hlim_a := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ (heq0 n).symm)
      rw [← hlim_a]
      exact integral_congr_ae ((embVal_Ztrans_D1p0_ae 0).mono fun y hy ↦ by
        dsimp only; rw [hy]; ring)
    rw [real_inner_comm, inner_Ztrans_D1p0 0 ψ₀, hint0, mul_zero]
  exact eq_zero_of_isLinearizedTalentiKernel_of_orth hker h0 ht0 ht1 ht2

end Papers.arxiv_2411_07951
