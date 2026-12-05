module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.Systems
public import PaperLib.Analysis.PrimitiveEquations.PeriodicConvect

/-!
# Skew-Symmetry and Physical-Space Pairing of $B$ and $\tilde{B}$

This module proves the $L^2$ orthogonality (skew-symmetry) properties `\eqref{zero}`
(`09-03.tex:273`) for the convective bilinear operator $B(u, v) = \mathcal{P}[(u \cdot \nabla) v]$
and the rotational bilinear operator $\tilde{B}(u, v) = -\mathcal{P}(u \times (\nabla \times v))$
on periodic 3D divergence-free velocity fields, together with the integration-by-parts physical
representation of $(\tilde{B}(u, v), g)_H$ used in `\eqref{bilin6}` (`09-03.tex:278`) and
`Theorem \ref{teoNSalpha}` (`09-03.tex:608-628`).

## Main declarations

* `Papers.«arxiv-2409.03042».bilinearBModes_skew`: $(B(u, v), v)_H = 0$ for all
  $u, v \in \dot{V}_2$.
* `Papers.«arxiv-2409.03042».summable_innerModesH_bilinearBTildeModes`: absolute summability of
  the Fourier pairing $(\tilde{B}(u, v), g)_H$ for $u, g \in \dot{V}_2$ and $v \in \dot{V}_0$.
* `Papers.«arxiv-2409.03042».bilinearBTildeModes_skew`: $(\tilde{B}(u, v), u)_H = 0$ for all
  $u \in \dot{V}_2$ and $v \in \dot{V}_0$.
* `Papers.«arxiv-2409.03042».vCompPhys`, `Papers.«arxiv-2409.03042».duCompPhys`: canonical $L^2$
  and $H^1$ physical realizations of components of $v \in \dot{V}_0$ and $\nabla u$ for
  $u \in \dot{V}_2$.
* `Papers.«arxiv-2409.03042».innerModesH_bilinearBTildeModes_eq_physical`: physical-space
  integration-by-parts identity for $(\tilde{B}(u, v), g)_H$ with zero derivatives on $v$.

## Source correspondence

* `Section 2.2` (`09-03.tex:263-279`): `bilinearBModes_skew`, `bilinearBTildeModes_skew`,
  `innerModesH_bilinearBTildeModes_eq_physical`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Component summability helpers and modewise Leray orthogonality -/

private theorem summable_vvel2_comp_l2 {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ ‖u.hat k j‖ ^ 2 := by
  have hs := (u.embed hL zero_le_two).summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)

private theorem summable_vvel2_comp_h1 {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeFreqSq L L (L / 2) k * ‖u.hat k j‖ ^ 2 := by
  have hs := (u.embed hL one_le_two).summable_sobolev
  simp only [Real.rpow_one] at hs
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (TauCeti.PDE.modeFreqSq_nonneg k) (sq_nonneg _))
    (fun k ↦ ?_) hs
  change cubeFreqSq L k * ‖u.hat k j‖ ^ 2 ≤ cubeFreqSq L k * modeVecNormSq (u.hat k)
  refine mul_le_mul_of_nonneg_left ?_ (cubeFreqSq_nonneg L k)
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)

private theorem summable_vvel2_comp_h2 {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeWeight L L (L / 2) 2 k * ‖u.hat k j‖ ^ 2 := by
  have hs0 := summable_vvel2_comp_l2 hL u j
  have hs2 : Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) u.summable_sobolev
    simp only [Real.rpow_two]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [modeVecNormSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 2 k).le (sq_nonneg _))
    (fun k ↦ ?_) ((hs0.add hs2).mul_left 2)
  have hw : TauCeti.PDE.modeWeight L L (L / 2) 2 k = (1 + cubeFreqSq L k) ^ 2 := by
    rw [TauCeti.PDE.modeWeight_def]; rfl
  rw [hw]
  have h1 : (1 + cubeFreqSq L k) ^ 2 ≤ 2 * (1 + cubeFreqSq L k ^ 2) := by
    nlinarith [sq_nonneg (cubeFreqSq L k - 1)]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u.hat k j‖)
  linarith

private theorem summable_vvel2_norm {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ ‖u.hat k j‖ :=
  TauCeti.PDE.summable_norm_of_summable_modeWeight_two hL hL (half_pos hL)
    (summable_vvel2_comp_h2 hL u j)

private theorem summable_vvel0_comp_l2 {L : ℝ} (v : VVelField L 0) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ ‖v.hat k j‖ ^ 2 := by
  have hs := v.summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v.hat k i‖) (Finset.mem_univ j)

private theorem summable_vvel2_freq_comp_l2 {L : ℝ} (hL : 0 < L) (u : VVelField L 2)
    (r j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ (|cubeFreq L k r| * ‖u.hat k j‖) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (summable_vvel2_comp_h1 hL u j)
  rw [mul_pow, sq_abs]
  change cubeFreq L k r ^ 2 * ‖u.hat k j‖ ^ 2 ≤ cubeFreqSq L k * ‖u.hat k j‖ ^ 2
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [cubeFreqSq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ r)

private theorem modeVecInner_lerayProjModes_eq {L : ℝ} (hL : 0 < L)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (w : VVelField L 0) (k : TauCeti.PDE.Mode3) :
    modeVecInner (lerayProjModes F k) (w.hat k) = modeVecInner (F k) (w.hat k) := by
  by_cases hk : k = 0
  · subst hk; simp [w.zero_mean, modeVecInner_def]
  · simp only [modeVecInner_def, lerayProjModes_def, hk, ↓reduceIte, sub_mul, Complex.sub_re,
      Finset.sum_sub_distrib]
    suffices hzero : ∑ j : Fin 3,
        (((∑ l : Fin 3, F k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) *
          (k j : ℂ) * starRingEnd ℂ (w.hat k j)).re = 0 by linarith
    have hdiv : ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (w.hat k j) = 0 := by
      have hd := congrArg (starRingEnd ℂ) (w.div_free k)
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero, cubeFreq_eq] at hd
      have hfac : ∀ j : Fin 3,
          ((2 * Real.pi * (k j : ℝ) / L : ℝ) : ℂ) * starRingEnd ℂ (w.hat k j) =
            ((2 * Real.pi / L : ℝ) : ℂ) * ((k j : ℂ) * starRingEnd ℂ (w.hat k j)) := fun j ↦ by
        push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum] at hd
      have hpi : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; have := Real.pi_pos; positivity
      exact (mul_eq_zero.mp hd).resolve_left hpi
    set c : ℂ := (∑ l : Fin 3, F k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)
    have hsum : ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (w.hat k j) = 0 := by
      calc ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (w.hat k j)
          = c * ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (w.hat k j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hdiv, mul_zero]
    rw [← Complex.re_sum, hsum, Complex.zero_re]

/-! ### 2. Skew-symmetry of the convective operator $B(u, v)$ -/

/-- Skew-symmetry $(B(u, v), v)_H = 0$ (`\eqref{zero}`, `09-03.tex:273`) for periodic 3D
divergence-free velocity fields $u, v \in \dot{V}_2$. -/
theorem bilinearBModes_skew {L : ℝ} (hL : 0 < L) (u v : VVelField L 2) :
    innerModesH L (bilinearBModes L u.hat v.hat) (v.embed hL zero_le_two) = 0 := by
  change innerModesH L (lerayProjModes (convectModes L u.hat v.hat)) (v.embed hL zero_le_two) = 0
  rw [innerModesH_lerayProjModes_eq hL, innerModesH_def]
  suffices hzero : (∑' k : TauCeti.PDE.Mode3, modeVecInner (convectModes L u.hat v.hat k)
      ((v.embed hL zero_le_two).hat k)) = 0 by
    rw [hzero, mul_zero]
  let uh : Fin 2 → TauCeti.PDE.Mode3 → ℂ := ![fun m ↦ u.hat m 0, fun m ↦ u.hat m 1]
  let u3 : TauCeti.PDE.Mode3 → ℂ := fun m ↦ u.hat m 2
  have hcomp_eq : ∀ (j : Fin 3) (k : TauCeti.PDE.Mode3),
      convectModes L u.hat v.hat k j =
        TauCeti.PDE.convect3DCoeff L L (L / 2) uh u3 (fun m ↦ v.hat m j) k := fun j k ↦ by
    rw [convectModes_def, Fin.sum_univ_three, TauCeti.PDE.convect3DCoeff_def]
    simp only [uh, u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hcomp_sum : ∀ j : Fin 3,
      Summable fun k : TauCeti.PDE.Mode3 ↦
        (convectModes L u.hat v.hat k j * starRingEnd ℂ (v.hat k j)).re := fun j ↦ by
    have hconv_l2 : ∀ l : Fin 3, Summable fun k : TauCeti.PDE.Mode3 ↦
        ‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m l)
          (fun m ↦ Complex.I * (cubeFreq L m l : ℂ) * v.hat m j) k‖ ^ 2 := fun l ↦ by
      have hdl : Summable fun m : TauCeti.PDE.Mode3 ↦
          ‖Complex.I * (cubeFreq L m l : ℂ) * v.hat m j‖ ^ 2 := by
        refine (summable_vvel2_freq_comp_l2 hL v l j).congr fun m ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (TauCeti.PDE.summable_and_tsum_sq_fourierConv_l1_l2
        (summable_vvel2_norm hL u l) hdl).2.1
    have hsum_l2 : Summable fun k : TauCeti.PDE.Mode3 ↦
        ‖convectModes L u.hat v.hat k j‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (((hconv_l2 0).add ((hconv_l2 1).add (hconv_l2 2))).mul_left 3)
      rw [convectModes_def, Fin.sum_univ_three]
      set a := ‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m 0)
        (fun m ↦ Complex.I * (cubeFreq L m 0 : ℂ) * v.hat m j) k‖
      set b := ‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m 1)
        (fun m ↦ Complex.I * (cubeFreq L m 1 : ℂ) * v.hat m j) k‖
      set c := ‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m 2)
        (fun m ↦ Complex.I * (cubeFreq L m 2 : ℂ) * v.hat m j) k‖
      have htri : ‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m 0)
            (fun m ↦ Complex.I * (cubeFreq L m 0 : ℂ) * v.hat m j) k +
          TauCeti.PDE.fourierConv (fun m ↦ u.hat m 1)
            (fun m ↦ Complex.I * (cubeFreq L m 1 : ℂ) * v.hat m j) k +
          TauCeti.PDE.fourierConv (fun m ↦ u.hat m 2)
            (fun m ↦ Complex.I * (cubeFreq L m 2 : ℂ) * v.hat m j) k‖ ≤ a + b + c :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      linarith
    refine Summable.of_norm_bounded ((hsum_l2.add (summable_vvel2_comp_l2 hL v j)).mul_left (1 / 2))
      fun k ↦ ?_
    have hre := Complex.abs_re_le_norm (convectModes L u.hat v.hat k j * starRingEnd ℂ (v.hat k j))
    rw [norm_mul, Complex.norm_conj] at hre
    simp only [Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖convectModes L u.hat v.hat k j‖ - ‖v.hat k j‖)]
  have hswap : (∑' k : TauCeti.PDE.Mode3, modeVecInner (convectModes L u.hat v.hat k)
      ((v.embed hL zero_le_two).hat k)) =
      ∑ j : Fin 3, ∑' k : TauCeti.PDE.Mode3,
        (convectModes L u.hat v.hat k j * starRingEnd ℂ (v.hat k j)).re := by
    simp_rw [modeVecInner_def, VVelField.embed_hat]
    exact Summable.tsum_finsetSum fun j _ ↦ hcomp_sum j
  rw [hswap]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp_rw [hcomp_eq j]
  exact TauCeti.PDE.tsum_convect3DCoeff_re_mul_conj_eq_zero
    (fun i k ↦ by fin_cases i <;> exact u.herm k _)
    (fun k ↦ u.herm k 2)
    (fun k ↦ by
      have hd := u.div_free k
      simp only [Fin.sum_univ_three] at hd
      exact hd)
    (fun i ↦ by fin_cases i <;> exact summable_vvel2_norm hL u _)
    (summable_vvel2_norm hL u 2)
    (summable_vvel2_comp_l2 hL v j)
    (summable_vvel2_comp_h1 hL v j)

/-! ### 3. Summability and skew-symmetry of the rotational operator $\tilde{B}(u, v)$ -/

private def tripleCrossTerm (L : ℝ) (u : VVelField L 2) (v : VVelField L 0)
    (g : VVelField L 2) (p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3) : ℂ :=
  -((u.hat p.1 1 * curlModes L v.hat p.2 2 - u.hat p.1 2 * curlModes L v.hat p.2 1) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 0) +
    (u.hat p.1 2 * curlModes L v.hat p.2 0 - u.hat p.1 0 * curlModes L v.hat p.2 2) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 1) +
    (u.hat p.1 0 * curlModes L v.hat p.2 1 - u.hat p.1 1 * curlModes L v.hat p.2 0) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 2))

private theorem summable_tripleCross_atom1 {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2)
    (a b c r : Fin 3) :
    Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      ‖u.hat p.1 a‖ * ‖v.hat p.2 b‖ * (|cubeFreq L (p.1 + p.2) r| * ‖g.hat (p.1 + p.2) c‖) := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  have hv2 := summable_vvel0_comp_l2 v b
  have hg1 := summable_vvel2_freq_comp_l2 hL g r c
  set B_in : ℝ := (1 / 2) * ((∑' q, ‖v.hat q b‖ ^ 2) +
    (∑' q, (|cubeFreq L q r| * ‖g.hat q c‖) ^ 2))
  have hinner : ∀ m : TauCeti.PDE.Mode3,
      Summable (fun n : TauCeti.PDE.Mode3 ↦
        ‖u.hat m a‖ * ‖v.hat n b‖ * (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖)) ∧
      (∑' n : TauCeti.PDE.Mode3,
        ‖u.hat m a‖ * ‖v.hat n b‖ * (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖)) ≤
      ‖u.hat m a‖ * B_in := fun m ↦ by
    have hg_sh : Summable fun n ↦ (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ^ 2 :=
      (Equiv.addLeft m).summable_iff.mpr hg1
    have hdom := (hv2.add hg_sh).mul_left (‖u.hat m a‖ * (1 / 2))
    have hpt : ∀ n, ‖u.hat m a‖ * ‖v.hat n b‖ * (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ≤
        ‖u.hat m a‖ * (1 / 2) *
          (‖v.hat n b‖ ^ 2 + (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ^ 2) := fun n ↦ by
      have ham : ‖v.hat n b‖ * (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ≤
          (1 / 2) * (‖v.hat n b‖ ^ 2 + (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ^ 2) := by
        nlinarith [sq_nonneg (‖v.hat n b‖ - |cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖)]
      have hmul := mul_le_mul_of_nonneg_left ham (norm_nonneg (u.hat m a))
      linarith
    have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
    refine ⟨hs, (hs.tsum_le_tsum hpt hdom).trans_eq ?_⟩
    have hsh : (∑' n, (|cubeFreq L (m + n) r| * ‖g.hat (m + n) c‖) ^ 2) =
        ∑' q, (|cubeFreq L q r| * ‖g.hat q c‖) ^ 2 :=
      (Equiv.addLeft m).tsum_eq (fun q ↦ (|cubeFreq L q r| * ‖g.hat q c‖) ^ 2)
    rw [tsum_mul_left, hv2.tsum_add hg_sh, hsh]
    dsimp only [B_in]; ring
  exact ⟨fun m ↦ (hinner m).1, Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun m ↦ (hinner m).2)
    ((summable_vvel2_norm hL u a).mul_right B_in)⟩

private theorem summable_tripleCross_atom2 {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2)
    (a b c r : Fin 3) :
    Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      (|cubeFreq L p.1 r| * ‖u.hat p.1 a‖) * ‖v.hat p.2 b‖ * ‖g.hat (p.1 + p.2) c‖ := by
  let e : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.1 + p.2, p.1),
      fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  rw [← e.summable_iff]
  have h1 : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      ‖g.hat q.1 c‖ * ‖v.hat (q.1 - q.2) b‖ * (|cubeFreq L q.2 r| * ‖u.hat q.2 a‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    have hv2 := summable_vvel0_comp_l2 v b
    have hu1 := summable_vvel2_freq_comp_l2 hL u r a
    set B_in : ℝ := (1 / 2) * ((∑' n, ‖v.hat n b‖ ^ 2) +
      (∑' n, (|cubeFreq L n r| * ‖u.hat n a‖) ^ 2))
    have hinner : ∀ k : TauCeti.PDE.Mode3,
        Summable (fun m : TauCeti.PDE.Mode3 ↦
          ‖g.hat k c‖ * ‖v.hat (k - m) b‖ * (|cubeFreq L m r| * ‖u.hat m a‖)) ∧
        (∑' m : TauCeti.PDE.Mode3,
          ‖g.hat k c‖ * ‖v.hat (k - m) b‖ * (|cubeFreq L m r| * ‖u.hat m a‖)) ≤
        ‖g.hat k c‖ * B_in := fun k ↦ by
      have hv_sh : Summable fun m ↦ ‖v.hat (k - m) b‖ ^ 2 :=
        (Equiv.subLeft k).summable_iff.mpr hv2
      have hdom := (hv_sh.add hu1).mul_left (‖g.hat k c‖ * (1 / 2))
      have hpt : ∀ m, ‖g.hat k c‖ * ‖v.hat (k - m) b‖ * (|cubeFreq L m r| * ‖u.hat m a‖) ≤
          ‖g.hat k c‖ * (1 / 2) *
            (‖v.hat (k - m) b‖ ^ 2 + (|cubeFreq L m r| * ‖u.hat m a‖) ^ 2) := fun m ↦ by
        have ham : ‖v.hat (k - m) b‖ * (|cubeFreq L m r| * ‖u.hat m a‖) ≤
            (1 / 2) * (‖v.hat (k - m) b‖ ^ 2 + (|cubeFreq L m r| * ‖u.hat m a‖) ^ 2) := by
          nlinarith [sq_nonneg (‖v.hat (k - m) b‖ - |cubeFreq L m r| * ‖u.hat m a‖)]
        have hmul := mul_le_mul_of_nonneg_left ham (norm_nonneg (g.hat k c))
        linarith
      have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
      refine ⟨hs, (hs.tsum_le_tsum hpt hdom).trans_eq ?_⟩
      have hsh : (∑' m, ‖v.hat (k - m) b‖ ^ 2) = ∑' n, ‖v.hat n b‖ ^ 2 :=
        (Equiv.subLeft k).tsum_eq (fun n ↦ ‖v.hat n b‖ ^ 2)
      rw [tsum_mul_left, hv_sh.tsum_add hu1, hsh]
      dsimp only [B_in]; ring
    exact ⟨fun k ↦ (hinner k).1, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ (hinner k).2)
      ((summable_vvel2_norm hL g c).mul_right B_in)⟩
  refine h1.congr fun q ↦ ?_
  dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  have hadd : q.2 + (q.1 - q.2) = q.1 := by abel
  rw [hadd]
  ring

private theorem summable_tripleCross_atom {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2)
    (a b c r : Fin 3) :
    Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      ‖u.hat p.1 a‖ * (|cubeFreq L p.2 r| * ‖v.hat p.2 b‖) * ‖g.hat (p.1 + p.2) c‖ := by
  have hs1 := summable_tripleCross_atom1 hL u v g a b c r
  have hs2 := summable_tripleCross_atom2 hL u v g a b c r
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (hs1.add hs2)
  have hfreq : |cubeFreq L p.2 r| ≤ |cubeFreq L (p.1 + p.2) r| + |cubeFreq L p.1 r| := by
    have heq : cubeFreq L p.2 r = cubeFreq L (p.1 + p.2) r - cubeFreq L p.1 r := by
      rw [cubeFreq_eq, cubeFreq_eq, cubeFreq_eq, Pi.add_apply, Int.cast_add]; ring
    rw [heq]; exact abs_sub _ _
  have hu_nn : 0 ≤ ‖u.hat p.1 a‖ := norm_nonneg _
  have hv_nn : 0 ≤ ‖v.hat p.2 b‖ := norm_nonneg _
  have hg_nn : 0 ≤ ‖g.hat (p.1 + p.2) c‖ := norm_nonneg _
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfreq hv_nn) hu_nn) hg_nn
  linarith

private theorem summable_tripleCrossTerm {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2) :
    Summable (tripleCrossTerm L u v g) := by
  have hterm : ∀ (a b c r : Fin 3),
      Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
        u.hat p.1 a * (Complex.I * (cubeFreq L p.2 r : ℂ) * v.hat p.2 b) *
          starRingEnd ℂ (g.hat (p.1 + p.2) c) := fun a b c r ↦ by
    refine Summable.of_norm_bounded (summable_tripleCross_atom hL u v g a b c r) fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  have h02 := (hterm 1 1 0 0).sub (hterm 1 0 0 1)
  have h01 := (hterm 2 0 0 2).sub (hterm 2 2 0 0)
  have h10 := (hterm 2 2 1 1).sub (hterm 2 1 1 2)
  have h12 := (hterm 0 1 1 0).sub (hterm 0 0 1 1)
  have h21 := (hterm 0 0 2 2).sub (hterm 0 2 2 0)
  have h20 := (hterm 1 2 2 1).sub (hterm 1 1 2 2)
  refine ((((h02.sub h01).add (h10.sub h12)).add (h21.sub h20)).neg).congr fun p ↦ ?_
  simp only [tripleCrossTerm, curlModes_def]
  ring

private theorem modeVecInner_rotConvModes_eq_tsum {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2) (k : TauCeti.PDE.Mode3) :
    modeVecInner (rotConvModes L u.hat v.hat k) (g.hat k) =
      (∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v g (m, k - m)).re := by
  let e : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun q ↦ (q.1, q.2 - q.1), fun p ↦ (p.1, p.1 + p.2),
      fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hsum_k : Summable fun m : TauCeti.PDE.Mode3 ↦ tripleCrossTerm L u v g (m, k - m) := by
    change Summable (fun m : TauCeti.PDE.Mode3 ↦ (tripleCrossTerm L u v g ∘ e) (m, k))
    exact (e.summable_iff.mpr (summable_tripleCrossTerm hL u v g)).comp_injective
      (i := fun m ↦ (m, k)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hconv : ∀ a b : Fin 3,
      Summable fun m : TauCeti.PDE.Mode3 ↦ u.hat m a * curlModes L v.hat (k - m) b := fun a b ↦ by
    have ha : ∀ (p q : Fin 3), Summable fun m : TauCeti.PDE.Mode3 ↦
        u.hat m a * (Complex.I * (cubeFreq L (k - m) p : ℂ) * v.hat (k - m) q) := fun p q ↦ by
      have hs0 : Summable fun m ↦ ‖u.hat m a‖ * ‖v.hat (k - m) q‖ := by
        have hv_sh := (Equiv.subLeft k).summable_iff.mpr (summable_vvel0_comp_l2 v q)
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
          (((summable_vvel2_comp_l2 hL u a).add hv_sh).mul_left (1 / 2))
        change ‖u.hat m a‖ * ‖v.hat (k - m) q‖ ≤ 1 / 2 * (‖u.hat m a‖ ^ 2 + ‖v.hat (k - m) q‖ ^ 2)
        nlinarith [sq_nonneg (‖u.hat m a‖ - ‖v.hat (k - m) q‖)]
      have hs1 : Summable fun m ↦ (|cubeFreq L m p| * ‖u.hat m a‖) * ‖v.hat (k - m) q‖ := by
        have hv_sh := (Equiv.subLeft k).summable_iff.mpr (summable_vvel0_comp_l2 v q)
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
          (((summable_vvel2_freq_comp_l2 hL u p a).add hv_sh).mul_left (1 / 2))
        change |cubeFreq L m p| * ‖u.hat m a‖ * ‖v.hat (k - m) q‖ ≤
          1 / 2 * ((|cubeFreq L m p| * ‖u.hat m a‖) ^ 2 + ‖v.hat (k - m) q‖ ^ 2)
        nlinarith [sq_nonneg (|cubeFreq L m p| * ‖u.hat m a‖ - ‖v.hat (k - m) q‖)]
      refine Summable.of_norm_bounded ((hs0.mul_left |cubeFreq L k p|).add hs1) fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hfreq : |cubeFreq L (k - m) p| ≤ |cubeFreq L k p| + |cubeFreq L m p| := by
        have heq : cubeFreq L (k - m) p = cubeFreq L k p - cubeFreq L m p := by
          rw [cubeFreq_eq, cubeFreq_eq, cubeFreq_eq, Pi.sub_apply, Int.cast_sub]; ring
        rw [heq]
        have htri := abs_sub_le (cubeFreq L k p) 0 (cubeFreq L m p)
        simpa only [sub_zero, zero_sub, abs_neg] using htri
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfreq (norm_nonneg (v.hat (k - m) q)))
        (norm_nonneg (u.hat m a))
      linarith [show ‖u.hat m a‖ * ((|cubeFreq L k p| + |cubeFreq L m p|) * ‖v.hat (k - m) q‖) =
        |cubeFreq L k p| * (‖u.hat m a‖ * ‖v.hat (k - m) q‖) +
          |cubeFreq L m p| * ‖u.hat m a‖ * ‖v.hat (k - m) q‖ by ring]
    fin_cases b
    · refine ((ha 1 2).sub (ha 2 1)).congr fun m ↦ ?_
      change u.hat m a * (Complex.I * (cubeFreq L (k - m) 1 : ℂ) * v.hat (k - m) 2) -
          u.hat m a * (Complex.I * (cubeFreq L (k - m) 2 : ℂ) * v.hat (k - m) 1) =
        u.hat m a * curlModes L v.hat (k - m) 0
      rw [curlModes_def]; dsimp only; ring
    · refine ((ha 2 0).sub (ha 0 2)).congr fun m ↦ ?_
      change u.hat m a * (Complex.I * (cubeFreq L (k - m) 2 : ℂ) * v.hat (k - m) 0) -
          u.hat m a * (Complex.I * (cubeFreq L (k - m) 0 : ℂ) * v.hat (k - m) 2) =
        u.hat m a * curlModes L v.hat (k - m) 1
      rw [curlModes_def]; dsimp only; ring
    · refine ((ha 0 1).sub (ha 1 0)).congr fun m ↦ ?_
      change u.hat m a * (Complex.I * (cubeFreq L (k - m) 0 : ℂ) * v.hat (k - m) 1) -
          u.hat m a * (Complex.I * (cubeFreq L (k - m) 1 : ℂ) * v.hat (k - m) 0) =
        u.hat m a * curlModes L v.hat (k - m) 2
      rw [curlModes_def]; dsimp only; ring
  have hts : (∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v g (m, k - m)) =
      (rotConvModes L u.hat v.hat k 0 * starRingEnd ℂ (g.hat k 0) +
       rotConvModes L u.hat v.hat k 1 * starRingEnd ℂ (g.hat k 1) +
       rotConvModes L u.hat v.hat k 2 * starRingEnd ℂ (g.hat k 2)) := by
    have hpt : ∀ m : TauCeti.PDE.Mode3, tripleCrossTerm L u v g (m, k - m) =
        -((u.hat m 1 * curlModes L v.hat (k - m) 2 -
            u.hat m 2 * curlModes L v.hat (k - m) 1) * starRingEnd ℂ (g.hat k 0) +
          (u.hat m 2 * curlModes L v.hat (k - m) 0 -
            u.hat m 0 * curlModes L v.hat (k - m) 2) * starRingEnd ℂ (g.hat k 1) +
          (u.hat m 0 * curlModes L v.hat (k - m) 1 -
            u.hat m 1 * curlModes L v.hat (k - m) 0) * starRingEnd ℂ (g.hat k 2)) := fun m ↦ by
      simp only [tripleCrossTerm, add_sub_cancel]
    simp_rw [hpt]
    rw [tsum_neg,
      (((((hconv 1 2).sub (hconv 2 1)).mul_right _).add
        (((hconv 2 0).sub (hconv 0 2)).mul_right _)).tsum_add
        (((hconv 0 1).sub (hconv 1 0)).mul_right _)),
      (((hconv 1 2).sub (hconv 2 1)).mul_right _).tsum_add
        (((hconv 2 0).sub (hconv 0 2)).mul_right _),
      tsum_mul_right, tsum_mul_right, tsum_mul_right,
      (hconv 1 2).tsum_sub (hconv 2 1),
      (hconv 2 0).tsum_sub (hconv 0 2),
      (hconv 0 1).tsum_sub (hconv 1 0)]
    simp only [rotConvModes_def, TauCeti.PDE.fourierConv_def]
    ring
  rw [hts, modeVecInner_def, Fin.sum_univ_three, Complex.add_re, Complex.add_re]

/-- Absolute summability of the Fourier pairing $(\tilde{B}(a, b), g)_H$ for
$a, g \in \dot{V}_2$ and $b \in \dot{V}_0$. -/
theorem summable_innerModesH_bilinearBTildeModes {L : ℝ} (hL : 0 < L)
    (a : VVelField L 2) (b : VVelField L 0) (g : VVelField L 2) :
    Summable fun k : TauCeti.PDE.Mode3 ↦
      modeVecInner (bilinearBTildeModes L a.hat b.hat k) (g.hat k) := by
  let e : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.1 + p.2, p.1),
      fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hprod : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      ‖tripleCrossTerm L a b g (q.2, q.1 - q.2)‖ := by
    change Summable (fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      ((fun p ↦ ‖tripleCrossTerm L a b g p‖) ∘ e) q)
    exact e.summable_iff.mpr (summable_tripleCrossTerm hL a b g).norm
  have houter := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod
  refine Summable.of_norm_bounded houter.2 fun k ↦ ?_
  change |modeVecInner (bilinearBTildeModes L a.hat b.hat k)
    ((g.embed hL zero_le_two).hat k)| ≤ _
  rw [bilinearBTildeModes_def, modeVecInner_lerayProjModes_eq hL]
  change |modeVecInner (rotConvModes L a.hat b.hat k) (g.hat k)| ≤ _
  rw [modeVecInner_rotConvModes_eq_tsum hL a b g k]
  exact (Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm (houter.1 k))

/-- Skew-symmetry $(\tilde{B}(u, v), u)_H = 0$ (`\eqref{zero}`, `09-03.tex:273`) for periodic 3D
divergence-free velocity fields $u \in \dot{V}_2$ and $v \in \dot{V}_0$. -/
theorem bilinearBTildeModes_skew {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) :
    innerModesH L (bilinearBTildeModes L u.hat v.hat) (u.embed hL zero_le_two) = 0 := by
  change innerModesH L (lerayProjModes (rotConvModes L u.hat v.hat)) (u.embed hL zero_le_two) = 0
  rw [innerModesH_lerayProjModes_eq hL, innerModesH_def]
  suffices hzero : (∑' k : TauCeti.PDE.Mode3, modeVecInner (rotConvModes L u.hat v.hat k)
      ((u.embed hL zero_le_two).hat k)) = 0 by
    rw [hzero, mul_zero]
  let e : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.1 + p.2, p.1),
      fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hprod : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      tripleCrossTerm L u v u (q.2, q.1 - q.2) := by
    change Summable (tripleCrossTerm L u v u ∘ e)
    exact e.summable_iff.mpr (summable_tripleCrossTerm hL u v u)
  have h1_s : ∀ k, Summable fun m ↦ tripleCrossTerm L u v u (m, k - m) :=
    fun k ↦ hprod.comp_injective (i := fun m ↦ (k, m)) fun _ _ h ↦ (Prod.mk.inj h).2
  have houter := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod.norm
  have hsum_k : Summable fun k : TauCeti.PDE.Mode3 ↦
      ∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v u (m, k - m) :=
    Summable.of_norm_bounded houter.2 fun k ↦ norm_tsum_le_tsum_norm (houter.1 k)
  have hrew : (∑' k : TauCeti.PDE.Mode3, modeVecInner (rotConvModes L u.hat v.hat k)
      ((u.embed hL zero_le_two).hat k)) =
      (∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3, tripleCrossTerm L u v u p).re := by
    have hpt : (fun k : TauCeti.PDE.Mode3 ↦ modeVecInner (rotConvModes L u.hat v.hat k)
        ((u.embed hL zero_le_two).hat k)) =
        fun k ↦ (∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v u (m, k - m)).re := funext fun k ↦
      modeVecInner_rotConvModes_eq_tsum hL u v u k
    simp_rw [hpt, ← Complex.reCLM_apply]
    rw [← Complex.reCLM.map_tsum hsum_k, ← hprod.tsum_prod' h1_s]
    change Complex.reCLM (∑' q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
        tripleCrossTerm L u v u (e q)) = _
    rw [e.tsum_eq (tripleCrossTerm L u v u), Complex.reCLM_apply]
  rw [hrew]
  let e_inv : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun p ↦ (-(p.1 + p.2), p.2), fun p ↦ (-(p.1 + p.2), p.2),
      fun p ↦ by ext <;> simp [add_assoc],
      fun p ↦ by ext <;> simp [add_assoc]⟩
  have hanti : ∀ p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
      tripleCrossTerm L u v u (e_inv p) = -tripleCrossTerm L u v u p := fun p ↦ by
    have hk : -(p.1 + p.2) + p.2 = -p.1 := by abel
    simp only [e_inv, Equiv.coe_fn_mk, tripleCrossTerm, hk, u.herm,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hneg_sum : (∑' p, tripleCrossTerm L u v u p) = -(∑' p, tripleCrossTerm L u v u p) := by
    calc (∑' p, tripleCrossTerm L u v u p)
        = ∑' p, tripleCrossTerm L u v u (e_inv p) := (e_inv.tsum_eq _).symm
      _ = ∑' p, -tripleCrossTerm L u v u p := tsum_congr hanti
      _ = -(∑' p, tripleCrossTerm L u v u p) := tsum_neg
  have hzeroC : (∑' p, tripleCrossTerm L u v u p) = 0 := CharZero.eq_neg_self_iff.mp hneg_sum
  rw [hzeroC, Complex.zero_re]

/-! ### 4. Physical-space integration-by-parts representation of $(\tilde{B}(u, v), g)_H$ -/

/-- Canonical $L^2(\Omega)$ physical realization of the $r$-th component of $v \in \dot{V}_0$. -/
def vCompPhys {L : ℝ} (hL : 0 < L) (v : VVelField L 0) (r : Fin 3) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 0
    (fun k ↦ v.herm k r) (by
      simpa only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul] using
        summable_vvel0_comp_l2 v r)).choose

theorem vCompPhys_mem {L : ℝ} (hL : 0 < L) (v : VVelField L 0) (r : Fin 3) :
    TauCeti.PDE.MemPeriodicDomainHk L L (L / 2) 0 (vCompPhys hL v r) :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 0
    (fun k ↦ v.herm k r) (by
      simpa only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul] using
        summable_vvel0_comp_l2 v r)).choose_spec.1

theorem vCompPhys_perFourierCoeff {L : ℝ} (hL : 0 < L) (v : VVelField L 0) (r : Fin 3)
    (k : TauCeti.PDE.Mode3) :
    TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) k = v.hat k r :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 0
    (fun k ↦ v.herm k r) (by
      simpa only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul] using
        summable_vvel0_comp_l2 v r)).choose_spec.2.2.1 k

/-- Canonical $H^1_{\mathrm{per}}(\Omega)$ physical realization of $\partial_j u_r$ for
$u \in \dot{V}_2$. -/
def duCompPhys {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j r : Fin 3) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 1
    (TauCeti.PDE.fourierDerivCoeff_herm j fun k ↦ u.herm k r)
    (TauCeti.PDE.summable_modeWeight_fourierDerivCoeff (s := 1) j
      (summable_vvel2_comp_h2 hL u r))).choose

theorem duCompPhys_mem {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j r : Fin 3) :
    TauCeti.PDE.MemPeriodicDomainHk L L (L / 2) 1 (duCompPhys hL u j r) :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 1
    (TauCeti.PDE.fourierDerivCoeff_herm j fun k ↦ u.herm k r)
    (TauCeti.PDE.summable_modeWeight_fourierDerivCoeff (s := 1) j
      (summable_vvel2_comp_h2 hL u r))).choose_spec.1

theorem duCompPhys_perFourierCoeff {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j r : Fin 3)
    (k : TauCeti.PDE.Mode3) :
    TauCeti.PDE.perFourierCoeff L L (L / 2) (duCompPhys hL u j r) k =
      TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) k :=
  (TauCeti.PDE.exists_memPeriodicDomainHk_of_summable_modeWeight hL hL (half_pos hL) 1
    (TauCeti.PDE.fourierDerivCoeff_herm j fun k ↦ u.herm k r)
    (TauCeti.PDE.summable_modeWeight_fourierDerivCoeff (s := 1) j
      (summable_vvel2_comp_h2 hL u r))).choose_spec.2.2.1 k

/-- Physical $j$-th velocity component of $w \in \dot{V}_2$. -/
@[expose] def uCompPhys (L : ℝ) (w : VVelField L 2) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.PDE.fourierEval L L (L / 2) (fun k ↦ w.hat k j) x

theorem uCompPhys_def (L : ℝ) (w : VVelField L 2) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    uCompPhys L w j x = TauCeti.PDE.fourierEval L L (L / 2) (fun k ↦ w.hat k j) x := rfl

private theorem memLp_mul_uCompPhys {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))))
    (w : VVelField L 2) (j : Fin 3) :
    MemLp (fun x ↦ f x * uCompPhys L w j x) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := by
  have hcont : Continuous (uCompPhys L w j) :=
    TauCeti.PDE.continuous_fourierEval (summable_vvel2_norm hL w j)
  obtain ⟨B, hB⟩ := (TauCeti.PDE.isBounded_periodicBox L L (L / 2)).isCompact_closure
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * uCompPhys L w j x)
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hf.integrable_sq.const_mul (B ^ 2)).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet]
    with x hx
  have hbx : ‖uCompPhys L w j x‖ ≤ B := hB x (subset_closure hx)
  rw [Real.norm_eq_abs, abs_sq, mul_pow]
  have hsq : uCompPhys L w j x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbx 2
  calc f x ^ 2 * uCompPhys L w j x ^ 2
      ≤ f x ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = B ^ 2 * f x ^ 2 := by ring

private theorem tripleCrossTerm_eq_ibp_sum {L : ℝ} (u : VVelField L 2) (v : VVelField L 0)
    (g : VVelField L 2) (p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3) :
    tripleCrossTerm L u v g p =
      ∑ j : Fin 3, ∑ r : Fin 3,
        (v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j) -
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (p.1 + p.2))) := by
  have hfreq : ∀ l : Fin 3,
      (cubeFreq L p.2 l : ℂ) =
        (cubeFreq L (p.1 + p.2) l : ℂ) - (cubeFreq L p.1 l : ℂ) := fun l ↦ by
    have heq : cubeFreq L p.2 l = cubeFreq L (p.1 + p.2) l - cubeFreq L p.1 l := by
      rw [cubeFreq_eq, cubeFreq_eq, cubeFreq_eq, Pi.add_apply, Int.cast_add]; ring
    rw [heq]; push_cast; ring
  have hdiv_u : (cubeFreq L p.1 0 : ℂ) * u.hat p.1 0 +
      (cubeFreq L p.1 1 : ℂ) * u.hat p.1 1 +
      (cubeFreq L p.1 2 : ℂ) * u.hat p.1 2 = 0 := by
    simpa only [Fin.sum_univ_three] using u.div_free p.1
  have hdiv_g : (cubeFreq L (p.1 + p.2) 0 : ℂ) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 0) +
      (cubeFreq L (p.1 + p.2) 1 : ℂ) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 1) +
      (cubeFreq L (p.1 + p.2) 2 : ℂ) *
      starRingEnd ℂ (g.hat (p.1 + p.2) 2) = 0 := by
    have hd := congrArg (starRingEnd ℂ) (g.div_free (p.1 + p.2))
    simpa only [Fin.sum_univ_three, map_add, map_mul, Complex.conj_ofReal, map_zero]
      using hd
  have hmf : ∀ (m : TauCeti.PDE.Mode3) (l : Fin 3),
      TauCeti.PDE.modeFreq L L (L / 2) m l = cubeFreq L m l := fun _ _ ↦ rfl
  simp only [Fin.sum_univ_three, tripleCrossTerm, curlModes_def,
    TauCeti.PDE.fourierDerivCoeff_def, hmf, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hfreq 0, hfreq 1, hfreq 2]
  linear_combination
    -Complex.I * (v.hat p.2 0 * starRingEnd ℂ (g.hat (p.1 + p.2) 0) +
      v.hat p.2 1 * starRingEnd ℂ (g.hat (p.1 + p.2) 1) +
      v.hat p.2 2 * starRingEnd ℂ (g.hat (p.1 + p.2) 2)) * hdiv_u -
    Complex.I * (u.hat p.1 0 * v.hat p.2 0 +
      u.hat p.1 1 * v.hat p.2 1 + u.hat p.1 2 * v.hat p.2 2) * hdiv_g

/-- Integration-by-parts physical representation of $(\tilde{B}(u, v), g)_H$ (`09-03.tex:278`,
`608-628`):
$(\tilde{B}(u, v), g)_H =
  \sum_{j, r} \int_\Omega v_r ((\partial_j u_r) g_j - u_j (\partial_j g_r))$,
moving all derivatives off $v \in \dot{V}_0$ onto $u, g \in \dot{V}_2$. -/
theorem innerModesH_bilinearBTildeModes_eq_physical {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2) :
    innerModesH L (bilinearBTildeModes L u.hat v.hat) (g.embed hL zero_le_two) =
      ∑ j : Fin 3, ∑ r : Fin 3,
        ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          vCompPhys hL v r x *
            (duCompPhys hL u j r x * uCompPhys L g j x -
              uCompPhys L u j x * duCompPhys hL g j r x) := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  have hvol_inv : (TauCeti.PDE.boxVolume L L (L / 2))⁻¹ = (L ^ 3)⁻¹ := by rw [hvol]
  have hL3_ne : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  have hv_lp : ∀ r : Fin 3, MemLp (vCompPhys hL v r) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := fun r ↦
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL v r).1
  have hdu_lp : ∀ (w : VVelField L 2) (j r : Fin 3), MemLp (duCompPhys hL w j r) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := fun w j r ↦
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
      ((duCompPhys_mem hL w j r).1.mono (Nat.zero_le 1))
  have hw_props : ∀ (w : VVelField L 2) (j : Fin 3),
      TauCeti.PDE.MemPeriodicDomainHk L L (L / 2) 2 (uCompPhys L w j) ∧
      TauCeti.PDE.IsBoxPeriodic L L (L / 2) (uCompPhys L w j) ∧
      ∀ k, TauCeti.PDE.perFourierCoeff L L (L / 2) (uCompPhys L w j) k = w.hat k j := fun w j ↦ by
    obtain ⟨hm, _, hp, hfc⟩ := TauCeti.PDE.fourierEval_props hL hL (half_pos hL) le_rfl
      (fun k ↦ w.herm k j) (summable_vvel2_comp_h2 hL w j)
    exact ⟨hm, hp, hfc⟩
  have hsum_a : ∀ (j r : Fin 3),
      Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
        v.hat p.2 r *
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
          starRingEnd ℂ (g.hat (p.1 + p.2) j) := by
    intro j r
    refine Summable.of_norm_bounded (summable_tripleCross_atom2 hL u v g r r j j) fun p ↦ ?_
    rw [norm_mul, norm_mul, TauCeti.PDE.norm_fourierDerivCoeff, Complex.norm_conj]
    change ‖v.hat p.2 r‖ * (|cubeFreq L p.1 j| * ‖u.hat p.1 r‖) * ‖g.hat (p.1 + p.2) j‖ ≤
      (|cubeFreq L p.1 j| * ‖u.hat p.1 r‖) * ‖v.hat p.2 r‖ * ‖g.hat (p.1 + p.2) j‖
    linarith [show ‖v.hat p.2 r‖ * (|cubeFreq L p.1 j| * ‖u.hat p.1 r‖) * ‖g.hat (p.1 + p.2) j‖ =
      (|cubeFreq L p.1 j| * ‖u.hat p.1 r‖) * ‖v.hat p.2 r‖ * ‖g.hat (p.1 + p.2) j‖ by ring]
  have hsum_b : ∀ (j r : Fin 3),
      Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
        v.hat p.2 r * u.hat p.1 j *
          starRingEnd ℂ
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (p.1 + p.2)) := by
    intro j r
    refine Summable.of_norm_bounded (summable_tripleCross_atom1 hL u v g j r r j) fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, TauCeti.PDE.norm_fourierDerivCoeff]
    change ‖v.hat p.2 r‖ * ‖u.hat p.1 j‖ *
      (|cubeFreq L (p.1 + p.2) j| * ‖g.hat (p.1 + p.2) r‖) ≤
      ‖u.hat p.1 j‖ * ‖v.hat p.2 r‖ *
        (|cubeFreq L (p.1 + p.2) j| * ‖g.hat (p.1 + p.2) r‖)
    linarith [show ‖v.hat p.2 r‖ * ‖u.hat p.1 j‖ *
      (|cubeFreq L (p.1 + p.2) j| * ‖g.hat (p.1 + p.2) r‖) =
      ‖u.hat p.1 j‖ * ‖v.hat p.2 r‖ *
        (|cubeFreq L (p.1 + p.2) j| * ‖g.hat (p.1 + p.2) r‖) by ring]
  have hint_eq : ∀ (j r : Fin 3),
      ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        vCompPhys hL v r x *
          (duCompPhys hL u j r x * uCompPhys L g j x -
            uCompPhys L u j x * duCompPhys hL g j r x) =
      L ^ 3 * (∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
        (v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j) -
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j
              (fun m ↦ g.hat m r) (p.1 + p.2)))).re := by
    intro j r
    have hp1 := memLp_mul_uCompPhys hL (hdu_lp u j r) g j
    have hp2' : MemLp (fun x ↦ uCompPhys L u j x * duCompPhys hL g j r x) 2
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := by
      simpa only [mul_comm] using memLp_mul_uCompPhys hL (hdu_lp g j r) u j
    have hsplit : (fun x ↦ vCompPhys hL v r x *
          (duCompPhys hL u j r x * uCompPhys L g j x -
            uCompPhys L u j x * duCompPhys hL g j r x)) =
        fun x ↦ vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x) -
          vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x) := by
      ext x; ring
    have hint1 : Integrable
        (fun x ↦ vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x))
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      (hv_lp r).integrable_mul hp1
    have hint2 : Integrable
        (fun x ↦ vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x))
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      (hv_lp r).integrable_mul hp2'
    rw [hsplit, integral_sub hint1 hint2]
    have hs1 :=
      (TauCeti.PDE.hasSum_re_prod_perFourierCoeff hL hL (half_pos hL) (hv_lp r) hp1).tsum_eq
    have hs2 :=
      (TauCeti.PDE.hasSum_re_prod_perFourierCoeff hL hL (half_pos hL) (hv_lp r) hp2').tsum_eq
    rw [hvol_inv] at hs1 hs2
    have hi1 : ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x) =
        L ^ 3 * (∑' n : TauCeti.PDE.Mode3,
          (starRingEnd ℂ (TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) n) *
            TauCeti.PDE.perFourierCoeff L L (L / 2)
              (fun x ↦ duCompPhys hL u j r x * uCompPhys L g j x) n).re) := by
      calc _ = L ^ 3 * ((L ^ 3)⁻¹ * _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hL3_ne, one_mul]
        _ = _ := by rw [← hs1]
    have hi2 : ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x) =
        L ^ 3 * (∑' n : TauCeti.PDE.Mode3,
          (starRingEnd ℂ (TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) n) *
            TauCeti.PDE.perFourierCoeff L L (L / 2)
              (fun x ↦ uCompPhys L u j x * duCompPhys hL g j r x) n).re) := by
      calc _ = L ^ 3 * ((L ^ 3)⁻¹ * _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hL3_ne, one_mul]
        _ = _ := by rw [← hs2]
    have hfc1 : ∀ n : TauCeti.PDE.Mode3,
        starRingEnd ℂ (TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) n) *
          TauCeti.PDE.perFourierCoeff L L (L / 2)
            (fun x ↦ duCompPhys hL u j r x * uCompPhys L g j x) n =
        v.hat (-n) r * TauCeti.PDE.fourierConv
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r))
          (fun m ↦ g.hat m j) n := fun n ↦ by
      rw [vCompPhys_perFourierCoeff, ← v.herm n r,
        TauCeti.PDE.perFourierCoeff_mul_of_h2 hL hL (half_pos hL) (hdu_lp u j r)
          (hw_props g j).1 (hw_props g j).2.1 n]
      congr 1
      simp only [TauCeti.PDE.fourierConv_def, duCompPhys_perFourierCoeff, (hw_props g j).2.2]
    have hfc2 : ∀ n : TauCeti.PDE.Mode3,
        starRingEnd ℂ (TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) n) *
          TauCeti.PDE.perFourierCoeff L L (L / 2)
            (fun x ↦ uCompPhys L u j x * duCompPhys hL g j r x) n =
        v.hat (-n) r * TauCeti.PDE.fourierConv
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r))
          (fun m ↦ u.hat m j) n := fun n ↦ by
      have hcomm : (fun x ↦ uCompPhys L u j x * duCompPhys hL g j r x) =
          fun x ↦ duCompPhys hL g j r x * uCompPhys L u j x := funext fun _ ↦ mul_comm _ _
      rw [vCompPhys_perFourierCoeff, ← v.herm n r, hcomm,
        TauCeti.PDE.perFourierCoeff_mul_of_h2 hL hL (half_pos hL) (hdu_lp g j r)
          (hw_props u j).1 (hw_props u j).2.1 n]
      congr 1
      simp only [TauCeti.PDE.fourierConv_def, duCompPhys_perFourierCoeff, (hw_props u j).2.2]
    simp_rw [hfc1] at hi1
    simp_rw [hfc2] at hi2
    have ha_eq : (∑' n : TauCeti.PDE.Mode3, (v.hat (-n) r *
          TauCeti.PDE.fourierConv
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r))
            (fun m ↦ g.hat m j) n).re) =
        (∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
          v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j)).re := by
      rw [← (Equiv.neg TauCeti.PDE.Mode3).tsum_eq (fun n ↦ (v.hat (-n) r *
            TauCeti.PDE.fourierConv
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r))
              (fun m ↦ g.hat m j) n).re)]
      simp only [Equiv.neg_apply]
      have h1 : (∑' n : TauCeti.PDE.Mode3, (v.hat (-(-n)) r *
            TauCeti.PDE.fourierConv
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r))
              (fun m ↦ g.hat m j) (-n)).re) =
          ∑' n : TauCeti.PDE.Mode3, (∑' m : TauCeti.PDE.Mode3,
            v.hat n r *
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) m) *
              starRingEnd ℂ (g.hat (m + n) j)).re := by
        refine tsum_congr fun n ↦ ?_
        simp only [neg_neg, TauCeti.PDE.fourierConv_def, ← tsum_mul_left]
        congr 1; refine tsum_congr fun m ↦ ?_
        have hsub : -n - m = -(m + n) := by ext i; simp; ring
        rw [hsub, g.herm (m + n) j]; ring
      rw [h1]
      have hsum_a_swap : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
          v.hat q.1 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) q.2) *
            starRingEnd ℂ (g.hat (q.2 + q.1) j) :=
        (Equiv.prodComm TauCeti.PDE.Mode3 TauCeti.PDE.Mode3).summable_iff.mpr (hsum_a j r)
      have houter_a := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsum_a_swap.norm
      have hinner_a : ∀ n : TauCeti.PDE.Mode3, Summable fun m : TauCeti.PDE.Mode3 ↦
          v.hat n r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) m) *
            starRingEnd ℂ (g.hat (m + n) j) :=
        fun n ↦ hsum_a_swap.comp_injective (i := fun m ↦ (n, m)) fun _ _ h ↦ (Prod.mk.inj h).2
      have htsum_outer_a : Summable fun n : TauCeti.PDE.Mode3 ↦ ∑' m : TauCeti.PDE.Mode3,
          v.hat n r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) m) *
            starRingEnd ℂ (g.hat (m + n) j) :=
        Summable.of_norm_bounded houter_a.2 fun n ↦ norm_tsum_le_tsum_norm (houter_a.1 n)
      simp_rw [← Complex.reCLM_apply]
      rw [← Complex.reCLM.map_tsum htsum_outer_a]
      congr 1
      rw [← hsum_a_swap.tsum_prod' hinner_a]
      exact (Equiv.prodComm TauCeti.PDE.Mode3 TauCeti.PDE.Mode3).tsum_eq
        (fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
          v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j))
    have hb_eq : (∑' n : TauCeti.PDE.Mode3, (v.hat (-n) r *
          TauCeti.PDE.fourierConv
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r))
            (fun m ↦ u.hat m j) n).re) =
        (∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j
              (fun m ↦ g.hat m r) (p.1 + p.2))).re := by
      rw [← (Equiv.neg TauCeti.PDE.Mode3).tsum_eq (fun n ↦ (v.hat (-n) r *
            TauCeti.PDE.fourierConv
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r))
              (fun m ↦ u.hat m j) n).re)]
      simp only [Equiv.neg_apply]
      have h1 : (∑' n : TauCeti.PDE.Mode3, (v.hat (-(-n)) r *
            TauCeti.PDE.fourierConv
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r))
              (fun m ↦ u.hat m j) (-n)).re) =
          ∑' n : TauCeti.PDE.Mode3, (∑' m : TauCeti.PDE.Mode3,
            v.hat n r * u.hat m j *
              starRingEnd ℂ
                (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun k ↦ g.hat k r) (m + n))).re := by
        refine tsum_congr fun n ↦ ?_
        simp only [neg_neg, TauCeti.PDE.fourierConv_def, ← tsum_mul_left]
        congr 1
        let e_m : TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 :=
          ⟨fun m ↦ -(m + n), fun m ↦ -(m + n),
            fun m ↦ by ext i; simp [add_assoc], fun m ↦ by ext i; simp [add_assoc]⟩
        rw [← e_m.tsum_eq]
        refine tsum_congr fun m ↦ ?_
        have hsub : -n - -(m + n) = m := by ext i; simp
        have hherm := (TauCeti.PDE.fourierDerivCoeff_herm (L₁ := L) (L₂ := L) (h := L / 2)
          j (a := fun k ↦ g.hat k r) (fun k ↦ g.herm k r) (m + n)).symm
        simp only [e_m, Equiv.coe_fn_mk, hsub, hherm]
        ring
      rw [h1]
      have hsum_b_swap : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
          v.hat q.1 r * u.hat q.2 j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (q.2 + q.1)) :=
        (Equiv.prodComm TauCeti.PDE.Mode3 TauCeti.PDE.Mode3).summable_iff.mpr (hsum_b j r)
      have houter_b := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsum_b_swap.norm
      have hinner_b : ∀ n : TauCeti.PDE.Mode3, Summable fun m : TauCeti.PDE.Mode3 ↦
          v.hat n r * u.hat m j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun k ↦ g.hat k r) (m + n)) :=
        fun n ↦ hsum_b_swap.comp_injective (i := fun m ↦ (n, m)) fun _ _ h ↦ (Prod.mk.inj h).2
      have htsum_outer_b : Summable fun n : TauCeti.PDE.Mode3 ↦ ∑' m : TauCeti.PDE.Mode3,
          v.hat n r * u.hat m j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun k ↦ g.hat k r) (m + n)) :=
        Summable.of_norm_bounded houter_b.2 fun n ↦ norm_tsum_le_tsum_norm (houter_b.1 n)
      simp_rw [← Complex.reCLM_apply]
      rw [← Complex.reCLM.map_tsum htsum_outer_b]
      congr 1
      rw [← hsum_b_swap.tsum_prod' hinner_b]
      exact (Equiv.prodComm TauCeti.PDE.Mode3 TauCeti.PDE.Mode3).tsum_eq
        (fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (p.1 + p.2)))
    rw [hi1, hi2, ha_eq, hb_eq, ← mul_sub, ← Complex.sub_re,
      ← (hsum_a j r).tsum_sub (hsum_b j r)]
  simp_rw [hint_eq, ← Finset.mul_sum]
  change innerModesH L (lerayProjModes (rotConvModes L u.hat v.hat)) (g.embed hL zero_le_two) = _
  rw [innerModesH_lerayProjModes_eq hL, innerModesH_def]
  congr 1
  let e : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ≃ TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.1 + p.2, p.1),
      fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hprod : Summable fun q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
      tripleCrossTerm L u v g (q.2, q.1 - q.2) := by
    change Summable (tripleCrossTerm L u v g ∘ e)
    exact e.summable_iff.mpr (summable_tripleCrossTerm hL u v g)
  have h1_s : ∀ k, Summable fun m ↦ tripleCrossTerm L u v g (m, k - m) :=
    fun k ↦ hprod.comp_injective (i := fun m ↦ (k, m)) fun _ _ h ↦ (Prod.mk.inj h).2
  have houter := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod.norm
  have hsum_k : Summable fun k : TauCeti.PDE.Mode3 ↦
      ∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v g (m, k - m) :=
    Summable.of_norm_bounded houter.2 fun k ↦ norm_tsum_le_tsum_norm (houter.1 k)
  have hpt : (fun k : TauCeti.PDE.Mode3 ↦ modeVecInner (rotConvModes L u.hat v.hat k)
      ((g.embed hL zero_le_two).hat k)) =
      fun k ↦ (∑' m : TauCeti.PDE.Mode3, tripleCrossTerm L u v g (m, k - m)).re := funext fun k ↦
    modeVecInner_rotConvModes_eq_tsum hL u v g k
  simp_rw [hpt, ← Complex.reCLM_apply]
  have he_sum : (∑' q : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
      tripleCrossTerm L u v g (q.2, q.1 - q.2)) =
      ∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3, tripleCrossTerm L u v g p :=
    e.tsum_eq (tripleCrossTerm L u v g)
  rw [← Complex.reCLM.map_tsum hsum_k, ← hprod.tsum_prod' h1_s, he_sum]
  have hterm_sum : ∀ j r : Fin 3,
      Summable fun p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3 ↦
        v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j) -
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (p.1 + p.2)) :=
    fun j r ↦ (hsum_a j r).sub (hsum_b j r)
  have htsum_swap :
      (∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3, tripleCrossTerm L u v g p) =
      ∑ j : Fin 3, ∑ r : Fin 3, ∑' p : TauCeti.PDE.Mode3 × TauCeti.PDE.Mode3,
        (v.hat p.2 r *
            (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r) p.1) *
            starRingEnd ℂ (g.hat (p.1 + p.2) j) -
          v.hat p.2 r * u.hat p.1 j *
            starRingEnd ℂ
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ g.hat m r) (p.1 + p.2))) := by
    simp_rw [tripleCrossTerm_eq_ibp_sum]
    rw [Summable.tsum_finsetSum (fun j _ ↦ summable_sum fun r _ ↦ hterm_sum j r)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Summable.tsum_finsetSum fun r _ ↦ hterm_sum j r
  simp_rw [Complex.reCLM_apply]
  rw [htsum_swap, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]

end Papers.arxiv_2409_03042
