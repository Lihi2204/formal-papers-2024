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

public import Papers.arxiv_2409_03042.ReferenceEstimates

/-!
# Long-Time Synchronization Error for the Simplified Bardina CDA Model

This module formalizes `Theorem \ref{teoBardina}` (`09-03.tex:455-534`) of `arXiv:2409.03042v1`,
establishing exponential synchronization up to an explicit parameter-mismatch error proportional
to $|\beta^2 - \alpha^2|^2 / \beta^2$ between a reference solution $u$ of the 3D simplified
Bardina model `\eqref{Bardina1Leray}` and an assimilated solution $w$ of `\eqref{Bardina1LerayCDA}`
driven by linear observational interpolant measurements $I_h$.

## Main declarations

* `Papers.«arxiv-2409.03042».bardinaErrorConstM2`: asymptotic parameter-mismatch error constant
  $M_2$ (`09-03.tex:469`, `528`).
* `Papers.«arxiv-2409.03042».bardina_cda_long_time_error`: exponential decay and asymptotic
  error bound for $\|w(t) - u(t)\|^2 + \beta^2 \|\nabla (w(t) - u(t))\|^2$ (`\eqref{error}`,
  `09-03.tex:464-465`).

## Source correspondence

* `Theorem \ref{teoBardina}` (`09-03.tex:455-471`): `bardinaErrorConstM2`,
  `bardina_cda_long_time_error`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

/-- Asymptotic parameter-mismatch error constant $M_2$ in `Theorem \ref{teoBardina}`
(`09-03.tex:469`, `528`, with the $\alpha^8$ denominator and distributed forcing factor):
$M_2 = \frac{7 M_1}{\alpha^2} + \frac{81}{256}\frac{c^{16} M_1^5}{\nu^8 \alpha^8 \lambda_1} +
\left(\frac{3}{\nu^2 \lambda_1} + \frac{13}{2\nu^2 \lambda_1^2 \alpha^2}\right) F_\infty^2$. -/
@[expose] def bardinaErrorConstM2 (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) : ℝ :=
  (7 * refBoundM1 L ν α hL u₀ F_sq) / α ^ 2 +
    (81 / 256 : ℝ) * ((gnConst ^ 16 * refBoundM1 L ν α hL u₀ F_sq ^ 5) /
      (ν ^ 8 * α ^ 8 * lambda1 L)) +
    (3 / (ν ^ 2 * lambda1 L) + (13 / 2 : ℝ) / (ν ^ 2 * lambda1 L ^ 2 * α ^ 2)) * F_sq

theorem bardinaErrorConstM2_def (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) :
    bardinaErrorConstM2 L ν α F_sq hL u₀ =
      (7 * refBoundM1 L ν α hL u₀ F_sq) / α ^ 2 +
        (81 / 256 : ℝ) * ((gnConst ^ 16 * refBoundM1 L ν α hL u₀ F_sq ^ 5) /
          (ν ^ 8 * α ^ 8 * lambda1 L)) +
        (3 / (ν ^ 2 * lambda1 L) + (13 / 2 : ℝ) / (ν ^ 2 * lambda1 L ^ 2 * α ^ 2)) * F_sq := rfl

private theorem normHSq_stokesOp_eq_normDASq (L : ℝ) (g : VVelField L 2) :
    normHSq L (stokesOp L g) = normDASq L g := by
  rw [normHSq_def, normSobolevSq_def, normDASq_def, normSobolevSq_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [Real.rpow_zero, one_mul, Real.rpow_two, stokesOp_hat, modeVecNormSq_def,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

private theorem bardina_diff_energy_identity {L ν α β η : ℝ} (hL : 0 < L)
    (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
    (u w : VVelField L 2) (u_t w_t f : VVelField L 0)
    (hpde_u : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBModes L u.hat u.hat k j = f.hat k j)
    (hpde_w : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * w_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * w.hat k j +
        bilinearBModes L w.hat w.hat k j =
        f.hat k j - (η : ℂ) * lerayProjModes (I_h w - I_h u).hat k j) :
    innerH L (w_t - u_t) ((w - u).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t - u_t) (stokesOp L (w - u)) +
      ν * (normVSq L ((w - u).embed hL one_le_two) + β ^ 2 * normDASq L (w - u)) =
      (α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L (w - u)) -
        ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L (w - u)) -
        innerModesH L (bilinearBModes L (w - u).hat u.hat) ((w - u).embed hL zero_le_two) -
        η * innerH L (I_h (w - u) - (w - u).embed hL zero_le_two) ((w - u).embed hL zero_le_two) -
        η * normHSq L ((w - u).embed hL zero_le_two) := by
  set g : VVelField L 2 := w - u
  set g_t : VVelField L 0 := w_t - u_t
  have hbilin : bilinearBModes L w.hat w.hat - bilinearBModes L u.hat u.hat =
      bilinearBModes L w.hat g.hat + bilinearBModes L g.hat u.hat := by
    have h1 := bilinearBModes_sub_right_VVel hL w w u
    have h2 := bilinearBModes_sub_left_VVel hL w u u
    dsimp only [g]
    calc bilinearBModes L w.hat w.hat - bilinearBModes L u.hat u.hat
        = (bilinearBModes L w.hat w.hat - bilinearBModes L w.hat u.hat) +
            (bilinearBModes L w.hat u.hat - bilinearBModes L u.hat u.hat) := by
            ext k j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      _ = bilinearBModes L w.hat (w - u).hat + bilinearBModes L (w - u).hat u.hat := by
          rw [← h1, ← h2]
  have hmode : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * g_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * g.hat k j +
        (bilinearBModes L w.hat g.hat k j + bilinearBModes L g.hat u.hat k j) =
      (((β ^ 2 - α ^ 2) * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j) -
        ((ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2 : ℝ) : ℂ) * u.hat k j -
        (η : ℂ) * lerayProjModes (I_h g).hat k j := fun k j ↦ by
    have hsub := congrArg₂ (· - ·) (hpde_w k j) (hpde_u k j)
    have hb_kj := congrFun (congrFun hbilin k) j
    simp only [Pi.sub_apply, Pi.add_apply] at hb_kj
    have hIh_lin : I_h w - I_h u = I_h g := by
      dsimp only [g]; rw [map_sub]
    rw [hIh_lin] at hsub
    have hgt : g_t.hat k j = w_t.hat k j - u_t.hat k j := rfl
    have hg : g.hat k j = w.hat k j - u.hat k j := rfl
    rw [hgt, hg]
    push_cast at hsub ⊢
    linear_combination hsub - hb_kj
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      modeVecInner (g_t.hat k) (g.hat k) +
        β ^ 2 * (cubeFreqSq L k * modeVecInner (g_t.hat k) (g.hat k)) +
        ν * (cubeFreqSq L k * modeVecNormSq (g.hat k)) +
        ν * β ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k)) +
        modeVecInner (bilinearBModes L w.hat g.hat k) (g.hat k) +
        modeVecInner (bilinearBModes L g.hat u.hat k) (g.hat k) =
      (α ^ 2 - β ^ 2) * (cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k)) -
        ν * (β ^ 2 - α ^ 2) * (cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k)) -
        η * modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := fun k ↦ by
    simp only [modeVecInner_def, modeVecNormSq_def]
    have hsum : ∀ j : Fin 3,
        (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re +
          β ^ 2 * (cubeFreqSq L k * (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re) +
          ν * (cubeFreqSq L k * ‖g.hat k j‖ ^ 2) +
          ν * β ^ 2 * (cubeFreqSq L k ^ 2 * ‖g.hat k j‖ ^ 2) +
          (bilinearBModes L w.hat g.hat k j * starRingEnd ℂ (g.hat k j)).re +
          (bilinearBModes L g.hat u.hat k j * starRingEnd ℂ (g.hat k j)).re =
        (α ^ 2 - β ^ 2) * (cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (g.hat k j)).re) -
          ν * (β ^ 2 - α ^ 2) * (cubeFreqSq L k ^ 2 * (u.hat k j * starRingEnd ℂ (g.hat k j)).re) -
          η * (lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re := fun j ↦ by
      have hm := congrArg (fun z : ℂ ↦ (z * starRingEnd ℂ (g.hat k j)).re) (hmode k j)
      simp only [add_mul, sub_mul, Complex.add_re, Complex.sub_re] at hm
      have h1 : (((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * g_t.hat k j *
          starRingEnd ℂ (g.hat k j)).re =
          (1 + β ^ 2 * cubeFreqSq L k) * (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have h2 : (((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * g.hat k j *
          starRingEnd ℂ (g.hat k j)).re =
          (ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k)) * ‖g.hat k j‖ ^ 2 := by
        rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      have h3 : (((β ^ 2 * cubeFreqSq L k - α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j) *
          starRingEnd ℂ (g.hat k j)).re =
          -((β ^ 2 - α ^ 2) * cubeFreqSq L k) * (u_t.hat k j * starRingEnd ℂ (g.hat k j)).re := by
        have ha : (((β ^ 2 * cubeFreqSq L k - α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j) *
            starRingEnd ℂ (g.hat k j)) =
            (-((β ^ 2 - α ^ 2) * cubeFreqSq L k) : ℝ) *
              (u_t.hat k j * starRingEnd ℂ (g.hat k j)) := by push_cast; ring
        rw [ha, Complex.re_ofReal_mul]
      have h4 : (((ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2 : ℝ) : ℂ) * u.hat k j *
          starRingEnd ℂ (g.hat k j)).re =
          (ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2) *
            (u.hat k j * starRingEnd ℂ (g.hat k j)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have h5 : ((η : ℂ) * lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re =
          η * (lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [h1, h2, h3, h4, h5] at hm
      linarith
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsum j
  have hembed0 : (g.embed hL zero_le_two).hat = g.hat := by ext k j; rfl
  have hembed1 : (g.embed hL one_le_two).hat = g.hat := by ext k j; rfl
  have hs_gt : Summable fun k ↦ modeVecInner (g_t.hat k) (g.hat k) := by
    have h := summable_innerSobolev g_t (g.embed hL zero_le_two)
    simpa only [Real.rpow_zero, one_mul, hembed0] using h
  have hs_gtA : Summable fun k ↦ β ^ 2 * (cubeFreqSq L k * modeVecInner (g_t.hat k) (g.hat k)) := by
    have h := (summable_innerSobolev g_t (stokesOp L g)).mul_left (β ^ 2)
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_zero, one_mul, modeVecInner_def, stokesOp_hat, map_mul,
      Complex.conj_ofReal]
    have hm : ∀ j : Fin 3, (g_t.hat k j * ((cubeFreqSq L k : ℂ) *
        starRingEnd ℂ (g.hat k j))).re =
        cubeFreqSq L k * (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re := fun j ↦ by
      have ha : g_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
          (cubeFreqSq L k : ℂ) * (g_t.hat k j * starRingEnd ℂ (g.hat k j)) := by ring
      rw [ha, Complex.re_ofReal_mul]
    simp_rw [hm, ← Finset.mul_sum]
  have hs_gV : Summable fun k ↦ ν * (cubeFreqSq L k * modeVecNormSq (g.hat k)) := by
    have h := ((g.embed hL one_le_two).summable_sobolev).mul_left ν
    simpa only [Real.rpow_one, hembed1] using h
  have hs_gDA : Summable fun k ↦ ν * β ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k)) := by
    have h := g.summable_sobolev.mul_left (ν * β ^ 2)
    simpa only [Real.rpow_two] using h
  have hs_utA : Summable fun k ↦
      (α ^ 2 - β ^ 2) * (cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k)) := by
    have h := (summable_innerSobolev u_t (stokesOp L g)).mul_left (α ^ 2 - β ^ 2)
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_zero, one_mul, modeVecInner_def, stokesOp_hat, map_mul,
      Complex.conj_ofReal]
    have hm : ∀ j : Fin 3, (u_t.hat k j * ((cubeFreqSq L k : ℂ) *
        starRingEnd ℂ (g.hat k j))).re =
        cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (g.hat k j)).re := fun j ↦ by
      have ha : u_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
          (cubeFreqSq L k : ℂ) * (u_t.hat k j * starRingEnd ℂ (g.hat k j)) := by ring
      rw [ha, Complex.re_ofReal_mul]
    simp_rw [hm, ← Finset.mul_sum]
  have hs_uA : Summable fun k ↦
      ν * (β ^ 2 - α ^ 2) * (cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k)) := by
    have h := (summable_innerSobolev (stokesOp L u) (stokesOp L g)).mul_left (ν * (β ^ 2 - α ^ 2))
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_zero, one_mul, modeVecInner_def, stokesOp_hat, map_mul,
      Complex.conj_ofReal]
    have hm : ∀ j : Fin 3, ((cubeFreqSq L k : ℂ) * u.hat k j *
        ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j))).re =
        cubeFreqSq L k ^ 2 * (u.hat k j * starRingEnd ℂ (g.hat k j)).re := fun j ↦ by
      have ha : (cubeFreqSq L k : ℂ) * u.hat k j *
          ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
          ((cubeFreqSq L k ^ 2 : ℝ) : ℂ) * (u.hat k j * starRingEnd ℂ (g.hat k j)) := by
        push_cast; ring
      rw [ha, Complex.re_ofReal_mul]
    simp_rw [hm, ← Finset.mul_sum]
  have hs_Ih : Summable fun k ↦ η * modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := by
    have h := (summable_innerSobolev (I_h g) (g.embed hL zero_le_two)).mul_left η
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_zero, one_mul, hembed0]
    by_cases hk : k = 0
    · subst hk; simp [g.zero_mean, modeVecInner_def]
    · congr 1
      simp only [modeVecInner_def, lerayProjModes_def, hk, ↓reduceIte, sub_mul, Complex.sub_re,
        Finset.sum_sub_distrib]
      suffices hzero : ∑ j : Fin 3,
          (((∑ l : Fin 3, (I_h g).hat k l * (k l : ℂ)) /
            ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) *
            (k j : ℂ) * starRingEnd ℂ (g.hat k j)).re = 0 by linarith
      have hdiv : ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (g.hat k j) = 0 := by
        have hd := congrArg (starRingEnd ℂ) (g.div_free k)
        simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero, cubeFreq_eq] at hd
        have hfac : ∀ j : Fin 3,
            ((2 * Real.pi * (k j : ℝ) / L : ℝ) : ℂ) * starRingEnd ℂ (g.hat k j) =
              ((2 * Real.pi / L : ℝ) : ℂ) * ((k j : ℂ) * starRingEnd ℂ (g.hat k j)) := fun j ↦ by
          push_cast; ring
        simp_rw [hfac, ← Finset.mul_sum] at hd
        have hpi : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; have := Real.pi_pos; positivity
        exact (mul_eq_zero.mp hd).resolve_left hpi
      set c : ℂ := (∑ l : Fin 3, (I_h g).hat k l * (k l : ℂ)) /
        ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)
      have hsum : ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (g.hat k j) = 0 := by
        calc ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (g.hat k j)
            = c * ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (g.hat k j) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hdiv, mul_zero]
      rw [← Complex.re_sum, hsum, Complex.zero_re]
  have hs_B : Summable fun k ↦
      modeVecInner (bilinearBModes L w.hat g.hat k) (g.hat k) +
        modeVecInner (bilinearBModes L g.hat u.hat k) (g.hat k) := by
    have hsub := ((hs_utA.sub hs_uA).sub hs_Ih).sub (((hs_gt.add hs_gtA).add hs_gV).add hs_gDA)
    refine Summable.congr hsub fun k ↦ ?_
    linarith [hpt k]
  have hs_Bgu : Summable fun k ↦ modeVecInner (bilinearBModes L g.hat u.hat k) (g.hat k) := by
    set C0 := (∑ l : Fin 3, ∑' m, ‖g.hat m l‖ ^ 2) +
      ∑ l : Fin 3, ∑ j : Fin 3, ∑' m,
        ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    have hB_norm : ∀ k : TauCeti.PDE.Mode3,
        modeVecNormSq (bilinearBModes L g.hat u.hat k) ≤ (2 * C0) ^ 2 := by
      intro k
      have hconv_le : ∀ j : Fin 3, ‖convectModes L g.hat u.hat k j‖ ≤ C0 := fun j ↦ by
        rw [convectModes_def]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ l : Fin 3,
            ‖TauCeti.PDE.fourierConv (fun m ↦ g.hat m l)
              (fun m ↦ Complex.I * (cubeFreq L m l : ℂ) * u.hat m j) k‖ ≤
            (∑' m, ‖g.hat m l‖ ^ 2) +
              ∑' m, ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2 := fun l ↦ by
          rw [TauCeti.PDE.fourierConv_def]
          have ha : Summable fun m ↦ ‖g.hat m l‖ ^ 2 := by
            have hs := (g.embed hL zero_le_two).summable_sobolev
            simp only [Real.rpow_zero, one_mul] at hs
            refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
            rw [modeVecNormSq_def]
            simp only [VVelField.embed_hat]
            exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖g.hat m i‖) (Finset.mem_univ l)
          have hb : Summable fun m ↦
              ‖Complex.I * (cubeFreq L (k - m) l : ℂ) * u.hat (k - m) j‖ ^ 2 := by
            have hs := (u.embed hL one_le_two).summable_sobolev
            simp only [Real.rpow_one] at hs
            have hs' : Summable fun m ↦
                ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2 := by
              refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
              refine mul_le_mul ?_ ?_ (sq_nonneg _) (cubeFreqSq_nonneg L m)
              · rw [cubeFreqSq_eq]
                exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (cubeFreq L m i))
                  (Finset.mem_univ l)
              · rw [modeVecNormSq_def]
                simp only [VVelField.embed_hat]
                exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u.hat m i‖) (Finset.mem_univ j)
            exact (Equiv.subLeft k).summable_iff.mpr hs'
          have hab : Summable fun m ↦
              ‖g.hat m l * (Complex.I * (cubeFreq L (k - m) l : ℂ) * u.hat (k - m) j)‖ := by
            refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (ha.add hb)
            rw [norm_mul]; nlinarith [sq_nonneg (‖g.hat m l‖ -
              ‖Complex.I * (cubeFreq L (k - m) l : ℂ) * u.hat (k - m) j‖)]
          refine (norm_tsum_le_tsum_norm hab).trans ?_
          have hts := hab.tsum_le_tsum (fun m ↦ by
            rw [norm_mul]; nlinarith [sq_nonneg (‖g.hat m l‖ -
              ‖Complex.I * (cubeFreq L (k - m) l : ℂ) * u.hat (k - m) j‖)]) (ha.add hb)
          rw [ha.tsum_add hb] at hts
          have hshift : (∑' m, ‖Complex.I * (cubeFreq L (k - m) l : ℂ) * u.hat (k - m) j‖ ^ 2) =
              ∑' m, ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2 :=
            (Equiv.subLeft k).tsum_eq
              (fun m ↦ ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2)
          linarith
        calc ∑ l : Fin 3,
              ‖TauCeti.PDE.fourierConv (fun m ↦ g.hat m l)
                (fun m ↦ Complex.I * (cubeFreq L m l : ℂ) * u.hat m j) k‖
            ≤ ∑ l : Fin 3, ((∑' m, ‖g.hat m l‖ ^ 2) +
                ∑' m, ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2) :=
              Finset.sum_le_sum fun l _ ↦ hterm l
          _ ≤ C0 := by
              dsimp only [C0]
              rw [Finset.sum_add_distrib]
              have hsum_le :
                  (∑ l : Fin 3, ∑' m, ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2) ≤
                  ∑ l : Fin 3, ∑ i : Fin 3, ∑' m,
                    ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m i‖ ^ 2 :=
                Finset.sum_le_sum fun l _ ↦
                  Finset.single_le_sum
                    (fun i _ ↦ tsum_nonneg fun m ↦
                      sq_nonneg ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m i‖)
                    (Finset.mem_univ j)
              linarith
      by_cases hk : k = 0
      · subst hk
        simp only [bilinearBModes_def, lerayProjModes_def, ↓reduceIte, modeVecNormSq_def,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity
      · have hproj : modeVecNormSq (lerayProjModes (convectModes L g.hat u.hat) k) ≤
            modeVecNormSq (convectModes L g.hat u.hat k) := by
          have hex : ∃ l : Fin 3, k l ≠ 0 := by
            by_contra hall; push Not at hall; exact hk (funext hall)
          obtain ⟨l₀, hl₀⟩ := hex
          have hpos : 0 < ∑ l : Fin 3, (k l : ℝ) ^ 2 := by
            refine lt_of_lt_of_le ?_
              (Finset.single_le_sum (fun l _ ↦ sq_nonneg (k l : ℝ)) (Finset.mem_univ l₀))
            exact sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hl₀)
          set v := convectModes L g.hat u.hat k
          set d : ℂ := ∑ l : Fin 3, v l * (k l : ℂ)
          set s : ℝ := ∑ l : Fin 3, (k l : ℝ) ^ 2
          have hsum_id : ∑ j : Fin 3,
              ‖v j - (d / (s : ℂ)) * (k j : ℂ)‖ ^ 2 =
              (∑ j : Fin 3, ‖v j‖ ^ 2) - Complex.normSq d / s := by
            have hpt_norm : ∀ j : Fin 3,
                ‖v j - (d / (s : ℂ)) * (k j : ℂ)‖ ^ 2 =
                  ‖v j‖ ^ 2 - 2 * (v j * starRingEnd ℂ ((d / (s : ℂ)) * (k j : ℂ))).re +
                    ‖(d / (s : ℂ)) * (k j : ℂ)‖ ^ 2 := fun j ↦ by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
                Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
              ring
            simp_rw [hpt_norm]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hcross : ∑ j : Fin 3,
                (v j * starRingEnd ℂ ((d / (s : ℂ)) * (k j : ℂ))).re =
                Complex.normSq d / s := by
              have h1 : ∀ j : Fin 3,
                  (v j * starRingEnd ℂ ((d / (s : ℂ)) * (k j : ℂ))).re =
                  ((starRingEnd ℂ d / (s : ℂ)) * (v j * (k j : ℂ))).re := fun j ↦ by
                congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, map_intCast]; ring
              simp_rw [h1, ← Complex.re_sum, ← Finset.mul_sum]
              change ((starRingEnd ℂ d / (s : ℂ)) * d).re = Complex.normSq d / s
              have h2 : (starRingEnd ℂ d / (s : ℂ)) * d =
                  ((Complex.normSq d / s : ℝ) : ℂ) := by
                rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.normSq_eq_norm_sq,
                  Complex.ofReal_div, Complex.ofReal_pow]
              rw [h2, Complex.ofReal_re]
            have hquad : ∑ j : Fin 3, ‖(d / (s : ℂ)) * (k j : ℂ)‖ ^ 2 =
                Complex.normSq d / s := by
              have h1 : ∀ j : Fin 3, ‖(d / (s : ℂ)) * (k j : ℂ)‖ ^ 2 =
                  (Complex.normSq d / s ^ 2) * (k j : ℝ) ^ 2 := fun j ↦ by
                rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hpos, Complex.norm_intCast, mul_pow, div_pow,
                  sq_abs, Complex.normSq_eq_norm_sq]
              simp_rw [h1, ← Finset.mul_sum]
              change (Complex.normSq d / s ^ 2) * s = Complex.normSq d / s
              field_simp [hpos.ne']
            rw [hcross, hquad]; ring
          have hnn : 0 ≤ Complex.normSq d / s := div_nonneg (Complex.normSq_nonneg d) hpos.le
          simp only [modeVecNormSq_def, lerayProjModes_def, hk, ↓reduceIte]
          linarith [hsum_id]
        have hv_sum : modeVecNormSq (convectModes L g.hat u.hat k) ≤ 3 * C0 ^ 2 := by
          simp only [modeVecNormSq_def]
          have h3 : ∑ _j : Fin 3, C0 ^ 2 = 3 * C0 ^ 2 := by simp
          linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hconv_le j) 2]
        rw [bilinearBModes_def]
        nlinarith [sq_nonneg C0]
    exact summable_modeVecInner_of_bounded hL (by positivity)
      (bilinearBModes L g.hat u.hat) hB_norm g
  have hs_Bwg : Summable fun k ↦ modeVecInner (bilinearBModes L w.hat g.hat k) (g.hat k) := by
    have hsub := hs_B.sub hs_Bgu
    refine Summable.congr hsub fun k ↦ by ring
  have htsum := congrArg tsum (funext hpt)
  rw [((((hs_gt.add hs_gtA).add hs_gV).add hs_gDA).add hs_Bwg).tsum_add hs_Bgu,
    (((hs_gt.add hs_gtA).add hs_gV).add hs_gDA).tsum_add hs_Bwg,
    ((hs_gt.add hs_gtA).add hs_gV).tsum_add hs_gDA,
    (hs_gt.add hs_gtA).tsum_add hs_gV, hs_gt.tsum_add hs_gtA,
    (hs_utA.sub hs_uA).tsum_sub hs_Ih, hs_utA.tsum_sub hs_uA] at htsum
  have hskew_w : ∑' k, modeVecInner (bilinearBModes L w.hat g.hat k) (g.hat k) = 0 := by
    have h0 := bilinearBModes_skew hL w g
    rw [innerModesH_def] at h0
    have heq : (fun k ↦ modeVecInner (bilinearBModes L w.hat g.hat k)
        ((g.embed hL zero_le_two).hat k)) =
        (fun k ↦ modeVecInner (bilinearBModes L w.hat g.hat k) (g.hat k)) := by
      ext k; rw [hembed0]
    rw [heq] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hL.ne')
  rw [hskew_w, add_zero, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at htsum
  have hgt_eq : innerH L g_t (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (g_t.hat k) (g.hat k) := by
    simp [innerH_def, innerSobolev_def, hembed0]
  have hgtA_eq : innerH L g_t (stokesOp L g) =
      L ^ 3 * ∑' k, cubeFreqSq L k * modeVecInner (g_t.hat k) (g.hat k) := by
    simp only [innerH_def, innerSobolev_def, Real.rpow_zero, one_mul, modeVecInner_def,
      stokesOp_hat, map_mul, Complex.conj_ofReal]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : g_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
        (cubeFreqSq L k : ℂ) * (g_t.hat k j * starRingEnd ℂ (g.hat k j)) := by ring
    rw [ha, Complex.re_ofReal_mul]
  have hgV_eq : normVSq L (g.embed hL one_le_two) =
      L ^ 3 * ∑' k, cubeFreqSq L k * modeVecNormSq (g.hat k) := by
    simp [normVSq_def, normSobolevSq_def, hembed1]
  have hgDA_eq : normDASq L g =
      L ^ 3 * ∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) := by
    simp [normDASq_def, normSobolevSq_def]
  have hutA_eq : innerH L u_t (stokesOp L g) =
      L ^ 3 * ∑' k, cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k) := by
    simp only [innerH_def, innerSobolev_def, Real.rpow_zero, one_mul, modeVecInner_def,
      stokesOp_hat, map_mul, Complex.conj_ofReal]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : u_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
        (cubeFreqSq L k : ℂ) * (u_t.hat k j * starRingEnd ℂ (g.hat k j)) := by ring
    rw [ha, Complex.re_ofReal_mul]
  have huA_eq : innerH L (stokesOp L u) (stokesOp L g) =
      L ^ 3 * ∑' k, cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k) := by
    simp only [innerH_def, innerSobolev_def, Real.rpow_zero, one_mul, modeVecInner_def,
      stokesOp_hat, map_mul, Complex.conj_ofReal]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : (cubeFreqSq L k : ℂ) * u.hat k j *
        ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
        ((cubeFreqSq L k ^ 2 : ℝ) : ℂ) * (u.hat k j * starRingEnd ℂ (g.hat k j)) := by
      push_cast; ring
    rw [ha, Complex.re_ofReal_mul]
  have hBgu_eq : innerModesH L (bilinearBModes L g.hat u.hat) (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (bilinearBModes L g.hat u.hat k) (g.hat k) := by
    simp [innerModesH_def, hembed0]
  have hIh_eq : innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
      normHSq L (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := by
    have h1 := innerModesH_lerayProjModes_eq hL (I_h g).hat (g.embed hL zero_le_two)
    have h2 : innerModesH L (I_h g).hat (g.embed hL zero_le_two) =
        innerH L (I_h g) (g.embed hL zero_le_two) := by
      simp [innerModesH_def, innerH_def, innerSobolev_def]
    have h3 : innerH L (I_h g) (g.embed hL zero_le_two) =
        innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
          normHSq L (g.embed hL zero_le_two) := by
      have ha : I_h g = (I_h g - g.embed hL zero_le_two) + g.embed hL zero_le_two := by abel
      calc innerH L (I_h g) (g.embed hL zero_le_two)
          = innerH L ((I_h g - g.embed hL zero_le_two) + g.embed hL zero_le_two)
              (g.embed hL zero_le_two) := by conv_lhs => rw [ha]
        _ = innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
              innerH L (g.embed hL zero_le_two) (g.embed hL zero_le_two) :=
            innerSobolev_add_left L 0 _ _ _
        _ = innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
              normHSq L (g.embed hL zero_le_two) := by
            rw [normHSq_def]; exact congrArg _ (innerSobolev_self L 0 _)
    rw [← h3, ← h2, ← h1, innerModesH_def, hembed0]
  rw [hgt_eq, hgtA_eq, hgV_eq, hgDA_eq, hutA_eq, huA_eq, hBgu_eq]
  have hmul := congrArg (fun x : ℝ ↦ L ^ 3 * x) htsum
  have hIh_scaled := congrArg (fun x : ℝ ↦ η * x) hIh_eq
  have hIh_dist1 : η * (innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
      normHSq L (g.embed hL zero_le_two)) =
      η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
        η * normHSq L (g.embed hL zero_le_two) := by ring
  have hIh_dist2 : η * (L ^ 3 * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) =
      L ^ 3 * (η * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) := by ring
  linarith

private theorem bardina_diff_pointwise_step {L ν α β η c₁ c₂ h M1 : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β) (_hM1_nn : 0 ≤ M1)
    (hIh : IsInterpolantApprox L c₁ c₂ h I_h)
    (hη : (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) < η)
    (hh1 : 2 * η * c₁ * h ^ 2 < ν)
    (hh2 : 2 * η * c₂ * h ^ 4 < ν * β ^ 2)
    (u w : VVelField L 2) (u_t w_t f : VVelField L 0)
    (hU1 : normVSq L (u.embed hL one_le_two) ≤ M1 / α ^ 2)
    (hpde_u : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBModes L u.hat u.hat k j = f.hat k j)
    (hpde_w : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * w_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * w.hat k j +
        bilinearBModes L w.hat w.hat k j =
        f.hat k j - (η : ℂ) * lerayProjModes (I_h w - I_h u).hat k j) :
    2 * (innerH L (w_t - u_t) ((w - u).embed hL zero_le_two) +
        β ^ 2 * innerH L (w_t - u_t) (stokesOp L (w - u))) +
      (lambda1 L * ν / 2) *
        (normHSq L ((w - u).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((w - u).embed hL one_le_two)) ≤
    2 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
      ((1 / ν) * normHSq L u_t + ν * normDASq L u) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hc_pos : 0 < gnConst := gnConst_pos
  have hη_pos : 0 < η := by
    have hnn : 0 ≤ (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) := by positivity
    linarith
  have hid := bardina_diff_energy_identity hL I_h u w u_t w_t f hpde_u hpde_w
  set g : VVelField L 2 := w - u
  set E₀ := normHSq L (g.embed hL zero_le_two)
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  set U₁ := normVSq L (u.embed hL one_le_two)
  have hE₀ : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hE₁ : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hU₁_nn : 0 ≤ U₁ := normVSq_nonneg hL.le _
  have hstokes_g : normHSq L (stokesOp L g) = E₂ := normHSq_stokesOp_eq_normDASq L g
  have hstokes_u : normHSq L (stokesOp L u) = normDASq L u := normHSq_stokesOp_eq_normDASq L u
  -- Term 1: `|(α^2 - β^2) (u_t, A g)|`
  have ht1 : (α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g) ≤
      (ν * β ^ 2 / 4) * E₂ + (|β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t := by
    have hcs := abs_innerSobolev_le hL.le 0 u_t (stokesOp L g)
    rw [← normHSq_def, ← normHSq_def, hstokes_g] at hcs
    have habs : |(α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g)| ≤
        |β ^ 2 - α ^ 2| * (Real.sqrt (normHSq L u_t) * Real.sqrt E₂) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    set A1 := |β ^ 2 - α ^ 2| * Real.sqrt (normHSq L u_t)
    set B1 := Real.sqrt E₂
    have hA1 : 0 ≤ A1 := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hB1 : 0 ≤ B1 := Real.sqrt_nonneg _
    have hden1 : 0 < ν * β ^ 2 := mul_pos hν (sq_pos_of_ne_zero hβ.ne')
    have hy1 : A1 * B1 ≤ (1 / (ν * β ^ 2)) * A1 ^ 2 + (ν * β ^ 2 / 4) * B1 ^ 2 := by
      have hsq : 0 ≤ ((1 / Real.sqrt (ν * β ^ 2)) * A1 - Real.sqrt (ν * β ^ 2 / 4) * B1) ^ 2 :=
        sq_nonneg _
      have h1 : (1 / Real.sqrt (ν * β ^ 2)) ^ 2 = 1 / (ν * β ^ 2) := by
        rw [one_div, inv_pow, Real.sq_sqrt hden1.le, one_div]
      have h2 : Real.sqrt (ν * β ^ 2 / 4) ^ 2 = ν * β ^ 2 / 4 :=
        Real.sq_sqrt (by positivity)
      have h3 : 2 * ((1 / Real.sqrt (ν * β ^ 2)) * A1) * (Real.sqrt (ν * β ^ 2 / 4) * B1) =
          A1 * B1 := by
        have hrt : Real.sqrt (ν * β ^ 2 / 4) = Real.sqrt (ν * β ^ 2) / 2 := by
          rw [Real.sqrt_div hden1.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hrt]
        have hne : Real.sqrt (ν * β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden1).ne'
        calc 2 * ((1 / Real.sqrt (ν * β ^ 2)) * A1) * (Real.sqrt (ν * β ^ 2) / 2 * B1)
            = ((1 / Real.sqrt (ν * β ^ 2)) * Real.sqrt (ν * β ^ 2)) * (A1 * B1) := by ring
          _ = A1 * B1 := by rw [one_div_mul_cancel hne, one_mul]
      have hexp : ((1 / Real.sqrt (ν * β ^ 2)) * A1 - Real.sqrt (ν * β ^ 2 / 4) * B1) ^ 2 =
          (1 / Real.sqrt (ν * β ^ 2)) ^ 2 * A1 ^ 2 -
            2 * ((1 / Real.sqrt (ν * β ^ 2)) * A1) * (Real.sqrt (ν * β ^ 2 / 4) * B1) +
            Real.sqrt (ν * β ^ 2 / 4) ^ 2 * B1 ^ 2 := by ring
      rw [h1, h2, h3] at hexp
      linarith
    have hA1sq : (1 / (ν * β ^ 2)) * A1 ^ 2 =
        (|β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t := by
      dsimp only [A1]; rw [mul_pow, Real.sq_sqrt (normHSq_nonneg hL.le _)]; ring
    have hB1sq : (ν * β ^ 2 / 4) * B1 ^ 2 = (ν * β ^ 2 / 4) * E₂ := by
      dsimp only [B1]; rw [Real.sq_sqrt hE₂]
    linarith [le_abs_self ((α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g))]
  -- Term 2: `|-ν (β^2 - α^2) (A u, A g)|`
  have ht2 : -(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g)) ≤
      (ν * β ^ 2 / 4) * E₂ + (ν / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2 := by
    have hcs := abs_innerSobolev_le hL.le 0 (stokesOp L u) (stokesOp L g)
    rw [← normHSq_def, ← normHSq_def, hstokes_u, hstokes_g] at hcs
    have habs : |-(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g))| ≤
        ν * (|β ^ 2 - α ^ 2| * Real.sqrt (normDASq L u) * Real.sqrt E₂) := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hν, innerH_def]
      calc ν * |β ^ 2 - α ^ 2| * |innerSobolev L 0 (stokesOp L u) (stokesOp L g)|
          ≤ ν * |β ^ 2 - α ^ 2| * (Real.sqrt (normDASq L u) * Real.sqrt E₂) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ν * (|β ^ 2 - α ^ 2| * Real.sqrt (normDASq L u) * Real.sqrt E₂) := by ring
    set A2 := |β ^ 2 - α ^ 2| * Real.sqrt (normDASq L u)
    set B2 := Real.sqrt E₂
    have hy2 : A2 * B2 ≤ (1 / β ^ 2) * A2 ^ 2 + (β ^ 2 / 4) * B2 ^ 2 := by
      have hsq : 0 ≤ ((1 / β) * A2 - (β / 2) * B2) ^ 2 := sq_nonneg _
      have hexp : ((1 / β) * A2 - (β / 2) * B2) ^ 2 =
          (1 / β ^ 2) * A2 ^ 2 - ((1 / β) * β) * (A2 * B2) + (β ^ 2 / 4) * B2 ^ 2 := by ring
      rw [one_div_mul_cancel hβ.ne', one_mul] at hexp
      linarith
    have hA2sq : (1 / β ^ 2) * A2 ^ 2 = (1 / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2 := by
      dsimp only [A2]; rw [mul_pow, Real.sq_sqrt (normDASq_nonneg hL.le _)]; ring
    have hB2sq : (β ^ 2 / 4) * B2 ^ 2 = (β ^ 2 / 4) * E₂ := by
      dsimp only [B2]; rw [Real.sq_sqrt hE₂]
    have hAB2 : A2 * B2 ≤ (1 / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2 + (β ^ 2 / 4) * E₂ := by
      linarith [hy2, hA2sq, hB2sq]
    have hmul := mul_le_mul_of_nonneg_left hAB2 hν.le
    have hdist : ν * ((1 / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2 + (β ^ 2 / 4) * E₂) =
        (ν * β ^ 2 / 4) * E₂ + (ν / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2 := by ring
    linarith [le_abs_self (-(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g)))]
  -- Term 3: `|-(B(g, u), g)|` via Gagliardo–Nirenberg and weighted Young
  have ht3 : -innerModesH L (bilinearBModes L g.hat u.hat) (g.embed hL zero_le_two) ≤
      (ν / 2) * E₁ + (gnConst ^ 4 / 32) * ((3 / ν) ^ 3) * E₀ * U₁ ^ 2 := by
    have hgn := abs_innerModesH_bilinearB_bound hL g u
    set X := ((2 / 3 : ℝ) * ν * E₁) ^ (3 / 4 : ℝ)
    set Y := (gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt U₁) /
      ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ)
    have hX_nn : 0 ≤ X := Real.rpow_nonneg (by positivity) _
    have hY_nn : 0 ≤ Y := div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    have hw := Real.geom_mean_le_arith_mean2_weighted
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (Real.rpow_nonneg hX_nn (4 / 3 : ℝ)) (Real.rpow_nonneg hY_nn 4)
      (by norm_num)
    have hXr1 : (X ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = X := by
      rw [← Real.rpow_mul hX_nn]; norm_num
    have hYr1 : (Y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = Y := by
      rw [← Real.rpow_mul hY_nn]; norm_num
    have hX43 : X ^ (4 / 3 : ℝ) = (2 / 3 : ℝ) * ν * E₁ := by
      dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hY4 : Y ^ (4 : ℝ) = (gnConst ^ 4 * E₀ * U₁ ^ 2) / ((2 / 3 : ℝ) * ν) ^ 3 := by
      dsimp only [Y]
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)]
      have hnum : (gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt U₁) ^ (4 : ℝ) =
          gnConst ^ 4 * E₀ * U₁ ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hs0 : (Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = E₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
          norm_num
          exact Real.sq_sqrt hE₀
        have hs1 : Real.sqrt U₁ ^ (4 : ℕ) = U₁ ^ 2 := by
          calc Real.sqrt U₁ ^ (4 : ℕ) = (Real.sqrt U₁ ^ 2) ^ 2 := by ring
            _ = U₁ ^ 2 := by rw [Real.sq_sqrt hU₁_nn]
        calc (gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt U₁) ^ (4 : ℕ)
            = gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) *
                Real.sqrt U₁ ^ (4 : ℕ) := by ring
          _ = gnConst ^ 4 * E₀ * U₁ ^ 2 := by rw [hs0, hs1]
      have hden : (((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = ((2 / 3 : ℝ) * ν) ^ 3 := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [hnum, hden]
    have hprod_eq : X * Y =
        gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt E₁ ^ (3 / 2 : ℝ) * Real.sqrt U₁ := by
      dsimp only [X, Y]
      rw [Real.mul_rpow (by positivity) hE₁]
      have hne : ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hE1_rpow : E₁ ^ (3 / 4 : ℝ) = Real.sqrt E₁ ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE₁]; norm_num
      rw [hE1_rpow]
      calc ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ) * Real.sqrt E₁ ^ (3 / 2 : ℝ) *
            (gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt U₁ /
              ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ))
          = (gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt U₁ /
              ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ)) * ((2 / 3 : ℝ) * ν) ^ (3 / 4 : ℝ) *
              Real.sqrt E₁ ^ (3 / 2 : ℝ) := by ring
        _ = gnConst * Real.sqrt E₀ ^ (1 / 2 : ℝ) * Real.sqrt E₁ ^ (3 / 2 : ℝ) *
              Real.sqrt U₁ := by
            rw [div_mul_cancel₀ _ hne]; ring
    rw [hXr1, hYr1, hprod_eq, hX43, hY4] at hw
    have hrhs : (3 / 4 : ℝ) * ((2 / 3 : ℝ) * ν * E₁) +
        (1 / 4 : ℝ) * ((gnConst ^ 4 * E₀ * U₁ ^ 2) / ((2 / 3 : ℝ) * ν) ^ 3) =
        (ν / 2) * E₁ + (gnConst ^ 4 / 32) * ((3 / ν) ^ 3) * E₀ * U₁ ^ 2 := by
      field_simp [hν.ne']; ring
    linarith [neg_le_abs (innerModesH L (bilinearBModes L g.hat u.hat) (g.embed hL zero_le_two))]
  -- Term 4: `-η (I_h g - g, g)`
  have ht4 : -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)) ≤
      (η * c₁ * h ^ 2 / 2) * E₁ + (η * c₂ * h ^ 4 / 2) * E₂ + (η / 2) * E₀ := by
    have hcs := abs_innerSobolev_le hL.le 0
      (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)
    rw [← normHSq_def, ← normHSq_def] at hcs
    have ham : Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two)) * Real.sqrt E₀ ≤
        normHSq L (I_h g - g.embed hL zero_le_two) / 2 + E₀ / 2 := by
      have hsq : 0 ≤ (Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two)) - Real.sqrt E₀) ^ 2 :=
        sq_nonneg _
      have ha2 := Real.sq_sqrt (normHSq_nonneg hL.le (I_h g - g.embed hL zero_le_two))
      have hb2 := Real.sq_sqrt hE₀
      nlinarith
    have hip := hIh.2.2.2 hL g
    have h1 : -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)) ≤
        η * |innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| := by
      calc -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two))
          ≤ |η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| :=
            neg_le_abs _
        _ = η * |innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| := by
            rw [abs_mul, abs_of_pos hη_pos]
    have h3 : normHSq L (I_h g - g.embed hL zero_le_two) / 2 + E₀ / 2 ≤
        (c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂) / 2 + E₀ / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left (hcs.trans (ham.trans h3)) hη_pos.le
    rw [← innerH_def] at h2
    have hdist : η * ((c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂) / 2 + E₀ / 2) =
        (η * c₁ * h ^ 2 / 2) * E₁ + (η * c₂ * h ^ 4 / 2) * E₂ + (η / 2) * E₀ := by ring
    linarith
  -- Combine into `09-03.tex:499-508`
  have hU1_sq : U₁ ^ 2 ≤ M1 ^ 2 / α ^ 4 := by
    calc U₁ ^ 2 ≤ (M1 / α ^ 2) ^ 2 := pow_le_pow_left₀ hU₁_nn hU1 2
      _ = M1 ^ 2 / α ^ 4 := by ring
  have hnonlin_drop : ((gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * U₁ ^ 2 - η) * E₀ ≤ 0 := by
    have hcoeff : (gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * U₁ ^ 2 ≤ η := by
      have h1 : (gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * U₁ ^ 2 ≤
          (gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) :=
        mul_le_mul_of_nonneg_left hU1_sq (by positivity)
      have h2 : (gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) ≤
          (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) := by
        have : 0 ≤ (gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (M1 ^ 2 / α ^ 4) := by positivity
        linarith
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hE₀
  have hp1 := poincare_H_le_V hL (g.embed hL one_le_two)
  have heq_g : (g.embed hL one_le_two).embed hL zero_le_one = g.embed hL zero_le_two := by
    ext k j; rfl
  rw [heq_g] at hp1
  have hp2 := poincare_V_le_DA hL g
  have hpoin1 : lambda1 L * E₀ ≤ E₁ := by
    have := mul_le_mul_of_nonneg_left hp1 hlam.le
    rwa [mul_inv_cancel_left₀ hlam.ne'] at this
  have hpoin2 : lambda1 L * E₁ ≤ E₂ := by
    have := mul_le_mul_of_nonneg_left hp2 hlam.le
    rwa [mul_inv_cancel_left₀ hlam.ne'] at this
  have hdiss_V : (lambda1 L * ν / 2) * E₀ ≤ (ν - η * c₁ * h ^ 2) * E₁ := by
    have h1 : (lambda1 L * ν / 2) * E₀ = (ν / 2) * (lambda1 L * E₀) := by ring
    have h2 : (ν / 2) * (lambda1 L * E₀) ≤ (ν / 2) * E₁ :=
      mul_le_mul_of_nonneg_left hpoin1 (by positivity)
    have h3 : (ν / 2) * E₁ ≤ (ν - η * c₁ * h ^ 2) * E₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hE₁
    linarith
  have hdiss_DA : (lambda1 L * ν / 2) * (β ^ 2 * E₁) ≤ (β ^ 2 * ν - η * c₂ * h ^ 4) * E₂ := by
    have h1 : (lambda1 L * ν / 2) * (β ^ 2 * E₁) = (β ^ 2 * ν / 2) * (lambda1 L * E₁) := by ring
    have h2 : (β ^ 2 * ν / 2) * (lambda1 L * E₁) ≤ (β ^ 2 * ν / 2) * E₂ :=
      mul_le_mul_of_nonneg_left hpoin2 (by positivity)
    have h3 : (β ^ 2 * ν / 2) * E₂ ≤ (β ^ 2 * ν - η * c₂ * h ^ 4) * E₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hE₂
    linarith
  have hrhs_eq :
      2 * ((|β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t +
        (ν / β ^ 2) * normDASq L u * |β ^ 2 - α ^ 2| ^ 2) =
      2 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * ((1 / ν) * normHSq L u_t + ν * normDASq L u) := by
    field_simp [hν.ne', hβ.ne']
  linarith

/-- `Theorem \ref{teoBardina}` (`09-03.tex:455-471`, `\eqref{error}`): exponential synchronization
up to the explicit parameter-mismatch error proportional to $|\beta^2 - \alpha^2|^2 / \beta^2$
between a reference solution $u$ of `\eqref{Bardina1Leray}` and an assimilated solution $w$ of
`\eqref{Bardina1LerayCDA}`. -/
theorem bardina_cda_long_time_error {L ν α β η c₁ c₂ h F_sq : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β)
    (hIh : IsInterpolantApprox L c₁ c₂ h I_h)
    (hf : IsForceBound L f F_sq)
    {u₀ w₀ : VVelField L 2}
    (hη : (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (refBoundM1 L ν α hL u₀ F_sq ^ 2 / α ^ 4) < η)
    (hh1 : 2 * η * c₁ * h ^ 2 < ν)
    (hh2 : 2 * η * c₂ * h ^ 4 < ν * β ^ 2)
    {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    {w : ℝ → VVelField L 2} {w_t : ℝ → VVelField L 0}
    (hsol_u : IsBardinaSol L ν α u₀ f u u_t)
    (hsol_w : IsBardinaCDASol L ν β η I_h w₀ f u w w_t) :
    ∀ t ≥ 0,
      normHSq L ((w t - u t).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((w t - u t).embed hL one_le_two) ≤
        Real.exp (-(lambda1 L * ν / 2) * t) *
          (normHSq L ((w₀ - u₀).embed hL zero_le_two) +
            β ^ 2 * normVSq L ((w₀ - u₀).embed hL one_le_two)) +
        ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * bardinaErrorConstM2 L ν α F_sq hL u₀) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne'
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.ne'
  set M1 := refBoundM1 L ν α hL u₀ F_sq
  have hM1_nn : 0 ≤ M1 := refBoundM1_nonneg hL u₀ hf.1
  set M2 := bardinaErrorConstM2 L ν α F_sq hL u₀
  have hM2_nn : 0 ≤ M2 := by
    dsimp only [M2, bardinaErrorConstM2]
    have := gnConst_pos; have := hf.1; positivity
  set C : ℝ := lambda1 L * ν / 2
  set T : ℝ := (lambda1 L * ν)⁻¹
  have hC : 0 < C := by positivity
  have hT : 0 < T := inv_pos.mpr (mul_pos hlam hν)
  set κ : ℝ := 2 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2)
  have hκ_nn : 0 ≤ κ := by positivity
  set M : ℝ := κ * M2
  have hM_nn : 0 ≤ M := mul_nonneg hκ_nn hM2_nn
  let ξ : ℝ → ℝ := fun s ↦
    normHSq L ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * normVSq L ((w s - u s).embed hL one_le_two)
  let ξ' : ℝ → ℝ := fun s ↦
    2 * (innerH L (w_t s - u_t s) ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t s - u_t s) (stokesOp L (w s - u s)))
  let γ : ℝ → ℝ := fun s ↦ κ * ((1 / ν) * normHSq L (u_t s) + ν * normDASq L (u s))
  have hM1_bound := bardina_energy_le_M1 hL hν hf hsol_u
  have hgron := gronwall_integral_bound (t₀ := 0) hC hM_nn hT
    (ξ := ξ) (ξ' := ξ') (β := γ)
    (fun s hs ↦ hsol_w.diff_deriv hL hsol_u.mode_deriv s hs)
    (fun a b ha hab ↦ hsol_w.diff_deriv_int hL hsol_u.mode_deriv a b ha hab)
    (fun s _ ↦ by
      dsimp only [γ]
      have h1 := normHSq_nonneg hL.le (u_t s)
      have h2 := normDASq_nonneg hL.le (u s)
      positivity)
    (fun a b ha hab ↦
      (((hsol_u.ut_int a b ha hab).const_mul (1 / ν)).add
        ((hsol_u.da_int a b ha hab).const_mul ν)).const_mul κ)
    (fun s hs ↦ ?_)
    (fun s hs ↦ ?_)
  · intro t ht
    have h1 := hgron t ht
    have hξ0 : ξ 0 = normHSq L ((w₀ - u₀).embed hL zero_le_two) +
        β ^ 2 * normVSq L ((w₀ - u₀).embed hL one_le_two) := by
      dsimp only [ξ]; rw [hsol_w.init, hsol_u.init]
    have hCT : C * T = 1 / 2 := by
      dsimp only [C, T]; field_simp [hlam.ne', hν.ne']
    have h2CT : 2 * C * T = 1 := by linarith
    have hexp : -C * (t - 0) = -(lambda1 L * ν / 2) * t := by
      dsimp only [C]; ring
    rw [hξ0, h2CT, hCT, hexp] at h1
    have hM_eq : M * (Real.exp 1 / (Real.exp (1 / 2 : ℝ) - 1)) =
        ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * M2) := by
      dsimp only [M, κ]; ring
    linarith
  · have hut_int := bardina_time_deriv_integral_bound hL hν hα.ne' hf hsol_u hs hT
    have hda_le := bardina_da_integral_bound hL hν hα.ne' hf hsol_u hs hT
    have hle_s : s ≤ s + T := by linarith
    have hint_γ : (∫ r in s..(s + T), γ r) =
        κ * ((1 / ν) * (∫ r in s..(s + T), normHSq L (u_t r)) +
          ν * (∫ r in s..(s + T), normDASq L (u r))) := by
      dsimp only [γ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((hsol_u.ut_int s (s + T) hs hle_s).const_mul (1 / ν))
          ((hsol_u.da_int s (s + T) hs hle_s).const_mul ν),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_γ]
    refine mul_le_mul_of_nonneg_left ?_ hκ_nn
    have hsum_le :
        (1 / ν) * (∫ r in s..(s + T), normHSq L (u_t r)) +
          ν * (∫ r in s..(s + T), normDASq L (u r)) ≤
        (1 / ν) * ((6 * M1 * ν) / α ^ 2 +
          (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5 * T) / (ν ^ 6 * α ^ 8)) +
          3 * T * (1 + 2 / (α ^ 2 * lambda1 L)) * F_sq) +
        ν * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hut_int (by positivity))
        (mul_le_mul_of_nonneg_left hda_le hν.le)
    have hm1_le : (13 / 2 : ℝ) * M1 / α ^ 2 ≤ 7 * M1 / α ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hα2.le
    have halg :
        (1 / ν) * ((6 * M1 * ν) / α ^ 2 +
          (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5 * T) / (ν ^ 6 * α ^ 8)) +
          3 * T * (1 + 2 / (α ^ 2 * lambda1 L)) * F_sq) +
        ν * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq)) ≤ M2 := by
      have heq :
          (1 / ν) * ((6 * M1 * ν) / α ^ 2 +
            (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5 * T) / (ν ^ 6 * α ^ 8)) +
            3 * T * (1 + 2 / (α ^ 2 * lambda1 L)) * F_sq) +
          ν * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq)) =
          (13 / 2 : ℝ) * M1 / α ^ 2 +
            (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5) / (ν ^ 8 * α ^ 8 * lambda1 L)) +
            (3 / (ν ^ 2 * lambda1 L) + (13 / 2 : ℝ) / (ν ^ 2 * lambda1 L ^ 2 * α ^ 2)) * F_sq := by
        dsimp only [T]
        field_simp [hν.ne', hα2.ne', hlam.ne']
        ring
      rw [heq, show M2 = (7 * M1) / α ^ 2 +
          (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5) / (ν ^ 8 * α ^ 8 * lambda1 L)) +
          (3 / (ν ^ 2 * lambda1 L) + (13 / 2 : ℝ) / (ν ^ 2 * lambda1 L ^ 2 * α ^ 2)) * F_sq from
        rfl]
      linarith
    exact hsum_le.trans halg
  · have hU1 : normVSq L ((u s).embed hL one_le_two) ≤ M1 / α ^ 2 := by
      rw [le_div_iff₀ hα2]
      have hE := hM1_bound s hs
      have h0 := normHSq_nonneg hL.le ((u s).embed hL zero_le_two)
      nlinarith
    exact bardina_diff_pointwise_step hL hν hα hβ hM1_nn hIh hη hh1 hh2
      (u s) (w s) (u_t s) (w_t s) (f s) hU1
      (hsol_u.pde_mode s hs) (hsol_w.pde_mode s hs)

end Papers.arxiv_2409_03042
