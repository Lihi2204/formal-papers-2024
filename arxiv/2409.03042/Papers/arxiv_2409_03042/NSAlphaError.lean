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
import Papers.arxiv_2409_03042.ModelSolutions

/-!
# Long-Time Synchronization Error for the Navier–Stokes-$\alpha$ CDA Model

This module formalizes `Theorem \ref{teoNSalpha}` (`09-03.tex:536-687`) of `arXiv:2409.03042v1`,
establishing exponential synchronization up to an explicit parameter-mismatch error proportional
to $|\beta^2 - \alpha^2|^2 / \beta^2$ between a reference solution $u$ of the 3D
Navier–Stokes-$\alpha$ model `\eqref{NSalpha1Leray}` and an assimilated solution $w$ of
`\eqref{NSalpha1LerayCDA}` driven by linear observational interpolant measurements $I_h$. It also
provides an explicit non-vacuity witness (`joint_hypotheses_inhabited`) showing joint satisfiability
of the parameter regimes for both `Theorem \ref{teoBardina}` and `Theorem \ref{teoNSalpha}`.

## Main declarations

* `Papers.«arxiv-2409.03042».nsAlphaErrorConstM3`: asymptotic parameter-mismatch error constant
  $M_3$ (`09-03.tex:550-552`, `682-684`).
* `Papers.«arxiv-2409.03042».nsAlpha_cda_long_time_error`: exponential decay and asymptotic error
  bound for $\|w(t) - u(t)\|^2 + \beta^2 \|\nabla (w(t) - u(t))\|^2$ (`\eqref{teo22}`,
  `09-03.tex:544-547`).
* `Papers.«arxiv-2409.03042».joint_hypotheses_inhabited`: joint satisfiability witness for all
  parameter, interpolant, forcing, and solution hypotheses of `Theorem \ref{teoBardina}` and
  `Theorem \ref{teoNSalpha}`.

## Source correspondence

* `Theorem \ref{teoNSalpha}` (`09-03.tex:536-554`): `nsAlphaErrorConstM3`,
  `nsAlpha_cda_long_time_error`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

/-- Asymptotic parameter-mismatch error constant $M_3$ in `Theorem \ref{teoNSalpha}`
(`09-03.tex:550-552`), with $c = \mathrm{gnConst}$:
$M_3 = \frac{4}{\nu}\left[\frac{6}{\alpha^2}\left(\nu^2 +
\frac{c^4 M_1}{\lambda_1^{1/2}\alpha^2}\right)
\left(\frac{M_1}{\nu} + \frac{1}{\nu^3\lambda_1^2}F_\infty^2\right) +
\frac{3 c^4 M_1^2}{\alpha^6 \nu \lambda_1^{3/2}} + \frac{3}{\nu \lambda_1} F_\infty^2\right] +
\frac{4\nu}{\alpha^2}\left(\frac{M_1}{\nu} + \frac{1}{\nu^3 \lambda_1^2} F_\infty^2\right) +
\frac{2 c^4 M_1}{\nu \alpha^4 \lambda_1^{1/2}}
\left(\frac{M_1}{\nu} + \frac{1}{\nu^3 \lambda_1^2} F_\infty^2\right)$. -/
@[expose] def nsAlphaErrorConstM3 (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) : ℝ :=
  (4 / ν) * ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq) /
      (Real.sqrt (lambda1 L) * α ^ 2)) *
    (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq) +
    (3 * gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq ^ 2) /
      (α ^ 6 * ν * Real.sqrt (lambda1 L) * lambda1 L) +
    (3 / (ν * lambda1 L)) * F_sq) +
  (4 * ν / α ^ 2) *
    (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq) +
  (2 * gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq) /
    (ν * α ^ 4 * Real.sqrt (lambda1 L)) *
    (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq)

theorem nsAlphaErrorConstM3_def (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) :
    nsAlphaErrorConstM3 L ν α F_sq hL u₀ =
      (4 / ν) * ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq) /
          (Real.sqrt (lambda1 L) * α ^ 2)) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq) +
        (3 * gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq ^ 2) /
          (α ^ 6 * ν * Real.sqrt (lambda1 L) * lambda1 L) +
        (3 / (ν * lambda1 L)) * F_sq) +
      (4 * ν / α ^ 2) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq) +
      (2 * gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq) /
        (ν * α ^ 4 * Real.sqrt (lambda1 L)) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (1 / (ν ^ 3 * lambda1 L ^ 2)) * F_sq) := rfl

private theorem normHSq_stokesOp_eq_normDASq_ns (L : ℝ) (g : VVelField L 2) :
    normHSq L (stokesOp L g) = normDASq L g := by
  rw [normHSq_def, normSobolevSq_def, normDASq_def, normSobolevSq_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [Real.rpow_zero, one_mul, Real.rpow_two, stokesOp_hat, modeVecNormSq_def,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

private theorem nsAlpha_diff_energy_identity {L ν α β η : ℝ} (hL : 0 < L)
    (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
    (u w : VVelField L 2) (u_t w_t f : VVelField L 0)
    (hpde_u : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBTildeModes L u.hat
          ((u.embed hL zero_le_two) + α ^ 2 • stokesOp L u).hat k j = f.hat k j)
    (hpde_w : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * w_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * w.hat k j +
        bilinearBTildeModes L w.hat
          ((w.embed hL zero_le_two) + β ^ 2 • stokesOp L w).hat k j =
        f.hat k j -
          ((η * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) *
            lerayProjModes (I_h w - I_h u).hat k j) :
    innerH L (w_t - u_t) ((w - u).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t - u_t) (stokesOp L (w - u)) +
      ν * (normVSq L ((w - u).embed hL one_le_two) + β ^ 2 * normDASq L (w - u)) =
      (α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L (w - u)) -
        ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L (w - u)) -
        innerModesH L (bilinearBTildeModes L u.hat (w - u).hat)
          ((w - u).embed hL zero_le_two) -
        β ^ 2 * innerModesH L (bilinearBTildeModes L u.hat (stokesOp L (w - u)).hat)
          ((w - u).embed hL zero_le_two) -
        (β ^ 2 - α ^ 2) * innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
          ((w - u).embed hL zero_le_two) -
        η * innerH L (I_h (w - u) - (w - u).embed hL zero_le_two) ((w - u).embed hL zero_le_two) -
        η * normHSq L ((w - u).embed hL zero_le_two) -
        η * β ^ 2 * innerH L (I_h (w - u) - (w - u).embed hL zero_le_two) (stokesOp L (w - u)) -
        η * β ^ 2 * normVSq L ((w - u).embed hL one_le_two) := by
  set g : VVelField L 2 := w - u
  set g_t : VVelField L 0 := w_t - u_t
  set v : VVelField L 0 := (u.embed hL zero_le_two) + α ^ 2 • stokesOp L u
  set z : VVelField L 0 := (w.embed hL zero_le_two) + β ^ 2 • stokesOp L w
  have hzv : z - v = (g.embed hL zero_le_two) + β ^ 2 • stokesOp L g +
      (β ^ 2 - α ^ 2) • stokesOp L u := by
    ext k j
    simp only [z, v, g, VVelField.sub_hat, VVelField.add_hat, VVelField.smul_hat,
      VVelField.embed_hat, stokesOp_hat]
    push_cast; ring
  have hbilin : bilinearBTildeModes L w.hat z.hat - bilinearBTildeModes L u.hat v.hat =
      bilinearBTildeModes L g.hat z.hat +
        bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat +
        β ^ 2 • bilinearBTildeModes L u.hat (stokesOp L g).hat +
        (β ^ 2 - α ^ 2) • bilinearBTildeModes L u.hat (stokesOp L u).hat := by
    have h1 := bilinearBTildeModes_add_left_VVel hL g u z
    have hg_wu : g + u = w := by ext k j; simp [g]
    rw [hg_wu] at h1
    have h2 := bilinearBTildeModes_sub_right_VVel hL u z v
    have h3 := bilinearBTildeModes_add_right_VVel hL u
      ((g.embed hL zero_le_two) + β ^ 2 • stokesOp L g) ((β ^ 2 - α ^ 2) • stokesOp L u)
    have h4 := bilinearBTildeModes_add_right_VVel hL u
      (g.embed hL zero_le_two) (β ^ 2 • stokesOp L g)
    have h5 := bilinearBTildeModes_smul_right_VVel L (β ^ 2) u (stokesOp L g)
    have h6 := bilinearBTildeModes_smul_right_VVel L (β ^ 2 - α ^ 2) u (stokesOp L u)
    rw [hzv, h3, h4, h5, h6] at h2
    ext k j
    have h1_kj := congrFun (congrFun h1 k) j
    have h2_kj := congrFun (congrFun h2 k) j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul] at h1_kj h2_kj ⊢
    linear_combination h1_kj - h2_kj
  set N_rhs : TauCeti.PDE.Mode3 → Fin 3 → ℂ :=
    bilinearBTildeModes L g.hat z.hat +
      bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat +
      β ^ 2 • bilinearBTildeModes L u.hat (stokesOp L g).hat +
      (β ^ 2 - α ^ 2) • bilinearBTildeModes L u.hat (stokesOp L u).hat
  have hmode : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * g_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * g.hat k j +
        N_rhs k j =
      (((β ^ 2 - α ^ 2) * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j) -
        ((ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2 : ℝ) : ℂ) * u.hat k j -
        ((η * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) *
          lerayProjModes (I_h g).hat k j := fun k j ↦ by
    have hsub := congrArg₂ (· - ·) (hpde_w k j) (hpde_u k j)
    have hb_kj := congrFun (congrFun hbilin k) j
    simp only [Pi.sub_apply] at hb_kj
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
        modeVecInner (N_rhs k) (g.hat k) =
      (α ^ 2 - β ^ 2) * (cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k)) -
        ν * (β ^ 2 - α ^ 2) * (cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k)) -
        η * (1 + β ^ 2 * cubeFreqSq L k) *
          modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := fun k ↦ by
    simp only [modeVecInner_def, modeVecNormSq_def]
    have hsum : ∀ j : Fin 3,
        (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re +
          β ^ 2 * (cubeFreqSq L k * (g_t.hat k j * starRingEnd ℂ (g.hat k j)).re) +
          ν * (cubeFreqSq L k * ‖g.hat k j‖ ^ 2) +
          ν * β ^ 2 * (cubeFreqSq L k ^ 2 * ‖g.hat k j‖ ^ 2) +
          (N_rhs k j * starRingEnd ℂ (g.hat k j)).re =
        (α ^ 2 - β ^ 2) * (cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (g.hat k j)).re) -
          ν * (β ^ 2 - α ^ 2) * (cubeFreqSq L k ^ 2 * (u.hat k j * starRingEnd ℂ (g.hat k j)).re) -
          η * (1 + β ^ 2 * cubeFreqSq L k) *
            (lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re := fun j ↦ by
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
      have h3 : ((((β ^ 2 * cubeFreqSq L k - α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j)) *
          starRingEnd ℂ (g.hat k j)).re =
          -((β ^ 2 - α ^ 2) * cubeFreqSq L k) * (u_t.hat k j * starRingEnd ℂ (g.hat k j)).re := by
        have ha : (((β ^ 2 * cubeFreqSq L k - α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (-u_t.hat k j)) *
            starRingEnd ℂ (g.hat k j) =
            (-((β ^ 2 - α ^ 2) * cubeFreqSq L k) : ℝ) *
              (u_t.hat k j * starRingEnd ℂ (g.hat k j)) := by push_cast; ring
        rw [ha, Complex.re_ofReal_mul]
      have h4 : (((ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2 : ℝ) : ℂ) * u.hat k j *
          starRingEnd ℂ (g.hat k j)).re =
          (ν * (β ^ 2 - α ^ 2) * cubeFreqSq L k ^ 2) *
            (u.hat k j * starRingEnd ℂ (g.hat k j)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have h5 : (((η * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) *
          lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re =
          η * (1 + β ^ 2 * cubeFreqSq L k) *
            (lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)).re := by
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
  have hs_N1 := summable_innerModesH_bilinearBTildeModes hL g z g
  have hs_N2 := summable_innerModesH_bilinearBTildeModes hL u (g.embed hL zero_le_two) g
  have hs_N3 : Summable fun k ↦
      β ^ 2 * modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k) :=
    (summable_innerModesH_bilinearBTildeModes hL u (stokesOp L g) g).mul_left (β ^ 2)
  have hs_N4 : Summable fun k ↦
      (β ^ 2 - α ^ 2) * modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k) :=
    (summable_innerModesH_bilinearBTildeModes hL u (stokesOp L u) g).mul_left (β ^ 2 - α ^ 2)
  have hs_N : Summable fun k ↦ modeVecInner (N_rhs k) (g.hat k) := by
    refine Summable.congr (((hs_N1.add hs_N2).add hs_N3).add hs_N4) fun k ↦ ?_
    simp only [N_rhs, modeVecInner_def, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hs_Ih : Summable fun k ↦
      η * (1 + β ^ 2 * cubeFreqSq L k) *
        modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := by
    have hsub := ((hs_utA.sub hs_uA).sub (((hs_gt.add hs_gtA).add hs_gV).add hs_gDA)).sub hs_N
    refine Summable.congr hsub fun k ↦ ?_
    linarith [hpt k]
  have htsum := congrArg (fun f : TauCeti.PDE.Mode3 → ℝ ↦ ∑' k, f k) (funext hpt)
  rw [(((hs_gt.add hs_gtA).add hs_gV).add hs_gDA).tsum_add hs_N,
    ((hs_gt.add hs_gtA).add hs_gV).tsum_add hs_gDA,
    (hs_gt.add hs_gtA).tsum_add hs_gV, hs_gt.tsum_add hs_gtA,
    (hs_utA.sub hs_uA).tsum_sub hs_Ih, hs_utA.tsum_sub hs_uA] at htsum
  have hN_tsum : (∑' k, modeVecInner (N_rhs k) (g.hat k)) =
      (∑' k, modeVecInner (bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat k) (g.hat k)) +
        β ^ 2 * (∑' k, modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k)) +
        (β ^ 2 - α ^ 2) *
          (∑' k, modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k)) := by
    have heq : (fun k ↦ modeVecInner (N_rhs k) (g.hat k)) =
        (fun k ↦ modeVecInner (bilinearBTildeModes L g.hat z.hat k) (g.hat k) +
          modeVecInner (bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat k) (g.hat k) +
          β ^ 2 * modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k) +
          (β ^ 2 - α ^ 2) *
            modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k)) := by
      ext k
      simp only [N_rhs, modeVecInner_def, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [heq, ((hs_N1.add hs_N2).add hs_N3).tsum_add hs_N4,
      (hs_N1.add hs_N2).tsum_add hs_N3, hs_N1.tsum_add hs_N2,
      tsum_mul_left, tsum_mul_left]
    have hskew_g : ∑' k, modeVecInner (bilinearBTildeModes L g.hat z.hat k) (g.hat k) = 0 := by
      have h0 := bilinearBTildeModes_skew hL g z
      rw [innerModesH_def] at h0
      have heq0 : (fun k ↦ modeVecInner (bilinearBTildeModes L g.hat z.hat k)
          ((g.embed hL zero_le_two).hat k)) =
          (fun k ↦ modeVecInner (bilinearBTildeModes L g.hat z.hat k) (g.hat k)) := by
        ext k; rw [hembed0]
      rw [heq0] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hL.ne')
    rw [hskew_g, zero_add]
  rw [hN_tsum, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_mul_left] at htsum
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
  have hB1_eq : innerModesH L (bilinearBTildeModes L u.hat g.hat) (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat k)
        (g.hat k) := by
    simp [innerModesH_def, hembed0]
  have hB2_eq : innerModesH L (bilinearBTildeModes L u.hat (stokesOp L g).hat)
      (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k) := by
    simp [innerModesH_def, hembed0]
  have hB3_eq : innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
      (g.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k) := by
    simp [innerModesH_def, hembed0]
  have hIh_eq :
      η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
        η * normHSq L (g.embed hL zero_le_two) +
        η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
        η * β ^ 2 * normVSq L (g.embed hL one_le_two) =
      L ^ 3 * ∑' k, η * (1 + β ^ 2 * cubeFreqSq L k) *
        modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := by
    have h1 := innerModesH_lerayProjModes_eq hL (I_h g).hat (g.embed hL zero_le_two)
    have h2 := innerModesH_lerayProjModes_eq hL (I_h g).hat (stokesOp L g)
    have h1a : innerModesH L (I_h g).hat (g.embed hL zero_le_two) =
        innerH L (I_h g) (g.embed hL zero_le_two) := by
      simp [innerModesH_def, innerH_def, innerSobolev_def]
    have h2a : innerModesH L (I_h g).hat (stokesOp L g) =
        innerH L (I_h g) (stokesOp L g) := by
      simp [innerModesH_def, innerH_def, innerSobolev_def]
    have h1b : innerH L (I_h g) (g.embed hL zero_le_two) =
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
            simp only [innerH_def, normHSq_def, innerSobolev_self]
    have h2b : innerH L (I_h g) (stokesOp L g) =
        innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
          normVSq L (g.embed hL one_le_two) := by
      have ha : I_h g = (I_h g - g.embed hL zero_le_two) + g.embed hL zero_le_two := by abel
      calc innerH L (I_h g) (stokesOp L g)
          = innerH L ((I_h g - g.embed hL zero_le_two) + g.embed hL zero_le_two)
              (stokesOp L g) := by conv_lhs => rw [ha]
        _ = innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
              innerH L (g.embed hL zero_le_two) (stokesOp L g) :=
            innerSobolev_add_left L 0 _ _ _
        _ = innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
              normVSq L (g.embed hL one_le_two) := by
            congr 1
            simp only [innerH_def, innerSobolev_def, normVSq_def, normSobolevSq_def,
              Real.rpow_zero, one_mul, Real.rpow_one, stokesOp_hat, VVelField.embed_hat,
              modeVecInner_def, modeVecNormSq_def]
            congr 1; refine tsum_congr fun k ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have ha : g.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
                (cubeFreqSq L k : ℂ) * (g.hat k j * starRingEnd ℂ (g.hat k j)) := by ring
            rw [map_mul, Complex.conj_ofReal, ha, Complex.re_ofReal_mul, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hs_L1 : Summable fun k ↦ η * modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) := by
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
    have hs_L2 : Summable fun k ↦
        η * β ^ 2 * (cubeFreqSq L k * modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) := by
      have hsub := hs_Ih.sub hs_L1
      refine Summable.congr hsub fun k ↦ by ring
    have heq_sum : (fun k ↦ η * (1 + β ^ 2 * cubeFreqSq L k) *
        modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) =
        (fun k ↦ η * modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) +
          η * β ^ 2 * (cubeFreqSq L k *
            modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k))) := by
      ext k; ring
    rw [heq_sum, hs_L1.tsum_add hs_L2, tsum_mul_left, tsum_mul_left]
    have hL1_eq : L ^ 3 * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) =
        innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
          normHSq L (g.embed hL zero_le_two) := by
      rw [← h1b, ← h1a, ← h1, innerModesH_def, hembed0]
    have hL2_eq : L ^ 3 * ∑' k, cubeFreqSq L k *
        modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) =
        innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
          normVSq L (g.embed hL one_le_two) := by
      rw [← h2b, ← h2a, ← h2, innerModesH_def]
      congr 1; refine tsum_congr fun k ↦ ?_
      simp only [modeVecInner_def, stokesOp_hat, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha : lerayProjModes (I_h g).hat k j *
          ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (g.hat k j)) =
          (cubeFreqSq L k : ℂ) *
            (lerayProjModes (I_h g).hat k j * starRingEnd ℂ (g.hat k j)) := by ring
      rw [ha, Complex.re_ofReal_mul]
    calc η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
          η * normHSq L (g.embed hL zero_le_two) +
          η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
          η * β ^ 2 * normVSq L (g.embed hL one_le_two)
        = η * (innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
            normHSq L (g.embed hL zero_le_two)) +
          η * β ^ 2 * (innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
            normVSq L (g.embed hL one_le_two)) := by ring
      _ = η * (L ^ 3 * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) +
          η * β ^ 2 * (L ^ 3 * ∑' k, cubeFreqSq L k *
            modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) := by rw [hL1_eq, hL2_eq]
      _ = L ^ 3 * (η * ∑' k, modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k) +
          η * β ^ 2 * ∑' k, cubeFreqSq L k *
            modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) := by ring
  rw [hgt_eq, hgtA_eq, hgV_eq, hgDA_eq, hutA_eq, huA_eq, hB1_eq, hB2_eq, hB3_eq]
  rw [hgV_eq] at hIh_eq
  have hmul := congrArg (fun x : ℝ ↦ L ^ 3 * x) htsum
  have hdiff : (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3), modeVecInner (g_t.hat k) (g.hat k) +
      β ^ 2 * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k *
        modeVecInner (g_t.hat k) (g.hat k)) +
      ν * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k * modeVecNormSq (g.hat k) +
        β ^ 2 * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k ^ 2 *
          modeVecNormSq (g.hat k)))) -
      ((α ^ 2 - β ^ 2) * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k)) -
        ν * (β ^ 2 - α ^ 2) * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k)) -
        L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          modeVecInner (bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat k) (g.hat k) -
        β ^ 2 * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k)) -
        (β ^ 2 - α ^ 2) * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k)) -
        η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) -
        η * normHSq L (g.embed hL zero_le_two) -
        η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) -
        η * β ^ 2 * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
          cubeFreqSq L k * modeVecNormSq (g.hat k))) = 0 := by
    calc _ = (L ^ 3 * (∑' (k : TauCeti.PDE.Mode3), modeVecInner (g_t.hat k) (g.hat k) +
          β ^ 2 * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k * modeVecInner (g_t.hat k) (g.hat k) +
          ν * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k * modeVecNormSq (g.hat k) +
          ν * β ^ 2 * ∑' (k : TauCeti.PDE.Mode3), cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) +
          (∑' (k : TauCeti.PDE.Mode3),
            modeVecInner (bilinearBTildeModes L u.hat (g.embed hL zero_le_two).hat k) (g.hat k) +
          β ^ 2 * ∑' (k : TauCeti.PDE.Mode3),
            modeVecInner (bilinearBTildeModes L u.hat (stokesOp L g).hat k) (g.hat k) +
          (β ^ 2 - α ^ 2) * ∑' (k : TauCeti.PDE.Mode3),
            modeVecInner (bilinearBTildeModes L u.hat (stokesOp L u).hat k) (g.hat k))) -
          L ^ 3 * ((α ^ 2 - β ^ 2) * ∑' (k : TauCeti.PDE.Mode3),
            cubeFreqSq L k * modeVecInner (u_t.hat k) (g.hat k) -
          ν * (β ^ 2 - α ^ 2) * ∑' (k : TauCeti.PDE.Mode3),
            cubeFreqSq L k ^ 2 * modeVecInner (u.hat k) (g.hat k) -
          ∑' (k : TauCeti.PDE.Mode3), η * (1 + β ^ 2 * cubeFreqSq L k) *
            modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k))) +
          ((η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two) +
            η * normHSq L (g.embed hL zero_le_two) +
            η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g) +
            η * β ^ 2 * (L ^ 3 * ∑' (k : TauCeti.PDE.Mode3),
              cubeFreqSq L k * modeVecNormSq (g.hat k))) -
          L ^ 3 * ∑' (k : TauCeti.PDE.Mode3), η * (1 + β ^ 2 * cubeFreqSq L k) *
            modeVecInner (lerayProjModes (I_h g).hat k) (g.hat k)) := by ring
      _ = (0 : ℝ) + 0 := by rw [sub_eq_zero.mpr hmul, sub_eq_zero.mpr hIh_eq]
      _ = 0 := zero_add 0
  exact sub_eq_zero.mp hdiff

private theorem nsAlpha_diff_est1 {L ν α β : ℝ} (hL : 0 < L) (hν : 0 < ν) (hβ : β ≠ 0)
    (u_t : VVelField L 0) (g : VVelField L 2) :
    (α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g) ≤
      (4 * |β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t +
        (ν * β ^ 2 / 16) * normDASq L g := by
  set E₂ := normDASq L g
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hden_nb : 0 < ν * β ^ 2 := mul_pos hν (sq_pos_of_ne_zero hβ)
  have hcs := abs_innerSobolev_le hL.le 0 u_t (stokesOp L g)
  rw [← normHSq_def, ← normHSq_def, normHSq_stokesOp_eq_normDASq_ns L g] at hcs
  have habs : |(α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g)| ≤
      |β ^ 2 - α ^ 2| * (Real.sqrt (normHSq L u_t) * Real.sqrt E₂) := by
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  set A := |β ^ 2 - α ^ 2| * Real.sqrt (normHSq L u_t)
  set B := Real.sqrt E₂
  have hy : A * B ≤ (4 / (ν * β ^ 2)) * A ^ 2 + (ν * β ^ 2 / 16) * B ^ 2 := by
    have hsq : 0 ≤ ((2 / Real.sqrt (ν * β ^ 2)) * A - (Real.sqrt (ν * β ^ 2) / 4) * B) ^ 2 :=
      sq_nonneg _
    have h1 : (2 / Real.sqrt (ν * β ^ 2)) ^ 2 = 4 / (ν * β ^ 2) := by
      rw [div_pow, Real.sq_sqrt hden_nb.le]; norm_num
    have h2 : (Real.sqrt (ν * β ^ 2) / 4) ^ 2 = ν * β ^ 2 / 16 := by
      rw [div_pow, Real.sq_sqrt hden_nb.le]; norm_num
    have h3 : 2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B) =
        A * B := by
      have hne : Real.sqrt (ν * β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_nb).ne'
      calc 2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B)
          = (Real.sqrt (ν * β ^ 2) / Real.sqrt (ν * β ^ 2)) * (A * B) := by ring
        _ = A * B := by rw [div_self hne, one_mul]
    have hexp : ((2 / Real.sqrt (ν * β ^ 2)) * A - (Real.sqrt (ν * β ^ 2) / 4) * B) ^ 2 =
        (4 / (ν * β ^ 2)) * A ^ 2 - A * B + (ν * β ^ 2 / 16) * B ^ 2 := by
      calc _ = (2 / Real.sqrt (ν * β ^ 2)) ^ 2 * A ^ 2 -
              2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B) +
              (Real.sqrt (ν * β ^ 2) / 4) ^ 2 * B ^ 2 := by ring
        _ = _ := by rw [h1, h2, h3]
    linarith
  have hAsq : (4 / (ν * β ^ 2)) * A ^ 2 =
      (4 * |β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t := by
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt (normHSq_nonneg hL.le _)]; ring
  have hBsq : (ν * β ^ 2 / 16) * B ^ 2 = (ν * β ^ 2 / 16) * E₂ := by
    dsimp only [B]; rw [Real.sq_sqrt hE₂]
  linarith [le_abs_self ((α ^ 2 - β ^ 2) * innerH L u_t (stokesOp L g))]

private theorem nsAlpha_diff_est2 {L ν α β : ℝ} (hL : 0 < L) (hν : 0 < ν) (hβ : β ≠ 0)
    (u g : VVelField L 2) :
    -(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g)) ≤
      (ν * β ^ 2 / 16) * normDASq L g +
        (4 * ν * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * normDASq L u := by
  set E₂ := normDASq L g
  set U₂ := normDASq L u
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hU₂_nn : 0 ≤ U₂ := normDASq_nonneg hL.le _
  have hcs := abs_innerSobolev_le hL.le 0 (stokesOp L u) (stokesOp L g)
  rw [← normHSq_def, ← normHSq_def, normHSq_stokesOp_eq_normDASq_ns L u,
    normHSq_stokesOp_eq_normDASq_ns L g] at hcs
  have habs : |-(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g))| ≤
      ν * (|β ^ 2 - α ^ 2| * Real.sqrt U₂ * Real.sqrt E₂) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hν, innerH_def]
    calc ν * |β ^ 2 - α ^ 2| * |innerSobolev L 0 (stokesOp L u) (stokesOp L g)|
        ≤ ν * |β ^ 2 - α ^ 2| * (Real.sqrt U₂ * Real.sqrt E₂) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ν * (|β ^ 2 - α ^ 2| * Real.sqrt U₂ * Real.sqrt E₂) := by ring
  set A := |β ^ 2 - α ^ 2| * Real.sqrt U₂
  set B := Real.sqrt E₂
  have hy : A * B ≤ (4 / β ^ 2) * A ^ 2 + (β ^ 2 / 16) * B ^ 2 := by
    have hsq : 0 ≤ ((2 / β) * A - (β / 4) * B) ^ 2 := sq_nonneg _
    have hexp : ((2 / β) * A - (β / 4) * B) ^ 2 =
        (4 / β ^ 2) * A ^ 2 - ((2 / β) * (β / 4) * 2) * (A * B) + (β ^ 2 / 16) * B ^ 2 := by
      ring
    have hc : (2 / β) * (β / 4) * 2 = 1 := by field_simp [hβ]; ring
    rw [hc, one_mul] at hexp
    linarith
  have hAsq : (4 / β ^ 2) * A ^ 2 = (4 * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * U₂ := by
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt hU₂_nn]; ring
  have hBsq : (β ^ 2 / 16) * B ^ 2 = (β ^ 2 / 16) * E₂ := by
    dsimp only [B]; rw [Real.sq_sqrt hE₂]
  have hAB : A * B ≤ (4 * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * U₂ + (β ^ 2 / 16) * E₂ := by
    linarith [hy, hAsq, hBsq]
  have hmul := mul_le_mul_of_nonneg_left hAB hν.le
  have hdist : ν * ((4 * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * U₂ + (β ^ 2 / 16) * E₂) =
      (ν * β ^ 2 / 16) * E₂ + (4 * ν * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * U₂ := by ring
  linarith [le_abs_self (-(ν * (β ^ 2 - α ^ 2) * innerH L (stokesOp L u) (stokesOp L g)))]

private theorem nsAlpha_diff_est3 {L ν : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (u g : VVelField L 2) :
    -innerModesH L (bilinearBTildeModes L u.hat g.hat) (g.embed hL zero_le_two) ≤
      (ν / 16) * normVSq L (g.embed hL one_le_two) +
        (432 * gnConst ^ 8 / ν ^ 3) * normVSq L (u.embed hL one_le_two) ^ 2 *
          normHSq L (g.embed hL zero_le_two) := by
  have hgn := abs_innerModesH_bilinearBTilde_self_bound hL u g
  have hc_pos : 0 < gnConst := gnConst_pos
  generalize gnConst = c_gn at hgn hc_pos ⊢
  set E₀ := normHSq L (g.embed hL zero_le_two)
  set E₁ := normVSq L (g.embed hL one_le_two)
  set U₁ := normVSq L (u.embed hL one_le_two)
  have hE₀ : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hE₁ : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hU₁_nn : 0 ≤ U₁ := normVSq_nonneg hL.le _
  set X := ((ν / 12) * E₁) ^ (3 / 4 : ℝ)
  set Y := (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₀ ^ (1 / 2 : ℝ)) / (ν / 12) ^ (3 / 4 : ℝ)
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY_nn : 0 ≤ Y := div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hw := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (Real.rpow_nonneg hX_nn (4 / 3 : ℝ)) (Real.rpow_nonneg hY_nn 4)
    (by norm_num)
  have hXr1 : (X ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = X := by rw [← Real.rpow_mul hX_nn]; norm_num
  have hYr1 : (Y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = Y := by rw [← Real.rpow_mul hY_nn]; norm_num
  have hX43 : X ^ (4 / 3 : ℝ) = (ν / 12) * E₁ := by
    dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hY4 : Y ^ (4 : ℝ) = (c_gn ^ 8 * U₁ ^ 2 * E₀) / (ν / 12) ^ 3 := by
    dsimp only [Y]
    rw [Real.div_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)]
    have hnum : (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℝ) =
        c_gn ^ 8 * U₁ ^ 2 * E₀ := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hs0 : (Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = E₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        norm_num
        exact Real.sq_sqrt hE₀
      have hs1 : Real.sqrt U₁ ^ (4 : ℕ) = U₁ ^ 2 := by
        calc Real.sqrt U₁ ^ (4 : ℕ) = (Real.sqrt U₁ ^ 2) ^ 2 := by ring
          _ = U₁ ^ 2 := by rw [Real.sq_sqrt hU₁_nn]
      calc (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℕ)
          = (c_gn ^ 2) ^ (4 : ℕ) * Real.sqrt U₁ ^ (4 : ℕ) *
              (Real.sqrt E₀ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) := by ring
        _ = c_gn ^ 8 * U₁ ^ 2 * E₀ := by rw [hs0, hs1]; ring
    have hden : ((ν / 12) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = (ν / 12) ^ 3 := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [hnum, hden]
  have hprod_eq : X * Y =
      c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (3 / 2 : ℝ) * Real.sqrt E₀ ^ (1 / 2 : ℝ) := by
    dsimp only [X, Y]
    rw [Real.mul_rpow (by positivity) hE₁]
    have hne : (ν / 12) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hE1_rpow : E₁ ^ (3 / 4 : ℝ) = Real.sqrt E₁ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE₁]; norm_num
    rw [hE1_rpow]
    calc (ν / 12) ^ (3 / 4 : ℝ) * Real.sqrt E₁ ^ (3 / 2 : ℝ) *
          (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₀ ^ (1 / 2 : ℝ) / (ν / 12) ^ (3 / 4 : ℝ))
        = (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₀ ^ (1 / 2 : ℝ) / (ν / 12) ^ (3 / 4 : ℝ)) *
            (ν / 12) ^ (3 / 4 : ℝ) * Real.sqrt E₁ ^ (3 / 2 : ℝ) := by ring
      _ = c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (3 / 2 : ℝ) * Real.sqrt E₀ ^ (1 / 2 : ℝ) := by
          rw [div_mul_cancel₀ _ hne]; ring
  rw [hXr1, hYr1, hprod_eq, hX43, hY4] at hw
  have hrhs : (3 / 4 : ℝ) * ((ν / 12) * E₁) +
      (1 / 4 : ℝ) * ((c_gn ^ 8 * U₁ ^ 2 * E₀) / (ν / 12) ^ 3) =
      (ν / 16) * E₁ + (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2 * E₀ := by
    field_simp [hν.ne']; ring
  linarith [neg_le_abs (innerModesH L (bilinearBTildeModes L u.hat g.hat)
    (g.embed hL zero_le_two))]

private theorem nsAlpha_diff_est4 {L ν β : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (u g : VVelField L 2) :
    -(β ^ 2 * innerModesH L (bilinearBTildeModes L u.hat (stokesOp L g).hat)
      (g.embed hL zero_le_two)) ≤
      (ν * β ^ 2 / 16) * normDASq L g +
        (432 * gnConst ^ 8 * β ^ 2 / ν ^ 3) * normVSq L (u.embed hL one_le_two) ^ 2 *
          normVSq L (g.embed hL one_le_two) := by
  have hgn := abs_innerModesH_bilinearBTilde_stokes_right_bound hL u g
  have hc_pos : 0 < gnConst := gnConst_pos
  generalize gnConst = c_gn at hgn hc_pos ⊢
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  set U₁ := normVSq L (u.embed hL one_le_two)
  have hE₁ : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hU₁_nn : 0 ≤ U₁ := normVSq_nonneg hL.le _
  set X := ((ν / 12) * E₂) ^ (3 / 4 : ℝ)
  set Y := (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (1 / 2 : ℝ)) / (ν / 12) ^ (3 / 4 : ℝ)
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY_nn : 0 ≤ Y := div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hw := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (Real.rpow_nonneg hX_nn (4 / 3 : ℝ)) (Real.rpow_nonneg hY_nn 4)
    (by norm_num)
  have hXr1 : (X ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = X := by rw [← Real.rpow_mul hX_nn]; norm_num
  have hYr1 : (Y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = Y := by rw [← Real.rpow_mul hY_nn]; norm_num
  have hX43 : X ^ (4 / 3 : ℝ) = (ν / 12) * E₂ := by
    dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hY4 : Y ^ (4 : ℝ) = (c_gn ^ 8 * U₁ ^ 2 * E₁) / (ν / 12) ^ 3 := by
    dsimp only [Y]
    rw [Real.div_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)]
    have hnum : (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (1 / 2 : ℝ)) ^ (4 : ℝ) =
        c_gn ^ 8 * U₁ ^ 2 * E₁ := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hs1 : (Real.sqrt E₁ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = E₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        norm_num
        exact Real.sq_sqrt hE₁
      have hu1 : Real.sqrt U₁ ^ (4 : ℕ) = U₁ ^ 2 := by
        calc Real.sqrt U₁ ^ (4 : ℕ) = (Real.sqrt U₁ ^ 2) ^ 2 := by ring
          _ = U₁ ^ 2 := by rw [Real.sq_sqrt hU₁_nn]
      calc (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (1 / 2 : ℝ)) ^ (4 : ℕ)
          = (c_gn ^ 2) ^ (4 : ℕ) * Real.sqrt U₁ ^ (4 : ℕ) *
              (Real.sqrt E₁ ^ (1 / 2 : ℝ)) ^ (4 : ℕ) := by ring
        _ = c_gn ^ 8 * U₁ ^ 2 * E₁ := by rw [hs1, hu1]; ring
    have hden : ((ν / 12) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = (ν / 12) ^ 3 := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [hnum, hden]
  have hprod_eq : X * Y =
      c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₂ ^ (3 / 2 : ℝ) * Real.sqrt E₁ ^ (1 / 2 : ℝ) := by
    dsimp only [X, Y]
    rw [Real.mul_rpow (by positivity) hE₂]
    have hne : (ν / 12) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hE2_rpow : E₂ ^ (3 / 4 : ℝ) = Real.sqrt E₂ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE₂]; norm_num
    rw [hE2_rpow]
    calc (ν / 12) ^ (3 / 4 : ℝ) * Real.sqrt E₂ ^ (3 / 2 : ℝ) *
          (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (1 / 2 : ℝ) / (ν / 12) ^ (3 / 4 : ℝ))
        = (c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₁ ^ (1 / 2 : ℝ) / (ν / 12) ^ (3 / 4 : ℝ)) *
            (ν / 12) ^ (3 / 4 : ℝ) * Real.sqrt E₂ ^ (3 / 2 : ℝ) := by ring
      _ = c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt E₂ ^ (3 / 2 : ℝ) * Real.sqrt E₁ ^ (1 / 2 : ℝ) := by
          rw [div_mul_cancel₀ _ hne]; ring
  rw [hXr1, hYr1, hprod_eq, hX43, hY4] at hw
  have hrhs : (3 / 4 : ℝ) * ((ν / 12) * E₂) +
      (1 / 4 : ℝ) * ((c_gn ^ 8 * U₁ ^ 2 * E₁) / (ν / 12) ^ 3) =
      (ν / 16) * E₂ + (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2 * E₁ := by
    field_simp [hν.ne']; ring
  rw [hrhs] at hw
  have hmul := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (hgn.trans hw)) (sq_nonneg β)
  have hlin : β ^ 2 * ((ν / 16) * E₂ + (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2 * E₁) =
      (ν * β ^ 2 / 16) * E₂ + (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 * E₁ := by ring
  linarith

private theorem nsAlpha_diff_est5 {L ν α β : ℝ} (hL : 0 < L) (hν : 0 < ν) (hβ : β ≠ 0)
    (u g : VVelField L 2) :
    -((β ^ 2 - α ^ 2) * innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
      (g.embed hL zero_le_two)) ≤
      (4 * gnConst ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) * |β ^ 2 - α ^ 2| ^ 2 *
        normVSq L (u.embed hL one_le_two) * normDASq L u +
        (ν * β ^ 2 / 16) * normDASq L g := by
  have hgn := abs_innerModesH_bilinearBTilde_stokes_left_bound hL u g
  have hc_pos : 0 < gnConst := gnConst_pos
  generalize gnConst = c_gn at hgn hc_pos ⊢
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hden_nb : 0 < ν * β ^ 2 := mul_pos hν (sq_pos_of_ne_zero hβ)
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  set U₁ := normVSq L (u.embed hL one_le_two)
  set U₂ := normDASq L u
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hU₁_nn : 0 ≤ U₁ := normVSq_nonneg hL.le _
  have hU₂_nn : 0 ≤ U₂ := normDASq_nonneg hL.le _
  have hp2 := poincare_V_le_DA hL g
  have hrt12 : Real.sqrt E₁ ≤ Real.sqrt ((lambda1 L)⁻¹) * Real.sqrt E₂ := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hlam.le)]
    exact Real.sqrt_le_sqrt hp2
  have hrt_half : Real.sqrt E₁ ^ (1 / 2 : ℝ) ≤
      (Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ) * Real.sqrt E₂ ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hrt12 (by norm_num)
  have hrt_prod : Real.sqrt E₁ ^ (1 / 2 : ℝ) * Real.sqrt E₂ ^ (1 / 2 : ℝ) ≤
      (Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ) * Real.sqrt E₂ := by
    calc Real.sqrt E₁ ^ (1 / 2 : ℝ) * Real.sqrt E₂ ^ (1 / 2 : ℝ)
        ≤ ((Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ) * Real.sqrt E₂ ^ (1 / 2 : ℝ)) *
            Real.sqrt E₂ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hrt_half (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      _ = (Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ) *
            (Real.sqrt E₂ ^ (1 / 2 : ℝ) * Real.sqrt E₂ ^ (1 / 2 : ℝ)) := by ring
      _ = (Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ) * Real.sqrt E₂ := by
          rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]
          norm_num
  set κ5 := (Real.sqrt ((lambda1 L)⁻¹)) ^ (1 / 2 : ℝ)
  have hκ5_nn : 0 ≤ κ5 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hκ5_sq : κ5 ^ 2 = (Real.sqrt (lambda1 L))⁻¹ := by
    dsimp only [κ5]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
    norm_num
  have hgn_bound : |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
      (g.embed hL zero_le_two)| ≤
      (c_gn ^ 2 * κ5 * Real.sqrt U₁ * Real.sqrt U₂) * Real.sqrt E₂ := by
    have h1 := mul_le_mul_of_nonneg_left hrt_prod
      (show 0 ≤ c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt U₂ by positivity)
    have h2 := hgn.trans ((mul_assoc _ _ _).le.trans h1)
    linarith [show c_gn ^ 2 * Real.sqrt U₁ * Real.sqrt U₂ * (κ5 * Real.sqrt E₂) =
      (c_gn ^ 2 * κ5 * Real.sqrt U₁ * Real.sqrt U₂) * Real.sqrt E₂ by ring]
  set A := |β ^ 2 - α ^ 2| * (c_gn ^ 2 * κ5 * Real.sqrt U₁ * Real.sqrt U₂)
  set B := Real.sqrt E₂
  have hy : A * B ≤ (4 / (ν * β ^ 2)) * A ^ 2 + (ν * β ^ 2 / 16) * B ^ 2 := by
    have hsq : 0 ≤ ((2 / Real.sqrt (ν * β ^ 2)) * A - (Real.sqrt (ν * β ^ 2) / 4) * B) ^ 2 :=
      sq_nonneg _
    have h1 : (2 / Real.sqrt (ν * β ^ 2)) ^ 2 = 4 / (ν * β ^ 2) := by
      rw [div_pow, Real.sq_sqrt hden_nb.le]; norm_num
    have h2 : (Real.sqrt (ν * β ^ 2) / 4) ^ 2 = ν * β ^ 2 / 16 := by
      rw [div_pow, Real.sq_sqrt hden_nb.le]; norm_num
    have h3 : 2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B) =
        A * B := by
      have hne : Real.sqrt (ν * β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_nb).ne'
      calc 2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B)
          = (Real.sqrt (ν * β ^ 2) / Real.sqrt (ν * β ^ 2)) * (A * B) := by ring
        _ = A * B := by rw [div_self hne, one_mul]
    have hexp : ((2 / Real.sqrt (ν * β ^ 2)) * A - (Real.sqrt (ν * β ^ 2) / 4) * B) ^ 2 =
        (4 / (ν * β ^ 2)) * A ^ 2 - A * B + (ν * β ^ 2 / 16) * B ^ 2 := by
      calc _ = (2 / Real.sqrt (ν * β ^ 2)) ^ 2 * A ^ 2 -
              2 * ((2 / Real.sqrt (ν * β ^ 2)) * A) * ((Real.sqrt (ν * β ^ 2) / 4) * B) +
              (Real.sqrt (ν * β ^ 2) / 4) ^ 2 * B ^ 2 := by ring
        _ = _ := by rw [h1, h2, h3]
    linarith
  have hAsq : (4 / (ν * β ^ 2)) * A ^ 2 =
      (4 * c_gn ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) * |β ^ 2 - α ^ 2| ^ 2 * U₁ * U₂ := by
    dsimp only [A]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hκ5_sq, Real.sq_sqrt hU₁_nn, Real.sq_sqrt hU₂_nn]
    field_simp [hν.ne', hβ, (Real.sqrt_pos.mpr hlam).ne']
  have hBsq : (ν * β ^ 2 / 16) * B ^ 2 = (ν * β ^ 2 / 16) * E₂ := by
    dsimp only [B]; rw [Real.sq_sqrt hE₂]
  have habs_lhs : -((β ^ 2 - α ^ 2) *
      innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
        (g.embed hL zero_le_two)) ≤
      |β ^ 2 - α ^ 2| * |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
        (g.embed hL zero_le_two)| := by
    rw [← abs_mul]; exact neg_le_abs _
  have hmul := mul_le_mul_of_nonneg_left hgn_bound (abs_nonneg (β ^ 2 - α ^ 2))
  linarith

private theorem nsAlpha_diff_est6 {L η c₁ c₂ h : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    (hL : 0 < L) (hη_pos : 0 < η) (hIh : IsInterpolantApprox L c₁ c₂ h I_h)
    (g : VVelField L 2) :
    -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)) ≤
      η * (c₁ * h ^ 2 * normVSq L (g.embed hL one_le_two) + c₂ * h ^ 4 * normDASq L g) +
        (η / 4) * normHSq L (g.embed hL zero_le_two) := by
  set E₀ := normHSq L (g.embed hL zero_le_two)
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  have hE₀ : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hcs := abs_innerSobolev_le hL.le 0 (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)
  rw [← normHSq_def, ← normHSq_def] at hcs
  have ham : Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two)) * Real.sqrt E₀ ≤
      normHSq L (I_h g - g.embed hL zero_le_two) + (1 / 4 : ℝ) * E₀ := by
    set a := Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two))
    set b := Real.sqrt E₀
    have hsq : 0 ≤ (a - (1 / 2 : ℝ) * b) ^ 2 := sq_nonneg _
    have ha2 : a ^ 2 = normHSq L (I_h g - g.embed hL zero_le_two) :=
      Real.sq_sqrt (normHSq_nonneg hL.le _)
    have hb2 : b ^ 2 = E₀ := Real.sq_sqrt hE₀
    linarith [show (a - (1 / 2 : ℝ) * b) ^ 2 = a ^ 2 - a * b + (1 / 4 : ℝ) * b ^ 2 by ring]
  have hip := hIh.2.2.2 hL g
  have h1 : -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)) ≤
      η * |innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| := by
    calc -(η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two))
        ≤ |η * innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| :=
          neg_le_abs _
      _ = η * |innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| := by
          rw [abs_mul, abs_of_pos hη_pos]
  have h3 : normHSq L (I_h g - g.embed hL zero_le_two) + (1 / 4 : ℝ) * E₀ ≤
      c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂ + (1 / 4 : ℝ) * E₀ := by linarith
  have h2 : η * |innerH L (I_h g - g.embed hL zero_le_two) (g.embed hL zero_le_two)| ≤
      η * (c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂ + (1 / 4 : ℝ) * E₀) := by
    rw [innerH_def]
    exact mul_le_mul_of_nonneg_left (hcs.trans (ham.trans h3)) hη_pos.le
  linarith

private theorem nsAlpha_diff_est7 {L ν β η c₁ c₂ h : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hβ : β ≠ 0) (hη_pos : 0 < η)
    (hIh : IsInterpolantApprox L c₁ c₂ h I_h) (g : VVelField L 2) :
    -(η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)) ≤
      (η ^ 2 * β ^ 2 / ν) *
        (c₁ * h ^ 2 * normVSq L (g.embed hL one_le_two) + c₂ * h ^ 4 * normDASq L g) +
        (ν / 4) * β ^ 2 * normDASq L g := by
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hcs := abs_innerSobolev_le hL.le 0 (I_h g - g.embed hL zero_le_two) (stokesOp L g)
  rw [← normHSq_def, ← normHSq_def, normHSq_stokesOp_eq_normDASq_ns L g] at hcs
  set A := η * β * Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two))
  set B := β * Real.sqrt E₂
  have hy : A * B ≤ (1 / ν) * A ^ 2 + (ν / 4) * B ^ 2 := by
    have hsq : 0 ≤ ((1 / Real.sqrt ν) * A - (Real.sqrt ν / 2) * B) ^ 2 := sq_nonneg _
    have h1 : (1 / Real.sqrt ν) ^ 2 = 1 / ν := by
      rw [one_div, inv_pow, Real.sq_sqrt hν.le, one_div]
    have h2 : (Real.sqrt ν / 2) ^ 2 = ν / 4 := by
      rw [div_pow, Real.sq_sqrt hν.le]; norm_num
    have h3 : 2 * ((1 / Real.sqrt ν) * A) * ((Real.sqrt ν / 2) * B) = A * B := by
      have hne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
      calc 2 * ((1 / Real.sqrt ν) * A) * ((Real.sqrt ν / 2) * B)
          = (Real.sqrt ν / Real.sqrt ν) * (A * B) := by ring
        _ = A * B := by rw [div_self hne, one_mul]
    have hexp : ((1 / Real.sqrt ν) * A - (Real.sqrt ν / 2) * B) ^ 2 =
        (1 / ν) * A ^ 2 - A * B + (ν / 4) * B ^ 2 := by
      calc _ = (1 / Real.sqrt ν) ^ 2 * A ^ 2 -
              2 * ((1 / Real.sqrt ν) * A) * ((Real.sqrt ν / 2) * B) +
              (Real.sqrt ν / 2) ^ 2 * B ^ 2 := by ring
        _ = _ := by rw [h1, h2, h3]
    linarith
  have hAsq : (1 / ν) * A ^ 2 =
      (η ^ 2 * β ^ 2 / ν) * normHSq L (I_h g - g.embed hL zero_le_two) := by
    dsimp only [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (normHSq_nonneg hL.le _)]; ring
  have hBsq : (ν / 4) * B ^ 2 = (ν / 4) * β ^ 2 * E₂ := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hE₂]; ring
  have hip := hIh.2.2.2 hL g
  have hip_scaled := mul_le_mul_of_nonneg_left hip (show 0 ≤ η ^ 2 * β ^ 2 / ν by positivity)
  have h1 : -(η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)) ≤
      η * β ^ 2 * |innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)| := by
    calc -(η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g))
        ≤ |η * β ^ 2 * innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)| :=
          neg_le_abs _
      _ = η * β ^ 2 * |innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)| := by
          rw [abs_mul, abs_of_pos (mul_pos hη_pos (sq_pos_of_ne_zero hβ))]
  have h2 : η * β ^ 2 * |innerH L (I_h g - g.embed hL zero_le_two) (stokesOp L g)| ≤ A * B := by
    have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg hη_pos.le (sq_nonneg β))
    have hab_eq : A * B = η * β ^ 2 *
        (Real.sqrt (normHSq L (I_h g - g.embed hL zero_le_two)) * Real.sqrt E₂) := by
      dsimp only [A, B]; ring
    rw [hab_eq]
    exact hmul
  linarith

private theorem nsAlpha_diff_pointwise_step {L ν α β η c₁ c₂ h M1 : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β)
    (hIh : IsInterpolantApprox L c₁ c₂ h I_h)
    (hη : (576 * gnConst ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) < η)
    (hh2 : η * c₁ * h ^ 2 + (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν +
      (432 * gnConst ^ 8 * β ^ 2 * M1 ^ 2) / (ν ^ 3 * α ^ 4) - η * β ^ 2 < 11 * ν / 16)
    (hh3 : η * c₂ * h ^ 4 + (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν < (ν / 4) * β ^ 2)
    (u w : VVelField L 2) (u_t w_t f : VVelField L 0)
    (hU1 : normVSq L (u.embed hL one_le_two) ≤ M1 / α ^ 2)
    (hpde_u : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBTildeModes L u.hat
          ((u.embed hL zero_le_two) + α ^ 2 • stokesOp L u).hat k j = f.hat k j)
    (hpde_w : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * w_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * w.hat k j +
        bilinearBTildeModes L w.hat
          ((w.embed hL zero_le_two) + β ^ 2 • stokesOp L w).hat k j =
        f.hat k j -
          ((η * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) *
            lerayProjModes (I_h w - I_h u).hat k j) :
    2 * (innerH L (w_t - u_t) ((w - u).embed hL zero_le_two) +
        β ^ 2 * innerH L (w_t - u_t) (stokesOp L (w - u))) +
      (lambda1 L * ν / 2) *
        (normHSq L ((w - u).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((w - u).embed hL one_le_two)) ≤
    8 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
      ((1 / ν) * normHSq L u_t +
        (ν + (gnConst ^ 4 * M1) / (ν * α ^ 2 * Real.sqrt (lambda1 L))) * normDASq L u) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hc_pos : 0 < gnConst := gnConst_pos
  have hη_pos : 0 < η := by
    have hnn : 0 ≤ (576 * gnConst ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) := by positivity
    linarith only [hnn, hη]
  have hid := nsAlpha_diff_energy_identity hL I_h u w u_t w_t f hpde_u hpde_w
  set g : VVelField L 2 := w - u
  have ht1 := nsAlpha_diff_est1 (α := α) hL hν hβ.ne' u_t g
  have ht2 := nsAlpha_diff_est2 (α := α) hL hν hβ.ne' u g
  have ht3 := nsAlpha_diff_est3 hL hν u g
  have ht4 := nsAlpha_diff_est4 hL hν (β := β) u g
  have ht5 := nsAlpha_diff_est5 hL hν hβ.ne' (α := α) u g
  have ht6 := nsAlpha_diff_est6 hL hη_pos hIh g
  have ht7 := nsAlpha_diff_est7 hL hν hβ.ne' hη_pos hIh g
  generalize gnConst = c_gn at hc_pos hη hh2 ht3 ht4 ht5 ⊢
  set E₀ := normHSq L (g.embed hL zero_le_two)
  set E₁ := normVSq L (g.embed hL one_le_two)
  set E₂ := normDASq L g
  set U₁ := normVSq L (u.embed hL one_le_two)
  set U₂ := normDASq L u
  have hE₀ : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hE₁ : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hU₁_nn : 0 ≤ U₁ := normVSq_nonneg hL.le _
  have hU₂_nn : 0 ≤ U₂ := normDASq_nonneg hL.le _
  have hU1_sq : U₁ ^ 2 ≤ M1 ^ 2 / α ^ 4 := by
    calc U₁ ^ 2 ≤ (M1 / α ^ 2) ^ 2 := pow_le_pow_left₀ hU₁_nn hU1 2
      _ = M1 ^ 2 / α ^ 4 := by ring
  have hE0_drop : (3 * η / 4 - (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2) * E₀ ≥ 0 := by
    have h1 : (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2 ≤
        (432 * c_gn ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) := by
      calc (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2
          ≤ (432 * c_gn ^ 8 / ν ^ 3) * (M1 ^ 2 / α ^ 4) :=
            mul_le_mul_of_nonneg_left hU1_sq (by positivity)
        _ = (432 * c_gn ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) := by ring
    have h34 : (432 * c_gn ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) =
        (3 / 4 : ℝ) * ((576 * c_gn ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3)) := by ring
    have h2 : (432 * c_gn ^ 8 * M1 ^ 2) / (α ^ 4 * ν ^ 3) ≤ 3 * η / 4 := by
      linarith only [h34, hη]
    exact mul_nonneg (by linarith only [h1, h2]) hE₀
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
  have hE1_coeff : ν / 4 ≤
      (15 / 16 : ℝ) * ν - (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 -
        η * c₁ * h ^ 2 - (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν + η * β ^ 2 := by
    have h1 : (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 ≤
        (432 * c_gn ^ 8 * β ^ 2 * M1 ^ 2) / (ν ^ 3 * α ^ 4) := by
      calc (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2
          ≤ (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * (M1 ^ 2 / α ^ 4) :=
            mul_le_mul_of_nonneg_left hU1_sq (by positivity)
        _ = (432 * c_gn ^ 8 * β ^ 2 * M1 ^ 2) / (ν ^ 3 * α ^ 4) := by ring
    linarith only [h1, hh2]
  have hdiss_E0 : (lambda1 L * ν / 2) * E₀ ≤
      2 * ((15 / 16 : ℝ) * ν - (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 -
        η * c₁ * h ^ 2 - (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν + η * β ^ 2) * E₁ := by
    have h1 : (lambda1 L * ν / 2) * E₀ = (ν / 2) * (lambda1 L * E₀) := by ring
    have h2 : (ν / 2) * (lambda1 L * E₀) ≤ (ν / 2) * E₁ :=
      mul_le_mul_of_nonneg_left hpoin1 (by positivity)
    have h3 : (ν / 2) * E₁ ≤ 2 * ((15 / 16 : ℝ) * ν -
        (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 -
        η * c₁ * h ^ 2 - (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν + η * β ^ 2) * E₁ :=
      mul_le_mul_of_nonneg_right (by linarith only [hE1_coeff]) hE₁
    linarith only [h1, h2, h3]
  have hdiss_E1 : (lambda1 L * ν / 2) * (β ^ 2 * E₁) ≤
      2 * ((ν / 2) * β ^ 2 - η * c₂ * h ^ 4 - (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν) * E₂ := by
    have h1 : (lambda1 L * ν / 2) * (β ^ 2 * E₁) = (β ^ 2 * ν / 2) * (lambda1 L * E₁) := by ring
    have h2 : (β ^ 2 * ν / 2) * (lambda1 L * E₁) ≤ (β ^ 2 * ν / 2) * E₂ :=
      mul_le_mul_of_nonneg_left hpoin2 (by positivity)
    have h3 : (β ^ 2 * ν / 2) * E₂ ≤
        2 * ((ν / 2) * β ^ 2 - η * c₂ * h ^ 4 - (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν) * E₂ :=
      mul_le_mul_of_nonneg_right (by linarith only [hh3]) hE₂
    linarith only [h1, h2, h3]
  have hU12 : (4 * c_gn ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) *
      |β ^ 2 - α ^ 2| ^ 2 * U₁ * U₂ ≤
      (4 * c_gn ^ 4 * M1 / (ν * β ^ 2 * α ^ 2 * Real.sqrt (lambda1 L))) *
        |β ^ 2 - α ^ 2| ^ 2 * U₂ := by
    have h1 : (4 * c_gn ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) *
        |β ^ 2 - α ^ 2| ^ 2 * U₁ ≤
        (4 * c_gn ^ 4 * M1 / (ν * β ^ 2 * α ^ 2 * Real.sqrt (lambda1 L))) *
          |β ^ 2 - α ^ 2| ^ 2 := by
      calc (4 * c_gn ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) * |β ^ 2 - α ^ 2| ^ 2 * U₁
          ≤ (4 * c_gn ^ 4 / (ν * β ^ 2 * Real.sqrt (lambda1 L))) * |β ^ 2 - α ^ 2| ^ 2 *
              (M1 / α ^ 2) := mul_le_mul_of_nonneg_left hU1 (by positivity)
        _ = (4 * c_gn ^ 4 * M1 / (ν * β ^ 2 * α ^ 2 * Real.sqrt (lambda1 L))) *
              |β ^ 2 - α ^ 2| ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right h1 hU₂_nn
  have hrhs_eq :
      2 * ((4 * |β ^ 2 - α ^ 2| ^ 2 / (ν * β ^ 2)) * normHSq L u_t +
        (4 * ν * |β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * U₂ +
        (4 * c_gn ^ 4 * M1 / (ν * β ^ 2 * α ^ 2 * Real.sqrt (lambda1 L))) *
          |β ^ 2 - α ^ 2| ^ 2 * U₂) =
      8 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
        ((1 / ν) * normHSq L u_t +
          (ν + (c_gn ^ 4 * M1) / (ν * α ^ 2 * Real.sqrt (lambda1 L))) * U₂) := by
    field_simp [hν.ne', hβ.ne', hα.ne', (Real.sqrt_pos.mpr hlam).ne']; ring
  have hdist_alg :
      η * (c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂) +
        (η ^ 2 * β ^ 2 / ν) * (c₁ * h ^ 2 * E₁ + c₂ * h ^ 4 * E₂) +
        (ν / 4) * β ^ 2 * E₂ + 4 * ((ν * β ^ 2 / 16) * E₂) -
        ν * (E₁ + β ^ 2 * E₂) + (ν / 16) * E₁ +
        (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 * E₁ -
        η * β ^ 2 * E₁ +
        (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2 * E₀ + (η / 4) * E₀ - η * E₀ =
      -((15 / 16 : ℝ) * ν - (432 * c_gn ^ 8 * β ^ 2 / ν ^ 3) * U₁ ^ 2 -
        η * c₁ * h ^ 2 - (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν + η * β ^ 2) * E₁ -
      ((ν / 2) * β ^ 2 - η * c₂ * h ^ 4 - (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν) * E₂ -
      (3 * η / 4 - (432 * c_gn ^ 8 / ν ^ 3) * U₁ ^ 2) * E₀ := by ring
  linarith only [hid, ht1, ht2, ht3, ht4, ht5, ht6, ht7,
    hE0_drop, hdiss_E0, hdiss_E1, hU12, hrhs_eq, hdist_alg]

/-- `Theorem \ref{teoNSalpha}` (`09-03.tex:536-554`, `\eqref{teo22}`): exponential
synchronization up to the explicit parameter-mismatch error proportional to
$|\beta^2 - \alpha^2|^2 / \beta^2$ between a reference solution $u$ of `\eqref{NSalpha1Leray}`
and an assimilated solution $w$ of `\eqref{NSalpha1LerayCDA}`. -/
theorem nsAlpha_cda_long_time_error {L ν α β η c₁ c₂ h F_sq : ℝ}
    {I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β)
    (hIh : IsInterpolantApprox L c₁ c₂ h I_h)
    (hf : IsForceBound L f F_sq)
    {u₀ w₀ : VVelField L 2}
    (hη : (576 * gnConst ^ 8 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (α ^ 4 * ν ^ 3) < η)
    (hh2 : η * c₁ * h ^ 2 + (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν +
      (432 * gnConst ^ 8 * β ^ 2 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (ν ^ 3 * α ^ 4) - η * β ^ 2 <
      11 * ν / 16)
    (hh3 : η * c₂ * h ^ 4 + (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν < (ν / 4) * β ^ 2)
    {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    {w : ℝ → VVelField L 2} {w_t : ℝ → VVelField L 0}
    (hsol_u : IsNSAlphaSol L ν α u₀ f u u_t)
    (hsol_w : IsNSAlphaCDASol L ν β η I_h w₀ f u w w_t) :
    ∀ t ≥ 0,
      normHSq L ((w t - u t).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((w t - u t).embed hL one_le_two) ≤
        Real.exp (-(lambda1 L * ν / 2) * t) *
          (normHSq L ((w₀ - u₀).embed hL zero_le_two) +
            β ^ 2 * normVSq L ((w₀ - u₀).embed hL one_le_two)) +
        ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * nsAlphaErrorConstM3 L ν α F_sq hL u₀) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne'
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.ne'
  set M1 := refBoundM1 L ν α hL u₀ F_sq
  have hM1_nn : 0 ≤ M1 := refBoundM1_nonneg hL u₀ hf.1
  set M3 := nsAlphaErrorConstM3 L ν α F_sq hL u₀
  have hM3_nn : 0 ≤ M3 := by
    dsimp only [M3, nsAlphaErrorConstM3]
    have := gnConst_pos; have := hf.1; positivity
  set C : ℝ := lambda1 L * ν / 2
  set T : ℝ := (lambda1 L * ν)⁻¹
  have hC : 0 < C := by positivity
  have hT : 0 < T := inv_pos.mpr (mul_pos hlam hν)
  set κ : ℝ := 8 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2)
  have hκ_nn : 0 ≤ κ := by positivity
  set c_da : ℝ := ν + (gnConst ^ 4 * M1) / (ν * α ^ 2 * Real.sqrt (lambda1 L))
  have hc_da_nn : 0 ≤ c_da := by have := gnConst_pos; positivity
  set M : ℝ := 2 * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * M3
  have hM_nn : 0 ≤ M := by positivity
  let ξ : ℝ → ℝ := fun s ↦
    normHSq L ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * normVSq L ((w s - u s).embed hL one_le_two)
  let ξ' : ℝ → ℝ := fun s ↦
    2 * (innerH L (w_t s - u_t s) ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t s - u_t s) (stokesOp L (w s - u s)))
  let γ : ℝ → ℝ := fun s ↦ κ * ((1 / ν) * normHSq L (u_t s) + c_da * normDASq L (u s))
  have hM1_bound := nsAlpha_energy_le_M1 hL hν hf hsol_u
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
        ((hsol_u.da_int a b ha hab).const_mul c_da)).const_mul κ)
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
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * M3) := by
      dsimp only [M]; ring
    linarith
  · have hut_int := nsAlpha_time_deriv_integral_bound hL hν hα.ne' hf hsol_u hs hT
    have hda_le := nsAlpha_da_integral_bound hL hν hα.ne' hf hsol_u hs hT
    have hle_s : s ≤ s + T := by linarith
    have hint_γ : (∫ r in s..(s + T), γ r) =
        κ * ((1 / ν) * (∫ r in s..(s + T), normHSq L (u_t r)) +
          c_da * (∫ r in s..(s + T), normDASq L (u r))) := by
      dsimp only [γ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((hsol_u.ut_int s (s + T) hs hle_s).const_mul (1 / ν))
          ((hsol_u.da_int s (s + T) hs hle_s).const_mul c_da),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_γ]
    have hsum_le :
        (1 / ν) * (∫ r in s..(s + T), normHSq L (u_t r)) +
          c_da * (∫ r in s..(s + T), normDASq L (u r)) ≤
        (1 / ν) * ((6 / α ^ 2) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) *
          (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) +
          (3 * gnConst ^ 4 * M1 ^ 2) / (Real.sqrt (lambda1 L) * α ^ 6) * T +
          3 * T * F_sq) +
        c_da * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hut_int (by positivity))
        (mul_le_mul_of_nonneg_left hda_le hc_da_nn)
    have halg :
        κ * ((1 / ν) * ((6 / α ^ 2) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) *
          (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) +
          (3 * gnConst ^ 4 * M1 ^ 2) / (Real.sqrt (lambda1 L) * α ^ 6) * T +
          3 * T * F_sq) +
        c_da * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq))) ≤ M := by
      have hmid : (4 * ν / α ^ 2) * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
          (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) ≤
          (8 * ν / α ^ 2) * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
          (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) := by
        have hcoef : 4 * ν / α ^ 2 ≤ 8 * ν / α ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hα2.le
        have hsum_nn : 0 ≤ M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq := by
          have := hf.1; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (by positivity)) hsum_nn
      have heq1 :
          κ * ((1 / ν) * ((6 / α ^ 2) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) *
            (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) +
            (3 * gnConst ^ 4 * M1 ^ 2) / (Real.sqrt (lambda1 L) * α ^ 6) * T +
            3 * T * F_sq) +
          c_da * ((1 / (2 * α ^ 2)) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq))) =
          (4 * ν / α ^ 2) * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
            (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) +
          (M - (8 * ν / α ^ 2) * (|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) *
            (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq)) := by
        dsimp only [M, κ, c_da, M3, nsAlphaErrorConstM3, T]
        field_simp [hν.ne', hα2.ne', hβ2.ne', hlam.ne', (Real.sqrt_pos.mpr hlam).ne']
        ring
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le hκ_nn).trans halg
  · have hU1 : normVSq L ((u s).embed hL one_le_two) ≤ M1 / α ^ 2 := by
      rw [le_div_iff₀ hα2]
      have hE := hM1_bound s hs
      have h0 := normHSq_nonneg hL.le ((u s).embed hL zero_le_two)
      nlinarith
    exact nsAlpha_diff_pointwise_step hL hν hα hβ hIh hη hh2 hh3
      (u s) (w s) (u_t s) (w_t s) (f s) hU1
      (hsol_u.pde_mode hL s hs) (hsol_w.pde_mode hL s hs)

/-- Non-vacuity witness showing that all parameter, interpolant, forcing, and solution
hypotheses of `bardina_cda_long_time_error` (`Theorem \ref{teoBardina}`) and
`nsAlpha_cda_long_time_error` (`Theorem \ref{teoNSalpha}`) are jointly satisfiable on nonzero
solutions with $\alpha \ne \beta$, $u_0 \ne 0$, $w_0 \ne u_0$, $f \ne 0$, and a genuinely
non-identity spectral truncation interpolant $I_h = P_N$. -/
theorem joint_hypotheses_inhabited :
    ∃ (L ν α β η c₁ c₂ h F_sq : ℝ) (hL : 0 < L)
      (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
      (f : ℝ → VVelField L 0)
      (u₀ w₀ : VVelField L 2)
      (u wB wN : ℝ → VVelField L 2)
      (u_t wB_t wN_t : ℝ → VVelField L 0),
      0 < ν ∧ 0 < α ∧ 0 < β ∧ α ≠ β ∧
      u₀ ≠ 0 ∧ w₀ ≠ u₀ ∧ (∀ t ≥ 0, f t ≠ 0) ∧
      (∃ φ : VVelField L 2, I_h φ ≠ φ.embed hL zero_le_two) ∧
      IsInterpolantApprox L c₁ c₂ h I_h ∧
      IsForceBound L f F_sq ∧
      (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (refBoundM1 L ν α hL u₀ F_sq ^ 2 / α ^ 4) < η ∧
      2 * η * c₁ * h ^ 2 < ν ∧
      2 * η * c₂ * h ^ 4 < ν * β ^ 2 ∧
      (576 * gnConst ^ 8 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (α ^ 4 * ν ^ 3) < η ∧
      η * c₁ * h ^ 2 + (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν +
        (432 * gnConst ^ 8 * β ^ 2 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (ν ^ 3 * α ^ 4) -
        η * β ^ 2 < 11 * ν / 16 ∧
      η * c₂ * h ^ 4 + (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν < (ν / 4) * β ^ 2 ∧
      IsBardinaSol L ν α u₀ f u u_t ∧
      IsBardinaCDASol L ν β η I_h w₀ f u wB wB_t ∧
      IsNSAlphaSol L ν α u₀ f u u_t ∧
      IsNSAlphaCDASol L ν β η I_h w₀ f u wN wN_t := by
  have hL : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; positivity
  set L : ℝ := 2 * Real.pi
  set E : ℝ := (2 * Real.pi) ^ 3 * 2
  set F_sq : ℝ := 4 * E
  set M1 : ℝ := 6 * E
  set T1 : ℝ := (27 * gnConst ^ 4 / 16) * 27 * M1 ^ 2
  set T4 : ℝ := 576 * gnConst ^ 8 * M1 ^ 2
  set η : ℝ := T1 + T4 + 1
  have hT1_nn : 0 ≤ T1 := by have := gnConst_pos; positivity
  have hT4_nn : 0 ≤ T4 := by have := gnConst_pos; positivity
  have hη1 : 1 ≤ η := by dsimp only [η]; linarith
  have hη : 0 < η := by linarith
  set h : ℝ := 1 / (8 * η)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 8 := by
    dsimp only [h]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hh_le1 : h ≤ 1 := hh_le.trans (by norm_num)
  have hηh : η * h = 1 / 8 := by dsimp only [h]; field_simp [hη.ne']
  set N : ℕ := Nat.ceil (1 / h) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_le : L / (2 * Real.pi * ((N : ℝ) + 1)) ≤ h := by
    have hLpi : L / (2 * Real.pi * ((N : ℝ) + 1)) = 1 / ((N : ℝ) + 1) := by
      dsimp only [L]; field_simp [Real.pi_ne_zero]
    rw [hLpi, div_le_iff₀ (by positivity)]
    have hceil : 1 / h ≤ (N : ℝ) :=
      (Nat.le_ceil (1 / h)).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (1 / h)))
    have h1N : 1 ≤ h * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hh_pos.le
      rwa [mul_div_cancel₀ _ hh_pos.ne'] at this
    linarith
  obtain ⟨u₀, w₀, f₀, u, wB, wN, u_t, wB_t, wN_t, hu0_norm, hu1_norm, hf0_norm,
    hu0_ne, hf0_ne, hw0_ne, hB, hNA, hBCDA, hNCDA⟩ :=
    singleMode_cda_witness zero_lt_one (by norm_num : (0 : ℝ) < 2) hη hN1 (α := 1) (a₀ := 1)
      (b₀ := 2)
  have hlam : lambda1 L = 1 := by
    dsimp only [L]; rw [lambda1_def]; field_simp [Real.pi_ne_zero]; norm_num
  have hM1_eq : refBoundM1 L 1 1 hL u₀ F_sq = M1 := by
    rw [refBoundM1_def, hu0_norm, hu1_norm, hlam]
    dsimp only [F_sq, M1]
    ring
  have hf_bound : IsForceBound L (fun _ ↦ f₀) F_sq := by
    refine ⟨by have := Real.pi_pos; positivity, fun _ _ ↦ ?_⟩
    rw [hf0_norm]
    dsimp only [F_sq]
    norm_num; rfl
  refine ⟨L, 1, 1, 2, η, 1, 1, h, F_sq, hL, spectralTruncInterp hL N, fun _ ↦ f₀,
    u₀, w₀, u, wB, wN, u_t, wB_t, wN_t, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    hu0_ne one_ne_zero, hw0_ne (by norm_num), fun _ _ ↦ hf0_ne one_ne_zero,
    spectralTruncInterp_ne_embed hL N,
    spectralTruncInterp_approx hL le_rfl zero_lt_one hh_pos N hN_le, hf_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, hB, hBCDA, hNA, hNCDA⟩
  · rw [hM1_eq]
    have hval : (27 * gnConst ^ 4 / 16) * ((3 / (1 : ℝ)) ^ 3) * (M1 ^ 2 / 1 ^ 4) = T1 := by
      dsimp only [T1]; ring
    rw [hval]; dsimp only [η]; linarith
  · have h2 : 2 * η * 1 * h ^ 2 = (1 / 4 : ℝ) * h := by
      calc 2 * η * 1 * h ^ 2 = 2 * (η * h) * h := by ring
        _ = 2 * (1 / 8) * h := by rw [hηh]
        _ = (1 / 4 : ℝ) * h := by ring
    linarith
  · have h4 : h ^ 4 ≤ h ^ 2 := by
      have : h ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg h]
    have h2 : 2 * η * 1 * h ^ 2 ≤ 1 / 32 := by
      calc 2 * η * 1 * h ^ 2 = 2 * (η * h) * h := by ring
        _ = (1 / 4 : ℝ) * h := by rw [hηh]; ring
        _ ≤ (1 / 4 : ℝ) * (1 / 8) := by linarith
        _ = 1 / 32 := by norm_num
    nlinarith
  · rw [hM1_eq]
    have hval : (576 * gnConst ^ 8 * M1 ^ 2) / ((1 : ℝ) ^ 4 * 1 ^ 3) = T4 := by
      dsimp only [T4]; ring
    rw [hval]; dsimp only [η]; linarith
  · rw [hM1_eq]
    have h1 : η * 1 * h ^ 2 ≤ 1 / 64 := by
      calc η * 1 * h ^ 2 = (η * h) * h := by ring
        _ = (1 / 8) * h := by rw [hηh]
        _ ≤ (1 / 8) * (1 / 8) := by linarith
        _ = 1 / 64 := by norm_num
    have h2 : (η ^ 2 * 1 * (2 : ℝ) ^ 2 * h ^ 2) / 1 = 1 / 16 := by
      calc (η ^ 2 * 1 * (2 : ℝ) ^ 2 * h ^ 2) / 1 = 4 * (η * h) ^ 2 := by ring
        _ = 4 * (1 / 8) ^ 2 := by rw [hηh]
        _ = 1 / 16 := by norm_num
    have h3 : (432 * gnConst ^ 8 * (2 : ℝ) ^ 2 * M1 ^ 2) / ((1 : ℝ) ^ 3 * 1 ^ 4) -
        η * (2 : ℝ) ^ 2 = -4 * T1 - T4 - 4 := by
      dsimp only [η, T4]; ring
    linarith
  · have h4 : h ^ 4 ≤ h ^ 2 := by
      have : h ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg h]
    have h1 : η * 1 * h ^ 4 ≤ 1 / 64 := by
      calc η * 1 * h ^ 4 ≤ η * 1 * h ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (η * h) * h := by ring
        _ = (1 / 8) * h := by rw [hηh]
        _ ≤ (1 / 8) * (1 / 8) := by linarith
        _ = 1 / 64 := by norm_num
    have h2 : (η ^ 2 * (2 : ℝ) ^ 2 * 1 * h ^ 4) / 1 ≤ 1 / 16 := by
      calc (η ^ 2 * (2 : ℝ) ^ 2 * 1 * h ^ 4) / 1
          ≤ (η ^ 2 * (2 : ℝ) ^ 2 * 1 * h ^ 2) / 1 := by
            gcongr
        _ = 4 * (η * h) ^ 2 := by ring
        _ = 4 * (1 / 8) ^ 2 := by rw [hηh]
        _ = 1 / 16 := by norm_num
    linarith

end Papers.arxiv_2409_03042
