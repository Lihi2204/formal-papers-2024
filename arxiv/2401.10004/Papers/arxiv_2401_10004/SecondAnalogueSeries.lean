module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10004.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2401_10004.IncompleteNuSeries
import Papers.arxiv_2401_10004.SecondAnalogue

/-!
# Section 4: Series, Differential Equations, and Bounds for `ρ(x, y, z)` (Theorem 2812b)

This module formalizes Theorem `\label{2812b}`(a)–(f) in Section 4 (lines 562–600) of Rafael Díaz,
*Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`): the power series
expansion and joint smoothness (`ContDiffOn ℝ ⊤`) of `ρ(x, y, z)` on `ℝ_{>0} × ℝ_{>0} × ℝ_{>1}`,
the partial derivative identities in `y` and `z`, Euler's homogeneity equation
`x ∂ρ/∂x + y ∂ρ/∂y = z ρ`, and the repaired upper bounds with `-γ` along with a counterexample
to the unadjusted sign in items (e)–(f).

## Main declarations

* `Papers.«arxiv-2401.10004».rho_eq_tsum` and `Papers.«arxiv-2401.10004».contDiffOn_rho`:
  Theorem `\label{2812b}`(a).
* `Papers.«arxiv-2401.10004».mul_deriv_rho_y`: Theorem `\label{2812b}`(b).
* `Papers.«arxiv-2401.10004».euler_homogeneity_rho`: Theorem `\label{2812b}`(c).
* `Papers.«arxiv-2401.10004».deriv_rho_z`: Theorem `\label{2812b}`(d).
* `Papers.«arxiv-2401.10004».thm_2812b_e_repaired`,
  `Papers.«arxiv-2401.10004».thm_2812b_f_repaired`, and
  `Papers.«arxiv-2401.10004».thm_2812b_e_counterexample`:
  repaired Theorem `\label{2812b}`(e)–(f) and counterexample to the unadjusted sign.

## Source correspondence

* Formalizes Section 4 (Theorem 19) of `main.tex` (`arXiv:2401.10004v2`).
* In Theorem 19(e)–(f), propagating the corrected sign of `γ` from Proposition 18(j),
  `thm_2812b_e_repaired` and `thm_2812b_f_repaired` prove the sharp upper bounds at `x = e^γ`
  and `x ≠ e^γ` (with denominator `log x - γ`), while `thm_2812b_e_counterexample` exhibits
  strict failure of the unadjusted bound at `z = 2` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### Theorem `\label{2812b}`(a)–(f): Series, Differential Equations, and Repaired Bounds
for `ρ(x, y, z)` -/

/-- Power series expansion of `ρ(x, y, z)` for `0 < x`, `0 < y`, and `1 < z`
(Theorem `\label{2812b}`(a), first part). -/
theorem rho_eq_tsum {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    rho x y z =
      x ^ z * ∑' n : ℕ,
        recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ (n + 1) /
          ((n + 1 : ℕ) : ℝ) := by
  have hu : 0 < y * (z - 1) ^ 2 / (2 * x) := by
    have hz1 : 0 < z - 1 := sub_pos.mpr hz; positivity
  rw [rho_eq_rpow_mul_incompleteNu hx hy.le hz.le, (hasSum_incompleteNu hu (z - 1)).tsum_eq]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `ρ(x, y, z)` on `ℝ_{>0} × ℝ_{>0} × ℝ_{>1}`
(Theorem `\label{2812b}`(a), second part). -/
theorem contDiffOn_rho :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ rho p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 1 < p.2.2} := by
  let U : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 1 < p.2.2}
  have heq : EqOn (fun p : ℝ × ℝ × ℝ ↦ rho p.1 p.2.1 p.2.2)
      (fun p : ℝ × ℝ × ℝ ↦
        p.1 ^ p.2.2 * incompleteNu (p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1)) (p.2.2 - 1)) U :=
    fun _ hp ↦ rho_eq_rpow_mul_incompleteNu hp.1 hp.2.1.le hp.2.2.le
  refine ContDiffOn.congr ?_ heq
  have hx_pow : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ p.2.2) U := by
    have heq2 : EqOn (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦ Real.exp (p.2.2 * Real.log p.1)) U := fun p hp ↦ by
      dsimp only; rw [Real.rpow_def_of_pos hp.1, mul_comm]
    refine ContDiffOn.congr ?_ heq2
    have hlog : ContDiffOn ℝ ω (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) U := fun p hp ↦
      ((Real.contDiffAt_log.mpr hp.1.ne').comp p contDiff_fst.contDiffAt).contDiffWithinAt
    exact (Real.contDiff_exp.comp_contDiffOn
      ((contDiff_snd.comp contDiff_snd).contDiffOn.mul hlog)).of_le le_top
  have hu_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1)) U := by
    refine ((((contDiff_fst.comp contDiff_snd).mul
        (((contDiff_snd.comp contDiff_snd).sub contDiff_const).pow 2)).contDiffOn).div
      (contDiff_const.mul contDiff_fst).contDiffOn ?_).of_le le_top
    intro p hp; have hx : 0 < p.1 := hp.1; positivity
  have hz_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - 1) U :=
    ((contDiff_snd.comp contDiff_snd).sub contDiff_const).contDiffOn.of_le le_top
  have hmaps : MapsTo
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1), p.2.2 - 1)) U
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    intro p hp; have hz1 : 0 < p.2.2 - 1 := sub_pos.mpr hp.2.2
    exact ⟨div_pos (mul_pos hp.2.1 (sq_pos_of_pos hz1)) (mul_pos zero_lt_two hp.1), hz1⟩
  exact hx_pow.mul (contDiffOn_incompleteNu.comp (hu_cd.prodMk hz_cd) hmaps)

private lemma hasDerivAt_rho_y {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    HasDerivAt (fun v : ℝ ↦ rho x v z)
      (x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (y * (z - 1) ^ 2 / (2 * x)) *
        ((z - 1) ^ 2 / (2 * x)))) y := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  let c : ℝ := (z - 1) ^ 2 / (2 * x)
  have hc : 0 < c := by positivity
  have hd_u : HasDerivAt (fun v : ℝ ↦ v * c) c y := by simpa using (hasDerivAt_id y).mul_const c
  have hd_comp : HasDerivAt (fun v : ℝ ↦ x ^ z * incompleteNu (v * c) (z - 1))
      (x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (y * c) * c)) y :=
    ((differentiableAt_incompleteNu_left (mul_pos hy hc) hz1).hasDerivAt.comp y hd_u).const_mul
      (x ^ z)
  have hev : (fun v : ℝ ↦ x ^ z * incompleteNu (v * c) (z - 1)) =ᶠ[𝓝 y]
      fun v : ℝ ↦ rho x v z := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    have hmul : v * c = v * (z - 1) ^ 2 / (2 * x) := by dsimp [c]; ring
    rw [hmul]; exact (rho_eq_rpow_mul_incompleteNu hx hv.le hz.le).symm
  have hc_eq : y * c = y * (z - 1) ^ 2 / (2 * x) := by dsimp [c]; ring
  have hd_comp' : HasDerivAt (fun v : ℝ ↦ x ^ z * incompleteNu (v * c) (z - 1))
      (x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (y * (z - 1) ^ 2 / (2 * x)) *
        ((z - 1) ^ 2 / (2 * x)))) y := by
    rw [hc_eq] at hd_comp; exact hd_comp
  exact hd_comp'.congr_of_eventuallyEq hev.symm

/-- Partial `y`-derivative identity `y ∂ρ/∂y = x^z ∑_{n=2}^∞ c_{n-2}(u) (z - 1)^n / n`
(Theorem `\label{2812b}`(b)). -/
theorem mul_deriv_rho_y {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    y * deriv (fun v : ℝ ↦ rho x v z) y =
      x ^ z * ∑' n : ℕ,
        recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ (n + 2) /
          ((n + 2 : ℕ) : ℝ) := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hu : 0 < y * (z - 1) ^ 2 / (2 * x) := by positivity
  rw [(hasDerivAt_rho_y hx hy hz).deriv]
  have heuler := (iteratedEulerOp_incompleteNu hu (le_refl 1) (z - 1)).tsum_eq
  simp only [Function.iterate_one] at heuler
  have hlin : y * (x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1))
      (y * (z - 1) ^ 2 / (2 * x)) * ((z - 1) ^ 2 / (2 * x)))) =
      x ^ z * ((y * (z - 1) ^ 2 / (2 * x)) *
        deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (y * (z - 1) ^ 2 / (2 * x))) := by ring
  rw [hlin, ← heuler]

/-- Euler homogeneity `x ∂ρ/∂x + y ∂ρ/∂y = z ρ` for `0 < x`, `0 < y`, and `1 < z`
(Theorem `\label{2812b}`(c)). -/
theorem euler_homogeneity_rho {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    x * deriv (fun u : ℝ ↦ rho u y z) x + y * deriv (fun v : ℝ ↦ rho x v z) y =
      z * rho x y z := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  let b : ℝ := y * (z - 1) ^ 2 / 2
  have hb : 0 < b := by positivity
  have hd_arg : HasDerivAt (fun u : ℝ ↦ b * u⁻¹) (b * (-1 / x ^ 2)) x :=
    ((hasDerivAt_inv hx.ne').const_mul b).congr_deriv (by ring)
  have hd_E : HasDerivAt (fun u : ℝ ↦ incompleteNu (b * u⁻¹) (z - 1))
      (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (b * x⁻¹) * (b * (-1 / x ^ 2))) x := by
    refine (differentiableAt_incompleteNu_left (mul_pos hb (inv_pos.mpr hx)) hz1).hasDerivAt.comp x
      hd_arg
  have hd_prod : HasDerivAt (fun u : ℝ ↦ u ^ z * incompleteNu (b * u⁻¹) (z - 1))
      (z * x ^ (z - 1) * incompleteNu (b * x⁻¹) (z - 1) +
        x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (b * x⁻¹) * (b * (-1 / x ^ 2)))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul hd_E
  have hev : (fun u : ℝ ↦ u ^ z * incompleteNu (b * u⁻¹) (z - 1)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ rho u y z := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    have heq_u : y * (z - 1) ^ 2 / (2 * u) = b * u⁻¹ := by dsimp [b]; ring
    rw [rho_eq_rpow_mul_incompleteNu hu hy.le hz.le, heq_u]
  rw [(hd_prod.congr_of_eventuallyEq hev.symm).deriv, (hasDerivAt_rho_y hx hy hz).deriv,
    rho_eq_rpow_mul_incompleteNu hx hy.le hz.le]
  have heq_u : y * (z - 1) ^ 2 / (2 * x) = b * x⁻¹ := by dsimp [b]; ring
  rw [heq_u]
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow : x * (z * x ^ (z - 1)) = z * x ^ z := by
    calc x * (z * x ^ (z - 1)) = z * (x ^ (z - 1) * x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = z * x ^ ((z - 1) + 1) := by rw [← Real.rpow_add hx]
      _ = z * x ^ z := by ring_nf
  have hcancel : x * (b * (-1 / x ^ 2)) + y * ((z - 1) ^ 2 / (2 * x)) = 0 := by
    dsimp [b]; field_simp [hx_ne]; ring
  calc x * (z * x ^ (z - 1) * incompleteNu (b * x⁻¹) (z - 1) +
          x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (b * x⁻¹) * (b * (-1 / x ^ 2)))) +
        y * (x ^ z * (deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (b * x⁻¹) *
          ((z - 1) ^ 2 / (2 * x))))
      = (x * (z * x ^ (z - 1))) * incompleteNu (b * x⁻¹) (z - 1) +
          x ^ z * deriv (fun w : ℝ ↦ incompleteNu w (z - 1)) (b * x⁻¹) *
            (x * (b * (-1 / x ^ 2)) + y * ((z - 1) ^ 2 / (2 * x))) := by ring
    _ = z * (x ^ z * incompleteNu (b * x⁻¹) (z - 1)) := by rw [hpow, hcancel]; ring

/-- Partial `z`-derivative identity for `ρ(x, y, z)` on `0 < x`, `0 < y`, and `1 < z`
(Theorem `\label{2812b}`(d)). -/
theorem deriv_rho_z {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    deriv (fun w : ℝ ↦ rho x y w) z =
      Real.log x * rho x y z + (2 * y / (z - 1)) * deriv (fun v : ℝ ↦ rho x v z) y +
        x ^ z * ∑' n : ℕ,
          recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ n := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  let u : ℝ → ℝ := fun w ↦ y * (w - 1) ^ 2 / (2 * x)
  have hu_pos : 0 < u z := by dsimp [u]; positivity
  have hdiff_E : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ incompleteNu q.1 q.2) (u z, z - 1) :=
    (contDiffOn_incompleteNu.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
        ⟨Set.mem_Ioi.mpr hu_pos, Set.mem_Ioi.mpr hz1⟩)).differentiableAt (by simp)
  have hd_u : HasDerivAt u (2 * y * (z - 1) / (2 * x)) z :=
    ((((hasDerivAt_id z).sub_const 1).pow 2).const_mul y |>.div_const (2 * x)).congr_deriv
      (by simp only [id_eq]; ring)
  have hd_uv : HasDerivAt (fun w : ℝ ↦ (u w, w - 1)) (2 * y * (z - 1) / (2 * x), 1) z :=
    hd_u.prodMk ((hasDerivAt_id z).sub_const 1)
  have hd_comp : HasDerivAt (fun w : ℝ ↦ incompleteNu (u w) (w - 1))
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ incompleteNu q.1 q.2) (u z, z - 1))
        (2 * y * (z - 1) / (2 * x), 1)) z := by
    simpa only [Function.comp_def] using hdiff_E.hasFDerivAt.comp_hasDerivAt z hd_uv
  have hF_lin : (fderiv ℝ (fun q : ℝ × ℝ ↦ incompleteNu q.1 q.2) (u z, z - 1))
      (2 * y * (z - 1) / (2 * x), 1) =
      (2 * y * (z - 1) / (2 * x)) * deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (u z) +
        deriv (fun b : ℝ ↦ incompleteNu (u z) b) (z - 1) := by
    let L := fderiv ℝ (fun q : ℝ × ℝ ↦ incompleteNu q.1 q.2) (u z, z - 1)
    have hvec : (2 * y * (z - 1) / (2 * x), (1 : ℝ)) =
        (2 * y * (z - 1) / (2 * x)) • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
    have hd1 : HasDerivAt (fun a : ℝ ↦ (a, z - 1)) (1, 0) (u z) :=
      (hasDerivAt_id (u z)).prodMk (hasDerivAt_const (u z) (z - 1))
    have hd2 : HasDerivAt (fun b : ℝ ↦ (u z, b)) (0, 1) (z - 1) :=
      (hasDerivAt_const (z - 1) (u z)).prodMk (hasDerivAt_id (z - 1))
    have hL1 : L (1, 0) = deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (u z) :=
      (hdiff_E.hasFDerivAt.comp_hasDerivAt (u z) hd1).deriv.symm
    have hL2 : L (0, 1) = deriv (fun b : ℝ ↦ incompleteNu (u z) b) (z - 1) :=
      (hdiff_E.hasFDerivAt.comp_hasDerivAt (z - 1) hd2).deriv.symm
    calc L (2 * y * (z - 1) / (2 * x), 1)
        = (2 * y * (z - 1) / (2 * x)) • L (1, 0) + (1 : ℝ) • L (0, 1) := by
          rw [hvec, map_add, map_smul, map_smul]
      _ = (2 * y * (z - 1) / (2 * x)) * deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (u z) +
            deriv (fun b : ℝ ↦ incompleteNu (u z) b) (z - 1) := by
          rw [hL1, hL2, smul_eq_mul, smul_eq_mul, one_mul]
  have hd_pow : HasDerivAt (fun w : ℝ ↦ x ^ w) (x ^ z * Real.log x) z := by
    simpa [mul_comm] using (hasDerivAt_id z).const_rpow hx
  have hd_prod : HasDerivAt (fun w : ℝ ↦ x ^ w * incompleteNu (u w) (w - 1))
      (x ^ z * Real.log x * incompleteNu (u z) (z - 1) +
        x ^ z * ((fderiv ℝ (fun q : ℝ × ℝ ↦ incompleteNu q.1 q.2) (u z, z - 1))
          (2 * y * (z - 1) / (2 * x), 1))) z :=
    hd_pow.mul hd_comp
  have hev : (fun w : ℝ ↦ x ^ w * incompleteNu (u w) (w - 1)) =ᶠ[𝓝 z]
      fun w : ℝ ↦ rho x y w := by
    filter_upwards [Ioi_mem_nhds hz] with w (hw : 1 < w)
    exact (rho_eq_rpow_mul_incompleteNu hx hy.le hw.le).symm
  rw [(hd_prod.congr_of_eventuallyEq hev.symm).deriv, hF_lin, (hasDerivAt_rho_y hx hy hz).deriv,
    rho_eq_rpow_mul_incompleteNu hx hy.le hz.le]
  have hderiv_b : deriv (fun b : ℝ ↦ incompleteNu (u z) b) (z - 1) =
      ∑' n : ℕ, recipGammaCoeffX n (u z) * (z - 1) ^ n := by
    have h1 := iteratedDeriv_incompleteNu_right hu_pos (le_refl 1) (z - 1)
    simp only [Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one, one_mul,
      Nat.add_sub_cancel, iteratedDeriv_one] at h1
    exact h1.tsum_eq.symm
  rw [hderiv_b]; dsimp only [u]
  have hz1_ne : z - 1 ≠ 0 := hz1.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hcoeff : x ^ z * (2 * y * (z - 1) / (2 * x)) =
      (2 * y / (z - 1)) * (x ^ z * ((z - 1) ^ 2 / (2 * x))) := by
    field_simp [hz1_ne, hx_ne]
  calc x ^ z * Real.log x * incompleteNu (y * (z - 1) ^ 2 / (2 * x)) (z - 1) +
        x ^ z * ((2 * y * (z - 1) / (2 * x)) *
          deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (y * (z - 1) ^ 2 / (2 * x)) +
          ∑' n : ℕ, recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ n)
      = Real.log x * (x ^ z * incompleteNu (y * (z - 1) ^ 2 / (2 * x)) (z - 1)) +
          (x ^ z * (2 * y * (z - 1) / (2 * x))) *
            deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (y * (z - 1) ^ 2 / (2 * x)) +
          x ^ z * ∑' n : ℕ, recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ n := by ring
    _ = Real.log x * (x ^ z * incompleteNu (y * (z - 1) ^ 2 / (2 * x)) (z - 1)) +
          (2 * y / (z - 1)) * (x ^ z *
            (deriv (fun a : ℝ ↦ incompleteNu a (z - 1)) (y * (z - 1) ^ 2 / (2 * x)) *
              ((z - 1) ^ 2 / (2 * x)))) +
          x ^ z * ∑' n : ℕ, recipGammaCoeffX n (y * (z - 1) ^ 2 / (2 * x)) * (z - 1) ^ n := by
        rw [hcoeff]; ring

/-- Repaired Theorem `\label{2812b}`(e):
`ρ(e^γ, 2 / (z - 1)^2, z) ≤ (z - 1) e^{γ z}` for `z > 1`. -/
theorem thm_2812b_e_repaired {z : ℝ} (hz : 1 < z) :
    rho (Real.exp Real.eulerMascheroniConstant) (2 / (z - 1) ^ 2) z ≤
      (z - 1) * Real.exp (Real.eulerMascheroniConstant * z) := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  rw [rho_eq_rpow_mul_incompleteNu (Real.exp_pos _) (by positivity) hz.le]
  have hu : (2 / (z - 1) ^ 2) * (z - 1) ^ 2 / (2 * Real.exp Real.eulerMascheroniConstant) =
      Real.exp (-Real.eulerMascheroniConstant) := by
    rw [Real.exp_neg]; have hz1_sq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hz1.ne'
    have hexp : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hz1_sq, hexp]
  rw [hu, ← Real.exp_mul]
  calc Real.exp (Real.eulerMascheroniConstant * z) *
        incompleteNu (Real.exp (-Real.eulerMascheroniConstant)) (z - 1)
      ≤ Real.exp (Real.eulerMascheroniConstant * z) * (z - 1) :=
        mul_le_mul_of_nonneg_left (incompleteNu_exp_neg_eulerMascheroni_le hz1.le)
          (Real.exp_pos _).le
    _ = (z - 1) * Real.exp (Real.eulerMascheroniConstant * z) := mul_comm _ _

/-- Repaired Theorem `\label{2812b}`(f):
`ρ(x, 2 / (z - 1)^2, z) ≤ (x^z - x e^{γ (z - 1)}) / (log x - γ)`
for `0 < x`, `x ≠ e^γ`, and `z > 1`. -/
theorem thm_2812b_f_repaired {x z : ℝ} (hx : 0 < x)
    (hx_ne : x ≠ Real.exp Real.eulerMascheroniConstant) (hz : 1 < z) :
    rho x (2 / (z - 1) ^ 2) z ≤
      (x ^ z - x * Real.exp (Real.eulerMascheroniConstant * (z - 1))) /
        (Real.log x - Real.eulerMascheroniConstant) := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  rw [rho_eq_rpow_mul_incompleteNu hx (by positivity) hz.le]
  have hu : (2 / (z - 1) ^ 2) * (z - 1) ^ 2 / (2 * x) = x⁻¹ := by
    have hz1_sq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hz1.ne'; field_simp [hz1_sq, hx.ne']
  rw [hu]
  have hx_inv_ne : x⁻¹ ≠ Real.exp (-Real.eulerMascheroniConstant) := by
    intro heq; apply hx_ne; rw [← inv_inv x, heq, Real.exp_neg, inv_inv]
  have hE := incompleteNu_le_exp_eulerMascheroni (inv_pos.mpr hx) hx_inv_ne hz1.le
  calc x ^ z * incompleteNu x⁻¹ (z - 1)
      ≤ x ^ z * (((x⁻¹) ^ (z - 1) * Real.exp (Real.eulerMascheroniConstant * (z - 1)) - 1) /
          (Real.log x⁻¹ + Real.eulerMascheroniConstant)) :=
        mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hx.le z)
    _ = (x ^ z - x * Real.exp (Real.eulerMascheroniConstant * (z - 1))) /
          (Real.log x - Real.eulerMascheroniConstant) := by
        rw [Real.log_inv, Real.inv_rpow hx.le]
        have hpow : x ^ z * (x ^ (z - 1))⁻¹ = x := by
          rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx,
            show z + -(z - 1) = 1 by ring, Real.rpow_one]
        rw [mul_div_assoc', mul_sub, mul_one, ← mul_assoc, hpow]
        have hden : -Real.log x + Real.eulerMascheroniConstant =
            -(Real.log x - Real.eulerMascheroniConstant) := by ring
        rw [hden, div_neg, ← neg_div, neg_sub]

/-- Counterexample to the unadjusted Theorem `\label{2812b}`(e) inequality
`ρ(e^{-γ}, 2 / (z - 1)^2, z) ≤ (z - 1) e^{-γ z}` at `z = 2`. -/
theorem thm_2812b_e_counterexample :
    (2 - 1 : ℝ) * Real.exp (-Real.eulerMascheroniConstant * 2) <
      rho (Real.exp (-Real.eulerMascheroniConstant)) (2 / (2 - 1 : ℝ) ^ 2) 2 := by
  rw [rho_eq_rpow_mul_incompleteNu (Real.exp_pos _) (by norm_num) (by norm_num)]
  have hu : (2 / (2 - 1 : ℝ) ^ 2) * (2 - 1 : ℝ) ^ 2 /
      (2 * Real.exp (-Real.eulerMascheroniConstant)) =
      Real.exp Real.eulerMascheroniConstant := by
    rw [Real.exp_neg]; have hexp : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp]
  rw [hu, show (2 : ℝ) - 1 = 1 by norm_num, ← Real.exp_mul, one_mul]
  calc Real.exp (-Real.eulerMascheroniConstant * 2)
      = Real.exp (-Real.eulerMascheroniConstant * 2) * 1 := (mul_one _).symm
    _ < Real.exp (-Real.eulerMascheroniConstant * 2) *
          incompleteNu (Real.exp Real.eulerMascheroniConstant) 1 :=
        mul_lt_mul_of_pos_left prop_2812a_j_counterexample (Real.exp_pos _)

end Papers.arxiv_2401_10004

end
