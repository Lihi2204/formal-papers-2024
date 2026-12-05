module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.EquationsOfMotion
public import Papers.arxiv_2402_19181.PerturbationTerms

/-!
# Fourth-Order Small-m Expansion of the HR4BP and Errata Disproof at L₄

This module proves the quadratic Taylor remainder for the inverse-cube gravitational force, the
complete fourth-order small-`m` asymptotic expansion of `hr4bpAccel` around `cr3bpAccel`, and the
formal `L₄(1 / 3)` disproof of the double-counted primary mass weights in the printed formula for
`[P]` (`arXiv:2402.19181`, Section 3.1).

## Main declarations

- **Inverse-cube Taylor remainder**: `norm_neg_inv_norm_cube_smul_sub_taylor_le`,
  `isBigO_neg_inv_norm_cube_smul_sub_taylor`.
- **Fourth-order small-`m` expansion of `hr4bpAccel`**: `exists_norm_hr4bpAccel_sub_taylor_le`,
  `isBigO_hr4bpAccel_sub_taylor`, `isBigO_hr4bpAccel_sub_secondOrder`,
  `isBigO_hr4bpAccel_sub_firstOrder`.
- **Errata counterexample and disproof at `L₄(1 / 3)`**: `hr4bpMatrixPPrinted`,
  `hr4bpPerturbH2Printed`, `hr4bpPerturbG2Printed`,
  `hr4bpMatrixPPrinted_ne_hr4bpMatrixP_lagrangePointL4`,
  `not_isLittleO_hr4bpAccel_printed_lagrangePointL4`,
  `not_isBigO_hr4bpAccel_printed_lagrangePointL4`.

## Source correspondence

- `3_1_EHEM.tex`: `\label{eqn:HR4BPgk}` and `\label{eqn:HR4BPhk}`.

## Formalization Notes

- **Location**: `3_1_EHEM.tex`, line 126.
- **Counterexample & disproof**: At `μ = 1 / 3`, `α = 0`, and `X = (lagrangePointL4 (1 / 3), 0)`,
  `hr4bpMatrixPPrinted` differs from `hr4bpMatrixP`
  (`hr4bpMatrixPPrinted_ne_hr4bpMatrixP_lagrangePointL4`),
  causing `hr4bpPerturbG2Printed` to fail both `o(m^2)` and `O(m^3)` remainders
  (`not_isLittleO_hr4bpAccel_printed_lagrangePointL4`,
  `not_isBigO_hr4bpAccel_printed_lagrangePointL4`).
- **Repair**: `hr4bpMatrixP` uses `κ₃`, yielding `isBigO_hr4bpAccel_sub_taylor`.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

private lemma toEuclideanLin_eq_vec3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin M v = !₂[M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2,
      M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2, M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2] := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]


/-! ### 3. Inverse-Cube Taylor Remainder and Fourth-Order Small-`m` Expansion of `hr4bpAccel` -/

private lemma abs_inv_cube_sub_bounds {a b s d : ℝ} (ha : 0 < a) (hb_lo : a / 2 ≤ b)
    (hb_hi : b ≤ (3 / 2 : ℝ) * a) (hd : 0 ≤ d) (hba : |b - a| ≤ d) (hs : |s| ≤ a * d)
    (hsq : b ^ 2 - a ^ 2 - 2 * s = d ^ 2) :
    |(b ^ 3)⁻¹ - (a ^ 3)⁻¹| ≤ (40 / a ^ 4) * d ∧
      |(b ^ 3)⁻¹ - (a ^ 3)⁻¹ + 3 * s / a ^ 5| ≤ (200 / a ^ 5) * d ^ 2 := by
  have hb : 0 < b := by linarith
  have hb3_lo : (1 / 8 : ℝ) * a ^ 3 ≤ b ^ 3 := by
    linarith [pow_le_pow_left₀ (by positivity) hb_lo 3,
      show (a / 2) ^ 3 = (1 / 8 : ℝ) * a ^ 3 by ring]
  have hq2 : b ^ 2 + a * b + a ^ 2 ≤ 5 * a ^ 2 := by nlinarith [sq_nonneg b]
  have hq2_nn : 0 ≤ b ^ 2 + a * b + a ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hden_pos : 0 < a ^ 3 * b ^ 3 := by positivity
    have hden_lo : (1 / 8 : ℝ) * a ^ 6 ≤ a ^ 3 * b ^ 3 :=
      (show (1 / 8 : ℝ) * a ^ 6 = a ^ 3 * ((1 / 8 : ℝ) * a ^ 3) by ring).trans_le
        (mul_le_mul_of_nonneg_left hb3_lo (by positivity))
    have hrat : (b ^ 3)⁻¹ - (a ^ 3)⁻¹ = -((b - a) * (b ^ 2 + a * b + a ^ 2)) / (a ^ 3 * b ^ 3) := by
      field_simp [ha.ne', hb.ne']; ring
    rw [hrat, abs_div, abs_neg, abs_mul, abs_of_nonneg hq2_nn, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    calc
      |b - a| * (b ^ 2 + a * b + a ^ 2) ≤ d * (5 * a ^ 2) := mul_le_mul hba hq2 hq2_nn hd
      _ = (40 / a ^ 4) * d * ((1 / 8 : ℝ) * a ^ 6) := by field_simp [ha.ne']; ring
      _ ≤ (40 / a ^ 4) * d * (a ^ 3 * b ^ 3) := mul_le_mul_of_nonneg_left hden_lo (by positivity)
  · set D : ℝ := a ^ 5 * b ^ 3 * (b + a)
    have hD_pos : 0 < D := by positivity
    have hD_lo : (3 / 16 : ℝ) * a ^ 9 ≤ D := by
      have hba_lo : (3 / 2 : ℝ) * a ≤ b + a := by linarith
      calc
        (3 / 16 : ℝ) * a ^ 9 = a ^ 5 * ((1 / 8 : ℝ) * a ^ 3 * ((3 / 2 : ℝ) * a)) := by ring
        _ ≤ a ^ 5 * (b ^ 3 * (b + a)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hb3_lo hba_lo (by positivity) (by positivity)) (by positivity)
        _ = D := by dsimp only [D]; ring
    have hq3 : 3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3 ≤ 32 * a ^ 3 := by
      have hb2 : b ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 := by nlinarith
      have hb3 : b ^ 3 ≤ (27 / 8 : ℝ) * a ^ 3 := (show b ^ 3 = b * b ^ 2 by ring).trans_le
        ((mul_le_mul hb_hi hb2 (sq_nonneg b) (by positivity)).trans_eq (by ring))
      linarith [pow_nonneg ha.le 3, show a * b ^ 2 ≤ (9 / 4 : ℝ) * a ^ 3 by nlinarith,
        show a ^ 2 * b ≤ (3 / 2 : ℝ) * a ^ 3 by nlinarith [sq_nonneg a]]
    have hq3_nn : 0 ≤ 3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3 := by positivity
    have hrat : (b ^ 3)⁻¹ - (a ^ 3)⁻¹ + 3 * s / a ^ 5 =
        (-a ^ 2 * (b ^ 2 + a * b + a ^ 2) * d ^ 2 +
          s * (b - a) * (3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3)) / D := by
      rw [← hsq]; have hbpa : b + a ≠ 0 := by positivity
      dsimp only [D]; field_simp [ha.ne', hb.ne', hbpa]; ring
    rw [hrat, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have hp1 : |-a ^ 2 * (b ^ 2 + a * b + a ^ 2) * d ^ 2| ≤ 5 * a ^ 4 * d ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a), abs_of_nonneg hq2_nn,
        abs_of_nonneg (sq_nonneg d)]
      exact (by gcongr : a ^ 2 * (b ^ 2 + a * b + a ^ 2) * d ^ 2 ≤
        a ^ 2 * (5 * a ^ 2) * d ^ 2).trans_eq (by ring)
    have hp2 : |s * (b - a) * (3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3)| ≤
        32 * a ^ 4 * d ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq3_nn]
      have hsba := (mul_le_mul hs hba (abs_nonneg _) (by positivity)).trans_eq
        (show (a * d) * d = a * d ^ 2 by ring)
      exact (mul_le_mul hsba hq3 hq3_nn (by positivity)).trans_eq (by ring)
    have hnum : |-a ^ 2 * (b ^ 2 + a * b + a ^ 2) * d ^ 2 +
        s * (b - a) * (3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3)| ≤
        37 * a ^ 4 * d ^ 2 := (abs_add_le _ _).trans (by linarith)
    calc
      _ ≤ 37 * a ^ 4 * d ^ 2 := hnum
      _ ≤ (375 / 10 : ℝ) * a ^ 4 * d ^ 2 := by nlinarith [pow_nonneg ha.le 4, sq_nonneg d]
      _ = (200 / a ^ 5) * d ^ 2 * ((3 / 16 : ℝ) * a ^ 9) := by field_simp [ha.ne']; ring
      _ ≤ (200 / a ^ 5) * d ^ 2 * D := mul_le_mul_of_nonneg_left hD_lo (by positivity)

/-- Explicit quadratic Taylor remainder bound for the Newtonian inverse-cube force field
$\bm{x} \mapsto -\|\bm{x}\|^{-3} \bm{x}$ on the ball $\|\bm{\delta}\| \le \|\bm{u}\| / 2$ around any
nonzero $\bm{u} \in \mathbb{R}^3$. -/
theorem norm_neg_inv_norm_cube_smul_sub_taylor_le {u δ : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) (hδ : ‖δ‖ ≤ ‖u‖ / 2) :
    ‖-(‖u + δ‖ ^ 3)⁻¹ • (u + δ) - (-(‖u‖ ^ 3)⁻¹ • u +
        Matrix.toEuclideanLin (-(‖u‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 / ‖u‖ ^ 5) • vecOuterProd u u) δ)‖ ≤ (240 / ‖u‖ ^ 4) * ‖δ‖ ^ 2 := by
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have htri : ‖u‖ ≤ ‖u + δ‖ + ‖δ‖ := by simpa [add_sub_cancel_right] using norm_add_le (u + δ) (-δ)
  have hba : |‖u + δ‖ - ‖u‖| ≤ ‖δ‖ := by
    simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (u + δ) u
  obtain ⟨hterm2, hterm1⟩ := abs_inv_cube_sub_bounds ha (by linarith)
    (by linarith [norm_add_le u δ]) (norm_nonneg δ) hba (abs_real_inner_le_norm u δ)
    (by linarith [norm_add_sq_real u δ])
  have hlin : Matrix.toEuclideanLin
      (-(‖u‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / ‖u‖ ^ 5) • vecOuterProd u u) δ =
      -(‖u‖ ^ 3)⁻¹ • δ + (3 * inner ℝ u δ / ‖u‖ ^ 5) • u := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, toEuclideanLin_vecOuterProd]
    rw [show Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) δ = δ by
      simp [Matrix.toEuclideanLin], smul_smul]; congr 2; ring
  have hdecomp : -(‖u + δ‖ ^ 3)⁻¹ • (u + δ) - (-(‖u‖ ^ 3)⁻¹ • u + Matrix.toEuclideanLin
        (-(‖u‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / ‖u‖ ^ 5) • vecOuterProd u u) δ) =
      -((‖u + δ‖ ^ 3)⁻¹ - (‖u‖ ^ 3)⁻¹ + 3 * inner ℝ u δ / ‖u‖ ^ 5) • u -
        ((‖u + δ‖ ^ 3)⁻¹ - (‖u‖ ^ 3)⁻¹) • δ := by
    rw [hlin]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdecomp]; refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have hv1 := (mul_le_mul_of_nonneg_right hterm1 ha.le).trans_eq
    (show ((200 / ‖u‖ ^ 5) * ‖δ‖ ^ 2) * ‖u‖ = (200 / ‖u‖ ^ 4) * ‖δ‖ ^ 2 by field_simp [ha.ne'])
  have hv2 := (mul_le_mul_of_nonneg_right hterm2 (norm_nonneg δ)).trans_eq
    (show ((40 / ‖u‖ ^ 4) * ‖δ‖) * ‖δ‖ = (40 / ‖u‖ ^ 4) * ‖δ‖ ^ 2 by ring)
  exact (add_le_add hv1 hv2).trans_eq (by ring)

/-- First-order Taylor expansion with $O(\|\bm{\delta}\|^2)$ remainder for the Newtonian
inverse-cube force field $\bm{x} \mapsto -\|\bm{x}\|^{-3} \bm{x}$ around any nonzero
$\bm{u} \in \mathbb{R}^3$. -/
theorem isBigO_neg_inv_norm_cube_smul_sub_taylor {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (fun δ : EuclideanSpace ℝ (Fin 3) ↦
        -(‖u + δ‖ ^ 3)⁻¹ • (u + δ) - (-(‖u‖ ^ 3)⁻¹ • u +
          Matrix.toEuclideanLin (-(‖u‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (3 / ‖u‖ ^ 5) • vecOuterProd u u) δ)) =O[nhds 0] (fun δ ↦ ‖δ‖ ^ 2) := by
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [Asymptotics.isBigO_iff']; refine ⟨240 / ‖u‖ ^ 4, by positivity, ?_⟩
  have hball : ∀ᶠ δ : EuclideanSpace ℝ (Fin 3) in nhds 0, ‖δ‖ < ‖u‖ / 2 :=
    (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))).eventually
      (gt_mem_nhds (by simpa using half_pos ha))
  filter_upwards [hball] with δ hδ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖δ‖)]
  exact norm_neg_inv_norm_cube_smul_sub_taylor_le hu hδ.le

private lemma norm_planar_vec_le (x y : ℝ) :
    ‖(!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ |x| + |y| := by
  rw [show (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) = x • iHat + y • jHat by
    ext i; fin_cases i <;> simp [iHat_def, jHat_def]]
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul])

private def hvoMode2 (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.cos (2 * α), (11 / 8 : ℝ) * Real.sin (2 * α), 0]
private def hvoMode3 (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(7 / 6 : ℝ) * Real.cos (2 * α), (13 / 6 : ℝ) * Real.sin (2 * α), 0]
private def hr4bpTidalLin (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin (-((1 - μ) * μ) • hr4bpMatrixP μ r)).toContinuousLinearMap
private def hr4bpGravVec (μ : ℝ) (r δ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - μ) • (-(‖cr3bpPrimaryVec1 μ r + μ • δ‖ ^ 3)⁻¹ • (cr3bpPrimaryVec1 μ r + μ • δ)) +
    μ • (-(‖cr3bpPrimaryVec2 μ r + -((1 - μ) • δ)‖ ^ 3)⁻¹ •
      (cr3bpPrimaryVec2 μ r + -((1 - μ) • δ)))

private lemma norm_hvoMode_bounds (α : ℝ) : ‖hvoMode2 α‖ ≤ 3 ∧ ‖hvoMode3 α‖ ≤ 4 := by
  refine ⟨(norm_planar_vec_le _ _).trans ?_, (norm_planar_vec_le _ _).trans ?_⟩
  · have hc : |-Real.cos (2 * α)| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one _
    have hs : |(11 / 8 : ℝ) * Real.sin (2 * α)| ≤ 11 / 8 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 8)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    linarith
  · have hc : |-(7 / 6 : ℝ) * Real.cos (2 * α)| ≤ 7 / 6 := by
      rw [abs_mul, abs_of_nonpos (by norm_num : -(7 / 6 : ℝ) ≤ 0), neg_neg]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    have hs : |(13 / 6 : ℝ) * Real.sin (2 * α)| ≤ 13 / 6 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 6)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    linarith

private lemma hr4bpAccel_sub_taylor_eq (μ m α : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m α X - (cr3bpAccel μ X + m • hr4bpPerturbG1 μ X +
        m ^ 2 • hr4bpPerturbG2 μ X α + m ^ 3 • hr4bpPerturbG3 μ X α) =
      (hvoMassScaleRatio m - (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2)) •
          hr4bpGravVec μ X.1 (hillVariationOrbit α m) +
        (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) •
          (hr4bpGravVec μ X.1 (hillVariationOrbit α m) -
            (hr4bpGravVec μ X.1 0 + m ^ 2 • hr4bpTidalLin μ X.1 (hvoMode2 α) +
              m ^ 3 • hr4bpTidalLin μ X.1 (hvoMode3 α))) +
        m ^ 4 • ((3 / 2 : ℝ) • hr4bpTidalLin μ X.1 (hvoMode2 α) +
          (2 : ℝ) • hr4bpTidalLin μ X.1 (hvoMode3 α) +
          ((3 / 2 : ℝ) * m) • hr4bpTidalLin μ X.1 (hvoMode3 α)) := by
  have hR1 : hr4bpPrimaryVec1 μ m α X.1 = cr3bpPrimaryVec1 μ X.1 + μ • hillVariationOrbit α m := by
    ext i; simp only [hr4bpPrimaryVec1_def, cr3bpPrimaryVec1_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hR2 : hr4bpPrimaryVec2 μ m α X.1 =
      cr3bpPrimaryVec2 μ X.1 + -((1 - μ) • hillVariationOrbit α m) := by
    ext i; simp only [hr4bpPrimaryVec2_def, cr3bpPrimaryVec2_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have hgrav : hvoMassScaleRatio m •
      (((1 - μ) / ‖hr4bpPrimaryVec1 μ m α X.1‖ ^ 3) • hr4bpPrimaryVec1 μ m α X.1 +
        (μ / ‖hr4bpPrimaryVec2 μ m α X.1‖ ^ 3) • hr4bpPrimaryVec2 μ m α X.1) =
      -(hvoMassScaleRatio m • hr4bpGravVec μ X.1 (hillVariationOrbit α m)) := by
    rw [hR1, hR2]; ext i
    simp only [hr4bpGravVec, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      div_eq_mul_inv]; ring
  have hLρ₂' : ((1 / 8 : ℝ) * (1 - μ) * μ) • Matrix.toEuclideanLin (hr4bpMatrixP μ X.1)
      !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0] = -hr4bpTidalLin μ X.1 (hvoMode2 α) := by
    have hv : hvoMode2 α = (1 / 8 : ℝ) • !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0] := by
      ext i; fin_cases i <;>
        simp only [hvoMode2, PiLp.smul_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, smul_eq_mul] <;> ring
    rw [hr4bpTidalLin, hv, LinearMap.coe_toContinuousLinearMap', map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, ← neg_smul]; congr 1; ring
  have hLρ₃ : (2 : ℝ) • hr4bpTidalLin μ X.1 (hvoMode2 α) + hr4bpTidalLin μ X.1 (hvoMode3 α) =
      hr4bpPerturbH3 μ X α := by
    have hc : (2 : ℝ) • hvoMode2 α + hvoMode3 α =
        (1 / 12 : ℝ) • !₂[-38 * Real.cos (2 * α), 59 * Real.sin (2 * α), 0] := by
      ext i; fin_cases i <;>
        simp only [hvoMode2, hvoMode3, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;> ring
    rw [← map_smul, ← map_add, hc, hr4bpTidalLin, hr4bpPerturbH3_def,
      LinearMap.coe_toContinuousLinearMap', map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    congr 1; ring
  rw [hr4bpAccel_def, hr4bpGradPotential_def, hgrav, sub_neg_eq_add, cr3bpAccel_def,
    hr4bpPerturbG1_def, hr4bpPerturbG2_def, hr4bpPerturbG3_def, ← hLρ₃, hr4bpPerturbH2_def,
    hLρ₂', sub_neg_eq_add, toEuclideanLin_eq_vec3]
  ext i; fin_cases i <;>
    simp only [cr3bpAccel_def, cr3bpGradPotential_def, hr4bpGravVec, smul_zero, neg_zero, add_zero,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul, div_eq_mul_inv] <;> ring

private lemma norm_hr4bpGravVec_sub_lin_le {μ : ℝ} {r δ : EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ r ≠ 0) (h2 : cr3bpPrimaryVec2 μ r ≠ 0)
    (hδ1 : ‖μ • δ‖ ≤ ‖cr3bpPrimaryVec1 μ r‖ / 2)
    (hδ2 : ‖-((1 - μ) • δ)‖ ≤ ‖cr3bpPrimaryVec2 μ r‖ / 2) :
    ‖hr4bpGravVec μ r δ - (hr4bpGravVec μ r 0 + hr4bpTidalLin μ r δ)‖ ≤
      (|1 - μ| * (240 / ‖cr3bpPrimaryVec1 μ r‖ ^ 4) * |μ| ^ 2 +
        |μ| * (240 / ‖cr3bpPrimaryVec2 μ r‖ ^ 4) * |1 - μ| ^ 2) * ‖δ‖ ^ 2 := by
  set u₁ := cr3bpPrimaryVec1 μ r
  set u₂ := cr3bpPrimaryVec2 μ r
  let T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun u ↦ -(‖u‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / ‖u‖ ^ 5) • vecOuterProd u u
  have hmat_id : ((1 - μ) * μ) • T u₁ - (μ * (1 - μ)) • T u₂ =
      -((1 - μ) * μ) • hr4bpMatrixP μ r := by
    ext i j; simp only [T, hr4bpMatrixP_def, u₁, u₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, one_div]; ring
  have hL_eq : (1 - μ) • Matrix.toEuclideanLin (T u₁) (μ • δ) +
      μ • Matrix.toEuclideanLin (T u₂) (-((1 - μ) • δ)) = hr4bpTidalLin μ r δ := by
    have h1w : (1 - μ) • Matrix.toEuclideanLin (T u₁) (μ • δ) =
        Matrix.toEuclideanLin (((1 - μ) * μ) • T u₁) δ := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    have h2w : μ • Matrix.toEuclideanLin (T u₂) (-((1 - μ) • δ)) =
        -Matrix.toEuclideanLin ((μ * (1 - μ)) • T u₂) δ := by
      rw [map_neg, map_smul, map_smul, LinearMap.smul_apply, smul_neg, smul_smul]
    rw [h1w, h2w, ← sub_eq_add_neg, ← LinearMap.sub_apply, ← map_sub, hmat_id, hr4bpTidalLin,
      LinearMap.coe_toContinuousLinearMap']
  have hsplit : hr4bpGravVec μ r δ - (hr4bpGravVec μ r 0 + hr4bpTidalLin μ r δ) =
      (1 - μ) • (-(‖u₁ + μ • δ‖ ^ 3)⁻¹ • (u₁ + μ • δ) -
        (-(‖u₁‖ ^ 3)⁻¹ • u₁ + Matrix.toEuclideanLin (T u₁) (μ • δ))) +
      μ • (-(‖u₂ + -((1 - μ) • δ)‖ ^ 3)⁻¹ • (u₂ + -((1 - μ) • δ)) -
        (-(‖u₂‖ ^ 3)⁻¹ • u₂ + Matrix.toEuclideanLin (T u₂) (-((1 - μ) • δ)))) := by
    rw [← hL_eq]; ext i
    simp only [hr4bpGravVec, u₁, u₂, smul_zero, neg_zero, add_zero, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have ht1 : ‖-(‖u₁ + μ • δ‖ ^ 3)⁻¹ • (u₁ + μ • δ) -
      (-(‖u₁‖ ^ 3)⁻¹ • u₁ + Matrix.toEuclideanLin (T u₁) (μ • δ))‖ ≤
      (240 / ‖u₁‖ ^ 4) * |μ| ^ 2 * ‖δ‖ ^ 2 :=
    (norm_neg_inv_norm_cube_smul_sub_taylor_le h1 hδ1).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs]; ring)
  have ht2 : ‖-(‖u₂ + -((1 - μ) • δ)‖ ^ 3)⁻¹ • (u₂ + -((1 - μ) • δ)) -
      (-(‖u₂‖ ^ 3)⁻¹ • u₂ + Matrix.toEuclideanLin (T u₂) (-((1 - μ) • δ)))‖ ≤
      (240 / ‖u₂‖ ^ 4) * |1 - μ| ^ 2 * ‖δ‖ ^ 2 :=
    (norm_neg_inv_norm_cube_smul_sub_taylor_le h2 hδ2).trans_eq
      (by rw [norm_neg, norm_smul, Real.norm_eq_abs]; ring)
  exact (add_le_add (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ht2 (abs_nonneg _))).trans_eq (by ring)

private lemma small_m_pow_bounds {m : ℝ} (hm : |m| ≤ 1) :
    m ^ 2 ≤ 1 ∧ |m| ^ 3 ≤ m ^ 2 ∧ m ^ 4 ≤ m ^ 2 ∧ |m| ^ 3 ≤ 1 ∧ m ^ 4 ≤ 1 ∧
      |1 + 2 * m + (3 / 2 : ℝ) * m ^ 2| ≤ 5 := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
  have hm3 : |m| ^ 3 ≤ m ^ 2 := by
    calc |m| ^ 3 = m ^ 2 * |m| := by rw [← sq_abs]; ring
      _ ≤ m ^ 2 * 1 := mul_le_mul_of_nonneg_left hm (sq_nonneg m)
      _ = m ^ 2 := mul_one _
  refine ⟨hm2, hm3, by nlinarith [sq_nonneg m], hm3.trans hm2, by nlinarith [sq_nonneg m], ?_⟩
  rw [abs_le]; constructor <;> nlinarith [abs_le.mp hm, sq_nonneg m]

/-- Uniform-in-$\alpha$ fourth-order small-$m$ bound for `hr4bpAccel` away from the two CR3BP
primaries. -/
theorem exists_norm_hr4bpAccel_sub_taylor_le {μ : ℝ}
    {X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ X.1 ≠ 0) (h2 : cr3bpPrimaryVec2 μ X.1 ≠ 0) :
    ∃ C > 0, ∀ᶠ m in nhds 0, ∀ α : ℝ,
      ‖hr4bpAccel μ m α X - (cr3bpAccel μ X + m • hr4bpPerturbG1 μ X +
          m ^ 2 • hr4bpPerturbG2 μ X α + m ^ 3 • hr4bpPerturbG3 μ X α)‖ ≤ C * m ^ 4 := by
  set u₁ := cr3bpPrimaryVec1 μ X.1; set u₂ := cr3bpPrimaryVec2 μ X.1
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr h1
  have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr h2
  obtain ⟨Cρ, hCρ_pos, hCρ_ev⟩ := exists_norm_hillVariationOrbit_sub_le
  obtain ⟨CS, hCS_pos, hCS_ev⟩ := Asymptotics.isBigO_iff'.mp isBigO_hvoMassScaleRatio
  let Kρ : ℝ := 7 + Cρ
  have hm_lt_one := (continuous_abs.tendsto (0 : ℝ)).eventually
    (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hm_ball1 := (by fun_prop : ContinuousAt (fun m : ℝ ↦ |μ| * Kρ * m ^ 2) 0).tendsto.eventually
    (gt_mem_nhds (by rw [zero_pow two_ne_zero, mul_zero]; exact half_pos hu₁_pos))
  have hm_ball2 : ∀ᶠ m in nhds (0 : ℝ), |1 - μ| * Kρ * m ^ 2 < ‖u₂‖ / 2 :=
    (by fun_prop : ContinuousAt (fun m : ℝ ↦ |1 - μ| * Kρ * m ^ 2) 0).tendsto.eventually
      (gt_mem_nhds (by rw [zero_pow two_ne_zero, mul_zero]; exact half_pos hu₂_pos))
  let CG : ℝ :=
    (|1 - μ| * (240 / ‖u₁‖ ^ 4) * |μ| ^ 2 + |μ| * (240 / ‖u₂‖ ^ 4) * |1 - μ| ^ 2) * Kρ ^ 2
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  set L := hr4bpTidalLin μ X.1; set G₀ := hr4bpGravVec μ X.1 0
  have hL_nn : 0 ≤ ‖L‖ := norm_nonneg L
  have hCGL : 0 ≤ CG + ‖L‖ * Cρ := add_nonneg hCG (mul_nonneg hL_nn hCρ_pos.le)
  have hLG₀ : 0 ≤ ‖G₀‖ + 7 * ‖L‖ + CG + ‖L‖ * Cρ := by linarith [norm_nonneg G₀]
  let Ctot := 1 + CS * (‖G₀‖ + 7 * ‖L‖ + CG + ‖L‖ * Cρ) + 5 * (CG + ‖L‖ * Cρ) + (37 / 2 : ℝ) * ‖L‖
  refine ⟨Ctot, by dsimp only [Ctot]; linarith [mul_nonneg hCS_pos.le hLG₀], ?_⟩
  filter_upwards [hCρ_ev, hCS_ev, hm_lt_one, hm_ball1, hm_ball2] with m hmρ hmS hm1 hmb1 hmb2 α
  set ρ := hillVariationOrbit α m
  obtain ⟨hρ₂_norm, hρ₃_norm⟩ := norm_hvoMode_bounds α
  have hm_abs : |m| ≤ 1 := hm1.le
  obtain ⟨hm2_1, hm3_m2, hm4_m2, hm3_1, hm4_1, hS₂_abs⟩ := small_m_pow_bounds hm_abs
  have hρ_sub : ‖ρ - (m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α)‖ ≤ Cρ * m ^ 4 := hmρ α
  have hρ_norm : ‖ρ‖ ≤ Kρ * m ^ 2 := by
    have htri := (congr_arg norm (sub_add_cancel ρ
      (m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α)).symm).trans_le (norm_add_le _ _)
    have hmain : ‖m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α‖ ≤ 7 * m ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m),
        abs_pow]
      linarith [mul_le_mul_of_nonneg_left hρ₂_norm (sq_nonneg m),
        mul_le_mul hm3_m2 hρ₃_norm (norm_nonneg _) (sq_nonneg m)]
    linarith [mul_le_mul_of_nonneg_left hm4_m2 hCρ_pos.le,
      show Cρ * m ^ 2 + 7 * m ^ 2 = Kρ * m ^ 2 by dsimp only [Kρ]; ring]
  have hδ1_le : ‖μ • ρ‖ ≤ ‖u₁‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hρ_norm (abs_nonneg μ), hmb1]
  have hδ2_le : ‖-((1 - μ) • ρ)‖ ≤ ‖u₂‖ / 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hρ_norm (abs_nonneg (1 - μ)), hmb2]
  have hG_lin : ‖hr4bpGravVec μ X.1 ρ - (G₀ + L ρ)‖ ≤ CG * m ^ 4 := by
    have hρ2_sq := (pow_le_pow_left₀ (norm_nonneg ρ) hρ_norm 2).trans_eq
      (show (Kρ * m ^ 2) ^ 2 = Kρ ^ 2 * m ^ 4 by ring)
    exact ((norm_hr4bpGravVec_sub_lin_le h1 h2 hδ1_le hδ2_le).trans
      (mul_le_mul_of_nonneg_left hρ2_sq (by positivity))).trans_eq (by dsimp only [CG]; ring)
  have hG_poly : ‖hr4bpGravVec μ X.1 ρ - (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α))‖ ≤
      (CG + ‖L‖ * Cρ) * m ^ 4 := by
    rw [show hr4bpGravVec μ X.1 ρ - (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α)) =
      (hr4bpGravVec μ X.1 ρ - (G₀ + L ρ)) +
        L (ρ - (m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α)) by
      rw [map_sub, map_add, map_smul, map_smul]; abel]
    have hLs : ‖L (ρ - (m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α))‖ ≤ ‖L‖ * Cρ * m ^ 4 :=
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hρ_sub hL_nn)).trans_eq (by ring)
    linarith [norm_add_le (hr4bpGravVec μ X.1 ρ - (G₀ + L ρ))
      (L (ρ - (m ^ 2 • hvoMode2 α + m ^ 3 • hvoMode3 α))),
      show CG * m ^ 4 + ‖L‖ * Cρ * m ^ 4 = (CG + ‖L‖ * Cρ) * m ^ 4 by ring]
  have hL2 : ‖L (hvoMode2 α)‖ ≤ 3 * ‖L‖ := by
    linarith [(L.le_opNorm (hvoMode2 α)).trans (mul_le_mul_of_nonneg_left hρ₂_norm hL_nn)]
  have hL3 : ‖L (hvoMode3 α)‖ ≤ 4 * ‖L‖ := by
    linarith [(L.le_opNorm (hvoMode3 α)).trans (mul_le_mul_of_nonneg_left hρ₃_norm hL_nn)]
  have hG_bdd : ‖hr4bpGravVec μ X.1 ρ‖ ≤ ‖G₀‖ + 7 * ‖L‖ + CG + ‖L‖ * Cρ := by
    have htri1 := (congr_arg norm (sub_add_cancel (hr4bpGravVec μ X.1 ρ)
      (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α))).symm).trans_le (norm_add_le _ _)
    have hbL2 : ‖m ^ 2 • L (hvoMode2 α)‖ ≤ 3 * ‖L‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m)]
      exact (mul_le_mul hm2_1 hL2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hbL3 : ‖m ^ 3 • L (hvoMode3 α)‖ ≤ 4 * ‖L‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact (mul_le_mul hm3_1 hL3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [norm_add_le (G₀ + m ^ 2 • L (hvoMode2 α)) (m ^ 3 • L (hvoMode3 α)),
      norm_add_le G₀ (m ^ 2 • L (hvoMode2 α)), mul_le_of_le_one_right hCGL hm4_1]
  set S₂ : ℝ := 1 + 2 * m + (3 / 2 : ℝ) * m ^ 2
  have hm4_nn : 0 ≤ m ^ 4 := by positivity
  have hS_sub : |hvoMassScaleRatio m - S₂| ≤ CS * m ^ 4 := by
    have hmS' := hmS; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm4_nn] at hmS'
    exact hmS'
  rw [hr4bpAccel_sub_taylor_eq μ m α X]
  change ‖(hvoMassScaleRatio m - S₂) • hr4bpGravVec μ X.1 ρ +
      S₂ • (hr4bpGravVec μ X.1 ρ - (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α))) +
      m ^ 4 • ((3 / 2 : ℝ) • L (hvoMode2 α) + (2 : ℝ) • L (hvoMode3 α) +
        ((3 / 2 : ℝ) * m) • L (hvoMode3 α))‖ ≤ Ctot * m ^ 4
  have hp1 : ‖(hvoMassScaleRatio m - S₂) • hr4bpGravVec μ X.1 ρ‖ ≤
      CS * (‖G₀‖ + 7 * ‖L‖ + CG + ‖L‖ * Cρ) * m ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hS_sub hG_bdd (norm_nonneg _) (mul_nonneg hCS_pos.le hm4_nn)).trans_eq
      (by ring)
  have hp2 : ‖S₂ • (hr4bpGravVec μ X.1 ρ -
      (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α)))‖ ≤ 5 * (CG + ‖L‖ * Cρ) * m ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hS₂_abs hG_poly (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq
      (by ring)
  have hp3 : ‖m ^ 4 • ((3 / 2 : ℝ) • L (hvoMode2 α) + (2 : ℝ) • L (hvoMode3 α) +
      ((3 / 2 : ℝ) * m) • L (hvoMode3 α))‖ ≤ (37 / 2 : ℝ) * ‖L‖ * m ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm4_nn]
    have ha1 := norm_add_le ((3 / 2 : ℝ) • L (hvoMode2 α) + (2 : ℝ) • L (hvoMode3 α))
      (((3 / 2 : ℝ) * m) • L (hvoMode3 α))
    have ha2 := norm_add_le ((3 / 2 : ℝ) • L (hvoMode2 α)) ((2 : ℝ) • L (hvoMode3 α))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at ha1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2
    have hm_term := (mul_le_mul (show (3 / 2 : ℝ) * |m| ≤ 3 / 2 by linarith) hL3
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
      (show (3 / 2 : ℝ) * (4 * ‖L‖) = 6 * ‖L‖ by ring)
    exact (mul_le_mul_of_nonneg_left (show ‖(3 / 2 : ℝ) • L (hvoMode2 α) +
      (2 : ℝ) • L (hvoMode3 α) + ((3 / 2 : ℝ) * m) • L (hvoMode3 α)‖ ≤ (37 / 2 : ℝ) * ‖L‖ by
      linarith) hm4_nn).trans_eq (by ring)
  have htri1 := norm_add_le ((hvoMassScaleRatio m - S₂) • hr4bpGravVec μ X.1 ρ +
    S₂ • (hr4bpGravVec μ X.1 ρ - (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α))))
    (m ^ 4 • ((3 / 2 : ℝ) • L (hvoMode2 α) + (2 : ℝ) • L (hvoMode3 α) +
      ((3 / 2 : ℝ) * m) • L (hvoMode3 α)))
  have htri2 := norm_add_le ((hvoMassScaleRatio m - S₂) • hr4bpGravVec μ X.1 ρ)
    (S₂ • (hr4bpGravVec μ X.1 ρ - (G₀ + m ^ 2 • L (hvoMode2 α) + m ^ 3 • L (hvoMode3 α))))
  linarith [show CS * (‖G₀‖ + 7 * ‖L‖ + CG + ‖L‖ * Cρ) * m ^ 4 + 5 * (CG + ‖L‖ * Cρ) * m ^ 4 +
    (37 / 2 : ℝ) * ‖L‖ * m ^ 4 + m ^ 4 = Ctot * m ^ 4 by dsimp only [Ctot]; ring]

/-- Fourth-order small-$m$ Taylor expansion of `hr4bpAccel` around the autonomous CR3BP limit at
any collision-free state `X`. -/
theorem isBigO_hr4bpAccel_sub_taylor {μ α : ℝ}
    {X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ X.1 ≠ 0) (h2 : cr3bpPrimaryVec2 μ X.1 ≠ 0) :
    (fun m ↦ hr4bpAccel μ m α X - (cr3bpAccel μ X + m • hr4bpPerturbG1 μ X +
        m ^ 2 • hr4bpPerturbG2 μ X α + m ^ 3 • hr4bpPerturbG3 μ X α))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_hr4bpAccel_sub_taylor_le h1 h2
  rw [Asymptotics.isBigO_iff']; refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hC] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m ^ 4)]; exact hm α

private lemma isLittleO_pow_succ_nhds_zero (k : ℕ) :
    (fun m : ℝ ↦ m ^ (k + 1)) =o[nhds 0] (fun m ↦ m ^ k) := by
  have hid : (fun m : ℝ ↦ m) =o[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]; exact continuous_id.tendsto 0
  exact (hid.mul_isBigO (Asymptotics.isBigO_refl (fun m : ℝ ↦ m ^ k) (nhds 0))).congr'
    (Filter.Eventually.of_forall fun m ↦ (pow_succ' m k).symm)
    (Filter.Eventually.of_forall fun m ↦ one_mul (m ^ k))

private lemma isBigO_pow_smul_const (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fun m : ℝ ↦ m ^ k • v) =O[nhds 0] (fun m ↦ m ^ k) :=
  Asymptotics.IsBigO.of_bound ‖v‖ (Filter.Eventually.of_forall fun m ↦ by rw [norm_smul, mul_comm])

/-- Second-order small-$m$ Taylor expansion of `hr4bpAccel` with $O(m^3)$ remainder away from the
two CR3BP primaries. -/
theorem isBigO_hr4bpAccel_sub_secondOrder {μ α : ℝ}
    {X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ X.1 ≠ 0) (h2 : cr3bpPrimaryVec2 μ X.1 ≠ 0) :
    (fun m ↦ hr4bpAccel μ m α X -
        (cr3bpAccel μ X + m • hr4bpPerturbG1 μ X + m ^ 2 • hr4bpPerturbG2 μ X α))
      =O[nhds 0] (fun m ↦ m ^ 3) :=
  (((isBigO_hr4bpAccel_sub_taylor (α := α) h1 h2).trans
    (isLittleO_pow_succ_nhds_zero 3).isBigO).add
    (isBigO_pow_smul_const 3 (hr4bpPerturbG3 μ X α))).congr'
    (Filter.Eventually.of_forall fun m ↦ by dsimp only; abel) Filter.EventuallyEq.rfl

/-- First-order small-$m$ Taylor expansion of `hr4bpAccel` with $O(m^2)$ remainder away from the
two CR3BP primaries. -/
theorem isBigO_hr4bpAccel_sub_firstOrder {μ α : ℝ}
    {X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ X.1 ≠ 0) (h2 : cr3bpPrimaryVec2 μ X.1 ≠ 0) :
    (fun m ↦ hr4bpAccel μ m α X - (cr3bpAccel μ X + m • hr4bpPerturbG1 μ X))
      =O[nhds 0] (fun m ↦ m ^ 2) :=
  (((isBigO_hr4bpAccel_sub_secondOrder (α := α) h1 h2).trans
    (isLittleO_pow_succ_nhds_zero 2).isBigO).add
    (isBigO_pow_smul_const 2 (hr4bpPerturbG2 μ X α))).congr'
    (Filter.Eventually.of_forall fun m ↦ by dsimp only; abel) Filter.EventuallyEq.rfl


/-! ### 5. Errata Disproof of the Printed Primary Tidal Matrix at `L₄` -/

/-- Literal printed primary matrix retaining erroneous mass weights in its isotropic part. -/
def hr4bpMatrixPPrinted (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3 - μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (3 / ‖cr3bpPrimaryVec1 μ r‖ ^ 5) • vecOuterProd (cr3bpPrimaryVec1 μ r) (cr3bpPrimaryVec1 μ r) +
    (3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) • vecOuterProd (cr3bpPrimaryVec2 μ r) (cr3bpPrimaryVec2 μ r)
lemma hr4bpMatrixPPrinted_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixPPrinted μ r =
      ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3 - μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (3 / ‖cr3bpPrimaryVec1 μ r‖ ^ 5) •
          vecOuterProd (cr3bpPrimaryVec1 μ r) (cr3bpPrimaryVec1 μ r) +
        (3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) •
          vecOuterProd (cr3bpPrimaryVec2 μ r) (cr3bpPrimaryVec2 μ r) := by rfl

/-- Second-order non-autonomous term $\bm{h}_{2, \mathrm{printed}}$ formed with
`hr4bpMatrixPPrinted`. -/
def hr4bpPerturbH2Printed (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -(3 / 2 : ℝ) • Matrix.toEuclideanLin
      (Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
        ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, 2 / 3]]) X.1 -
    ((1 / 8 : ℝ) * (1 - μ) * μ) • Matrix.toEuclideanLin (hr4bpMatrixPPrinted μ X.1)
      !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0]
lemma hr4bpPerturbH2Printed_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbH2Printed μ X α = -(3 / 2 : ℝ) • Matrix.toEuclideanLin
        (Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
          ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, 2 / 3]]) X.1 -
      ((1 / 8 : ℝ) * (1 - μ) * μ) • Matrix.toEuclideanLin (hr4bpMatrixPPrinted μ X.1)
        !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0] := by rfl

/-- Second-order perturbation term $\bm{g}_{2, \mathrm{printed}}$ formed with
`hr4bpMatrixPPrinted`. -/
def hr4bpPerturbG2Printed (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (3 : ℝ) • euclidCross omegaVec X.2 + (3 / 2 : ℝ) • cr3bpAccel μ X + hr4bpPerturbH2Printed μ X α
lemma hr4bpPerturbG2Printed_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbG2Printed μ X α = (3 : ℝ) • euclidCross omegaVec X.2 +
      (3 / 2 : ℝ) • cr3bpAccel μ X + hr4bpPerturbH2Printed μ X α := by rfl

private lemma hr4bpMatrixPPrinted_sub_hr4bpMatrixP_lagrangePointL4 (μ : ℝ) :
    hr4bpMatrixPPrinted μ (lagrangePointL4 μ) - hr4bpMatrixP μ (lagrangePointL4 μ) =
      (1 - 2 * μ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [hr4bpMatrixPPrinted_def, hr4bpMatrixP_def, norm_cr3bpPrimaryVec1_lagrangePointL4,
    norm_cr3bpPrimaryVec2_lagrangePointL4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_pow, div_one]
  ring

/-- At $\mu = 1 / 3 \in (0, 1)$ and the collision-free equilateral equilibrium $L_4(1 / 3)$,
`hr4bpMatrixPPrinted` disagrees with `hr4bpMatrixP`. -/
theorem hr4bpMatrixPPrinted_ne_hr4bpMatrixP_lagrangePointL4 :
    hr4bpMatrixPPrinted (1 / 3) (lagrangePointL4 (1 / 3)) ≠
      hr4bpMatrixP (1 / 3) (lagrangePointL4 (1 / 3)) := by
  intro heq; have hsub := sub_eq_zero.mpr heq
  rw [hr4bpMatrixPPrinted_sub_hr4bpMatrixP_lagrangePointL4] at hsub
  have h00 := congr_fun (congr_fun hsub 0) 0
  norm_num [Matrix.smul_apply] at h00

/-- Formal disproof of the unedited second-order acceleration expansion at $o(m^2)$: at $\mu =
1 / 3$, $\alpha = 0$, and $X = (L_4(1 / 3), \bm{0})$, replacing `hr4bpPerturbG2` by
`hr4bpPerturbG2Printed` fails $o(m^2)$ as $m \to 0$. -/
theorem not_isLittleO_hr4bpAccel_printed_lagrangePointL4 :
    ¬ ((fun m ↦ hr4bpAccel (1 / 3) m 0 (lagrangePointL4 (1 / 3), 0) -
          (cr3bpAccel (1 / 3) (lagrangePointL4 (1 / 3), 0) +
            m • hr4bpPerturbG1 (1 / 3) (lagrangePointL4 (1 / 3), 0) +
            m ^ 2 • hr4bpPerturbG2Printed (1 / 3) (lagrangePointL4 (1 / 3), 0) 0))
        =o[nhds 0] (fun m ↦ m ^ 2)) := by
  intro hprint
  let X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (lagrangePointL4 (1 / 3), 0)
  have htrue := (isBigO_hr4bpAccel_sub_secondOrder (α := 0) (X := X)
    (cr3bpPrimaryVec1_lagrangePointL4_ne_zero (1 / 3))
    (cr3bpPrimaryVec2_lagrangePointL4_ne_zero (1 / 3))).trans_isLittleO
    (isLittleO_pow_succ_nhds_zero 2)
  let Δ : EuclideanSpace ℝ (Fin 3) := hr4bpPerturbG2 (1 / 3) X 0 - hr4bpPerturbG2Printed (1 / 3) X 0
  have hΔ0 : Δ 0 = -(2 / 27 : ℝ) := by
    have hdiff : Δ = ((1 / 8 : ℝ) * (1 - (1 / 3 : ℝ)) * (1 / 3 : ℝ)) •
        Matrix.toEuclideanLin (hr4bpMatrixPPrinted (1 / 3) (lagrangePointL4 (1 / 3)) -
          hr4bpMatrixP (1 / 3) (lagrangePointL4 (1 / 3)))
          !₂[-8 * Real.cos (2 * (0 : ℝ)), 11 * Real.sin (2 * (0 : ℝ)), 0] := by
      rw [map_sub]; ext i
      simp only [Δ, X, hr4bpPerturbG2_def, hr4bpPerturbG2Printed_def, hr4bpPerturbH2_def,
        hr4bpPerturbH2Printed_def, LinearMap.sub_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hr4bpMatrixPPrinted_sub_hr4bpMatrixP_lagrangePointL4, toEuclideanLin_eq_vec3] at hdiff
    rw [hdiff]
    simp only [PiLp.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.cons_val,
      Fin.reduceEq, ite_true, ite_false, smul_eq_mul, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
    rw [hΔ0, PiLp.zero_apply] at hc; norm_num at hc
  have hdiff_o : (fun m : ℝ ↦ m ^ 2 • Δ) =o[nhds 0] (fun m ↦ m ^ 2) :=
    (hprint.sub htrue).congr'
      (Filter.Eventually.of_forall fun m ↦ by dsimp only [Δ, X]; rw [smul_sub]; abel)
      Filter.EventuallyEq.rfl
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hdiff_o.def (half_pos hΔ_pos))
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos
  have hineq := hε (y := ε / 2) hdist
  have hm2_pos : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε_pos)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm2_pos] at hineq
  nlinarith

/-- Formal disproof of the unedited second-order acceleration expansion with $O(m^3)$ remainder at
$\mu = 1 / 3$, $\alpha = 0$, and $X = (L_4(1 / 3), \bm{0})$. -/
theorem not_isBigO_hr4bpAccel_printed_lagrangePointL4 :
    ¬ ((fun m ↦ hr4bpAccel (1 / 3) m 0 (lagrangePointL4 (1 / 3), 0) -
          (cr3bpAccel (1 / 3) (lagrangePointL4 (1 / 3), 0) +
            m • hr4bpPerturbG1 (1 / 3) (lagrangePointL4 (1 / 3), 0) +
            m ^ 2 • hr4bpPerturbG2Printed (1 / 3) (lagrangePointL4 (1 / 3), 0) 0))
        =O[nhds 0] (fun m ↦ m ^ 3)) := by
  intro hbig
  exact not_isLittleO_hr4bpAccel_printed_lagrangePointL4
    (hbig.trans_isLittleO (isLittleO_pow_succ_nhds_zero 2))

end Papers.arxiv_2402_19181

end

end
