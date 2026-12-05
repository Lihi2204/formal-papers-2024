module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis, "A
   Primal-Dual Frank-Wolfe Algorithm for Linear Programming", arXiv:2402.18514,
   https://arxiv.org/abs/2402.18514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18514.Defs

/-!
# Primal-Dual Frank-Wolfe Potential Recursion and $O(1/\sqrt{k})$ Convergence Rate

Formalization under standard Lean axioms of the algebraic potential recursion, perturbation
residual lower bounds, and $O(1/\sqrt{k})$ potential-function decay theorem for the perturbed
primal-dual Frank-Wolfe algorithm FWLP-P of Hough and Vavasis (`arXiv:2402.18514v1`).

## Main declarations

- `Papers.arxiv_2402_18514.fwlppDelta_rearrange`,
  `Papers.arxiv_2402_18514.fwlppEps_rearrange`,
  `Papers.arxiv_2402_18514.inner_c_fwlppX_succ`,
  `Papers.arxiv_2402_18514.neg_inner_b_fwlppY_succ`,
  `Papers.arxiv_2402_18514.fwlppPotential_recursion`: exact potential recursion for `1 ≤ k`.
- `Papers.arxiv_2402_18514.fwlppEps_nonneg`,
  `Papers.arxiv_2402_18514.fwlppEps_ge_neg_div`: nonnegativity and lower bound on the dual
  perturbation residual `fwlppEps` for `2 ≤ k`.
- `Papers.arxiv_2402_18514.fwlppDelta_ge_neg_constD_div`,
  `Papers.arxiv_2402_18514.fwlppDelta_ge_neg_constD_div_rpow`: $-D / k^{3/2}$ lower bound on the
  primal perturbation residual `fwlppDelta` for `1 ≤ k`.
- `Papers.arxiv_2402_18514.fwlppPotential_succ_le`,
  `Papers.arxiv_2402_18514.fwlppPotential_succ_le_rpow`,
  `Papers.arxiv_2402_18514.fwlppPotential_le_div_sqrt`,
  `Papers.arxiv_2402_18514.fwlppPotential_succ_le_div_sqrt`, and `*_init` specializations:
  one-step potential inequality and $O(1/\sqrt{k})$ decay bound for `2 ≤ k`.

## Source correspondence

Anchored to `fwlp.tex` (`arXiv:2402.18514v1`, Section 3.1–3.2):
- `\eqref{eq:del2}`, `\eqref{eq:eps2}`, `\eqref{eq:cxk1}`, `\eqref{eq:byk1}`, and
  `\eqref{eq:recursion}`: `fwlppDelta_rearrange`, `fwlppEps_rearrange`, `inner_c_fwlppX_succ`,
  `neg_inner_b_fwlppY_succ`, `fwlppPotential_recursion`.
- `\label{lem:epsk1_bound}` and `\eqref{eq:epsk1_bound}`: `fwlppEps_nonneg`, `fwlppEps_ge_neg_div`.
- `\label{lem:deltak1_bound}` and `\eqref{eq:deltak1_bound}`: `fwlppDelta_ge_neg_constD_div`,
  `fwlppDelta_ge_neg_constD_div_rpow`.
- `\eqref{eq:recursion2}` and `\label{thm:Ukdec}`: `fwlppPotential_succ_le`,
  `fwlppPotential_succ_le_rpow`, `fwlppPotential_le_div_sqrt`, `fwlppPotential_succ_le_div_sqrt`.

## Formalization Notes

In the proof of `\label{lem:epsk1_bound}` (`fwlp.tex` lines 395–397), the intermediate step
bounding `\eps_{k+1}'''` in isolation invokes `(k - 1/(3k))^2 \le k^2 - 1`, which holds in the
reverse direction (at `k = 2`, the third term factor evaluates to `(\sqrt{3} - 2)/4 < -1/24`).
The full residual `\eps_{k+1}` is nonetheless nonnegative for all `k \ge 2` (`fwlppEps_nonneg`),
so the stated inequality `\eqref{eq:epsk1_bound}` (`fwlppEps_ge_neg_div`) holds as stated.
-/

public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_18514

/-! ### Elementary Real Square-Root, Power, and Quadratic Helpers -/

section RealHelpers

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), Real.sqrt_zero, mul_zero]
  · have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sqrt_succ_sub_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) + 1) - Real.sqrt k ≤ 1 / Real.sqrt k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrtpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hprod_sq : (Real.sqrt k * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hkpos.le, Real.sq_sqrt (by positivity)]
    nlinarith
  have hprod : Real.sqrt k * Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 :=
    (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
  have hmul : Real.sqrt k * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) ≤ 1 := by
    rw [mul_sub, ← sq, Real.sq_sqrt hkpos.le]
    linarith
  exact (le_div_iff₀' hsqrtpos).mpr hmul

private lemma inv_sqrt_succ_sub_inv_sqrt_ge {k : ℕ} (hk : 1 ≤ k) :
    -(1 / (4 * (k : ℝ) * Real.sqrt k)) ≤
      1 / (2 * Real.sqrt ((k : ℝ) + 1)) - 1 / (2 * Real.sqrt k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq : ((2 * (k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
      (2 * (k : ℝ) * Real.sqrt k) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hkpos.le]
    nlinarith
  have hlin : (2 * (k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) ≤ 2 * (k : ℝ) * Real.sqrt k :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmul : 2 * (k : ℝ) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) ≤ Real.sqrt ((k : ℝ) + 1) := by
    linarith
  have hden : 0 < 4 * (k : ℝ) * Real.sqrt k * Real.sqrt ((k : ℝ) + 1) := by positivity
  rw [← sub_nonneg]
  have hid :
      1 / (2 * Real.sqrt ((k : ℝ) + 1)) - 1 / (2 * Real.sqrt k) -
          -(1 / (4 * (k : ℝ) * Real.sqrt k)) =
        (Real.sqrt ((k : ℝ) + 1) -
            2 * (k : ℝ) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)) /
          (4 * (k : ℝ) * Real.sqrt k * Real.sqrt ((k : ℝ) + 1)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hmul) hden.le

private lemma sqrt_add_inv_three_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt k + 1 / (3 * Real.sqrt k) ≤ Real.sqrt ((k : ℝ) + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hsq : (Real.sqrt k + 1 / (3 * Real.sqrt k)) ^ 2 ≤ (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    have h9k : 1 / (9 * (k : ℝ)) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hexp : (Real.sqrt k + 1 / (3 * Real.sqrt k)) ^ 2 =
        (k : ℝ) + 2 / 3 + 1 / (9 * (k : ℝ)) := by
      field_simp
      rw [Real.sq_sqrt hkpos.le]
      ring
    linarith
  exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2

private lemma quad_form_nonneg {a b c x y : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 - b * x * y + c * y ^ 2 := by
  have h4a : 0 < 4 * a := by positivity
  have hsq : 0 ≤ (2 * a * x - b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
  have hmul :
      (2 * a * x - b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 =
        (4 * a) * (a * x ^ 2 - b * x * y + c * y ^ 2) := by
    ring
  exact nonneg_of_mul_nonneg_right (hmul ▸ hsq) h4a

private lemma fwlppEps_disc_nonneg {k : ℕ} (hk : 2 ≤ k) :
    (1 / Real.sqrt ((k : ℝ) - 1)) ^ 2 ≤
      4 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / (2 * Real.sqrt k)) *
        (Real.sqrt ((k : ℝ) + 1) / (2 * (k : ℝ))) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hkp1_pos : 0 < (k : ℝ) + 1 := by linarith
  have hsm : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hkm1_pos
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsp : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hkp1_pos
  have hsq_kk1 : (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hkk1 : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) ≤ (k : ℝ) + 1 / 2 :=
    (abs_le_of_sq_le_sq' hsq_kk1 (by positivity)).2
  have hmul_sqrt :
      Real.sqrt k * Real.sqrt ((k : ℝ) + 1) = Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) :=
    (Real.sqrt_mul hk_pos.le ((k : ℝ) + 1)).symm
  have hlhs_sq :
      ((k : ℝ) * Real.sqrt k + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
        (2 * Real.sqrt k * Real.sqrt ((k : ℝ) ^ 2 - 1)) ^ 2 := by
    have hpoly : 0 ≤ 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 1 := by nlinarith
    have hinner_prod :
        Real.sqrt k * Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 / 2 := by
      rw [hmul_sqrt]; exact hkk1
    have hcross :
        2 * (k : ℝ) * ((k : ℝ) - 1) * (Real.sqrt k * Real.sqrt ((k : ℝ) + 1)) ≤
          2 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_left hinner_prod (by nlinarith)
    have h1 :
        ((k : ℝ) * Real.sqrt k + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) ^ 2 =
          (k : ℝ) ^ 2 * (Real.sqrt k) ^ 2 + ((k : ℝ) - 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1)) ^ 2 +
            2 * (k : ℝ) * ((k : ℝ) - 1) * (Real.sqrt k * Real.sqrt ((k : ℝ) + 1)) := by
      ring
    have h2 :
        (2 * Real.sqrt k * Real.sqrt ((k : ℝ) ^ 2 - 1)) ^ 2 =
          4 * (Real.sqrt k) ^ 2 * (Real.sqrt ((k : ℝ) ^ 2 - 1)) ^ 2 := by
      ring
    rw [h1, h2, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hkp1_pos.le,
      Real.sq_sqrt (by nlinarith)]
    linarith
  have hmain :
      (k : ℝ) * Real.sqrt k + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) ≤
        2 * Real.sqrt k * Real.sqrt ((k : ℝ) ^ 2 - 1) :=
    (abs_le_of_sq_le_sq' hlhs_sq (by positivity)).2
  have hprod_split :
      Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) - 1) = Real.sqrt ((k : ℝ) ^ 2 - 1) := by
    rw [← Real.sqrt_mul hkp1_pos.le ((k : ℝ) - 1)]
    congr 1
    ring
  have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) * Real.sqrt k := by positivity
  rw [← sub_nonneg]
  have hid :
      4 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / (2 * Real.sqrt k)) *
          (Real.sqrt ((k : ℝ) + 1) / (2 * (k : ℝ))) -
          (1 / Real.sqrt ((k : ℝ) - 1)) ^ 2 =
        (2 * Real.sqrt k * Real.sqrt ((k : ℝ) ^ 2 - 1) -
            ((k : ℝ) * Real.sqrt k + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1))) /
          ((k : ℝ) * ((k : ℝ) - 1) * Real.sqrt k) := by
    rw [← hprod_split]
    set sm := Real.sqrt ((k : ℝ) - 1)
    set sp := Real.sqrt ((k : ℝ) + 1)
    have hsm_sq : (k : ℝ) - 1 = sm ^ 2 := (Real.sq_sqrt hkm1_pos.le).symm
    rw [hsm_sq]
    field_simp [hk_pos.ne', hsm.ne', hsk.ne']
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hmain) hden.le

end RealHelpers

/-! ### Algebraic Potential Recursion -/

section PotentialRecursion

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c : EuclideanSpace ℝ (Fin n)} {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Rearrangement of the primal perturbation residual `fwlppDelta` for `1 ≤ k`. -/
theorem fwlppDelta_rearrange {k : ℕ} (hk : 1 ≤ k) :
    fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) -
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2),
            c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ -
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) + 1)) +
        (1 / ((k : ℝ) + 1)) *
          ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
            c - Matrix.toEuclideanLin Aᵀ (fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ =
      ((k : ℝ) / ((k : ℝ) + 1)) *
        (-⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
            c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
          ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hysplit :
      c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) =
        ((k : ℝ) / ((k : ℝ) + 1)) •
            (c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)) +
          (1 / ((k : ℝ) + 1)) •
            (c - Matrix.toEuclideanLin Aᵀ (fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1))) := by
    rw [fwlppY_succ_eq hk, map_add, map_smul, map_smul]
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hk1_ne]
    ring
  rw [fwlppDelta_def, hysplit]
  simp only [inner_add_right, real_inner_smul_right]
  field_simp [hk_pos.ne', hk1_ne, hsk_pos.ne']
  ring

/-- Rearrangement of the dual perturbation residual `fwlppEps` for `1 ≤ k`. -/
theorem fwlppEps_rearrange {k : ℕ} (hk : 1 ≤ k) :
    fwlppEps A b c ξ hξ η hη x₁ y₁ (k + 1) +
        ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ -
        (1 / ((k : ℝ) + 1)) *
          ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            b - Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) + 1)) =
      ((k : ℝ) / ((k : ℝ) + 1)) *
        (⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
          ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hxsplit :
      b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1)) =
        ((k : ℝ) / ((k : ℝ) + 1)) •
            (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)) +
          (1 / ((k : ℝ) + 1)) •
            (b - Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))) := by
    rw [fwlppX_succ_eq hk, map_add, map_smul, map_smul]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hk1_ne]
    ring
  rw [fwlppEps_def, hxsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  set sp := Real.sqrt ((k : ℝ) + 1)
  have hsp_ne : sp ≠ 0 := by positivity
  have hsp_sq : sp ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  field_simp [hk_ne, hk1_ne, hsp_ne, hsk_ne]
  ring_nf
  rw [hsp_sq]
  ring

/-- Primal objective recursion identity for `fwlppX` at step `k + 1` (`1 ≤ k`). -/
theorem inner_c_fwlppX_succ {k : ℕ} (hk : 1 ≤ k) :
    ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ -
        (1 / ((k : ℝ) + 1)) * ⟪c, fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ =
      ((k : ℝ) / ((k : ℝ) + 1)) * ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ := by
  rw [fwlppX_succ_eq hk, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Dual objective recursion identity for `fwlppY` at step `k + 1` (`1 ≤ k`). -/
theorem neg_inner_b_fwlppY_succ {k : ℕ} (hk : 1 ≤ k) :
    -⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ +
        (1 / ((k : ℝ) + 1)) * ⟪b, fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ =
      -((k : ℝ) / ((k : ℝ) + 1)) * ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ := by
  rw [fwlppY_succ_eq hk, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Exact potential recursion identity relating `fwlppPotential` at `k + 1` and `k` for `1 ≤ k`. -/
theorem fwlppPotential_recursion {k : ℕ} (hk : 1 ≤ k) :
    fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) +
        fwlppEps A b c ξ hξ η hη x₁ y₁ (k + 1) +
        fwlppPotential A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) * fwlppPotential A b c ξ hξ η hη x₁ y₁ k := by
  have h1 := fwlppDelta_rearrange (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have h2 := fwlppEps_rearrange (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have h3 := inner_c_fwlppX_succ (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have h4 := neg_inner_b_fwlppY_succ (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have hadj :
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          Matrix.toEuclideanLin Aᵀ (fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ =
        ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
          Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ := by
    rw [real_inner_comm, ← inner_toEuclideanLin_right]
  have hrc :
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1), c⟫ =
        ⟪c, fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ := real_inner_comm _ _
  have hsb :
      ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1), b⟫ =
        ⟪b, fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ := real_inner_comm _ _
  have hr_split :
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ =
        ⟪c, fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ -
          ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ := by
    rw [inner_sub_right, hrc, hadj]
  have hs_split :
      ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
          b - Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ =
        ⟪b, fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ -
          ⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ := by
    rw [inner_sub_right, hsb]
  rw [hr_split] at h1
  rw [hs_split] at h2
  rw [fwlppPotential_def A b c ξ hξ η hη x₁ y₁ (k + 1), fwlppPotential_def A b c ξ hξ η hη x₁ y₁ k]
  push_cast
  linarith

end PotentialRecursion

/-! ### Dual Perturbation Lower Bound -/

section DualPerturbationBound

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c : EuclideanSpace ℝ (Fin n)} {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Nonnegativity of the dual perturbation residual `fwlppEps ... (k + 1)` for all `2 ≤ k`. -/
theorem fwlppEps_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ fwlppEps A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  set u := b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)
  set sk := fwlppS A b c ξ hξ η hη x₁ y₁ k
  set sk1 := fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)
  have hsk_eq : sk = projDualBox η hη (Real.sqrt ((k : ℝ) - 1) • u) := fwlppS_eq hk
  have hsk1_mem : sk1 ∈ dualBox m η := fwlppS_mem (Nat.le_add_left 1 k)
  have hvi : ⟪Real.sqrt ((k : ℝ) - 1) • u - sk, sk1 - sk⟫ ≤ 0 := by
    rw [hsk_eq]; exact inner_sub_projDualBox_le_zero hη _ hsk1_mem
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsm_pos : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hvi_exp :
      Real.sqrt ((k : ℝ) - 1) * (⟪sk1, u⟫ - ⟪sk, u⟫) - ⟪sk, sk1⟫ + ‖sk‖ ^ 2 ≤ 0 := by
    have hcalc :
        ⟪Real.sqrt ((k : ℝ) - 1) • u - sk, sk1 - sk⟫ =
          Real.sqrt ((k : ℝ) - 1) * (⟪sk1, u⟫ - ⟪sk, u⟫) - ⟪sk, sk1⟫ + ‖sk‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm u sk1, real_inner_comm u sk]
      ring
    linarith
  have hinner_diff :
      (‖sk‖ ^ 2 - ‖sk‖ * ‖sk1‖) / Real.sqrt ((k : ℝ) - 1) ≤ ⟪sk, u⟫ - ⟪sk1, u⟫ := by
    have hcs : ⟪sk, sk1⟫ ≤ ‖sk‖ * ‖sk1‖ := real_inner_le_norm sk sk1
    have h1 : ‖sk‖ ^ 2 - ‖sk‖ * ‖sk1‖ ≤
        Real.sqrt ((k : ℝ) - 1) * (⟪sk, u⟫ - ⟪sk1, u⟫) := by linarith
    exact (div_le_iff₀' hsm_pos).mpr h1
  set a := 1 / Real.sqrt ((k : ℝ) - 1) - 1 / (2 * Real.sqrt k)
  set bc := 1 / Real.sqrt ((k : ℝ) - 1)
  set cc := Real.sqrt ((k : ℝ) + 1) / (2 * (k : ℝ))
  have ha_pos : 0 < a := by
    have hlt : Real.sqrt ((k : ℝ) - 1) < 2 * Real.sqrt k := by
      have h1 : Real.sqrt ((k : ℝ) - 1) < Real.sqrt k :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hsm_pos hlt)
  have hquad : 0 ≤ a * ‖sk‖ ^ 2 - bc * ‖sk‖ * ‖sk1‖ + cc * ‖sk1‖ ^ 2 :=
    quad_form_nonneg ha_pos (fwlppEps_disc_nonneg hk)
  have hquad_le :
      a * ‖sk‖ ^ 2 - bc * ‖sk‖ * ‖sk1‖ + cc * ‖sk1‖ ^ 2 ≤
        -⟪sk1, u⟫ + cc * ‖sk1‖ ^ 2 + ⟪sk, u⟫ - ‖sk‖ ^ 2 / (2 * Real.sqrt k) := by
    have hrew :
        a * ‖sk‖ ^ 2 - bc * ‖sk‖ * ‖sk1‖ + cc * ‖sk1‖ ^ 2 =
          (‖sk‖ ^ 2 - ‖sk‖ * ‖sk1‖) / Real.sqrt ((k : ℝ) - 1) +
            cc * ‖sk1‖ ^ 2 - ‖sk‖ ^ 2 / (2 * Real.sqrt k) := by
      dsimp only [a, bc]
      ring
    linarith
  rw [fwlppEps_def]
  exact mul_nonneg (by positivity) (hquad.trans hquad_le)

/-- Lower bound on the dual perturbation residual `fwlppEps ... (k + 1)` for `2 ≤ k`. -/
theorem fwlppEps_ge_neg_div {k : ℕ} (hk : 2 ≤ k) :
    -(m : ℝ) * η ^ 2 / (6 * (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) - 1)) ≤
      fwlppEps A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  have hnonpos :
      -(m : ℝ) * η ^ 2 / (6 * (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) - 1)) ≤ 0 := by
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)
  exact hnonpos.trans (fwlppEps_nonneg hk)

end DualPerturbationBound

/-! ### Primal Perturbation Lower Bound -/

section PrimalPerturbationBound

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c : EuclideanSpace ℝ (Fin n)} {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

private lemma fwlppY_succ_sub_self {k : ℕ} (hk : 1 ≤ k) :
    fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k =
      (1 / ((k : ℝ) + 1)) •
        (fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k) := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [fwlppY_succ_eq hk]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hk1_ne]
  ring

private lemma norm_fwlppY_succ_sub_le (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    ‖fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖ ≤
      2 * Real.sqrt m * η / ((k : ℝ) + 1) := by
  rw [fwlppY_succ_sub_self hk, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hs : ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ≤ Real.sqrt m * η :=
    norm_le_of_mem_dualBox hη (fwlppS_mem (Nat.le_add_left 1 k))
  have hy : ‖fwlppY A b c ξ hξ η hη x₁ y₁ k‖ ≤ Real.sqrt m * η := norm_fwlppY_le hy₁ hk
  have hdiff : ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖ ≤
      2 * Real.sqrt m * η := by
    calc ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖
        ≤ ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)‖ + ‖fwlppY A b c ξ hξ η hη x₁ y₁ k‖ :=
          norm_sub_le _ _
      _ ≤ Real.sqrt m * η + Real.sqrt m * η := add_le_add hs hy
      _ = 2 * Real.sqrt m * η := by ring
  calc (1 / ((k : ℝ) + 1)) *
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖
      ≤ (1 / ((k : ℝ) + 1)) * (2 * Real.sqrt m * η) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 * Real.sqrt m * η / ((k : ℝ) + 1) := by ring

private lemma norm_fwlppR_succ_sub_le (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ≤
      (3 * ‖A‖ * Real.sqrt m * η + ‖c‖) / Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le_kp1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hdiff_vec :
      Real.sqrt ((k : ℝ) + 1) •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c) -
          Real.sqrt k •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c) =
        (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c) +
          Real.sqrt k • Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k) := by
    rw [map_sub]
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hAy :
      ‖Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c‖ ≤
        ‖A‖ * Real.sqrt m * η + ‖c‖ := by
    have h1 := norm_toEuclideanLin_transpose_le A (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))
    have h2 : ‖fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ≤ Real.sqrt m * η :=
      norm_fwlppY_le hy₁ (Nat.le_add_left 1 k)
    have h3 : ‖A‖ * ‖fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ≤ ‖A‖ * (Real.sqrt m * η) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg A)
    calc ‖Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c‖
        ≤ ‖Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))‖ + ‖c‖ :=
          norm_sub_le _ _
      _ ≤ ‖A‖ * Real.sqrt m * η + ‖c‖ := by linarith
  have hy_step :
      ‖fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖ ≤
        2 * Real.sqrt m * η / (k : ℝ) :=
    (norm_fwlppY_succ_sub_le hy₁ hk).trans
      (div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_kp1)
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt k :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hk_le_kp1)
  have hterm1 :
      ‖(Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) •
          (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c)‖ ≤
        (1 / Real.sqrt k) * (‖A‖ * Real.sqrt m * η + ‖c‖) := by
    rw [norm_smul, Real.norm_of_nonneg hsqrt_nonneg]
    exact mul_le_mul (sqrt_succ_sub_sqrt_le hk) hAy (norm_nonneg _) (by positivity)
  have hterm2 :
      ‖Real.sqrt k • Matrix.toEuclideanLin Aᵀ
          (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k)‖ ≤
        (2 / Real.sqrt k) * (‖A‖ * Real.sqrt m * η) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hA_diff :
        ‖Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k)‖ ≤
          ‖A‖ * (2 * Real.sqrt m * η / (k : ℝ)) :=
      (norm_toEuclideanLin_transpose_le A _).trans
        (mul_le_mul_of_nonneg_left hy_step (norm_nonneg A))
    have hle := mul_le_mul_of_nonneg_left hA_diff (Real.sqrt_nonneg (k : ℝ))
    have heq : Real.sqrt k * (‖A‖ * (2 * Real.sqrt m * η / (k : ℝ))) =
        (2 / Real.sqrt k) * (‖A‖ * Real.sqrt m * η) := by
      have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      field_simp [hsk_ne]
      rw [Real.sq_sqrt hk_pos.le]
      ring
    exact hle.trans_eq heq
  rw [fwlppR_succ_eq A b c ξ hξ η hη x₁ y₁ (k + 1), fwlppR_succ_eq A b c ξ hξ η hη x₁ y₁ k]
  push_cast
  calc ‖projPrimalSimplex ξ hξ _ - projPrimalSimplex ξ hξ _‖
      ≤ ‖Real.sqrt ((k : ℝ) + 1) •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c) -
          Real.sqrt k •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c)‖ :=
        norm_projPrimalSimplex_sub_le ξ hξ _ _
    _ ≤ ‖(Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) •
            (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)) - c)‖ +
          ‖Real.sqrt k • Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k)‖ := by
        rw [hdiff_vec]; exact norm_add_le _ _
    _ ≤ (1 / Real.sqrt k) * (‖A‖ * Real.sqrt m * η + ‖c‖) +
          (2 / Real.sqrt k) * (‖A‖ * Real.sqrt m * η) := add_le_add hterm1 hterm2
    _ = (3 * ‖A‖ * Real.sqrt m * η + ‖c‖) / Real.sqrt k := by ring

private lemma fwlppDelta_eq_four_terms (k : ℕ) :
    fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) =
      (fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k
          (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)) -
        fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k
          (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))) +
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
        Matrix.toEuclideanLin Aᵀ
          (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ +
      (1 / (2 * Real.sqrt ((k : ℝ) + 1)) - 1 / (2 * Real.sqrt k)) *
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 +
      (1 / (2 * Real.sqrt k) - (k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k)) *
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 := by
  rw [fwlppDelta_def, fwlppPrimalSubObj_def, fwlppPrimalSubObj_def]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  have h1 :
      ⟪c, fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)⟫ =
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2), c⟫ := real_inner_comm _ _
  have h2 :
      ⟪c, fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ =
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1), c⟫ := real_inner_comm _ _
  have h3 :
      ⟪Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k),
          fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)⟫ =
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2),
          Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ := real_inner_comm _ _
  have h4 :
      ⟪Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k),
          fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)⟫ =
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ := real_inner_comm _ _
  rw [h1, h2, h3, h4]
  ring

private lemma fwlppDelta_prime_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤
      fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k
          (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)) -
        fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k
          (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)) := by
  have hr2 : fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) ∈ primalSimplex n ξ :=
    fwlppR_mem (Nat.le_add_left 1 (k + 1))
  have hmin :=
    fwlppPrimalSubObj_projPrimalSimplex_le A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) hξ hk hr2
  rw [← fwlppR_succ_eq] at hmin
  exact sub_nonneg.mpr hmin

private lemma fwlppDelta_doublePrime_ge (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    -(2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖)) / ((k : ℝ) * Real.sqrt k) ≤
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
        Matrix.toEuclideanLin Aᵀ
          (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcs :
      -(‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ *
          ‖Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))‖) ≤
        ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h1 := norm_fwlppR_succ_sub_le (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) hy₁ hk
  have h2 :
      ‖Matrix.toEuclideanLin Aᵀ
          (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))‖ ≤
        ‖A‖ * (2 * Real.sqrt m * η / (k : ℝ)) := by
    calc ‖Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))‖
        ≤ ‖A‖ * ‖fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1)‖ :=
          norm_toEuclideanLin_transpose_le A _
      _ = ‖A‖ * ‖fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) - fwlppY A b c ξ hξ η hη x₁ y₁ k‖ := by
          rw [norm_sub_rev]
      _ ≤ ‖A‖ * (2 * Real.sqrt m * η / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (norm_fwlppY_succ_sub_le hy₁ hk) (norm_nonneg A)
      _ ≤ ‖A‖ * (2 * Real.sqrt m * η / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith))
            (norm_nonneg A)
  have hprod :
      ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) - fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ *
          ‖Matrix.toEuclideanLin Aᵀ
            (fwlppY A b c ξ hξ η hη x₁ y₁ k - fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))‖ ≤
        (2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖)) /
          ((k : ℝ) * Real.sqrt k) := by
    have hm := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have heq :
        ((3 * ‖A‖ * Real.sqrt m * η + ‖c‖) / Real.sqrt k) *
            (‖A‖ * (2 * Real.sqrt m * η / (k : ℝ))) =
          (2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖)) /
            ((k : ℝ) * Real.sqrt k) := by
      ring
    exact hm.trans_eq heq
  rw [neg_div]
  linarith

private lemma fwlppDelta_triplePrime_ge {k : ℕ} (hk : 1 ≤ k) :
    -(ξ ^ 2 / (4 * (k : ℝ) * Real.sqrt k)) ≤
      (1 / (2 * Real.sqrt ((k : ℝ) + 1)) - 1 / (2 * Real.sqrt k)) *
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 := by
  have hr2 : fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2) ∈ primalSimplex n ξ :=
    fwlppR_mem (Nat.le_add_left 1 (k + 1))
  have hnorm_le : ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 ≤ ξ ^ 2 :=
    norm_sq_le_of_mem_primalSimplex hξ hr2
  have hc1 := inv_sqrt_succ_sub_inv_sqrt_ge hk
  have hstep1 :
      -(1 / (4 * (k : ℝ) * Real.sqrt k)) * ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 ≤
        (1 / (2 * Real.sqrt ((k : ℝ) + 1)) - 1 / (2 * Real.sqrt k)) *
          ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
  have hstep2 :
      -(ξ ^ 2 / (4 * (k : ℝ) * Real.sqrt k)) ≤
        -(1 / (4 * (k : ℝ) * Real.sqrt k)) * ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hnorm_le
      (by positivity : 0 ≤ 1 / (4 * (k : ℝ) * Real.sqrt k))
    rw [← one_div_mul_eq_div]
    linarith
  exact hstep2.trans hstep1

private lemma fwlppDelta_fourth_nonneg {k : ℕ} :
    0 ≤
      (1 / (2 * Real.sqrt k) - (k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k)) *
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 := by
  have hcoeff : 0 ≤ 1 / (2 * Real.sqrt k) - (k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k) := by
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ 1 / (2 * Real.sqrt k))
    have heq : (k : ℝ) / ((k : ℝ) + 1) * (1 / (2 * Real.sqrt k)) =
        (k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    linarith
  exact mul_nonneg hcoeff (sq_nonneg _)

/-- Lower bound `-D / (k * √k) ≤ fwlppDelta ... (k + 1)` on the primal perturbation residual for
`1 ≤ k` whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppDelta_ge_neg_constD_div (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    -fwlppConstD A c ξ η / ((k : ℝ) * Real.sqrt k) ≤
      fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  have hsplit := fwlppDelta_eq_four_terms (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) k
  have h1 := fwlppDelta_prime_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have h2 := fwlppDelta_doublePrime_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) hy₁ hk
  have h3 := fwlppDelta_triplePrime_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have h4 := fwlppDelta_fourth_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) (k := k)
  rw [fwlppConstD_def]
  have hadd :
      -(2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖) + ξ ^ 2 / 4) /
          ((k : ℝ) * Real.sqrt k) =
        -(2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖)) /
            ((k : ℝ) * Real.sqrt k) -
          ξ ^ 2 / (4 * (k : ℝ) * Real.sqrt k) := by
    ring
  linarith

/-- `Real.rpow` form `-D / k ^ (3 / 2) ≤ fwlppDelta ... (k + 1)` of the primal residual lower
bound for `1 ≤ k` whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppDelta_ge_neg_constD_div_rpow (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    -fwlppConstD A c ξ η / ((k : ℝ) ^ ((3 : ℝ) / 2)) ≤
      fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg k)]
  exact fwlppDelta_ge_neg_constD_div hy₁ hk

end PrimalPerturbationBound

/-! ### One-Step Potential Inequality and $O(1/\sqrt{k})$ Convergence Rate -/

section PotentialDecayTheorem

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c : EuclideanSpace ℝ (Fin n)} {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Uncombined one-step potential inequality keeping separate primal and dual remainder denominators
for `2 ≤ k` whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppPotential_succ_le_split (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ (k + 1) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) * fwlppPotential A b c ξ hξ η hη x₁ y₁ k +
        fwlppConstD A c ξ η / ((k : ℝ) * Real.sqrt k) +
        (m : ℝ) * η ^ 2 / (6 * (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) - 1)) := by
  have hrec := fwlppPotential_recursion (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hdel := fwlppDelta_ge_neg_constD_div (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) hy₁ (Nat.one_le_of_lt hk)
  have heps := fwlppEps_ge_neg_div (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  rw [neg_div] at hdel
  rw [neg_mul, neg_div] at heps
  linarith

/-- One-step potential inequality `U_{k+1} ≤ (k / (k + 1)) U_k + D̄ / (k * √k)` for `2 ≤ k`
whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppPotential_succ_le (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ (k + 1) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) * fwlppPotential A b c ξ hξ η hη x₁ y₁ k +
        fwlppConstDBar A c ξ η / ((k : ℝ) * Real.sqrt k) := by
  have hrec := fwlppPotential_recursion (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hdel := fwlppDelta_ge_neg_constD_div (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) hy₁ (Nat.one_le_of_lt hk)
  have heps := fwlppEps_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  have hm_nonneg : 0 ≤ ((m : ℝ) * η ^ 2 / 6) / ((k : ℝ) * Real.sqrt k) := by positivity
  rw [neg_div] at hdel
  rw [fwlppConstDBar_def, add_div]
  linarith

/-- `Real.rpow` form `U_{k+1} ≤ (k / (k + 1)) U_k + D̄ / k ^ (3 / 2)` of the one-step potential
inequality for `2 ≤ k` whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppPotential_succ_le_rpow (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ (k + 1) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) * fwlppPotential A b c ξ hξ η hη x₁ y₁ k +
        fwlppConstDBar A c ξ η / ((k : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg k)]
  exact fwlppPotential_succ_le hy₁ hk

/-- $O(1/\sqrt{k})$ decay bound `U_k ≤ F / √k` for `2 ≤ k` whenever `y₁ ∈ dualBox m η`. -/
theorem fwlppPotential_le_div_sqrt (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ k ≤
      fwlppConstF A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hF : Real.sqrt 2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ 2 ≤
        fwlppConstF A b c ξ hξ η hη x₁ y₁ := by
      rw [fwlppConstF_def]; exact le_max_left _ _
    push_cast
    exact (le_div_iff₀' hs2).mpr hF
  | succ k hk ih =>
    set F := fwlppConstF A b c ξ hξ η hη x₁ y₁
    set Dbar := fwlppConstDBar A c ξ η
    have hk_one : 1 ≤ k := Nat.one_le_of_lt hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_one
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hsk1_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
    have hF_nonneg : 0 ≤ F := fwlppConstF_nonneg A b c ξ hξ η hη x₁ y₁
    have hDbar_nonneg : 0 ≤ Dbar := fwlppConstDBar_nonneg A c ξ hη
    have hDbar_le : 6 * Dbar ≤ F := by
      dsimp only [F, Dbar]; rw [fwlppConstF_def]; exact le_max_right _ _
    have hsucc := fwlppPotential_succ_le (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
      (x₁ := x₁) hy₁ hk
    have hstep1 :
        ((k : ℝ) / ((k : ℝ) + 1)) * fwlppPotential A b c ξ hξ η hη x₁ y₁ k +
            Dbar / ((k : ℝ) * Real.sqrt k) ≤
          ((k : ℝ) / ((k : ℝ) + 1)) * (F / Real.sqrt k) + Dbar / ((k : ℝ) * Real.sqrt k) := by
      gcongr
    have hid1 :
        ((k : ℝ) / ((k : ℝ) + 1)) * (F / Real.sqrt k) + Dbar / ((k : ℝ) * Real.sqrt k) =
          ((k : ℝ) ^ 2 * F + Dbar * ((k : ℝ) + 1)) /
            (((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) := by
      field_simp [hk_pos.ne', hk1_pos.ne', hsk_pos.ne']
    have hDbar_kp1 : Dbar * ((k : ℝ) + 1) ≤ F * (k : ℝ) / 3 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_one
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      have h1 : Dbar * ((k : ℝ) + 1) ≤ Dbar * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hk1_le hDbar_nonneg
      have h2 : Dbar * (2 * (k : ℝ)) = (6 * Dbar) * (k : ℝ) / 3 := by ring
      have h3 : (6 * Dbar) * (k : ℝ) / 3 ≤ F * (k : ℝ) / 3 := by gcongr
      exact h1.trans (h2 ▸ h3)
    have hnum_le :
        (k : ℝ) ^ 2 * F + Dbar * ((k : ℝ) + 1) ≤ F * ((k : ℝ) ^ 2 + (k : ℝ) / 3) := by
      linarith
    have hstep2 :
        ((k : ℝ) ^ 2 * F + Dbar * ((k : ℝ) + 1)) /
            (((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) ≤
          (F * ((k : ℝ) ^ 2 + (k : ℝ) / 3)) /
            (((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) := by
      gcongr
    have hden_le :
        (k : ℝ) ^ 2 + (k : ℝ) / 3 ≤
          Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k) := by
      have h1 := mul_le_mul_of_nonneg_right (sqrt_add_inv_three_sqrt_le hk_one)
        (by positivity : 0 ≤ (k : ℝ) * Real.sqrt k)
      have heq :
          (Real.sqrt k + 1 / (3 * Real.sqrt k)) * ((k : ℝ) * Real.sqrt k) =
            (k : ℝ) ^ 2 + (k : ℝ) / 3 := by
        field_simp [hsk_pos.ne']
        rw [Real.sq_sqrt hk_pos.le]
        ring
      exact heq ▸ h1
    have hratio_le :
        ((k : ℝ) ^ 2 + (k : ℝ) / 3) /
            (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) ≤ 1 :=
      div_le_one_of_le₀ hden_le (by positivity)
    have hfactor :
        (F * ((k : ℝ) ^ 2 + (k : ℝ) / 3)) /
            (((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) =
          (F / Real.sqrt ((k : ℝ) + 1)) *
            (((k : ℝ) ^ 2 + (k : ℝ) / 3) /
              (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k))) := by
      have hsp_sq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
      field_simp [hk_pos.ne', hk1_pos.ne', hsk_pos.ne', hsk1_pos.ne']
      rw [hsp_sq]
    have hstep3 :
        (F * ((k : ℝ) ^ 2 + (k : ℝ) / 3)) /
            (((k : ℝ) + 1) * ((k : ℝ) * Real.sqrt k)) ≤
          F / Real.sqrt ((k : ℝ) + 1) := by
      rw [hfactor]
      exact mul_le_of_le_one_right (div_nonneg hF_nonneg hsk1_pos.le) hratio_le
    push_cast
    exact hsucc.trans (hstep1.trans (hid1 ▸ (hstep2.trans hstep3)))

/-- Shifted-index $O(1/\sqrt{k})$ decay bound `U_{k+1} ≤ F / √k` for `2 ≤ k` whenever
`y₁ ∈ dualBox m η`. -/
theorem fwlppPotential_succ_le_div_sqrt (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ (k + 1) ≤
      fwlppConstF A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by norm_num) hk
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
  have hsqrt_le : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt hk_le
  have hF_nonneg : 0 ≤ fwlppConstF A b c ξ hξ η hη x₁ y₁ :=
    fwlppConstF_nonneg A b c ξ hξ η hη x₁ y₁
  have hmain := fwlppPotential_le_div_sqrt (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) hy₁ (Nat.le_succ_of_le hk)
  push_cast at hmain
  exact hmain.trans (div_le_div_of_nonneg_left hF_nonneg hsk_pos hsqrt_le)

section InitSpecializations

variable [NeZero n] {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)}

/-- Primal residual lower bound `-D / (k * √k) ≤ fwlppDelta ... (k + 1)` when initialized from
`fwlpInitFrom A b c ξ η x₀ y₀` for `1 ≤ k`. -/
theorem fwlppDelta_ge_neg_constD_div_init {k : ℕ} (hk : 1 ≤ k) :
    -fwlppConstD A c ξ η / ((k : ℝ) * Real.sqrt k) ≤
      fwlppDelta A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 (k + 1) :=
  fwlppDelta_ge_neg_constD_div (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

/-- `Real.rpow` primal residual lower bound when initialized from `fwlpInitFrom A b c ξ η x₀ y₀`
for `1 ≤ k`. -/
theorem fwlppDelta_ge_neg_constD_div_rpow_init {k : ℕ} (hk : 1 ≤ k) :
    -fwlppConstD A c ξ η / ((k : ℝ) ^ ((3 : ℝ) / 2)) ≤
      fwlppDelta A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 (k + 1) :=
  fwlppDelta_ge_neg_constD_div_rpow (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

/-- One-step potential inequality when initialized from `fwlpInitFrom A b c ξ η x₀ y₀` for
`2 ≤ k`. -/
theorem fwlppPotential_succ_le_init {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 (k + 1) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) *
          fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
            (fwlpInitFrom A b c ξ η x₀ y₀).2 k +
        fwlppConstDBar A c ξ η / ((k : ℝ) * Real.sqrt k) :=
  fwlppPotential_succ_le (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

/-- `Real.rpow` one-step potential inequality when initialized from `fwlpInitFrom A b c ξ η x₀ y₀`
for `2 ≤ k`. -/
theorem fwlppPotential_succ_le_rpow_init {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 (k + 1) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) *
          fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
            (fwlpInitFrom A b c ξ η x₀ y₀).2 k +
        fwlppConstDBar A c ξ η / ((k : ℝ) ^ ((3 : ℝ) / 2)) :=
  fwlppPotential_succ_le_rpow (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

/-- Potential decay bound `U_k ≤ F / √k` when initialized from `fwlpInitFrom A b c ξ η x₀ y₀` for
`2 ≤ k`. -/
theorem fwlppPotential_le_div_sqrt_init {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 k ≤
      fwlppConstF A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 / Real.sqrt k :=
  fwlppPotential_le_div_sqrt (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

/-- Shifted-index potential decay bound `U_{k+1} ≤ F / √k` when initialized from
`fwlpInitFrom A b c ξ η x₀ y₀` for `2 ≤ k`. -/
theorem fwlppPotential_succ_le_div_sqrt_init {k : ℕ} (hk : 2 ≤ k) :
    fwlppPotential A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 (k + 1) ≤
      fwlppConstF A b c ξ hξ η hη (fwlpInitFrom A b c ξ η x₀ y₀).1
        (fwlpInitFrom A b c ξ η x₀ y₀).2 / Real.sqrt k :=
  fwlppPotential_succ_le_div_sqrt (fwlpInitFrom_mem A b c hξ hη x₀ y₀).2 hk

end InitSpecializations

end PotentialDecayTheorem

end Papers.arxiv_2402_18514
