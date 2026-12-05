module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2402_15479.Regions

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cardano Closed Forms for Symmetric Fixed Points

Formalization of the Cardano cubic formulas $N, u_1, u_2, u_3$ and $x_i = u_i^2$
(`\eqref{umr}`, `arXiv:2402.15479v1`, lines 295–301) for the symmetric fixed points
$p^*_i = (x_i, x_i)$ of $W$.
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function Complex

/-! ### Cardano Closed Forms for Symmetric Fixed Points (`\eqref{umr}`) -/
section SymmetricFixedPoints
/-- Cubic discriminant polynomial under the inner radical in `N` (line 296). -/
def cardanoDisc (θ L : ℝ) : ℝ :=
  216 + 648 * θ + 648 * θ ^ 2 + 216 * θ ^ 3 +
    (1917 - 1026 * θ - 27 * θ ^ 2 + 108 * L) * L
/-- Complex Cardano radical `N` (Section 3.1, line 296), taking the real cube root when
`0 ≤ cardanoDisc θ L`. -/
noncomputable def cardanoN (θ L : ℝ) : ℂ :=
  if 0 ≤ cardanoDisc θ L then
    let inner : ℝ := (45 - 9 * θ + L) * Real.sqrt L + Real.sqrt (cardanoDisc θ L)
    if 0 ≤ inner then ((inner ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
    else ((-((-inner) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)
  else
    (((45 - 9 * θ + L) * Real.sqrt L : ℝ) +
      ((cardanoDisc θ L : ℂ) ^ ((1 : ℂ) / 2))) ^ ((1 : ℂ) / 3)
/-- First Cardano root `u₁` (Section 3.1, line 297). -/
noncomputable def cardanoU1 (θ L : ℝ) : ℂ :=
  ((Real.sqrt L / 6 : ℝ) : ℂ) - ((6 + 6 * θ - L : ℝ) : ℂ) / (6 * cardanoN θ L) +
    (1 / 6 : ℂ) * cardanoN θ L
/-- Second Cardano root `u₂` (Section 3.1, line 298). -/
noncomputable def cardanoU2 (θ L : ℝ) : ℂ :=
  ((Real.sqrt L / 6 : ℝ) : ℂ) +
    ((1 + (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * cardanoN θ L) -
    (1 / 12 : ℂ) * (1 - (Real.sqrt 3 : ℂ) * I) * cardanoN θ L
/-- Third Cardano root `u₃` (Section 3.1, line 299). -/
noncomputable def cardanoU3 (θ L : ℝ) : ℂ :=
  ((Real.sqrt L / 6 : ℝ) : ℂ) +
    ((1 - (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * cardanoN θ L) -
    (1 / 12 : ℂ) * (1 + (Real.sqrt 3 : ℂ) * I) * cardanoN θ L
/-- Symmetric fixed-point coordinate `x₁ = Re(u₁²)` (`\eqref{umr}`, line 301). -/
@[expose] noncomputable def fixedPtX1 (θ L : ℝ) : ℝ := (cardanoU1 θ L ^ 2).re
/-- Symmetric fixed-point coordinate `x₂ = Re(u₂²)` (`\eqref{umr}`, line 301). -/
@[expose] noncomputable def fixedPtX2 (θ L : ℝ) : ℝ := (cardanoU2 θ L ^ 2).re
/-- Symmetric fixed-point coordinate `x₃ = Re(u₃²)` (`\eqref{umr}`, line 301). -/
@[expose] noncomputable def fixedPtX3 (θ L : ℝ) : ℝ := (cardanoU3 θ L ^ 2).re
/-- First symmetric fixed point `p*₁ = (x₁, x₁)` (line 329). -/
@[expose] noncomputable def symFixedPt1 (θ L : ℝ) : ℝ × ℝ := (fixedPtX1 θ L, fixedPtX1 θ L)
/-- Second symmetric fixed point `p*₂ = (x₂, x₂)` (line 329). -/
@[expose] noncomputable def symFixedPt2 (θ L : ℝ) : ℝ × ℝ := (fixedPtX2 θ L, fixedPtX2 θ L)
/-- Third symmetric fixed point `p*₃ = (x₃, x₃)` (line 329). -/
@[expose] noncomputable def symFixedPt3 (θ L : ℝ) : ℝ × ℝ := (fixedPtX3 θ L, fixedPtX3 θ L)
lemma fixedPtX1_apply (θ L : ℝ) : fixedPtX1 θ L = (cardanoU1 θ L ^ 2).re := rfl
lemma fixedPtX2_apply (θ L : ℝ) : fixedPtX2 θ L = (cardanoU2 θ L ^ 2).re := rfl
lemma fixedPtX3_apply (θ L : ℝ) : fixedPtX3 θ L = (cardanoU3 θ L ^ 2).re := rfl
lemma symFixedPt1_def (θ L : ℝ) : symFixedPt1 θ L = (fixedPtX1 θ L, fixedPtX1 θ L) := rfl
lemma symFixedPt2_def (θ L : ℝ) : symFixedPt2 θ L = (fixedPtX2 θ L, fixedPtX2 θ L) := rfl
lemma symFixedPt3_def (θ L : ℝ) : symFixedPt3 θ L = (fixedPtX3 θ L, fixedPtX3 θ L) := rfl
lemma cardanoDisc_apply (θ L : ℝ) :
    cardanoDisc θ L = 216 + 648 * θ + 648 * θ ^ 2 + 216 * θ ^ 3 +
      (1917 - 1026 * θ - 27 * θ ^ 2 + 108 * L) * L := by
  rfl
lemma cardanoN_apply (θ L : ℝ) :
    cardanoN θ L = if 0 ≤ cardanoDisc θ L then
      let inner : ℝ := (45 - 9 * θ + L) * Real.sqrt L + Real.sqrt (cardanoDisc θ L)
      if 0 ≤ inner then ((inner ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
      else ((-((-inner) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)
    else
      (((45 - 9 * θ + L) * Real.sqrt L : ℝ) +
        ((cardanoDisc θ L : ℂ) ^ ((1 : ℂ) / 2))) ^ ((1 : ℂ) / 3) := by
  rfl
lemma cardanoU1_apply (θ L : ℝ) :
    cardanoU1 θ L = ((Real.sqrt L / 6 : ℝ) : ℂ) -
      ((6 + 6 * θ - L : ℝ) : ℂ) / (6 * cardanoN θ L) +
      (1 / 6 : ℂ) * cardanoN θ L := by
  rfl
private lemma cpow_inv_nat_pow (z : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (z ^ ((1 : ℂ) / (n : ℂ))) ^ n = z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hz : z = 0
  · subst hz; rw [zero_cpow (div_ne_zero one_ne_zero hn0), zero_pow (by omega)]
  · rw [cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
      show (n : ℂ) * (Complex.log z * ((1 : ℂ) / (n : ℂ))) = Complex.log z by
        field_simp [hn0], Complex.exp_log hz]
private lemma cardano_algebraic_identity {θ L : ℝ} (hL : 0 ≤ L) :
    ((45 - 9 * θ + L) * Real.sqrt L) ^ 2 - cardanoDisc θ L = -(6 + 6 * θ - L) ^ 3 := by
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  dsimp [cardanoDisc]; linear_combination (45 - 9 * θ + L) ^ 2 * hsq
lemma cardanoDisc_factor_of_seventeen_le {θ : ℝ} (hθ : 17 ≤ θ) (L : ℝ) :
    cardanoDisc θ L = 108 * (L - LHat1 θ) * (L - LHat2 θ) := by
  have hsq := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ)
  rw [LHat1_apply, LHat2_apply]; dsimp [cardanoDisc]
  linear_combination (27 / 64 : ℝ) * (2 * θ - 34) ^ 2 * hsq
lemma cardanoDisc_pos_of_lt_seventeen {θ L : ℝ} (hθ0 : 0 < θ) (hθ17 : θ < 17)
    (hL : 0 < L) : 0 < cardanoDisc θ L := by
  have h1 : 108 * cardanoDisc θ L = (108 * L + (1917 - 1026 * θ - 27 * θ ^ 2) / 2) ^ 2 +
      (729 / 4 : ℝ) * (1 - θ) * (θ - 17) ^ 3 := by dsimp [cardanoDisc]; ring
  have hsq : 0 < (θ - 17) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hcube : (θ - 17) ^ 3 < 0 := by
    have : (θ - 17) ^ 3 = (θ - 17) * (θ - 17) ^ 2 := by ring
    nlinarith
  rcases le_or_gt θ 1 with hθ1 | hθ1
  · have hB : 0 < (1917 - 1026 * θ - 27 * θ ^ 2) / 2 := by nlinarith
    have hsq_lt : ((1917 - 1026 * θ - 27 * θ ^ 2) / 2) ^ 2 <
        (108 * L + (1917 - 1026 * θ - 27 * θ ^ 2) / 2) ^ 2 := by nlinarith
    have hid2 : ((1917 - 1026 * θ - 27 * θ ^ 2) / 2) ^ 2 +
        (729 / 4 : ℝ) * (1 - θ) * (θ - 17) ^ 3 = 23328 * (1 + θ) ^ 3 := by ring
    have hpos3 : 0 < (1 + θ) ^ 3 := pow_pos (by linarith) 3; linarith
  · have hd : 0 < (1 - θ) * (θ - 17) ^ 3 := by nlinarith
    linarith [sq_nonneg (108 * L + (1917 - 1026 * θ - 27 * θ ^ 2) / 2)]
private lemma ofReal_cpow_one_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt x : ℂ) := by
  rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num, ← ofReal_cpow hx, ← Real.sqrt_eq_rpow]
private lemma cardano_poly_factor {θ L : ℝ} (hL : 0 ≤ L) (hN : cardanoN θ L ≠ 0) (X : ℂ) :
    2 * (X - cardanoU1 θ L) * (X - cardanoU2 θ L) * (X - cardanoU3 θ L) =
      2 * X ^ 3 - (Real.sqrt L : ℂ) * X ^ 2 + ((1 + θ : ℝ) : ℂ) * X - (Real.sqrt L : ℂ) := by
  set N := cardanoN θ L; set A : ℂ := (((45 - 9 * θ + L) * Real.sqrt L : ℝ) : ℂ)
  set B : ℂ := ((cardanoDisc θ L : ℂ) ^ ((1 : ℂ) / 2))
  set C : ℂ := ((6 + 6 * θ - L : ℝ) : ℂ); set α : ℂ := N / 6; set β : ℂ := -C / (6 * N)
  set ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * I) / 2
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω1 : ω ^ 2 + ω + 1 = 0 := by dsimp [ω]; ring_nf; rw [h3, I_sq]; ring
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω1
  have hu1 : cardanoU1 θ L = (Real.sqrt L : ℂ) / 6 + α + β := by
    dsimp [cardanoU1, α, β, C]; push_cast; ring
  have hu2 : cardanoU2 θ L = (Real.sqrt L : ℂ) / 6 + ω * α + ω ^ 2 * β := by
    dsimp [cardanoU2, α, β, ω, C]; push_cast; ring_nf; rw [h3, I_sq]; ring
  have hu3 : cardanoU3 θ L = (Real.sqrt L : ℂ) / 6 + ω ^ 2 * α + ω * β := by
    dsimp [cardanoU3, α, β, ω, C]; push_cast; ring_nf; rw [h3, I_sq]; ring
  have hN3 : N ^ 3 = A + B := by
    set inner : ℝ := (45 - 9 * θ + L) * Real.sqrt L + Real.sqrt (cardanoDisc θ L)
    have h13 : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
    dsimp [N, cardanoN]
    change (if hD : 0 ≤ cardanoDisc θ L then
      if 0 ≤ inner then ((inner ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
      else ((-((-inner) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) else _) ^ 3 = A + B
    split_ifs with hD hinner
    · have hB : B = (Real.sqrt (cardanoDisc θ L) : ℂ) := ofReal_cpow_one_half_of_nonneg hD
      rw [hB, ← ofReal_add, ← ofReal_pow]
      have hp := Real.rpow_inv_natCast_pow hinner (by norm_num : (3 : ℕ) ≠ 0)
      rw [h13] at hp; exact_mod_cast hp
    · push Not at hinner
      have hB : B = (Real.sqrt (cardanoDisc θ L) : ℂ) := ofReal_cpow_one_half_of_nonneg hD
      rw [hB, ← ofReal_add, ← ofReal_pow]
      have hp := Real.rpow_inv_natCast_pow (by linarith : 0 ≤ -inner) (by norm_num : (3 : ℕ) ≠ 0)
      rw [h13] at hp
      have h3r : (-((-inner) ^ ((1 : ℝ) / 3))) ^ 3 = inner := by linear_combination -hp
      exact_mod_cast h3r
    · exact cpow_inv_nat_pow _ (by norm_num)
  have hB2 : B ^ 2 = (cardanoDisc θ L : ℂ) := cpow_inv_nat_pow _ (by norm_num)
  have hAB : A ^ 2 - B ^ 2 = -C ^ 3 := by
    rw [hB2]; have hc := congr_arg Complex.ofReal (@cardano_algebraic_identity θ L hL)
    dsimp [A, C]; push_cast at hc ⊢; exact hc
  have hαβ : α * β = -C / 36 := by dsimp [α, β]; field_simp [hN]; ring
  have hα3β3 : α ^ 3 + β ^ 3 = A / 108 := by
    have hN3ne : N ^ 3 ≠ 0 := pow_ne_zero 3 hN
    have hβ3 : β ^ 3 = (A - B) / 216 := by
      have h1 : β ^ 3 * N ^ 3 = -C ^ 3 / 216 := by dsimp [β]; field_simp [hN]; ring
      rw [hN3] at h1
      have h2 : (A + B) * (A - B) = A ^ 2 - B ^ 2 := by ring
      apply mul_right_cancel₀ (hN3 ▸ hN3ne : A + B ≠ 0)
      calc β ^ 3 * (A + B) = -C ^ 3 / 216 := h1
        _ = (A ^ 2 - B ^ 2) / 216 := by rw [hAB]
        _ = (A - B) / 216 * (A + B) := by linear_combination (1 / 216 : ℂ) * h2
    have hα3 : α ^ 3 = (A + B) / 216 := by dsimp [α]; rw [div_pow, hN3]; norm_num
    rw [hα3, hβ3]; ring
  have hLsq : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by exact_mod_cast Real.sq_sqrt hL
  have hC : C = 6 + 6 * (θ : ℂ) - (Real.sqrt L : ℂ) ^ 2 := by dsimp [C]; rw [hLsq]; push_cast; ring
  have hA : A = (45 - 9 * (θ : ℂ) + (Real.sqrt L : ℂ) ^ 2) * (Real.sqrt L : ℂ) := by
    dsimp [A]; rw [hLsq]; push_cast; ring
  rw [hu1, hu2, hu3]; set sL : ℂ := (Real.sqrt L : ℂ); set Y : ℂ := X - sL / 6
  have hexp : 2 * (X - (sL / 6 + α + β)) * (X - (sL / 6 + ω * α + ω ^ 2 * β)) *
      (X - (sL / 6 + ω ^ 2 * α + ω * β)) =
      2 * X ^ 3 - sL * X ^ 2 + (sL ^ 2 / 6 - 6 * (α * β)) * X -
        (sL ^ 3 / 108 - sL * (α * β) + 2 * (α ^ 3 + β ^ 3)) := by
    have hdiff : 2 * (Y - (α + β)) * (Y - (ω * α + ω ^ 2 * β)) *
        (Y - (ω ^ 2 * α + ω * β)) - (2 * Y ^ 3 - 6 * (α * β) * Y - 2 * (α ^ 3 + β ^ 3)) = 0 := by
      linear_combination (-2 * (α + β) * Y ^ 2 + (2 * (α ^ 2 + β ^ 2) + 6 * α * β) * Y -
          2 * (α + β) * α * β) * hω1 +
        ((2 * (α ^ 2 + β ^ 2) + 2 * ω * α * β) * Y -
          2 * (α + β) * (α ^ 2 + β ^ 2 + ω * α * β)) * hω3
    dsimp [Y] at hdiff; linear_combination hdiff
  rw [hexp, hαβ, hα3β3, hC, hA]; push_cast; ring
lemma poly_pos_of_nonpos {θ L u : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hu : u ≤ 0) :
    2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L < 0 := by
  have hsq := Real.sqrt_pos.mpr hL; have h1 : 2 * u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
  have h2 : 0 ≤ Real.sqrt L * u ^ 2 := by positivity
  have h3 : (1 + θ) * u ≤ 0 := by nlinarith
  linarith
private lemma real_root_eq_re {u r : ℝ} {z : ℂ} (h1 : (u : ℂ) = z) (h2 : z = (r : ℂ)) :
    u = z.re :=
  (by exact_mod_cast h1.trans h2 : u = r).trans (by rw [h2, ofReal_re])
private lemma cardano_real_root_props {θ L r : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hN : cardanoN θ L ≠ 0) {u : ℂ} (hu : u = (r : ℂ))
    (hfac_zero : (u - cardanoU1 θ L) * (u - cardanoU2 θ L) * (u - cardanoU3 θ L) = 0) :
    u.im = 0 ∧ (u ^ 2).im = 0 ∧ 0 < (u ^ 2).re ∧
      2 * u.re ^ 3 - Real.sqrt L * u.re ^ 2 + (1 + θ) * u.re - Real.sqrt L = 0 := by
  have hfac := cardano_poly_factor hL.le hN (r : ℂ)
  have hzero : 2 * ((r : ℂ) - cardanoU1 θ L) * ((r : ℂ) - cardanoU2 θ L) *
      ((r : ℂ) - cardanoU3 θ L) = 0 := by
    rw [← hu, mul_assoc 2, mul_assoc 2, hfac_zero, mul_zero]
  rw [hzero] at hfac
  have hpoly : 2 * r ^ 3 - Real.sqrt L * r ^ 2 + (1 + θ) * r - Real.sqrt L = 0 := by
    exact_mod_cast hfac.symm
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle; linarith [poly_pos_of_nonpos hθ hL hle]
  refine ⟨by rw [hu, ofReal_im], by rw [hu, ← ofReal_pow]; exact ofReal_im _, ?_,
    by rw [hu, ofReal_re]; exact hpoly⟩
  rw [hu, ← ofReal_pow, ofReal_re]; exact sq_pos_of_pos hr_pos
private lemma cardano_root_mem {θ L u : ℝ} (hL : 0 ≤ L) (hN : cardanoN θ L ≠ 0)
    (hu : 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0) :
    (u : ℂ) = cardanoU1 θ L ∨ (u : ℂ) = cardanoU2 θ L ∨ (u : ℂ) = cardanoU3 θ L := by
  have hzu : 2 * (u : ℂ) ^ 3 - (Real.sqrt L : ℂ) * (u : ℂ) ^ 2 +
      ((1 + θ : ℝ) : ℂ) * (u : ℂ) - (Real.sqrt L : ℂ) = 0 := by exact_mod_cast hu
  have hprod : 2 * ((u : ℂ) - cardanoU1 θ L) * ((u : ℂ) - cardanoU2 θ L) *
      ((u : ℂ) - cardanoU3 θ L) = 0 := (cardano_poly_factor hL hN (u : ℂ)).trans hzu
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hprod
  rcases hprod with (h1 | h2) | h3 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2);
    exact Or.inr (Or.inr h3)]
lemma cardanoU1_real_of_disc_pos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hD : 0 < cardanoDisc θ L) (hne : ¬(17 < θ ∧ L = 6 + 6 * θ)) :
    (cardanoU1 θ L).im = 0 ∧ (cardanoU1 θ L ^ 2).im = 0 ∧ 0 < fixedPtX1 θ L ∧
    2 * (cardanoU1 θ L).re ^ 3 - Real.sqrt L * (cardanoU1 θ L).re ^ 2 +
      (1 + θ) * (cardanoU1 θ L).re - Real.sqrt L = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re) := by
  set inner : ℝ := (45 - 9 * θ + L) * Real.sqrt L + Real.sqrt (cardanoDisc θ L)
  have hsD := Real.sqrt_pos.mpr hD; have hsD2 := Real.sq_sqrt hD.le
  have hid := @cardano_algebraic_identity θ L hL.le
  have hinner_id : inner ^ 2 + (6 + 6 * θ - L) ^ 3 = 2 * inner * Real.sqrt (cardanoDisc θ L) := by
    have hs2 : (inner - Real.sqrt (cardanoDisc θ L)) ^ 2 =
        cardanoDisc θ L - (6 + 6 * θ - L) ^ 3 := by
      rw [show inner - Real.sqrt (cardanoDisc θ L) = (45 - 9 * θ + L) * Real.sqrt L by
        dsimp [inner]; ring]; linarith
    linear_combination hs2 - hsD2
  have hinner_ne : inner ≠ 0 := by
    intro h0; rw [h0] at hinner_id
    have hLeq : L = 6 + 6 * θ := by
      have hc : (6 + 6 * θ - L) ^ 3 = 0 := by linarith
      linarith [(pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hc]
    have h51 : (51 - 3 * θ) * Real.sqrt L + Real.sqrt (cardanoDisc θ L) = 0 := by
      have h0' : (45 - 9 * θ + L) * Real.sqrt L + Real.sqrt (cardanoDisc θ L) = 0 := h0
      rw [hLeq] at h0' ⊢; linear_combination h0'
    have h51neg : 51 - 3 * θ < 0 := by nlinarith [Real.sqrt_pos.mpr hL]
    exact hne ⟨by linarith, hLeq⟩
  set r : ℝ := if 0 ≤ inner then inner ^ ((1 : ℝ) / 3) else -((-inner) ^ ((1 : ℝ) / 3))
  have h13 : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have hr3 : r ^ 3 = inner := by
    dsimp [r]; split_ifs with hpos
    · rw [h13]; exact Real.rpow_inv_natCast_pow hpos (by norm_num)
    · push Not at hpos
      have hp := Real.rpow_inv_natCast_pow (by linarith : 0 ≤ -inner) (by norm_num : (3 : ℕ) ≠ 0)
      rw [← h13] at hp; linear_combination -hp
  have hr : r ≠ 0 := fun hr0 ↦ hinner_ne (by rw [← hr3, hr0]; ring)
  have hN : cardanoN θ L = (r : ℂ) := by
    simp only [cardanoN]; dsimp [r]; split_ifs with h1 <;> first | exact False.elim (h1 hD.le) | rfl
  have hNne : cardanoN θ L ≠ 0 := by rw [hN]; exact_mod_cast hr
  obtain ⟨u1r, hu1r⟩ : ∃ u1r, u1r = Real.sqrt L / 6 - (6 + 6 * θ - L) / (6 * r) + r / 6 := ⟨_, rfl⟩
  have hu1 : cardanoU1 θ L = (u1r : ℂ) := by simp only [cardanoU1]; rw [hN, hu1r]; push_cast; ring
  have hp1 := cardano_real_root_props hθ hL hNne hu1 (by simp)
  refine ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2, fun u hu ↦ ?_⟩
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnonreal : 6 + 6 * θ - L + r ^ 2 ≠ 0 := fun hsum0 ↦ by
    have hr6 : (r ^ 3) ^ 2 = -(6 + 6 * θ - L) ^ 3 := by
      have : r ^ 2 = -(6 + 6 * θ - L) := by linarith
      calc (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
        _ = -(6 + 6 * θ - L) ^ 3 := by rw [this]; ring
    rw [hr3] at hr6; exact mul_ne_zero (mul_ne_zero two_ne_zero hinner_ne) hsD.ne' (by linarith)
  have hcontra : (6 + 6 * θ - L) * r⁻¹ + r = 0 → False := fun h0 ↦ by
    have : ((6 + 6 * θ - L) * r⁻¹ + r) * r = 0 := by rw [h0, zero_mul]
    rw [add_mul, inv_mul_cancel_right₀ hr] at this; exact hnonreal (by linarith)
  rcases cardano_root_mem hL.le hNne hu with h1 | h2 | h3
  · exact real_root_eq_re h1 hu1
  · have him2 : (cardanoU2 θ L).im = (Real.sqrt 3 / 12) * ((6 + 6 * θ - L) * r⁻¹ + r) := by
      simp only [cardanoU2]; rw [hN]
      rw [show ((1 + (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * (r : ℂ)) =
        (((6 + 6 * θ - L) * r⁻¹ / 12 : ℝ) : ℂ) +
        (((Real.sqrt 3 / 12 * ((6 + 6 * θ - L) * r⁻¹) : ℝ) : ℂ) * I) by
          push_cast; field_simp [hr]]
      simp [mul_comm, mul_left_comm, mul_assoc]; ring
    have him0 : (cardanoU2 θ L).im = 0 := by rw [← h2, ofReal_im]
    rw [him2] at him0; exact False.elim (hcontra (by nlinarith))
  · have him3 : (cardanoU3 θ L).im = -(Real.sqrt 3 / 12) * ((6 + 6 * θ - L) * r⁻¹ + r) := by
      simp only [cardanoU3]; rw [hN]
      rw [show ((1 - (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * (r : ℂ)) =
        (((6 + 6 * θ - L) * r⁻¹ / 12 : ℝ) : ℂ) -
        (((Real.sqrt 3 / 12 * ((6 + 6 * θ - L) * r⁻¹) : ℝ) : ℂ) * I) by
          push_cast; field_simp [hr]]
      simp [mul_comm, mul_left_comm, mul_assoc]; ring
    have him0 : (cardanoU3 θ L).im = 0 := by rw [← h3, ofReal_im]
    rw [him3] at him0; exact False.elim (hcontra (by nlinarith))
lemma cardanoU1_triple_root_seventeen :
    (cardanoU1 17 108).im = 0 ∧ (cardanoU1 17 108 ^ 2).im = 0 ∧ 0 < fixedPtX1 17 108 ∧
    2 * (cardanoU1 17 108).re ^ 3 - Real.sqrt 108 * (cardanoU1 17 108).re ^ 2 +
      (1 + 17) * (cardanoU1 17 108).re - Real.sqrt 108 = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt 108 * u ^ 2 + (1 + 17) * u - Real.sqrt 108 = 0 →
      u = (cardanoU1 17 108).re) := by
  have hD : cardanoDisc 17 108 = 0 := by dsimp [cardanoDisc]; norm_num
  have hA : (45 - 9 * (17 : ℝ) + 108) * Real.sqrt 108 = 0 := by norm_num
  have hN : cardanoN 17 108 = 0 := by
    simp only [cardanoN, hD, Real.sqrt_zero, add_zero, hA]
    split_ifs with h1
    · rw [Real.zero_rpow (by norm_num), ofReal_zero]
    · exact False.elim (h1 le_rfl)
  have hu1 : cardanoU1 17 108 = ((Real.sqrt 108 / 6 : ℝ) : ℂ) := by
    simp only [cardanoU1]; rw [hN]; norm_num
  have hs2 : Real.sqrt 108 ^ 2 = 108 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 108 ^ 3 = 108 * Real.sqrt 108 := by linear_combination Real.sqrt 108 * hs2
  refine ⟨by rw [hu1, ofReal_im], by rw [hu1, ← ofReal_pow]; exact ofReal_im _,
    by dsimp [fixedPtX1]; rw [hu1, ← ofReal_pow, ofReal_re]; positivity,
    by rw [hu1, ofReal_re]; linear_combination -(1 / 54 : ℝ) * hs3, fun u hu ↦ ?_⟩
  have hcube : (u - Real.sqrt 108 / 6) ^ 3 = 0 := by
    have h1 : 2 * (u - Real.sqrt 108 / 6) ^ 3 = 2 * u ^ 3 - Real.sqrt 108 * u ^ 2 +
        (Real.sqrt 108 ^ 2 / 6) * u - Real.sqrt 108 ^ 3 / 108 := by ring
    rw [hs2, hs3] at h1; linarith
  rw [hu1, ofReal_re]; exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hcube)
private lemma six_add_six_mul_lt_LHat1 {θ : ℝ} (hθ : 17 < θ) : 6 + 6 * θ < LHat1 θ := by
  have hs0 : 0 ≤ Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ.le)
  have hlt : (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) < θ ^ 2 - 10 * θ - 119 := by
    nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity,
      show 0 < θ - 17 by linarith]
  simp only [LHat1_apply]; linarith
private lemma LHat1_lt_nine_mul_sub_fortyfive {θ : ℝ} (hθ : 17 < θ) : LHat1 θ < 9 * θ - 45 := by
  have hs0 : 0 ≤ Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ.le)
  have hgt : θ ^ 2 - 34 * θ + 289 < (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) := by
    nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity,
      sq_nonneg (θ - 17)]
  simp only [LHat1_apply]; linarith
private lemma neg_sq_of_cube_eq {c A C : ℝ} (hc3 : c ^ 3 = A) (hC3 : C ^ 3 = -A ^ 2) :
    C = -c ^ 2 :=
  ((by decide : Odd (3 : ℕ)).strictMono_pow).injective (by rw [hC3, ← hc3]; ring)
private lemma sq_re_lt_of_ofReal {z₁ z₂ : ℂ} {r₁ r₂ : ℝ} (h1 : z₁ = (r₁ : ℂ)) (h2 : z₂ = (r₂ : ℂ))
    (hsum : 0 < r₁ + r₂) (hord : r₁ < r₂) : (z₁ ^ 2).re < (z₂ ^ 2).re := by
  rw [h1, h2, ← ofReal_pow, ofReal_re, ← ofReal_pow, ofReal_re]; exact sq_lt_sq' (by linarith) hord
private lemma cardano_double_root_summary {θ L u1r u2r : ℝ} (hθ0 : 0 < θ) (hLpos : 0 < L)
    (hNne : cardanoN θ L ≠ 0) (hu1 : cardanoU1 θ L = (u1r : ℂ))
    (hu2 : cardanoU2 θ L = (u2r : ℂ))
    (hu3 : cardanoU3 θ L = (u1r : ℂ) ∨ cardanoU3 θ L = (u2r : ℂ))
    (hne : u1r ≠ u2r) (hsum_pos : 0 < u1r + u2r) :
    (cardanoU1 θ L).im = 0 ∧ (cardanoU2 θ L).im = 0 ∧
    (cardanoU1 θ L ^ 2).im = 0 ∧ (cardanoU2 θ L ^ 2).im = 0 ∧
    0 < fixedPtX1 θ L ∧ 0 < fixedPtX2 θ L ∧ fixedPtX1 θ L ≠ fixedPtX2 θ L ∧
    2 * (cardanoU1 θ L).re ^ 3 - Real.sqrt L * (cardanoU1 θ L).re ^ 2 +
      (1 + θ) * (cardanoU1 θ L).re - Real.sqrt L = 0 ∧
    2 * (cardanoU2 θ L).re ^ 3 - Real.sqrt L * (cardanoU2 θ L).re ^ 2 +
      (1 + θ) * (cardanoU2 θ L).re - Real.sqrt L = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re ∨ u = (cardanoU2 θ L).re) := by
  have hp1 := cardano_real_root_props hθ0 hLpos hNne hu1 (by simp)
  have hp2 := cardano_real_root_props hθ0 hLpos hNne hu2 (by simp)
  have hne_sq : fixedPtX1 θ L ≠ fixedPtX2 θ L := by
    dsimp [fixedPtX1, fixedPtX2]
    rw [hu1, ← ofReal_pow, ofReal_re, hu2, ← ofReal_pow, ofReal_re]
    exact fun hsq ↦ mul_ne_zero (sub_ne_zero.mpr hne) hsum_pos.ne' (by linear_combination hsq)
  refine ⟨hp1.1, hp2.1, hp1.2.1, hp2.2.1, hp1.2.2.1, hp2.2.2.1, hne_sq,
    hp1.2.2.2, hp2.2.2.2, fun u hu ↦ ?_⟩
  rcases cardano_root_mem hLpos.le hNne hu with h1 | h2 | h3'
  · exact Or.inl (real_root_eq_re h1 hu1)
  · exact Or.inr (real_root_eq_re h2 hu2)
  · rcases hu3 with hu3 | hu3
    · exact Or.inl (real_root_eq_re (h3'.trans (hu3.trans hu1.symm)) hu1)
    · exact Or.inr (real_root_eq_re (h3'.trans (hu3.trans hu2.symm)) hu2)
private lemma cardano_u123_of_real_N {θ L c : ℝ} (hc : c ≠ 0)
    (hN : cardanoN θ L = (c : ℂ)) (hC : 6 + 6 * θ - L = -c ^ 2) :
    cardanoU1 θ L = ((Real.sqrt L / 6 + c / 3 : ℝ) : ℂ) ∧
    cardanoU2 θ L = ((Real.sqrt L / 6 - c / 6 : ℝ) : ℂ) ∧
    cardanoU3 θ L = ((Real.sqrt L / 6 - c / 6 : ℝ) : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [cardanoU1, cardanoU2, cardanoU3]; rw [hN, hC]; push_cast
    field_simp [hc']; ring
lemma cardanoU1_U2_real_of_disc_zero {θ L : ℝ} (hθ : 17 < θ)
    (hL : L = LHat1 θ ∨ L = LHat2 θ) :
    (cardanoU1 θ L).im = 0 ∧ (cardanoU2 θ L).im = 0 ∧
    (cardanoU1 θ L ^ 2).im = 0 ∧ (cardanoU2 θ L ^ 2).im = 0 ∧
    0 < fixedPtX1 θ L ∧ 0 < fixedPtX2 θ L ∧ fixedPtX1 θ L ≠ fixedPtX2 θ L ∧
    2 * (cardanoU1 θ L).re ^ 3 - Real.sqrt L * (cardanoU1 θ L).re ^ 2 +
      (1 + θ) * (cardanoU1 θ L).re - Real.sqrt L = 0 ∧
    2 * (cardanoU2 θ L).re ^ 3 - Real.sqrt L * (cardanoU2 θ L).re ^ 2 +
      (1 + θ) * (cardanoU2 θ L).re - Real.sqrt L = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re ∨ u = (cardanoU2 θ L).re) := by
  have hθ0 : 0 < θ := by linarith
  have h13 : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have hLpos : 0 < L := by rcases hL with rfl | rfl <;>
    [exact LHat1_pos_of_seventeen_le hθ.le; exact LHat2_pos_of_seventeen_le hθ.le]
  have hD : cardanoDisc θ L = 0 := by
    rw [cardanoDisc_factor_of_seventeen_le hθ.le]; rcases hL with rfl | rfl <;> ring
  have hid := @cardano_algebraic_identity θ L hLpos.le; rw [hD, sub_zero] at hid
  rcases hL with rfl | rfl
  · obtain ⟨A, hA_def⟩ : ∃ A, A = (45 - 9 * θ + LHat1 θ) * Real.sqrt (LHat1 θ) := ⟨_, rfl⟩
    have hAneg : A < 0 := hA_def ▸ mul_neg_of_neg_of_pos
      (by linarith [LHat1_lt_nine_mul_sub_fortyfive hθ]) (Real.sqrt_pos.mpr hLpos)
    obtain ⟨M, hM_def⟩ : ∃ M, M = (-A) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
    have hM : 0 < M := hM_def ▸ Real.rpow_pos_of_pos (by linarith) _
    have hM3 : M ^ 3 = -A := by
      rw [hM_def, h13]; exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    rw [← hA_def] at hid
    have hCeq : 6 + 6 * θ - LHat1 θ = -(-M) ^ 2 := by
      linarith [neg_sq_of_cube_eq hM3 (by linarith : (6 + 6 * θ - LHat1 θ) ^ 3 = -(-A) ^ 2)]
    have hN : cardanoN θ (LHat1 θ) = ((-M : ℝ) : ℂ) := by
      simp only [cardanoN, hD, Real.sqrt_zero, add_zero, ← hA_def]
      split_ifs with h1 h2
      · exact False.elim (not_le.mpr hAneg h2)
      · rw [hM_def]
      · exact False.elim (h1 le_rfl)
    obtain ⟨hu1, hu2, hu3⟩ := cardano_u123_of_real_N (by linarith : -M ≠ 0) hN hCeq
    have hsL := Real.sqrt_pos.mpr hLpos; have hsL2 := Real.sq_sqrt hLpos.le
    have h41 := four_mul_sub_one_lt_LHat1 hθ
    have hM_lt : M < 2 * Real.sqrt (LHat1 θ) := by
      have h1 : (2 * Real.sqrt (LHat1 θ)) ^ 3 = 8 * LHat1 θ * Real.sqrt (LHat1 θ) := by
        linear_combination 8 * Real.sqrt (LHat1 θ) * hsL2
      have hM3_lt : M ^ 3 < (2 * Real.sqrt (LHat1 θ)) ^ 3 := by rw [hM3, hA_def, h1]; nlinarith
      nlinarith [sq_nonneg M, sq_nonneg (2 * Real.sqrt (LHat1 θ))]
    exact cardano_double_root_summary hθ0 hLpos (by rw [hN]; exact_mod_cast (by linarith : -M ≠ 0))
      hu1 hu2 (Or.inr hu3) (by linarith) (by linarith)
  · obtain ⟨A, hA_def⟩ : ∃ A, A = (45 - 9 * θ + LHat2 θ) * Real.sqrt (LHat2 θ) := ⟨_, rfl⟩
    have hApos : 0 < A := by
      have h45 : 0 < 45 - 9 * θ + LHat2 θ := by
        have : 0 ≤ Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_nonneg _
        simp only [LHat2_apply]; nlinarith [sq_nonneg (θ - 17)]
      rw [hA_def]; exact mul_pos h45 (Real.sqrt_pos.mpr hLpos)
    obtain ⟨r, hr_def⟩ : ∃ r, r = A ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
    have hr : 0 < r := hr_def ▸ Real.rpow_pos_of_pos hApos _
    have hr3 : r ^ 3 = A := by
      rw [hr_def, h13]; exact Real.rpow_inv_natCast_pow hApos.le (by norm_num)
    rw [← hA_def] at hid
    have hCeq : 6 + 6 * θ - LHat2 θ = -r ^ 2 := neg_sq_of_cube_eq hr3 (by linarith)
    have hN : cardanoN θ (LHat2 θ) = (r : ℂ) := by
      simp only [cardanoN, hD, Real.sqrt_zero, add_zero, ← hA_def]
      split_ifs with h1 h2
      · rw [hr_def]
      · exact False.elim (h2 hApos.le)
      · exact False.elim (h1 le_rfl)
    obtain ⟨hu1, hu2, hu3⟩ := cardano_u123_of_real_N hr.ne' hN hCeq
    have hsL := Real.sqrt_pos.mpr hLpos
    exact cardano_double_root_summary hθ0 hLpos (by rw [hN]; exact_mod_cast hr.ne')
      hu1 hu2 (Or.inr hu3) (by linarith) (by linarith)
lemma cardanoU1_U2_U3_real_of_disc_neg {θ L : ℝ} (hθ : 17 < θ)
    (hL1 : LHat1 θ < L) (hL2 : L < LHat2 θ) :
    (cardanoU1 θ L).im = 0 ∧ (cardanoU2 θ L).im = 0 ∧ (cardanoU3 θ L).im = 0 ∧
    (cardanoU1 θ L ^ 2).im = 0 ∧ (cardanoU2 θ L ^ 2).im = 0 ∧ (cardanoU3 θ L ^ 2).im = 0 ∧
    0 < fixedPtX2 θ L ∧ fixedPtX2 θ L < fixedPtX3 θ L ∧ fixedPtX3 θ L < fixedPtX1 θ L ∧
    2 * (cardanoU1 θ L).re ^ 3 - Real.sqrt L * (cardanoU1 θ L).re ^ 2 +
      (1 + θ) * (cardanoU1 θ L).re - Real.sqrt L = 0 ∧
    2 * (cardanoU2 θ L).re ^ 3 - Real.sqrt L * (cardanoU2 θ L).re ^ 2 +
      (1 + θ) * (cardanoU2 θ L).re - Real.sqrt L = 0 ∧
    2 * (cardanoU3 θ L).re ^ 3 - Real.sqrt L * (cardanoU3 θ L).re ^ 2 +
      (1 + θ) * (cardanoU3 θ L).re - Real.sqrt L = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re ∨ u = (cardanoU2 θ L).re ∨ u = (cardanoU3 θ L).re) := by
  have hθ0 : 0 < θ := by linarith
  have hLpos : 0 < L := (LHat1_pos_of_seventeen_le hθ.le).trans hL1
  have hD : cardanoDisc θ L < 0 := by rw [cardanoDisc_factor_of_seventeen_le hθ.le]; nlinarith
  have hCneg : 6 + 6 * θ - L < 0 := sub_neg.mpr ((six_add_six_mul_lt_LHat1 hθ).trans hL1)
  obtain ⟨K, hK_def⟩ : ∃ K, K = L - 6 - 6 * θ := ⟨_, rfl⟩
  have hK : 0 < K := by linarith
  obtain ⟨sD, hsD_def⟩ : ∃ sD, sD = Real.sqrt (-cardanoDisc θ L) := ⟨_, rfl⟩
  have hsD : 0 < sD := hsD_def ▸ Real.sqrt_pos.mpr (by linarith)
  have hB : ((cardanoDisc θ L : ℂ) ^ ((1 : ℂ) / 2)) = (sD : ℂ) * I := by
    have hlog : Complex.log (cardanoDisc θ L : ℂ) =
        (Real.log (-cardanoDisc θ L) : ℝ) + (Real.pi : ℂ) * I :=
      Complex.ext (by simp [Complex.log_re, abs_of_neg hD])
        (by simp [Complex.log_im, Complex.arg_ofReal_of_neg hD])
    rw [cpow_def_of_ne_zero (by exact_mod_cast hD.ne), hlog, add_mul, exp_add]
    have h1 : Complex.exp ((Real.log (-cardanoDisc θ L) : ℂ) * ((1 : ℂ) / 2)) = (sD : ℂ) := by
      rw [hsD_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; push_cast; ring_nf
    have h2 : Complex.exp ((Real.pi : ℂ) * I * ((1 : ℂ) / 2)) = I := by
      rw [show (Real.pi : ℂ) * I * ((1 : ℂ) / 2) = (((Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring,
        exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [h1, h2]
  obtain ⟨Z, hZ_def⟩ : ∃ Z : ℂ, Z = (((45 - 9 * θ + L) * Real.sqrt L : ℝ) : ℂ) + (sD : ℂ) * I :=
    ⟨_, rfl⟩
  have hZim : 0 < Z.im := by rw [hZ_def]; simp [hsD]
  have hZne : Z ≠ 0 := fun h ↦ by rw [h] at hZim; simp at hZim
  have hZnorm : ‖Z‖ = K ^ ((3 : ℝ) / 2) := by
    have hsq : ‖Z‖ ^ 2 = (K ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hZ_def]; simp only [add_re, ofReal_re, mul_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      have hs2 : sD ^ 2 = -cardanoDisc θ L := hsD_def ▸ Real.sq_sqrt (by linarith)
      have hid := @cardano_algebraic_identity θ L hLpos.le
      have hK3 : -(6 + 6 * θ - L) ^ 3 = K ^ 3 := by rw [hK_def]; ring
      have h2 : (K ^ ((3 : ℝ) / 2)) ^ 2 = K ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
      linarith
    nlinarith [norm_nonneg Z, Real.rpow_nonneg hK.le ((3 : ℝ) / 2)]
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ, ψ = Complex.arg Z / 3 := ⟨_, rfl⟩
  have harg_pos : 0 < Complex.arg Z := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hZim.le)
    (Ne.symm fun h0 ↦ by rw [Complex.arg_eq_zero_iff] at h0; linarith)
  have harg_lt : Complex.arg Z < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hZim.ne')
  obtain ⟨hψ_pos, hψ_lt⟩ : 0 < ψ ∧ ψ < Real.pi / 3 := ⟨by linarith, by linarith⟩
  obtain ⟨sK, hsK_def⟩ : ∃ sK, sK = Real.sqrt K := ⟨_, rfl⟩
  obtain ⟨hsK, hsK2⟩ : 0 < sK ∧ sK ^ 2 = K :=
    ⟨hsK_def ▸ Real.sqrt_pos.mpr hK, hsK_def ▸ Real.sq_sqrt hK.le⟩
  have hN : cardanoN θ L = (sK : ℂ) * ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I) := by
    have hcard : cardanoN θ L = Z ^ ((1 : ℂ) / 3) := by
      simp only [cardanoN]; split_ifs with h1 _
      · exact False.elim (not_le.mpr hD h1)
      · exact False.elim (not_le.mpr hD h1)
      · rw [hB, hZ_def]
    have hlogZ : Complex.log Z = (Real.log ‖Z‖ : ℝ) + (Complex.arg Z : ℂ) * I :=
      Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
    rw [hcard, cpow_def_of_ne_zero hZne, hlogZ, add_mul, exp_add]
    have h1 : Complex.exp ((Real.log ‖Z‖ : ℂ) * ((1 : ℂ) / 3)) = (sK : ℂ) := by
      rw [hsK_def, hZnorm, Real.log_rpow hK, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK]
      push_cast; ring_nf
    have h2 : Complex.exp ((Complex.arg Z : ℂ) * I * ((1 : ℂ) / 3)) =
        (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I := by
      rw [show (Complex.arg Z : ℂ) * I * ((1 : ℂ) / 3) = (ψ : ℂ) * I by
        rw [hψ_def]; push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rw [h1, h2]
  have hcs : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ψ
  have hrot_ne : (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I ≠ 0 := fun h0 ↦ by
    have hnorm := congr_arg Complex.normSq h0
    rw [Complex.normSq_add_mul_I, Complex.normSq_zero] at hnorm; linarith [Real.cos_sq_add_sin_sq ψ]
  have hNne : cardanoN θ L ≠ 0 := by rw [hN]; exact mul_ne_zero (by exact_mod_cast hsK.ne') hrot_ne
  obtain ⟨hcos2, hsin2⟩ : Real.cos (2 * Real.pi / 3) = -(1 / 2) ∧
      Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 :=
    ⟨by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three],
     by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]⟩
  have hcos_sub : Real.cos (ψ - 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos ψ + (Real.sqrt 3 / 2) * Real.sin ψ := by
    rw [Real.cos_sub, hcos2, hsin2]; ring
  have hcos_add : Real.cos (ψ + 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos ψ - (Real.sqrt 3 / 2) * Real.sin ψ := by
    rw [Real.cos_add, hcos2, hsin2]; ring
  obtain ⟨u1r, hu1r⟩ : ∃ u1r, u1r = Real.sqrt L / 6 + (sK / 3) * Real.cos ψ := ⟨_, rfl⟩
  obtain ⟨u2r, hu2r⟩ : ∃ u2r, u2r = Real.sqrt L / 6 + (sK / 3) * Real.cos (ψ + 2 * Real.pi / 3) :=
    ⟨_, rfl⟩
  obtain ⟨u3r, hu3r⟩ : ∃ u3r, u3r = Real.sqrt L / 6 + (sK / 3) * Real.cos (ψ - 2 * Real.pi / 3) :=
    ⟨_, rfl⟩
  have hC : ((6 + 6 * θ - L : ℝ) : ℂ) = -(sK : ℂ) ^ 2 := by
    exact_mod_cast (by linarith : 6 + 6 * θ - L = -sK ^ 2)
  have hw_inv : ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I)⁻¹ =
      (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * I := inv_eq_of_mul_eq_one_right <| by
    calc ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I) * ((Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * I) =
          (Real.cos ψ : ℂ) ^ 2 - (Real.sin ψ : ℂ) ^ 2 * I ^ 2 := by ring
      _ = 1 := by rw [I_sq]; linear_combination hcs
  have hCN : ((6 + 6 * θ - L : ℝ) : ℂ) / cardanoN θ L =
      -(sK : ℂ) * ((Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * I) := by
    rw [hN, hC, div_eq_mul_inv, mul_inv, hw_inv]
    field_simp [show (sK : ℂ) ≠ 0 by exact_mod_cast hsK.ne']
  have hu1 : cardanoU1 θ L = (u1r : ℂ) := by
    simp only [cardanoU1]
    rw [show ((6 + 6 * θ - L : ℝ) : ℂ) / (6 * cardanoN θ L) =
      (((6 + 6 * θ - L : ℝ) : ℂ) / cardanoN θ L) / 6 by ring, hCN, hN, hu1r]; push_cast; ring
  have hu2 : cardanoU2 θ L = (u2r : ℂ) := by
    simp only [cardanoU2]
    rw [show ((1 + (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * cardanoN θ L) =
      (1 + (Real.sqrt 3 : ℂ) * I) * (((6 + 6 * θ - L : ℝ) : ℂ) / cardanoN θ L) / 12 by ring,
      hCN, hN, hu2r, hcos_add]; push_cast; ring_nf; rw [I_sq]; ring
  have hu3 : cardanoU3 θ L = (u3r : ℂ) := by
    simp only [cardanoU3]
    rw [show ((1 - (Real.sqrt 3 : ℂ) * I) * ((6 + 6 * θ - L : ℝ) : ℂ)) / (12 * cardanoN θ L) =
      (1 - (Real.sqrt 3 : ℂ) * I) * (((6 + 6 * θ - L : ℝ) : ℂ) / cardanoN θ L) / 12 by ring,
      hCN, hN, hu3r, hcos_sub]; push_cast; ring_nf; rw [I_sq]; ring
  have hp1 := cardano_real_root_props hθ0 hLpos hNne hu1 (by simp)
  have hp2 := cardano_real_root_props hθ0 hLpos hNne hu2 (by simp)
  have hp3 := cardano_real_root_props hθ0 hLpos hNne hu3 (by simp)
  have hpi := Real.pi_pos; have hsin := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu2_lt_u3 : u2r < u3r := by
    have hterm : 0 < (sK / 3) * (Real.sqrt 3 / 2 * Real.sin ψ) := by positivity
    rw [hu2r, hu3r, hcos_sub, hcos_add]; linarith
  have hu3_lt_u1 : u3r < u1r := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hψ_pos.le (by linarith)
      (by linarith : ψ < 2 * Real.pi / 3 - ψ)
    have hcos_sym : Real.cos (2 * Real.pi / 3 - ψ) = Real.cos (ψ - 2 * Real.pi / 3) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos_sym] at h1; rw [hu3r, hu1r]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h1 (div_pos hsK (by norm_num : (0 : ℝ) < 3)))
      (Real.sqrt L / 6)
  have hu2_pos : 0 < u2r := by
    by_contra hle; push Not at hle
    have hre2 : (cardanoU2 θ L).re ≤ 0 := by rw [hu2, ofReal_re]; exact hle
    linarith only [hp2.2.2.2, poly_pos_of_nonpos hθ0 hLpos hre2]
  refine ⟨hp1.1, hp2.1, hp3.1, hp1.2.1, hp2.2.1, hp3.2.1, hp2.2.2.1,
    sq_re_lt_of_ofReal hu2 hu3 (by linarith) hu2_lt_u3,
    sq_re_lt_of_ofReal hu3 hu1 (by linarith) hu3_lt_u1,
    hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, fun u hu ↦ ?_⟩
  rcases cardano_root_mem hLpos.le hNne hu with h1 | h2 | h3
  · exact Or.inl (real_root_eq_re h1 hu1)
  · exact Or.inr (Or.inl (real_root_eq_re h2 hu2))
  · exact Or.inr (Or.inr (real_root_eq_re h3 hu3))

end SymmetricFixedPoints

end Papers.arxiv_2402_15479
