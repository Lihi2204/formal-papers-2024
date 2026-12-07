module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs
public import Papers.arxiv_2403_03464.ScaledRootLattice
public import Papers.arxiv_2403_03464.Sl4StringFunctions

import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2403_03464.EtaDissections
import Papers.arxiv_2403_03464.QSeriesPrereqs

/-!
# Section 4.2 Twisted $A_2/\sqrt{2}$ Lattice Characters and Parafermion Identities

This module formalizes the twist-inserted $A_2/\sqrt{2}$ lattice orbifold characters and the
second theorem of Section 4.2 (`\eqref{eq:chi-gamma-0-T}`, `\eqref{eq:chi-gamma-1-T}`, and
`\eqref{eq:A3Tunshf}`--`\eqref{eq:A3Torb}`) of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.scaledTypeACharT`, `Papers.arxiv_2403_03464.scaledTypeACharT_def`,
  `Papers.arxiv_2403_03464.scaledTypeACharT_gamma0`,
  `Papers.arxiv_2403_03464.scaledTypeACharT_gamma1`,
  `Papers.arxiv_2403_03464.scaledTypeACharT_gamma2`:
  twist-inserted $A_2/\sqrt{2}$ coset character on `TauCeti.IntegralLattice.typeARootLattice 2`
  and its evaluation on the three discriminant cosets $\gamma_0, \gamma_1, \gamma_2$.
* `Papers.arxiv_2403_03464.sum_chiA2_gamma0_T_eq`,
  `Papers.arxiv_2403_03464.sum_chiA2_gamma1_T_eq`:
  Euler-product evaluations of the twisted double theta series via Lemma 11 and Lemma 5.
* `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_ne_printed`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_ne_printed_I`:
  repaired identity `\eqref{eq:A3Tunshf}` with $-2 b^{2000}_{0101}$ and witness on the upper
  half-plane (and at $\tau = i$) that the printed coefficient $-1$ is false.
* `Papers.arxiv_2403_03464.theorem_A2lat_twisted_shifted`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_orb`:
  twisted character identities `\eqref{eq:A3Tshf}` and `\eqref{eq:A3Torb}`.
* `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed_I`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_shifted_pf2Sl4Char`,
  `Papers.arxiv_2403_03464.theorem_A2lat_twisted_orb_pf2Sl4Char`:
  canonical `AffineKacMoody.stringFunction`-based (`pf2Sl4Char`) versions of
  `\eqref{eq:A3Tunshf}`--`\eqref{eq:A3Torb}` and the counterexamples for `\eqref{eq:A3Tunshf}`.

## Source correspondence

* Section 4.2 (`\eqref{eq:chi-gamma-0-T}`, `\eqref{eq:chi-gamma-1-T}`): `scaledTypeACharT`,
  `scaledTypeACharT_gamma0`, `scaledTypeACharT_gamma1`, `scaledTypeACharT_gamma2`.
* Section 4.2, second theorem (`\eqref{eq:A3Tunshf}`--`\eqref{eq:A3Torb}`):
  `sum_chiA2_gamma0_T_eq`, `theorem_A2lat_twisted_unshifted`,
  `theorem_A2lat_twisted_unshifted_ne_printed`, `theorem_A2lat_twisted_unshifted_ne_printed_I`,
  `sum_chiA2_gamma1_T_eq`, `theorem_A2lat_twisted_shifted`, `theorem_A2lat_twisted_orb`, and
  their canonical string-function counterparts
  `theorem_A2lat_twisted_unshifted_pf2Sl4Char`,
  `theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed`,
  `theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed_I`,
  `theorem_A2lat_twisted_shifted_pf2Sl4Char`, `theorem_A2lat_twisted_orb_pf2Sl4Char`.

## Formalization notes

* Section 4.2 (`arXiv:2403.03464v2`, `\eqref{eq:A3Tunshf}`): the printed statement
  $\chi_{\gamma_0}^T = b^{2000}_{2000} + b^{2000}_{0020} - b^{2000}_{0101}$ omits a factor of $2$
  on the final term, whereas the paper's own proof establishes the equivalent eta-quotient
  identity with $-2 q E(q^4)^2 E(q^{12})^2 / (E(q^2)^3 E(q^6))$, which equals
  $-2 b^{2000}_{0101}$. The corrected identity is proved in `theorem_A2lat_twisted_unshifted`
  (and `theorem_A2lat_twisted_unshifted_pf2Sl4Char`), while
  `theorem_A2lat_twisted_unshifted_ne_printed` (`theorem_A2lat_twisted_unshifted_ne_printed_I` at
  $\tau = i$, and their `pf2Sl4Char` counterparts) witnesses the printed discrepancy on the upper
  half-plane.
-/

public section

namespace Papers.arxiv_2403_03464

open PaperLib

/-! ### Private algebraic and product helpers -/

section Helpers

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_two_mul (a b : ℤ) : (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [zpow_add₀ h1, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

private lemma norm_pow_lt_one {u : ℂ} (hu : ‖u‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖u ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu hk

private lemma qPochhammerInf_half_sq {u : ℂ} (hu : ‖u‖ < 1) :
    TauCeti.qPochhammerInf u (u ^ 2) = eulerE u / eulerE (u ^ 2) := by
  have h := QCalculus.qPochhammerInf_eq_mul_even_odd u hu
  rw [← sq] at h
  have hE2 : eulerE (u ^ 2) ≠ 0 := eulerE_pow_ne_zero hu two_pos
  simp only [eulerE_def] at hE2 ⊢
  exact eq_div_of_mul_eq hE2 h.symm

private lemma qPochhammerInf_neg_self_eq {u : ℂ} (hu : ‖u‖ < 1) :
    TauCeti.qPochhammerInf (-u) u = eulerE (u ^ 2) / eulerE u := by
  have h := QCalculus.qPochhammerInf_sq_eq_mul_neg u hu
  have hE1 : eulerE u ≠ 0 := eulerE_ne_zero hu
  simp only [eulerE_def] at hE1 ⊢
  exact eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact h.symm)

private lemma qPochhammerInf_neg_odd_eq {u : ℂ} (hu : ‖u‖ < 1) :
    TauCeti.qPochhammerInf (-u) (u ^ 2) = eulerE (u ^ 2) ^ 2 / (eulerE u * eulerE (u ^ 4)) := by
  have hu2 : ‖u ^ 2‖ < 1 := norm_pow_lt_one hu two_ne_zero
  have hu4 : ‖u ^ 4‖ < 1 := norm_pow_lt_one hu (by norm_num)
  have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg u hu2
  rw [show (u ^ 2) ^ 2 = u ^ 4 by ring] at h2
  have hq_odd_ne : TauCeti.qPochhammerInf u (u ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hu2 hu
  have hE1 : eulerE u ≠ 0 := eulerE_ne_zero hu
  have hE2 : eulerE (u ^ 2) ≠ 0 := eulerE_ne_zero hu2
  have hE4 : eulerE (u ^ 4) ≠ 0 := eulerE_ne_zero hu4
  have hC : TauCeti.qPochhammerInf (-u) (u ^ 2) =
      TauCeti.qPochhammerInf (u ^ 2) (u ^ 4) / TauCeti.qPochhammerInf u (u ^ 2) :=
    eq_div_of_mul_eq hq_odd_ne (by rw [mul_comm]; exact h2.symm)
  rw [hC, show u ^ 4 = (u ^ 2) ^ 2 by ring, qPochhammerInf_half_sq hu2, qPochhammerInf_half_sq hu,
    show (u ^ 2) ^ 2 = u ^ 4 by ring]
  field_simp [hE1, hE2, hE4]

private lemma eta_nat_mul_eq {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((k : ℂ) * τ) =
      qPow (1 / 24) τ ^ k * eulerE (qPow (1 / 2) τ ^ (2 * k)) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hcast : ((k : ℚ) : ℂ) * τ = (k : ℂ) * τ := by norm_cast
  rw [← hcast, eta_mul_eq_qPow_mul_eulerE hkQ hτ, qPow_pow, qPow_pow]
  congr 1
  · congr 1; ring
  · congr 2; push_cast; ring

private lemma eta_one_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ = qPow (1 / 24) τ * eulerE (qPow (1 / 2) τ ^ 2) := by
  simpa only [Nat.cast_one, one_mul, pow_one, mul_one] using eta_nat_mul_eq (k := 1) one_pos hτ

private lemma eta_two_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (2 * τ) = qPow (1 / 24) τ ^ 2 * eulerE (qPow (1 / 2) τ ^ 4) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 2) (by norm_num) hτ

private lemma eta_three_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (3 * τ) = qPow (1 / 24) τ ^ 3 * eulerE (qPow (1 / 2) τ ^ 6) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 3) (by norm_num) hτ

private lemma eta_four_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (4 * τ) = qPow (1 / 24) τ ^ 4 * eulerE (qPow (1 / 2) τ ^ 8) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 4) (by norm_num) hτ

private lemma eta_six_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (6 * τ) = qPow (1 / 24) τ ^ 6 * eulerE (qPow (1 / 2) τ ^ 12) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 6) (by norm_num) hτ

private lemma eta_eight_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (8 * τ) = qPow (1 / 24) τ ^ 8 * eulerE (qPow (1 / 2) τ ^ 16) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 8) (by norm_num) hτ

private lemma eta_twelve_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (12 * τ) = qPow (1 / 24) τ ^ 12 * eulerE (qPow (1 / 2) τ ^ 24) := by
  simpa only [Nat.cast_ofNat] using eta_nat_mul_eq (k := 12) (by norm_num) hτ

private lemma eta_div_two_eq_pow {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (τ / 2) = qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ) := by
  have hhalf : (((1 / 2 : ℚ) : ℂ) * τ) = τ / 2 := by push_cast; ring
  rw [← hhalf, eta_mul_eq_qPow_mul_eulerE (c := 1 / 2) (by norm_num) hτ]
  norm_num

end Helpers

/-! ### Twist-Inserted $A_2 / \sqrt{2}$ Lattice Coset Characters -/

section TwistedCosetCharacters

open TauCeti.IntegralLattice

private lemma typeA2_form_self (x : Fin 2 → ℚ) :
    (typeARootLattice 2).form x x = 2 * (x 0 ^ 2 + x 1 ^ 2 - x 0 * x 1) := by
  rw [typeARootLattice_form_apply, CartanMatrix.A_two]; simp [Fin.sum_univ_two]; ring

/-- Twist-inserted $A_2 / \sqrt{2}$ lattice coset character
$\chi_\gamma^T(\tau) = \eta(\tau)^{-2} \sum_{m, n \in \mathbb{Z}} (-1)^{m + n}
q^{\frac{1}{4}\mathrm{form}_{A_2}(m\alpha_1 + n\alpha_2 + \gamma)}$
defined on `TauCeti.IntegralLattice.typeARootLattice 2`. -/
noncomputable def scaledTypeACharT (γ : Fin 2 → ℚ) (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) *
    ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
      qPow ((TauCeti.IntegralLattice.typeARootLattice 2).form
        (p.1 • TauCeti.IntegralLattice.typeASimpleRoot 2 0 +
          p.2 • TauCeti.IntegralLattice.typeASimpleRoot 2 1 + γ)
        (p.1 • TauCeti.IntegralLattice.typeASimpleRoot 2 0 +
          p.2 • TauCeti.IntegralLattice.typeASimpleRoot 2 1 + γ) / 4) τ

/-- Unfolding lemma for `scaledTypeACharT`. -/
lemma scaledTypeACharT_def (γ : Fin 2 → ℚ) (τ : ℂ) :
    scaledTypeACharT γ τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) *
        ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
          qPow ((TauCeti.IntegralLattice.typeARootLattice 2).form
            (p.1 • TauCeti.IntegralLattice.typeASimpleRoot 2 0 +
              p.2 • TauCeti.IntegralLattice.typeASimpleRoot 2 1 + γ)
            (p.1 • TauCeti.IntegralLattice.typeASimpleRoot 2 0 +
              p.2 • TauCeti.IntegralLattice.typeASimpleRoot 2 1 + γ) / 4) τ := by rfl

private lemma simpleRoot_lincomb_apply (m n : ℤ) (γ : Fin 2 → ℚ) :
    (m • typeASimpleRoot 2 0 + n • typeASimpleRoot 2 1 + γ) 0 = (m : ℚ) + γ 0 ∧
      (m • typeASimpleRoot 2 0 + n • typeASimpleRoot 2 1 + γ) 1 = (n : ℚ) + γ 1 := by
  constructor <;> simp [typeASimpleRoot_apply]

/-- The zero coset twisted character of $A_2 / \sqrt{2}$ equals `chiA2_gamma0_T`. -/
theorem scaledTypeACharT_gamma0 (τ : ℂ) : scaledTypeACharT a2Gamma0 τ = chiA2_gamma0_T τ := by
  rw [scaledTypeACharT_def, chiA2_gamma0_T_def, a2Gamma0_def]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [typeA2_form_self]
  obtain ⟨h0, h1⟩ := simpleRoot_lincomb_apply p.1 p.2 0
  rw [h0, h1]
  simp only [Pi.zero_apply, add_zero]
  congr 2; ring

/-- The shifted coset twisted character of $A_2 / \sqrt{2}$ for $\gamma_1$ equals
`chiA2_gamma1_T`. -/
theorem scaledTypeACharT_gamma1 (τ : ℂ) : scaledTypeACharT a2Gamma1 τ = chiA2_gamma1_T τ := by
  rw [scaledTypeACharT_def, chiA2_gamma1_T_def, mul_assoc]
  congr 1
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + 1, p.2 + 1)
      invFun := fun p ↦ (p.1 - 1, p.2 - 1)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring }
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  change (-1 : ℂ) ^ ((p.1 + 1) + (p.2 + 1)) *
      qPow ((typeARootLattice 2).form
        ((p.1 + 1) • typeASimpleRoot 2 0 + (p.2 + 1) • typeASimpleRoot 2 1 + a2Gamma1)
        ((p.1 + 1) • typeASimpleRoot 2 0 + (p.2 + 1) • typeASimpleRoot 2 1 + a2Gamma1) / 4) τ =
    qPow (2 / 3) τ * ((-1 : ℂ) ^ (p.1 + p.2) *
      qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ)
  rw [show (p.1 + 1) + (p.2 + 1) = (p.1 + p.2) + 2 * 1 by ring, neg_one_zpow_add_two_mul,
    mul_left_comm, ← qPow_add, typeA2_form_self]
  obtain ⟨h0, h1⟩ := simpleRoot_lincomb_apply (p.1 + 1) (p.2 + 1) a2Gamma1
  rw [h0, h1, a2Gamma1_eq_vec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one]
  congr 2; ring

/-- The shifted coset twisted character of $A_2 / \sqrt{2}$ for $\gamma_2$ equals
`chiA2_gamma1_T`. -/
theorem scaledTypeACharT_gamma2 (τ : ℂ) : scaledTypeACharT a2Gamma2 τ = chiA2_gamma1_T τ := by
  rw [← scaledTypeACharT_gamma1 τ, scaledTypeACharT_def, scaledTypeACharT_def]
  congr 1
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-p.1 - 1, -p.2 + 1)
      invFun := fun p ↦ (-p.1 - 1, -p.2 + 1)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring }
  rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change (-1 : ℂ) ^ ((-p.1 - 1) + (-p.2 + 1)) *
      qPow ((typeARootLattice 2).form
        ((-p.1 - 1) • typeASimpleRoot 2 0 + (-p.2 + 1) • typeASimpleRoot 2 1 + a2Gamma2)
        ((-p.1 - 1) • typeASimpleRoot 2 0 + (-p.2 + 1) • typeASimpleRoot 2 1 + a2Gamma2) / 4) τ =
    (-1 : ℂ) ^ (p.1 + p.2) *
      qPow ((typeARootLattice 2).form
        (p.1 • typeASimpleRoot 2 0 + p.2 • typeASimpleRoot 2 1 + a2Gamma1)
        (p.1 • typeASimpleRoot 2 0 + p.2 • typeASimpleRoot 2 1 + a2Gamma1) / 4) τ
  rw [show (-p.1 - 1) + (-p.2 + 1) = -(p.1 + p.2) by ring, neg_one_zpow_neg,
    typeA2_form_self, typeA2_form_self]
  obtain ⟨h0, h1⟩ := simpleRoot_lincomb_apply (-p.1 - 1) (-p.2 + 1) a2Gamma2
  obtain ⟨g0, g1⟩ := simpleRoot_lincomb_apply p.1 p.2 a2Gamma1
  rw [h0, h1, g0, g1, a2Gamma2_eq_vec, a2Gamma1_eq_vec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_add, Int.cast_neg,
    Int.cast_one]
  congr 2; ring

end TwistedCosetCharacters

/-! ### Twisted $A_2 / \sqrt{2}$ Character Identities and Discrepancy Witnesses -/

section TwistedIdentities

/-- Euler-product evaluation of the unshifted twisted $A_2 / \sqrt{2}$ double theta series
on the upper half-plane $\mathrm{Im}\,\tau > 0$. -/
theorem sum_chiA2_gamma0_T_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
        qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ) =
      eulerE (qPow (1 / 2) τ) ^ 2 * eulerE (qPow (3 / 2) τ) ^ 2 /
        (eulerE (qPow 1 τ) * eulerE (qPow 3 τ)) := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hd := double_sum_rep_qPow hτ h1 h1
  have hlhs :
      (∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ) =
        ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2 *
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ :=
    tsum_congr fun p ↦ by rw [zpow_add₀ h1]
  rw [hlhs, hd]
  have hvan : TauCeti.qPochhammerInf (-(-1 : ℂ)) (qPow 1 τ) = 0 := by
    rw [neg_neg, TauCeti.qPochhammerInf_one_left]
  rw [hvan, zero_mul, zero_mul, mul_zero, add_zero]
  have hqhalf : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq3half : ‖qPow (3 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hsq1 : qPow (1 / 2) τ ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hsq3 : qPow (3 / 2) τ ^ 2 = qPow 3 τ := by rw [qPow_pow]; norm_num
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_qPow_ne_zero zero_lt_one hτ
  have hE3 : eulerE (qPow 3 τ) ≠ 0 := eulerE_qPow_ne_zero (by norm_num) hτ
  have hf1 : TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow 1 τ) =
      eulerE (qPow (1 / 2) τ) / eulerE (qPow 1 τ) := by
    rw [← hsq1, qPochhammerInf_half_sq hqhalf]
  have hf3 : TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow 3 τ) =
      eulerE (qPow (3 / 2) τ) / eulerE (qPow 3 τ) := by
    rw [← hsq3, qPochhammerInf_half_sq hq3half]
  rw [show -(-1 : ℂ) ^ 2 * (-1) * qPow (3 / 2) τ = qPow (3 / 2) τ by ring,
    show -(-1 : ℂ)⁻¹ ^ 2 * (-1)⁻¹ * qPow (3 / 2) τ = qPow (3 / 2) τ by norm_num,
    show -(-1 : ℂ) * qPow (1 / 2) τ = qPow (1 / 2) τ by ring,
    show -(-1 : ℂ)⁻¹ * qPow (1 / 2) τ = qPow (1 / 2) τ by norm_num,
    hf1, hf3, ← eulerE_def (qPow 3 τ), ← eulerE_def (qPow 1 τ)]
  field_simp [hE1, hE3]

/-- Corrected unshifted twisted $A_2 / \sqrt{2}$ character identity on the upper half-plane:
$\chi_{\gamma_0}^T(\tau) = b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau)
- 2 b^{2000}_{0101}(\tau)$. -/
theorem theorem_A2lat_twisted_unshifted {τ : ℂ} (hτ : 0 < τ.im) :
    chiA2_gamma0_T τ = bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ := by
  rw [chiA2_gamma0_T_def, sum_chiA2_gamma0_T_eq hτ, bSl4_2000_2000_add_0020, bSl4_2000_sum_def,
    bSl4_2000_0101_def, eta_one_eq_pow hτ, eta_two_eq_pow hτ, eta_three_eq_pow hτ,
    eta_four_eq_pow hτ, eta_six_eq_pow hτ, eta_twelve_eq_pow hτ, zpow_neg, zpow_ofNat]
  set q : ℂ := qPow (1 / 2) τ
  set t : ℂ := qPow (1 / 24) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have ht0 : t ≠ 0 := qPow_ne_zero (1 / 24) τ
  have ht12 : t ^ 12 = q := by dsimp only [t, q]; rw [qPow_pow]; norm_num
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq3 : q ^ 3 = qPow (3 / 2) τ := by rw [qPow_pow]; norm_num
  have hq6 : q ^ 6 = qPow 3 τ := by rw [qPow_pow]; norm_num
  have hE (k : ℕ) (hk : 0 < k) : eulerE (q ^ k) ≠ 0 := eulerE_pow_ne_zero hq hk
  rw [← hq2, ← hq3, ← hq6,
    show eulerE q ^ 2 * eulerE (q ^ 3) ^ 2 = (eulerE q * eulerE (q ^ 3)) ^ 2 by ring,
    two_dissection_eulerE_mul_cube hq]
  field_simp [ht0, hE 2 (by norm_num), hE 4 (by norm_num), hE 6 (by norm_num),
    hE 8 (by norm_num), hE 12 (by norm_num), hE 24 (by norm_num)]
  rw [← ht12]; ring

/-- Witness on the upper half-plane that $\chi_{\gamma_0}^T(\tau)$ does not equal
$b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) - b^{2000}_{0101}(\tau)$. -/
theorem theorem_A2lat_twisted_unshifted_ne_printed {τ : ℂ} (hτ : 0 < τ.im) :
    chiA2_gamma0_T τ ≠ bSl4_2000_2000 τ + bSl4_2000_0020 τ - bSl4_2000_0101 τ := by
  rw [theorem_A2lat_twisted_unshifted hτ]
  intro h
  exact bSl4_2000_0101_ne_zero hτ (by linear_combination -h)

/-- Explicit witness at $\tau = i$ that $\chi_{\gamma_0}^T(i)$ does not equal
$b^{2000}_{2000}(i) + b^{2000}_{0020}(i) - b^{2000}_{0101}(i)$. -/
theorem theorem_A2lat_twisted_unshifted_ne_printed_I :
    chiA2_gamma0_T Complex.I ≠
      bSl4_2000_2000 Complex.I + bSl4_2000_0020 Complex.I - bSl4_2000_0101 Complex.I :=
  theorem_A2lat_twisted_unshifted_ne_printed (by simp)

/-- Euler-product evaluation of the shifted twisted $A_2 / \sqrt{2}$ double theta series
on the upper half-plane $\mathrm{Im}\,\tau > 0$. -/
theorem sum_chiA2_gamma1_T_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
        qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ) =
      -(qPow (-1 / 2) τ * eulerE (qPow (1 / 2) τ) ^ 3 * eulerE (qPow 3 τ) ^ 2 /
        (eulerE (qPow 1 τ) ^ 2 * eulerE (qPow (3 / 2) τ))) := by
  let s : ℂ := qPow (1 / 2) τ
  have hs0 : s ≠ 0 := qPow_ne_zero (1 / 2) τ
  have hs : ‖s‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  have hs3 : ‖s ^ 3‖ < 1 := norm_pow_lt_one hs (by norm_num)
  have hs6 : ‖s ^ 6‖ < 1 := norm_pow_lt_one hs (by norm_num)
  have hz1 : -s⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hs0)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-p.2 - 1, p.1 - p.2 - 1)
      invFun := fun p ↦ (p.2 - p.1, -p.1 - 1)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> ring }
  have hchg :
      (∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ) =
        qPow (-1 / 2) τ *
          ∑' p : ℤ × ℤ, (-s⁻¹) ^ p.1 * (1 : ℂ) ^ p.2 * s ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) := by
    rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    change (-1 : ℂ) ^ ((-p.2 - 1) + (p.1 - p.2 - 1)) *
        qPow ((((-p.2 - 1 : ℤ) : ℚ) ^ 2 + ((p.1 - p.2 - 1 : ℤ) : ℚ) ^ 2 -
          ((-p.2 - 1 : ℤ) : ℚ) * ((p.1 - p.2 - 1 : ℤ) : ℚ) + 2 * ((-p.2 - 1 : ℤ) : ℚ)) / 2) τ =
      qPow (-1 / 2) τ * ((-s⁻¹) ^ p.1 * (1 : ℂ) ^ p.2 * s ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2))
    rw [show (-p.2 - 1) + (p.1 - p.2 - 1) = p.1 + 2 * (-p.2 - 1) by ring,
      neg_one_zpow_add_two_mul, one_zpow, mul_one, neg_eq_neg_one_mul s⁻¹, mul_zpow, inv_zpow']
    have hq_exp : qPow (-1 / 2) τ * (s ^ (-p.1) * s ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
        qPow ((((-p.2 - 1 : ℤ) : ℚ) ^ 2 + ((p.1 - p.2 - 1 : ℤ) : ℚ) ^ 2 -
          ((-p.2 - 1 : ℤ) : ℚ) * ((p.1 - p.2 - 1 : ℤ) : ℚ) + 2 * ((-p.2 - 1 : ℤ) : ℚ)) / 2) τ := by
      rw [← zpow_add₀ hs0]
      dsimp only [s]
      rw [qPow_zpow, ← qPow_add]
      congr 1; push_cast; ring
    rw [← hq_exp]; ring
  rw [hchg, double_sum_rep hs0 hs hz1 one_ne_zero]
  have hE1 : eulerE s ≠ 0 := eulerE_ne_zero hs
  have hE2 : eulerE (s ^ 2) ≠ 0 := eulerE_pow_ne_zero hs (by norm_num)
  have hE3 : eulerE (s ^ 3) ≠ 0 := eulerE_pow_ne_zero hs (by norm_num)
  have hE4 : eulerE (s ^ 4) ≠ 0 := eulerE_pow_ne_zero hs (by norm_num)
  have hE6 : eulerE (s ^ 6) ≠ 0 := eulerE_pow_ne_zero hs (by norm_num)
  have hE12 : eulerE (s ^ 12) ≠ 0 := eulerE_pow_ne_zero hs (by norm_num)
  have hcube1 := QCalculus.qPochhammerInf_eq_mul_cube (-s) hs2
  rw [show (s ^ 2) ^ 3 = s ^ 6 by ring, show -s * s ^ 2 = -(s ^ 3) by ring,
    show -s * (s ^ 2) ^ 2 = -(s ^ 5) by ring] at hcube1
  have hneg3_ne : TauCeti.qPochhammerInf (-(s ^ 3)) (s ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs6 (by simpa only [norm_neg] using hs3)
  have hpair1 : TauCeti.qPochhammerInf (-s) (s ^ 6) * TauCeti.qPochhammerInf (-(s ^ 5)) (s ^ 6) =
      TauCeti.qPochhammerInf (-s) (s ^ 2) / TauCeti.qPochhammerInf (-(s ^ 3)) (s ^ 6) :=
    eq_div_of_mul_eq hneg3_ne (by linear_combination -hcube1)
  have hcube2 := QCalculus.qPochhammerInf_eq_mul_cube (-(s ^ 2)) hs2
  rw [show (s ^ 2) ^ 3 = s ^ 6 by ring, show -(s ^ 2) * s ^ 2 = -(s ^ 4) by ring,
    show -(s ^ 2) * (s ^ 2) ^ 2 = -(s ^ 6) by ring] at hcube2
  have hneg6_ne : TauCeti.qPochhammerInf (-(s ^ 6)) (s ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs6 (by simpa only [norm_neg] using hs6)
  have hpair2 : TauCeti.qPochhammerInf (-(s ^ 4)) (s ^ 6) *
      TauCeti.qPochhammerInf (-(s ^ 2)) (s ^ 6) =
      TauCeti.qPochhammerInf (-(s ^ 2)) (s ^ 2) / TauCeti.qPochhammerInf (-(s ^ 6)) (s ^ 6) :=
    eq_div_of_mul_eq hneg6_ne (by linear_combination -hcube2)
  have hshift : TauCeti.qPochhammerInf (-1 : ℂ) (s ^ 2) =
      2 * TauCeti.qPochhammerInf (-(s ^ 2)) (s ^ 2) := by
    have hsh := TauCeti.qPochhammerInf_eq_mul_shift hs2 (-1 : ℂ)
    rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hsh
    exact hsh
  have ha1 : -(-s⁻¹) ^ 2 * 1 * s ^ 3 = -s := by field_simp [hs0]
  have ha2 : -(-s⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ * s ^ 3 = -(s ^ 5) := by
    rw [inv_neg, inv_inv, inv_one]; ring
  have ha3 : -(-s⁻¹) ^ 2 * 1 * s ^ 6 = -(s ^ 4) := by field_simp [hs0]
  have ha4 : -(-s⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ = -(s ^ 2) := by
    rw [inv_neg, inv_inv, inv_one]; ring
  have ha5 : -s⁻¹ * s = -1 := by field_simp [hs0]
  have ha6 : -(1 : ℂ) * s = -s := by ring
  have ha7 : -(1 : ℂ)⁻¹ * s = -s := by rw [inv_one]; ring
  have ha8 : -(1 : ℂ)⁻¹ * s ^ 2 = -(s ^ 2) := by rw [inv_one]; ring
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, hpair1, hpair2, hshift,
    qPochhammerInf_neg_odd_eq hs,
    show s ^ 6 = (s ^ 3) ^ 2 by ring, qPochhammerInf_neg_odd_eq hs3,
    show (s ^ 3) ^ 2 = s ^ 6 by ring, show (s ^ 3) ^ 4 = s ^ 12 by ring,
    qPochhammerInf_neg_self_eq hs2, qPochhammerInf_neg_self_eq hs6,
    show (s ^ 2) ^ 2 = s ^ 4 by ring, show (s ^ 6) ^ 2 = s ^ 12 by ring,
    ← eulerE_def (s ^ 6), ← eulerE_def (s ^ 2)]
  have hcomb :
      (eulerE (s ^ 2) ^ 2 / (eulerE s * eulerE (s ^ 4)) /
            (eulerE (s ^ 6) ^ 2 / (eulerE (s ^ 3) * eulerE (s ^ 12))) * eulerE (s ^ 6)) *
          (eulerE (s ^ 2) ^ 2 / (eulerE s * eulerE (s ^ 4)) *
            (eulerE (s ^ 2) ^ 2 / (eulerE s * eulerE (s ^ 4))) * eulerE (s ^ 2)) +
        (-1 : ℂ) * (eulerE (s ^ 4) / eulerE (s ^ 2) / (eulerE (s ^ 12) / eulerE (s ^ 6)) *
            eulerE (s ^ 6)) *
          (2 * (eulerE (s ^ 4) / eulerE (s ^ 2)) * (eulerE (s ^ 4) / eulerE (s ^ 2)) *
            eulerE (s ^ 2)) =
        eulerE (s ^ 2) ^ 7 * eulerE (s ^ 3) * eulerE (s ^ 12) /
            (eulerE s ^ 3 * eulerE (s ^ 4) ^ 3 * eulerE (s ^ 6)) -
          2 * eulerE (s ^ 4) ^ 3 * eulerE (s ^ 6) ^ 2 /
            (eulerE (s ^ 2) ^ 2 * eulerE (s ^ 12)) := by
    field_simp [hE1, hE2, hE3, hE4, hE6, hE12]; ring
  rw [hcomb, cubic_eta_identity_sub hs]
  have hs2_eq : s ^ 2 = qPow 1 τ := by dsimp only [s]; rw [qPow_pow]; norm_num
  have hs3_eq : s ^ 3 = qPow (3 / 2) τ := by dsimp only [s]; rw [qPow_pow]; norm_num
  have hs6_eq : s ^ 6 = qPow 3 τ := by dsimp only [s]; rw [qPow_pow]; norm_num
  rw [hs2_eq, hs3_eq, hs6_eq]
  dsimp only [s]; ring

/-- Shifted twisted $A_2 / \sqrt{2}$ character identity on the upper half-plane:
$\chi_{\gamma_1}^T(\tau) = b^{0101}_{2000}(\tau) - b^{0101}_{0101}(\tau)$. -/
theorem theorem_A2lat_twisted_shifted {τ : ℂ} (hτ : 0 < τ.im) :
    chiA2_gamma1_T τ = bSl4_0101_2000 τ - bSl4_0101_0101 τ := by
  rw [chiA2_gamma1_T_def, sum_chiA2_gamma1_T_eq hτ, bSl4_0101_2000_def, bSl4_0101_0101_def,
    eta_one_eq_pow hτ, eta_two_eq_pow hτ, eta_three_eq_pow hτ, eta_six_eq_pow hτ,
    zpow_neg, zpow_ofNat]
  set q : ℂ := qPow (1 / 2) τ
  set t : ℂ := qPow (1 / 24) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have ht0 : t ≠ 0 := qPow_ne_zero (1 / 24) τ
  have ht12 : t ^ 12 = q := by dsimp only [t, q]; rw [qPow_pow]; norm_num
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq3 : q ^ 3 = qPow (3 / 2) τ := by rw [qPow_pow]; norm_num
  have hq6 : q ^ 6 = qPow 3 τ := by rw [qPow_pow]; norm_num
  have hpref : qPow (2 / 3) τ * qPow (-1 / 2) τ = t ^ 4 := by
    rw [← qPow_add, qPow_pow]; congr 1; norm_num
  have hE (k : ℕ) (hk : 0 < k) : eulerE (q ^ k) ≠ 0 := eulerE_pow_ne_zero hq hk
  have hcube : eulerE q ^ 3 =
      (eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
        3 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) * eulerE (q ^ 3) := by
    rw [← two_dissection_eulerE_cube_div_cube hq, div_mul_cancel₀ _ (hE 3 (by norm_num))]
  rw [← hq2, ← hq3, ← hq6,
    show ((t * eulerE (q ^ 2)) ^ 2)⁻¹ * qPow (2 / 3) τ *
        -(qPow (-1 / 2) τ * eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 3))) =
      -(((t * eulerE (q ^ 2)) ^ 2)⁻¹ * (qPow (2 / 3) τ * qPow (-1 / 2) τ) *
        (eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 3)))) by ring,
    hpref, hcube]
  field_simp [ht0, hE 2 (by norm_num), hE 3 (by norm_num), hE 4 (by norm_num),
    hE 6 (by norm_num), hE 12 (by norm_num)]
  rw [← ht12]; ring

/-- Twisted-sector orbifold character identity for $A_2 / \sqrt{2}$ on the upper half-plane:
$\chi_{\mathrm{orb}}^T(\tau) = b^{1100}_{1100}(\tau) - b^{1100}_{0011}(\tau)$. -/
theorem theorem_A2lat_twisted_orb {τ : ℂ} (hτ : 0 < τ.im) :
    chiA2_orb_T τ = bSl4_1100_1100 τ - bSl4_1100_0011 τ := by
  rw [chiA2_orb_T_def, bSl4_1100_1100_def, bSl4_1100_0011_def,
    eta_div_two_eq_pow hτ, eta_one_eq_pow hτ, eta_two_eq_pow hτ, eta_four_eq_pow hτ,
    eta_eight_eq_pow hτ, zpow_neg, zpow_ofNat]
  set q : ℂ := qPow (1 / 2) τ
  set u : ℂ := qPow (1 / 48) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hu0 : u ≠ 0 := qPow_ne_zero (1 / 48) τ
  have hu2 : qPow (1 / 24) τ = u ^ 2 := by rw [qPow_pow]; norm_num
  have hu24 : u ^ 24 = q := by dsimp only [u, q]; rw [qPow_pow]; norm_num
  have hE (k : ℕ) (hk : 0 < k) : eulerE (q ^ k) ≠ 0 := eulerE_pow_ne_zero hq hk
  rw [hu2, mul_pow u (eulerE q) 2, two_dissection_eulerE_sq hq]
  field_simp [hu0, hE 2 (by norm_num), hE 4 (by norm_num), hE 8 (by norm_num),
    hE 16 (by norm_num)]
  rw [← hu24]

/-- Corrected unshifted twisted $A_2 / \sqrt{2}$ character identity (`\eqref{eq:A3Tunshf}`) stated
directly in terms of canonical `AffineKacMoody.stringFunction`-based parafermionic characters
`pf2Sl4Char`. -/
theorem theorem_A2lat_twisted_unshifted_pf2Sl4Char (τ : UpperHalfPlane) :
    chiA2_gamma0_T τ =
      pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ -
        2 * pf2Sl4Char a3Weight2000 a3Weight0101 τ := by
  rw [pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101]
  exact theorem_A2lat_twisted_unshifted τ.coe_im_pos

/-- Witness on the upper half-plane that $\chi_{\gamma_0}^T(\tau)$ does not equal
$b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) - b^{2000}_{0101}(\tau)$ in terms of
`pf2Sl4Char`. -/
theorem theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed (τ : UpperHalfPlane) :
    chiA2_gamma0_T τ ≠
      pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ -
        pf2Sl4Char a3Weight2000 a3Weight0101 τ := by
  rw [pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101]
  exact theorem_A2lat_twisted_unshifted_ne_printed τ.coe_im_pos

/-- Explicit witness at $\tau = i$ that $\chi_{\gamma_0}^T(i)$ does not equal
$b^{2000}_{2000}(i) + b^{2000}_{0020}(i) - b^{2000}_{0101}(i)$ in terms of `pf2Sl4Char`. -/
theorem theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed_I :
    chiA2_gamma0_T UpperHalfPlane.I ≠
      pf2Sl4Char a3Weight2000 a3Weight2000 UpperHalfPlane.I +
        pf2Sl4Char a3Weight2000 a3Weight0020 UpperHalfPlane.I -
        pf2Sl4Char a3Weight2000 a3Weight0101 UpperHalfPlane.I :=
  theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed UpperHalfPlane.I

/-- Shifted twisted $A_2 / \sqrt{2}$ character identity (`\eqref{eq:A3Tshf}`) stated directly in
terms of canonical `AffineKacMoody.stringFunction`-based parafermionic characters `pf2Sl4Char`. -/
theorem theorem_A2lat_twisted_shifted_pf2Sl4Char (τ : UpperHalfPlane) :
    chiA2_gamma1_T τ =
      pf2Sl4Char a3Weight0101 a3Weight2000 τ - pf2Sl4Char a3Weight0101 a3Weight0101 τ := by
  rw [pf2Sl4Char_eq_bSl4_0101_2000, pf2Sl4Char_eq_bSl4_0101_0101]
  exact theorem_A2lat_twisted_shifted τ.coe_im_pos

/-- Twisted-sector orbifold character identity for $A_2 / \sqrt{2}$ (`\eqref{eq:A3Torb}`) stated
directly in terms of canonical `AffineKacMoody.stringFunction`-based parafermionic characters
`pf2Sl4Char`. -/
theorem theorem_A2lat_twisted_orb_pf2Sl4Char (τ : UpperHalfPlane) :
    chiA2_orb_T τ =
      pf2Sl4Char a3Weight1100 a3Weight1100 τ - pf2Sl4Char a3Weight1100 a3Weight0011 τ := by
  rw [pf2Sl4Char_eq_bSl4_1100_1100, pf2Sl4Char_eq_bSl4_1100_0011]
  exact theorem_A2lat_twisted_orb τ.coe_im_pos

end TwistedIdentities

end Papers.arxiv_2403_03464
