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
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2403_03464.QSeriesPrereqs
import Papers.arxiv_2403_03464.Transforms

/-!
# Section 4 Scaled Root Lattice Characters and Untwisted $A_2/\sqrt{2}$ UCPF Identities

This module formalizes Section 4.1 and the untwisted part of Section 4.2 (Theorem `\ref{th:A2lat}`,
equations `\eqref{eq:A3unshf}`--`\eqref{eq:A3orb}`, together with `\eqref{eq:VOA-2}`) of
Bouwknegt, Chern, and Han, *"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.scaledTypeAChar`, `Papers.arxiv_2403_03464.scaledTypeACharDisc`:
  scaled root-lattice character $\chi_\gamma(\tau)$ on the canonical root lattice
  `TauCeti.IntegralLattice.typeARootLattice n` and its descent to the discriminant group
  $(A_n^* / \sqrt{2}) / (A_n / \sqrt{2})$.
* `Papers.arxiv_2403_03464.scaledTypeACharDisc_one_zero`,
  `Papers.arxiv_2403_03464.scaledTypeACharDisc_one_one`,
  `Papers.arxiv_2403_03464.chiA1_0_eq_eta`,
  `Papers.arxiv_2403_03464.chiA1_1_eq_two_mul_eta`,
  `Papers.arxiv_2403_03464.chiA1_1_ne_printed`:
  $A_1 / \sqrt{2}$ discriminant coset characters, Dedekind $\eta$-quotient formulas, and
  counterexample to the omitted factor of $2$ in Section 4.1.
* `Papers.arxiv_2403_03464.a2Gamma0`, `Papers.arxiv_2403_03464.a2Gamma1`,
  `Papers.arxiv_2403_03464.a2Gamma2`,
  `Papers.arxiv_2403_03464.natCard_discriminantGroup_typeA2_eq_three`,
  `Papers.arxiv_2403_03464.scaledTypeAChar_two_gamma0`,
  `Papers.arxiv_2403_03464.scaledTypeAChar_two_gamma1`,
  `Papers.arxiv_2403_03464.scaledTypeAChar_two_gamma2`:
  the three coset representatives of $(A_2^* / \sqrt{2}) / (A_2 / \sqrt{2})$, order $3$ of the
  discriminant group, and their characters.
* `Papers.arxiv_2403_03464.voa_2_identity`: equation `\eqref{eq:VOA-2}` expressing the shifted
  $\mathbf{G}_4$ sextuple sum as $4 E(q^2)^2 / E(q)^2$.
* `Papers.arxiv_2403_03464.theorem_A2lat_unshifted`,
  `Papers.arxiv_2403_03464.theorem_A2lat_shifted`,
  `Papers.arxiv_2403_03464.theorem_A2lat_orb`:
  Theorem `\ref{th:A2lat}` (`\eqref{eq:A3unshf}`, `\eqref{eq:A3shf}`, `\eqref{eq:A3orb}`).

## Source correspondence

* Section 3.4 / Section 5 (`\eqref{eq:VOA-2}`): `voa_2_identity`.
* Section 4.1 (unnumbered displays for $\chi_\gamma$, $\chi_0$, $\chi_1$): `scaledTypeAChar`,
  `scaledTypeACharDisc`, `scaledTypeACharDisc_one_zero`, `scaledTypeACharDisc_one_one`,
  `chiA1_0_eq_eta`, `chiA1_1_eq_two_mul_eta`, `chiA1_1_ne_printed`.
* Section 4.2 (cosets $\gamma_0, \gamma_1, \gamma_2$ and Theorem `\ref{th:A2lat}`,
  `\eqref{eq:A3unshf}`--`\eqref{eq:A3orb}`): `a2Gamma0`, `a2Gamma1`, `a2Gamma2`,
  `natCard_discriminantGroup_typeA2_eq_three`, `scaledTypeAChar_two_gamma0`,
  `scaledTypeAChar_two_gamma1`, `scaledTypeAChar_two_gamma2`, `theorem_A2lat_unshifted`,
  `theorem_A2lat_shifted`, `theorem_A2lat_orb`.

## Formalization notes

* Section 4.1 (`arXiv:2403.03464v2`, display for $\chi_1$): the printed equality
  $\chi_1 = \eta(\tau)^{-2} \eta(2\tau)^2$ omits a factor of $2$, because the bilateral sum
  $\sum_{n \in \mathbb{Z}} q^{\frac{1}{2}(n + 1/2)^2} = 2 q^{1/8} \psi(q)$ pairs $n \ge 0$ with
  $-1 - n < 0$. The corrected identity is proved in `chiA1_1_eq_two_mul_eta`, and
  `chiA1_1_ne_printed` (`chiA1_1_ne_printed_I` at $\tau = i$) witnesses the printed discrepancy on
  the upper half-plane.
-/

public section

namespace Papers.arxiv_2403_03464

open TauCeti.IntegralLattice

/-! ### Private analytic and lattice helpers -/

section Helpers

private lemma half_mul_eq_div_two (τ : ℂ) : (((1 / 2 : ℚ) : ℂ) * τ) = τ / 2 := by
  push_cast; ring

private lemma two_mul_eq_ratCast (τ : ℂ) : (((2 : ℚ) : ℂ) * τ) = 2 * τ := by
  push_cast; ring

private lemma eta_div_two_eq {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (τ / 2) = qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ) := by
  rw [← half_mul_eq_div_two, eta_mul_eq_qPow_mul_eulerE (c := 1 / 2) (by norm_num) hτ]; norm_num

private lemma eta_two_mul_eq {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (2 * τ) = qPow (1 / 12) τ * eulerE (qPow 2 τ) := by
  rw [← two_mul_eq_ratCast, eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ]; norm_num

private lemma summable_int_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℤ ↦ r ^ n.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1⟩

private lemma two_mul_a2_quad_ge (m n c : ℤ) (hc : c = -1 ∨ c = 1) :
    (m.natAbs : ℤ) + (n.natAbs : ℤ) - 4 ≤ 2 * (m ^ 2 + n ^ 2 - m * n + c * m) := by
  have hsq : 0 ≤ (m - n) ^ 2 := sq_nonneg (m - n)
  have hn : (n.natAbs : ℤ) ≤ n ^ 2 + 1 := by
    rcases le_or_gt 0 n with h | h
    · rw [Int.natAbs_of_nonneg h]; nlinarith [sq_nonneg (2 * n - 1)]
    · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith [sq_nonneg (2 * n + 1)]
  have hm : (m.natAbs : ℤ) ≤ m ^ 2 + 2 * c * m + 3 := by
    rcases hc with rfl | rfl <;> rcases le_or_gt 0 m with h | h
    · rw [Int.natAbs_of_nonneg h]; nlinarith [sq_nonneg (2 * m - 3)]
    · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith [sq_nonneg (2 * m - 1)]
    · rw [Int.natAbs_of_nonneg h]; nlinarith [sq_nonneg (2 * m + 1)]
    · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith [sq_nonneg (2 * m + 3)]
  linarith

private lemma summable_a2_theta_linear {τ : ℂ} (hτ : 0 < τ.im) {c : ℤ} (hc : c = -1 ∨ c = 1) :
    Summable fun p : ℤ × ℤ ↦
      qPow (1 / 2) τ ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 + c * p.1) := by
  let s : ℝ := ‖qPow (1 / 4) τ‖
  have hs0 : 0 < s := norm_pos_iff.mpr (qPow_ne_zero (1 / 4) τ)
  have hs1 : s < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq_eq : qPow (1 / 2) τ = qPow (1 / 4) τ ^ 2 := by rw [qPow_pow]; norm_num
  have h1 : Summable fun m : ℤ ↦ s ^ m.natAbs := summable_int_geom hs0.le hs1
  have h2 : Summable fun p : ℤ × ℤ ↦ s ^ p.1.natAbs * s ^ p.2.natAbs :=
    h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded (h2.mul_left (s ^ (-4 : ℤ))) fun p ↦ ?_
  rw [hq_eq, norm_zpow, norm_pow, ← zpow_natCast s 2, ← zpow_mul]
  refine (zpow_le_zpow_right_of_le_one₀ hs0 hs1.le (two_mul_a2_quad_ge p.1 p.2 c hc)).trans_eq ?_
  rw [sub_eq_add_neg, zpow_add₀ hs0.ne', zpow_add₀ hs0.ne', zpow_natCast, zpow_natCast]; ring

private lemma typeA1_form_self (x : Fin 1 → ℚ) :
    (typeARootLattice 1).form x x = 2 * x 0 ^ 2 := by
  rw [typeARootLattice_form_apply, CartanMatrix.A_one]; simp; ring

private lemma typeA2_form_self (x : Fin 2 → ℚ) :
    (typeARootLattice 2).form x x = 2 * (x 0 ^ 2 + x 1 ^ 2 - x 0 * x 1) := by
  rw [typeARootLattice_form_apply, CartanMatrix.A_two]; simp [Fin.sum_univ_two]; ring

private def typeA1Equiv : ℤ ≃ typeARootLattice 1 where
  toFun n := ⟨fun _ ↦ (n : ℚ), (mem_typeARootLattice_carrier_iff 1 _).mpr fun _ ↦ ⟨n, rfl⟩⟩
  invFun v := (v.1 0).num
  left_inv n := by simp
  right_inv v := by
    ext i; fin_cases i
    obtain ⟨z, hz⟩ := (mem_typeARootLattice_carrier_iff 1 v.1).mp v.2 0
    simp [← hz]

private def typeA2Equiv : ℤ × ℤ ≃ typeARootLattice 2 where
  toFun p := ⟨![(p.1 : ℚ), (p.2 : ℚ)], (mem_typeARootLattice_carrier_iff 2 _).mpr fun i ↦ by
    fin_cases i
    · exact ⟨p.1, rfl⟩
    · exact ⟨p.2, rfl⟩⟩
  invFun v := ((v.1 0).num, (v.1 1).num)
  left_inv p := by ext <;> simp
  right_inv v := by
    ext i; fin_cases i
    · obtain ⟨z, hz⟩ := (mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 0; simp [← hz]
    · obtain ⟨z, hz⟩ := (mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 1; simp [← hz]

private lemma quadFormG4_ge_add_three (N : Fin 6 → ℕ) :
    N 0 + N 1 + N 5 ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
  have h0 : N 0 ≤ N 0 ^ 2 := Nat.le_self_pow two_ne_zero (N 0)
  have h1 : N 1 ≤ N 1 ^ 2 := Nat.le_self_pow two_ne_zero (N 1)
  have h5 : N 5 ≤ N 5 ^ 2 := Nat.le_self_pow two_ne_zero (N 5)
  rw [quadFormG4_def]; omega

end Helpers

/-! ### Canonical $A_n / \sqrt{2}$ Scaled Root Lattice Characters -/

section ScaledTypeA

/-- Scaled root-lattice character
$\chi_\gamma(\tau) = \eta(\tau)^{-n} \sum_{v \in A_n/\sqrt{2} + \gamma} q^{\frac{1}{2}|v|^2}$
defined on the canonical root lattice `TauCeti.IntegralLattice.typeARootLattice n`
(where $|v/\sqrt{2}|^2 / 2 = \mathrm{form}_{A_n}(v, v) / 4$). -/
noncomputable def scaledTypeAChar (n : ℕ) (γ : Fin n → ℚ) (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-(n : ℤ)) *
    ∑' v : TauCeti.IntegralLattice.typeARootLattice n,
      qPow ((TauCeti.IntegralLattice.typeARootLattice n).form
        ((v : Fin n → ℚ) + γ) ((v : Fin n → ℚ) + γ) / 4) τ

/-- Unfolding lemma for `scaledTypeAChar`. -/
lemma scaledTypeAChar_def (n : ℕ) (γ : Fin n → ℚ) (τ : ℂ) :
    scaledTypeAChar n γ τ =
      (ModularForm.eta τ) ^ (-(n : ℤ)) *
        ∑' v : TauCeti.IntegralLattice.typeARootLattice n,
          qPow ((TauCeti.IntegralLattice.typeARootLattice n).form
            ((v : Fin n → ℚ) + γ) ((v : Fin n → ℚ) + γ) / 4) τ := by rfl

/-- Translating the shift vector `γ` by an element of the root lattice `A_n` leaves
`scaledTypeAChar` invariant. -/
theorem scaledTypeAChar_add_mem_lattice (n : ℕ) (γ : Fin n → ℚ) {u : Fin n → ℚ}
    (hu : u ∈ (TauCeti.IntegralLattice.typeARootLattice n).carrier) (τ : ℂ) :
    scaledTypeAChar n (γ + u) τ = scaledTypeAChar n γ τ := by
  rw [scaledTypeAChar_def, scaledTypeAChar_def]
  congr 1
  symm
  rw [← (Equiv.addRight (⟨u, hu⟩ : typeARootLattice n)).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  change qPow (((typeARootLattice n).form ((v : Fin n → ℚ) + u + γ))
    ((v : Fin n → ℚ) + u + γ) / 4) τ = _
  rw [add_right_comm, add_assoc]

/-- Negating the shift vector `γ` leaves `scaledTypeAChar` invariant by symmetry of `A_n`. -/
theorem scaledTypeAChar_neg (n : ℕ) (γ : Fin n → ℚ) (τ : ℂ) :
    scaledTypeAChar n (-γ) τ = scaledTypeAChar n γ τ := by
  rw [scaledTypeAChar_def, scaledTypeAChar_def]
  congr 1
  rw [← (Equiv.neg (typeARootLattice n)).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hv : ((Equiv.neg (typeARootLattice n) v : typeARootLattice n) : Fin n → ℚ) + (-γ) =
      -((v : Fin n → ℚ) + γ) := by
    change -(v : Fin n → ℚ) + (-γ) = -((v : Fin n → ℚ) + γ); abel
  change qPow (((typeARootLattice n).form
    ((Equiv.neg (typeARootLattice n) v : typeARootLattice n) + (-γ)))
    ((Equiv.neg (typeARootLattice n) v : typeARootLattice n) + (-γ)) / 4) τ = _
  rw [hv]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- Scaled root-lattice character descended to the discriminant group
$(A_n^* / \sqrt{2}) / (A_n / \sqrt{2}) \cong A_n^* / A_n$. -/
noncomputable def scaledTypeACharDisc (n : ℕ)
    (c : (TauCeti.IntegralLattice.typeARootLattice n).DiscriminantGroup) (τ : ℂ) : ℂ :=
  Quotient.liftOn c (fun x ↦ scaledTypeAChar n (x : Fin n → ℚ) τ) fun x y hxy ↦ by
    have hdiff : ((x - y : (typeARootLattice n).dualCarrier) : Fin n → ℚ) ∈
        (typeARootLattice n).carrier :=
      (discriminantGroup_mk_eq_iff (typeARootLattice n) x y).mp (Quotient.sound hxy)
    have hx : (x : Fin n → ℚ) =
        (y : Fin n → ℚ) + ((x - y : (typeARootLattice n).dualCarrier) : Fin n → ℚ) := by simp
    rw [hx, scaledTypeAChar_add_mem_lattice n (y : Fin n → ℚ) hdiff τ]

/-- Evaluation of `scaledTypeACharDisc` on a discriminant class represented by a dual vector. -/
@[simp]
lemma scaledTypeACharDisc_mk (n : ℕ)
    (x : (TauCeti.IntegralLattice.typeARootLattice n).dualCarrier) (τ : ℂ) :
    scaledTypeACharDisc n (Submodule.Quotient.mk x) τ =
      scaledTypeAChar n (x : Fin n → ℚ) τ := by rfl

/-- Evaluation of `scaledTypeACharDisc` on the zero discriminant class. -/
lemma scaledTypeACharDisc_zero (n : ℕ) (τ : ℂ) :
    scaledTypeACharDisc n 0 τ = scaledTypeAChar n 0 τ := by rfl

end ScaledTypeA

/-! ### Section 4.1: $A_1 / \sqrt{2}$ Discriminant Cosets and Characters $\chi_0, \chi_1$ -/

section TypeA1

/-- The zero coset of $(A_1^* / \sqrt{2}) / (A_1 / \sqrt{2})$ yields the character $\chi_0$. -/
theorem scaledTypeACharDisc_one_zero (τ : ℂ) :
    scaledTypeACharDisc 1 0 τ = chiA1_0 τ := by
  rw [scaledTypeACharDisc_zero, scaledTypeAChar_def, chiA1_0_def, Nat.cast_one, zpow_neg_one]
  congr 1
  rw [← typeA1Equiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [add_zero, typeA1_form_self]
  change qPow (2 * (n : ℚ) ^ 2 / 4) τ = qPow ((n : ℚ) ^ 2 / 2) τ
  congr 1; ring

/-- The nontrivial coset of $(A_1^* / \sqrt{2}) / (A_1 / \sqrt{2})$, represented by the fundamental
weight $\omega_1 = \frac{1}{2}\alpha_1$, yields the character $\chi_1$. -/
theorem scaledTypeACharDisc_one_one (τ : ℂ) :
    scaledTypeACharDisc 1 (TauCeti.IntegralLattice.typeAFundamentalWeightClass 1) τ =
      chiA1_1 τ := by
  rw [← mk_typeAFundamentalWeightDual 1, scaledTypeACharDisc_mk, scaledTypeAChar_def, chiA1_1_def,
    Nat.cast_one, zpow_neg_one]
  congr 1
  rw [← typeA1Equiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [typeA1_form_self, coe_typeAFundamentalWeightDual]
  have hw : typeAFundamentalWeight 1 0 = 1 / 2 := by rw [typeAFundamentalWeight_apply]; norm_num
  have hval : ((typeA1Equiv n : Fin 1 → ℚ) + typeAFundamentalWeight 1) 0 = (n : ℚ) + 1 / 2 := by
    change (n : ℚ) + typeAFundamentalWeight 1 0 = (n : ℚ) + 1 / 2; rw [hw]
  rw [hval]; congr 1; ring

/-- The discriminant group $(A_1^* / \sqrt{2}) / (A_1 / \sqrt{2})$ has order $2$. -/
theorem natCard_discriminantGroup_typeA1_eq_two :
    Nat.card (TauCeti.IntegralLattice.typeARootLattice 1).DiscriminantGroup = 2 :=
  natCard_discriminantGroup_typeARootLattice 1

/-- Every discriminant-group character of $A_1 / \sqrt{2}$ equals either $\chi_0$ or $\chi_1$. -/
theorem scaledTypeACharDisc_one_eq_or
    (c : (TauCeti.IntegralLattice.typeARootLattice 1).DiscriminantGroup) (τ : ℂ) :
    scaledTypeACharDisc 1 c τ = chiA1_0 τ ∨ scaledTypeACharDisc 1 c τ = chiA1_1 τ := by
  obtain ⟨a, rfl⟩ := (typeADiscriminantGroupEquiv 1).surjective c
  rw [typeADiscriminantGroupEquiv_apply]
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  rcases ha with rfl | rfl
  · left; rw [ZMod.val_zero, zero_smul]; exact scaledTypeACharDisc_one_zero τ
  · right; rw [show (1 : ZMod 2).val = 1 from rfl, one_smul]; exact scaledTypeACharDisc_one_one τ

/-- Dedekind $\eta$-quotient representation of $\chi_0(\tau)$ for $\mathrm{Im}\,\tau > 0$:
$\chi_0(\tau) = \eta(\tau)^4 \eta(\tau/2)^{-2} \eta(2\tau)^{-2}$. -/
theorem chiA1_0_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    chiA1_0 τ =
      (ModularForm.eta τ) ^ 4 * (ModularForm.eta (τ / 2)) ^ (-2 : ℤ) *
        (ModularForm.eta (2 * τ)) ^ (-2 : ℤ) := by
  have hqhalf : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hsum : (∑' n : ℤ, qPow ((n : ℚ) ^ 2 / 2) τ) = ramanujanPhi (qPow (1 / 2) τ) := by
    rw [ramanujanPhi_def]
    refine tsum_congr fun n ↦ ?_
    rw [qPow_pow]; congr 1
    have hsqz : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 := by
      rw [← Int.cast_natCast, hsqz]; push_cast; rfl
    rw [hsq]; ring
  rw [chiA1_0_def, hsum, ramanujanPhi_eq_prod hqhalf,
    show qPow (1 / 2) τ ^ 2 = qPow 1 τ by rw [qPow_pow]; norm_num,
    show qPow (1 / 2) τ ^ 4 = qPow 2 τ by rw [qPow_pow]; norm_num,
    eta_eq_qPow_mul_eulerE hτ, eta_div_two_eq hτ, eta_two_mul_eq hτ]
  have hq24 : qPow (1 / 24) τ = qPow (1 / 48) τ ^ 2 := by rw [qPow_pow]; norm_num
  have hq12 : qPow (1 / 12) τ = qPow (1 / 48) τ ^ 4 := by rw [qPow_pow]; norm_num
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_qPow_ne_zero zero_lt_one hτ
  have hEh : eulerE (qPow (1 / 2) τ) ≠ 0 := eulerE_qPow_ne_zero (by norm_num) hτ
  have hE2 : eulerE (qPow 2 τ) ≠ 0 := eulerE_qPow_ne_zero (by norm_num) hτ
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero (1 / 48) τ
  rw [hq24, hq12, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp [hE1, hEh, hE2, hq48]

/-- Corrected Dedekind $\eta$-quotient representation of $\chi_1(\tau)$ for $\mathrm{Im}\,\tau > 0$:
$\chi_1(\tau) = 2 \eta(\tau)^{-2} \eta(2\tau)^2$. -/
theorem chiA1_1_eq_two_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    chiA1_1 τ = 2 * (ModularForm.eta τ) ^ (-2 : ℤ) * (ModularForm.eta (2 * τ)) ^ 2 := by
  have hq1 : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have hnat : ∀ k : ℕ,
      qPow (((k : ℚ) + 1 / 2) ^ 2 / 2) τ = qPow (1 / 8) τ * qPow 1 τ ^ (k * (k + 1) / 2) :=
    fun k ↦ by
      rw [qPow_pow, ← qPow_add]; congr 1
      have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have hdiv : (2 : ℚ) * ((k * (k + 1) / 2 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) + 1) := by
        exact_mod_cast h2
      linarith [show ((k : ℚ) + 1 / 2) ^ 2 / 2 = 1 / 8 + (k : ℚ) * ((k : ℚ) + 1) / 2 by ring]
  have hneg : ∀ k : ℕ,
      qPow ((((-((k : ℤ) + 1) : ℤ) : ℚ) + 1 / 2) ^ 2 / 2) τ =
        qPow (((k : ℚ) + 1 / 2) ^ 2 / 2) τ := fun k ↦ by congr 1; push_cast; ring
  have hsum_nat : Summable fun k : ℕ ↦ qPow (((k : ℚ) + 1 / 2) ^ 2 / 2) τ :=
    ((summable_ramanujanPsi hq1).mul_left (qPow (1 / 8) τ)).congr fun k ↦ (hnat k).symm
  have hbilat : (∑' n : ℤ, qPow (((n : ℚ) + 1 / 2) ^ 2 / 2) τ) =
      2 * (qPow (1 / 8) τ * ramanujanPsi (qPow 1 τ)) := by
    rw [tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ qPow (((n : ℚ) + 1 / 2) ^ 2 / 2) τ)
      (by simpa only [Int.cast_natCast] using hsum_nat)
      (hsum_nat.congr fun k ↦ (hneg k).symm)]
    have hpos : (∑' k : ℕ, qPow ((((k : ℤ) : ℚ) + 1 / 2) ^ 2 / 2) τ) =
        qPow (1 / 8) τ * ramanujanPsi (qPow 1 τ) := by
      rw [ramanujanPsi_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simpa only [Int.cast_natCast] using hnat k
    rw [hpos, tsum_congr hneg, ramanujanPsi_def, ← tsum_mul_left, tsum_congr hnat]; ring
  rw [chiA1_1_def, hbilat, ramanujanPsi_eq_prod hq1,
    show qPow 1 τ ^ 2 = qPow 2 τ by rw [qPow_pow]; norm_num,
    eta_eq_qPow_mul_eulerE hτ, eta_two_mul_eq hτ]
  have hq12 : qPow (1 / 12) τ = qPow (1 / 24) τ ^ 2 := by rw [qPow_pow]; norm_num
  have hq8 : qPow (1 / 8) τ = qPow (1 / 24) τ ^ 3 := by rw [qPow_pow]; norm_num
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_qPow_ne_zero zero_lt_one hτ
  have hq24 : qPow (1 / 24) τ ≠ 0 := qPow_ne_zero (1 / 24) τ
  rw [hq12, hq8, zpow_neg, zpow_ofNat]
  field_simp [hE1, hq24]

/-- Witness on the upper half-plane that $\chi_1(\tau)$ does not equal the unscaled product
$\eta(\tau)^{-2} \eta(2\tau)^2$ (which misses the factor of $2$). -/
theorem chiA1_1_ne_printed {τ : ℂ} (hτ : 0 < τ.im) :
    chiA1_1 τ ≠ (ModularForm.eta τ) ^ (-2 : ℤ) * (ModularForm.eta (2 * τ)) ^ 2 := by
  rw [chiA1_1_eq_two_mul_eta hτ]
  intro h
  have hη1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have hη2 : ModularForm.eta (2 * τ) ≠ 0 := by
    rw [← two_mul_eq_ratCast]; exact eta_mul_ne_zero_of_im_pos (c := 2) (by norm_num) hτ
  have hx : (ModularForm.eta τ) ^ (-2 : ℤ) * (ModularForm.eta (2 * τ)) ^ 2 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero (-2 : ℤ) hη1) (pow_ne_zero 2 hη2)
  have h21 : (2 : ℂ) = 1 := mul_right_cancel₀ hx (by simpa only [mul_assoc, one_mul] using h)
  norm_num at h21

/-- Explicit witness at $\tau = i$ that $\chi_1(i) \neq \eta(i)^{-2} \eta(2i)^2$. -/
theorem chiA1_1_ne_printed_I :
    chiA1_1 Complex.I ≠
      (ModularForm.eta Complex.I) ^ (-2 : ℤ) * (ModularForm.eta (2 * Complex.I)) ^ 2 :=
  chiA1_1_ne_printed (by simp)

end TypeA1

/-! ### Section 4.2: $A_2 / \sqrt{2}$ Discriminant Cosets and Characters -/

section TypeA2Cosets

/-- Zero coset representative $\gamma_0 = 0$ of $A_2^* / A_2$. -/
def a2Gamma0 : Fin 2 → ℚ := 0

/-- First nontrivial coset representative $\gamma_1 = \frac{1}{3}(\alpha_1 - \alpha_2)$ of
$A_2^* / A_2$ (corresponding to $\frac{1}{3\sqrt{2}}(\alpha_1 - \alpha_2)$ in $A_2^* / \sqrt{2}$).
-/
noncomputable def a2Gamma1 : Fin 2 → ℚ :=
  (1 / 3 : ℚ) • (TauCeti.IntegralLattice.typeASimpleRoot 2 0 -
    TauCeti.IntegralLattice.typeASimpleRoot 2 1)

/-- Second nontrivial coset representative $\gamma_2 = \frac{2}{3}(\alpha_1 - \alpha_2)$ of
$A_2^* / A_2$ (corresponding to $\frac{2}{3\sqrt{2}}(\alpha_1 - \alpha_2)$ in $A_2^* / \sqrt{2}$).
-/
noncomputable def a2Gamma2 : Fin 2 → ℚ :=
  (2 / 3 : ℚ) • (TauCeti.IntegralLattice.typeASimpleRoot 2 0 -
    TauCeti.IntegralLattice.typeASimpleRoot 2 1)

/-- Unfolding lemma for `a2Gamma0`. -/
lemma a2Gamma0_def : a2Gamma0 = 0 := by rfl

/-- Unfolding lemma for `a2Gamma1`. -/
lemma a2Gamma1_def :
    a2Gamma1 = (1 / 3 : ℚ) • (TauCeti.IntegralLattice.typeASimpleRoot 2 0 -
      TauCeti.IntegralLattice.typeASimpleRoot 2 1) := by rfl

/-- Unfolding lemma for `a2Gamma2`. -/
lemma a2Gamma2_def :
    a2Gamma2 = (2 / 3 : ℚ) • (TauCeti.IntegralLattice.typeASimpleRoot 2 0 -
      TauCeti.IntegralLattice.typeASimpleRoot 2 1) := by rfl

/-- Coordinate evaluation of `a2Gamma1`: `a2Gamma1 = ![1 / 3, -1 / 3]`. -/
lemma a2Gamma1_eq_vec : a2Gamma1 = ![(1 / 3 : ℚ), -1 / 3] := by
  ext i; fin_cases i <;> simp [a2Gamma1_def, typeASimpleRoot_apply]; norm_num

/-- Coordinate evaluation of `a2Gamma2`: `a2Gamma2 = ![2 / 3, -2 / 3]`. -/
lemma a2Gamma2_eq_vec : a2Gamma2 = ![(2 / 3 : ℚ), -2 / 3] := by
  ext i; fin_cases i <;> simp [a2Gamma2_def, typeASimpleRoot_apply]; norm_num

/-- `a2Gamma1` belongs to the dual lattice $A_2^*$ since
$\gamma_1 = \alpha_1 - \omega_1 \in A_2^*$. -/
theorem a2Gamma1_mem_dualCarrier :
    a2Gamma1 ∈ (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier := by
  have hrel : a2Gamma1 = typeASimpleRoot 2 0 - typeAFundamentalWeight 2 := by
    ext i; fin_cases i <;>
      simp [a2Gamma1_eq_vec, typeASimpleRoot_apply, typeAFundamentalWeight_apply] <;> norm_num
  rw [hrel]
  refine sub_mem ((typeARootLattice 2).le_dualCarrier ?_) (typeAFundamentalWeight_mem_dualCarrier 2)
  rw [mem_typeARootLattice_carrier_iff]; intro i; fin_cases i
  · exact ⟨1, by simp [typeASimpleRoot_apply]⟩
  · exact ⟨0, by simp [typeASimpleRoot_apply]⟩

/-- `a2Gamma2` belongs to the dual lattice $A_2^*$ since
$\gamma_2 = \omega_1 - \alpha_2 \in A_2^*$. -/
theorem a2Gamma2_mem_dualCarrier :
    a2Gamma2 ∈ (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier := by
  have hrel : a2Gamma2 = typeAFundamentalWeight 2 - typeASimpleRoot 2 1 := by
    ext i; fin_cases i <;>
      simp [a2Gamma2_eq_vec, typeASimpleRoot_apply, typeAFundamentalWeight_apply] <;> norm_num
  rw [hrel]
  refine sub_mem (typeAFundamentalWeight_mem_dualCarrier 2) ((typeARootLattice 2).le_dualCarrier ?_)
  rw [mem_typeARootLattice_carrier_iff]; intro i; fin_cases i
  · exact ⟨0, by simp [typeASimpleRoot_apply]⟩
  · exact ⟨1, by simp [typeASimpleRoot_apply]⟩

/-- In the discriminant group $A_2^* / A_2$, the class of `a2Gamma1` equals
`-(typeAFundamentalWeightClass 2)`. -/
theorem mk_a2Gamma1_eq_neg_fundamentalWeightClass :
    (Submodule.Quotient.mk
        (⟨a2Gamma1, a2Gamma1_mem_dualCarrier⟩ :
          (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier) :
        (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup) =
      -TauCeti.IntegralLattice.typeAFundamentalWeightClass 2 := by
  have h := (mk_eq_zsmul_typeAFundamentalWeightClass_iff
    (⟨a2Gamma1, a2Gamma1_mem_dualCarrier⟩ : (typeARootLattice 2).dualCarrier) (-1 : ℤ)).mpr ?_
  · simpa only [neg_one_zsmul] using h
  · rw [mem_typeARootLattice_carrier_iff]; intro i; fin_cases i
    · exact ⟨1, by simp [a2Gamma1_eq_vec, typeAFundamentalWeight_apply]; norm_num⟩
    · exact ⟨0, by simp [a2Gamma1_eq_vec, typeAFundamentalWeight_apply]; norm_num⟩

/-- In the discriminant group $A_2^* / A_2$, the class of `a2Gamma2` equals
`typeAFundamentalWeightClass 2`. -/
theorem mk_a2Gamma2_eq_fundamentalWeightClass :
    (Submodule.Quotient.mk
        (⟨a2Gamma2, a2Gamma2_mem_dualCarrier⟩ :
          (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier) :
        (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup) =
      TauCeti.IntegralLattice.typeAFundamentalWeightClass 2 := by
  have h := (mk_eq_zsmul_typeAFundamentalWeightClass_iff
    (⟨a2Gamma2, a2Gamma2_mem_dualCarrier⟩ : (typeARootLattice 2).dualCarrier) (1 : ℤ)).mpr ?_
  · simpa only [one_zsmul] using h
  · rw [mem_typeARootLattice_carrier_iff]; intro i; fin_cases i
    · exact ⟨0, by simp [a2Gamma2_eq_vec, typeAFundamentalWeight_apply]; norm_num⟩
    · exact ⟨-1, by simp [a2Gamma2_eq_vec, typeAFundamentalWeight_apply]; norm_num⟩

/-- The discriminant class of `a2Gamma1` generates the cyclic discriminant group $A_2^* / A_2$
of order $3$. -/
theorem zmultiples_mk_a2Gamma1_eq_top :
    AddSubgroup.zmultiples
      (Submodule.Quotient.mk
        (⟨a2Gamma1, a2Gamma1_mem_dualCarrier⟩ :
          (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier) :
        (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup) = ⊤ := by
  rw [mk_a2Gamma1_eq_neg_fundamentalWeightClass, AddSubgroup.zmultiples_neg,
    zmultiples_typeAFundamentalWeightClass]

/-- The discriminant group $(A_2^* / \sqrt{2}) / (A_2 / \sqrt{2})$ has order $3$. -/
theorem natCard_discriminantGroup_typeA2_eq_three :
    Nat.card (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup = 3 :=
  natCard_discriminantGroup_typeARootLattice 2

/-- The vectors $\gamma_1 = \frac{1}{3}(\alpha_1 - \alpha_2)$ and $\alpha_1$ span the dual
lattice $A_2^*$ over $\mathbb{Z}$. -/
theorem span_a2Gamma1_simpleRoot_eq_dualCarrier :
    Submodule.span ℤ ({a2Gamma1, TauCeti.IntegralLattice.typeASimpleRoot 2 0} : Set (Fin 2 → ℚ)) =
      (TauCeti.IntegralLattice.typeARootLattice 2).dualCarrier := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact a2Gamma1_mem_dualCarrier
    · refine (typeARootLattice 2).le_dualCarrier ((mem_typeARootLattice_carrier_iff 2 _).mpr ?_)
      intro i; fin_cases i
      · exact ⟨1, by simp [typeASimpleRoot_apply]⟩
      · exact ⟨0, by simp [typeASimpleRoot_apply]⟩
  · intro x hx
    have hmem : (Submodule.Quotient.mk (⟨x, hx⟩ : (typeARootLattice 2).dualCarrier) :
        (typeARootLattice 2).DiscriminantGroup) ∈
        AddSubgroup.zmultiples (typeAFundamentalWeightClass 2) := by
      rw [zmultiples_typeAFundamentalWeightClass]; trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hdiff := (mk_eq_zsmul_typeAFundamentalWeightClass_iff
      (⟨x, hx⟩ : (typeARootLattice 2).dualCarrier) k).mp hk.symm
    obtain ⟨m, hm⟩ := (mem_typeARootLattice_carrier_iff 2 _).mp hdiff 0
    obtain ⟨n, hn⟩ := (mem_typeARootLattice_carrier_iff 2 _).mp hdiff 1
    have hx_eq : x = (-k - 3 * n) • a2Gamma1 + (k + m + n) • typeASimpleRoot 2 0 := by
      ext i; fin_cases i
      · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul,
          a2Gamma1_eq_vec, typeASimpleRoot_apply]
        rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, typeAFundamentalWeight_apply] at hm
        change (m : ℚ) = x 0 - (k : ℚ) * ((2 - ((0 : Fin 2).val : ℚ)) / (2 + 1)) at hm
        change x 0 = (-k - 3 * n : ℤ) * (1 / 3 : ℚ) +
          (k + m + n : ℤ) * (if (0 : Fin 2) = 0 then 1 else 0)
        simp only [Fin.val_zero, ↓reduceIte] at hm ⊢
        push_cast at hm ⊢; linarith
      · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul,
          a2Gamma1_eq_vec, typeASimpleRoot_apply]
        rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, typeAFundamentalWeight_apply] at hn
        change (n : ℚ) = x 1 - (k : ℚ) * ((2 - ((1 : Fin 2).val : ℚ)) / (2 + 1)) at hn
        change x 1 = (-k - 3 * n : ℤ) * (-1 / 3 : ℚ) +
          (k + m + n : ℤ) * (if (1 : Fin 2) = 0 then 1 else 0)
        simp only [Fin.val_one] at hn
        rw [show (if (1 : Fin 2) = 0 then (1 : ℚ) else 0) = 0 by decide]
        push_cast at hn ⊢; linarith
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The zero coset character of $A_2 / \sqrt{2}$ equals `chiA2_gamma0`. -/
theorem scaledTypeAChar_two_gamma0 (τ : ℂ) :
    scaledTypeAChar 2 a2Gamma0 τ = chiA2_gamma0 τ := by
  rw [scaledTypeAChar_def, chiA2_gamma0_def, a2Gamma0_def]
  congr 1
  rw [← typeA2Equiv.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [add_zero, typeA2_form_self]
  change qPow (2 * ((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 4) τ = _
  congr 1; ring

/-- The shifted coset character of $A_2 / \sqrt{2}$ for $\gamma_1$ equals `chiA2_gamma1`. -/
theorem scaledTypeAChar_two_gamma1 (τ : ℂ) :
    scaledTypeAChar 2 a2Gamma1 τ = chiA2_gamma1 τ := by
  rw [scaledTypeAChar_def, chiA2_gamma1_def, mul_assoc]
  congr 1
  rw [← typeA2Equiv.tsum_eq]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + 1, p.2 + 1)
      invFun := fun p ↦ (p.1 - 1, p.2 - 1)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring }
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [typeA2_form_self, ← qPow_add]
  have h0 : ((typeA2Equiv (e p) : Fin 2 → ℚ) + a2Gamma1) 0 = (p.1 : ℚ) + 4 / 3 := by
    change ((p.1 + 1 : ℤ) : ℚ) + a2Gamma1 0 = (p.1 : ℚ) + 4 / 3
    rw [a2Gamma1_eq_vec]; simp only [Matrix.cons_val_zero, Int.cast_add, Int.cast_one]; ring
  have h1 : ((typeA2Equiv (e p) : Fin 2 → ℚ) + a2Gamma1) 1 = (p.2 : ℚ) + 2 / 3 := by
    change ((p.2 + 1 : ℤ) : ℚ) + a2Gamma1 1 = (p.2 : ℚ) + 2 / 3
    rw [a2Gamma1_eq_vec]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_add, Int.cast_one]; ring
  rw [h0, h1]; congr 1; ring

/-- The shifted coset character of $A_2 / \sqrt{2}$ for $\gamma_2$ equals `chiA2_gamma1`. -/
theorem scaledTypeAChar_two_gamma2 (τ : ℂ) :
    scaledTypeAChar 2 a2Gamma2 τ = chiA2_gamma1 τ := by
  have hu : typeASimpleRoot 2 0 - typeASimpleRoot 2 1 ∈ (typeARootLattice 2).carrier := by
    rw [mem_typeARootLattice_carrier_iff]; intro i; fin_cases i
    · exact ⟨1, by simp [typeASimpleRoot_apply]⟩
    · exact ⟨-1, by simp [typeASimpleRoot_apply]⟩
  have hrel : a2Gamma2 = -a2Gamma1 + (typeASimpleRoot 2 0 - typeASimpleRoot 2 1) := by
    ext i; fin_cases i <;>
      simp [a2Gamma1_eq_vec, a2Gamma2_eq_vec, typeASimpleRoot_apply] <;> norm_num
  rw [hrel, scaledTypeAChar_add_mem_lattice 2 (-a2Gamma1) hu τ, scaledTypeAChar_neg,
    scaledTypeAChar_two_gamma1]

/-- Every discriminant-group character of $A_2 / \sqrt{2}$ equals either `chiA2_gamma0` or
`chiA2_gamma1`. -/
theorem scaledTypeACharDisc_two_eq_or
    (c : (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup) (τ : ℂ) :
    scaledTypeACharDisc 2 c τ = chiA2_gamma0 τ ∨ scaledTypeACharDisc 2 c τ = chiA2_gamma1 τ := by
  obtain ⟨a, rfl⟩ := (typeADiscriminantGroupEquiv 2).surjective c
  rw [typeADiscriminantGroupEquiv_apply]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases ha with rfl | rfl | rfl
  · left
    rw [ZMod.val_zero, zero_smul, scaledTypeACharDisc_zero]
    exact scaledTypeAChar_two_gamma0 τ
  · right
    rw [show (1 : ZMod 3).val = 1 from rfl, one_smul,
      ← mk_a2Gamma2_eq_fundamentalWeightClass, scaledTypeACharDisc_mk]
    exact scaledTypeAChar_two_gamma2 τ
  · right
    have hval2 : (2 : ZMod 3).val = 2 := rfl
    have h2 : (2 : ℕ) • typeAFundamentalWeightClass 2 = -typeAFundamentalWeightClass 2 := by
      have h3 : (3 : ℤ) • typeAFundamentalWeightClass 2 = 0 :=
        (zsmul_typeAFundamentalWeightClass_eq_zero_iff 2 3).mpr dvd_rfl
      have hadd : (2 : ℤ) • typeAFundamentalWeightClass 2 +
          (1 : ℤ) • typeAFundamentalWeightClass 2 = 0 := by
        rw [← add_zsmul]; exact h3
      rw [one_zsmul] at hadd
      change (2 : ℤ) • typeAFundamentalWeightClass 2 + typeAFundamentalWeightClass 2 = 0 at hadd
      have hnat : (2 : ℕ) • typeAFundamentalWeightClass 2 =
          (2 : ℤ) • typeAFundamentalWeightClass 2 := rfl
      rw [hnat]
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hval2, h2, ← mk_a2Gamma1_eq_neg_fundamentalWeightClass, scaledTypeACharDisc_mk]
    exact scaledTypeAChar_two_gamma1 τ

end TypeA2Cosets

/-! ### Untwisted $A_2 / \sqrt{2}$ UCPF Identities and `\eqref{eq:VOA-2}` -/

section TheoremA2Lat

/-- Sextuple $\mathbf{G}_4$ summation with linear shift $-(N_1 + N_2 + N_6)$ equals
$4 E(q^2)^2 / E(q)^2$ for $0 < \lVert q \rVert < 1$. -/
theorem voa_2_identity {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      4 * eulerE (q ^ 2) ^ 2 / eulerE q ^ 2 := by
  have hsp := transform_G4_2_sp1 hq0 hq 1
  simp only [one_pow, one_mul] at hsp
  rw [hsp]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ)
  rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hshift
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have heven := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at heven
  have hE1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hE2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hneg_q : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q :=
    eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact hsq.symm)
  have hodd_q : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    eq_div_of_mul_eq hE2 heven.symm
  rw [hshift, hneg_q, hodd_q, eulerE_def, eulerE_def]
  field_simp [hE1, hE2]
  ring

/-- Unshifted $A_2 / \sqrt{2}$ character equals the unshifted $\mathbf{G}_4$ UCPF for
$\mathrm{Im}\,\tau > 0$: $\chi_{\gamma_0}(\tau) = \mathrm{UCPF}(\mathbf{G}_4; \mathbf{0})$. -/
theorem theorem_A2lat_unshifted {τ : ℂ} (hτ : 0 < τ.im) :
    chiA2_gamma0 τ = ucpf matrixG4 0 (-1 / 12) τ := by
  let q : ℂ := qPow (1 / 2) τ
  have hq0 : q ≠ 0 := qPow_ne_zero (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by dsimp only [q]; rw [qPow_pow]; norm_num
  have htr := transform_VOA_z hq0 hq one_ne_zero one_ne_zero (Or.inl rfl) (Or.inl rfl)
  simp only [one_zpow, one_mul, Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero,
    mul_one] at htr
  rw [ucpf_def]
  have hlhs :
      (∑' N : Fin 6 → ℕ,
        qPow (ucpfExponent matrixG4 0 N) τ /
          ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
      (∑' N : Fin 6 → ℕ,
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) /
          ∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    congr 1; dsimp only [q]; rw [qPow_zpow]; congr 1; push_cast; ring
  rw [hlhs, htr, hq2, chiA2_gamma0_def, ← mul_assoc]
  have hpref : qPow (-1 / 12) τ * (TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2)⁻¹ =
      (ModularForm.eta τ) ^ (-2 : ℤ) := by
    rw [eta_eq_qPow_mul_eulerE hτ, eulerE_def, zpow_neg, zpow_ofNat, mul_pow, mul_inv,
      show (qPow (1 / 24) τ ^ 2)⁻¹ = qPow (-1 / 12) τ by rw [qPow_pow, ← qPow_neg]; norm_num]
  rw [hpref]
  congr 1
  refine tsum_congr fun p ↦ ?_
  dsimp only [q]; rw [qPow_zpow]; congr 1; push_cast; ring

/-- Shifted $A_2 / \sqrt{2}$ character identity for $\mathrm{Im}\,\tau > 0$:
$2 \chi_{\gamma_1}(\tau) = \mathrm{UCPF}(\mathbf{G}_4; \frac{1}{2}(1, 0, 1, 1, 0, 1))$. -/
theorem theorem_A2lat_shifted {τ : ℂ} (hτ : 0 < τ.im) :
    2 * chiA2_gamma1 τ =
      ucpf matrixG4 ![(1 / 2 : ℚ), 0, 1 / 2, 1 / 2, 0, 1 / 2] (1 / 6 - 1 / 12) τ := by
  let q : ℂ := qPow (1 / 2) τ
  have hq0 : q ≠ 0 := qPow_ne_zero (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by dsimp only [q]; rw [qPow_pow]; norm_num
  have htr := transform_VOA_z hq0 hq (inv_ne_zero hq0) one_ne_zero (Or.inr rfl) (Or.inl rfl)
  simp only [one_zpow, mul_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
    add_zero, one_mul] at htr
  rw [ucpf_def]
  have hlhs :
      (∑' N : Fin 6 → ℕ,
        qPow (ucpfExponent matrixG4 ![(1 / 2 : ℚ), 0, 1 / 2, 1 / 2, 0, 1 / 2] N) τ /
          ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
      (∑' N : Fin 6 → ℕ,
        (q⁻¹) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
          q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
            2 * ((N 3 : ℤ) + N 5)) /
          ∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    congr 1; rw [inv_zpow', ← zpow_add₀ hq0]; dsimp only [q]; rw [qPow_zpow]
    congr 1; push_cast; ring
  rw [hlhs, htr, hq2]
  have hsplit :
      (∑' p : ℤ × ℤ,
        (q⁻¹) ^ p.1 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) * (1 + q ^ (2 * p.1))) =
      2 * ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1) := by
    have hterm : ∀ p : ℤ × ℤ,
        (q⁻¹) ^ p.1 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) * (1 + q ^ (2 * p.1)) =
          q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1) +
            q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 + p.1) := fun p ↦ by
      rw [mul_add, mul_one, inv_zpow', ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1 <;> congr 1 <;> ring
    have hsum_m : Summable fun p : ℤ × ℤ ↦ q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1) := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using
        summable_a2_theta_linear hτ (c := -1) (Or.inl rfl)
    have hsum_p : Summable fun p : ℤ × ℤ ↦ q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 + p.1) := by
      simpa only [one_mul] using summable_a2_theta_linear hτ (c := 1) (Or.inr rfl)
    rw [tsum_congr hterm, hsum_m.tsum_add hsum_p]
    have hneg_eq :
        (∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 + p.1)) =
          ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1) := by
      rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      exact tsum_congr fun p ↦ by
        change q ^ ((-p.1) ^ 2 + (-p.2) ^ 2 - (-p.1) * (-p.2) + (-p.1)) = _; congr 1; ring
    rw [hneg_eq]; ring
  rw [hsplit]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2 - p.1, -p.1 - 1)
      invFun := fun p ↦ (-p.2 - 1, p.1 - p.2 - 1)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> ring }
  have hchg :
      (∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1)) =
        qPow (1 / 2) τ *
          ∑' p : ℤ × ℤ,
            qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2)
              τ := by
    rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    change qPow (1 / 2) τ ^ ((p.2 - p.1) ^ 2 + (-p.1 - 1) ^ 2 - (p.2 - p.1) * (-p.1 - 1) -
      (p.2 - p.1)) = _
    rw [qPow_zpow, ← qPow_add]; congr 1; push_cast; ring
  rw [hchg, chiA2_gamma1_def]
  have hpref :
      qPow (1 / 6 - 1 / 12) τ * ((TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2)⁻¹ *
          (2 * qPow (1 / 2) τ)) =
        2 * ((ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ) := by
    rw [eta_eq_qPow_mul_eulerE hτ, eulerE_def, zpow_neg, zpow_ofNat, mul_pow, mul_inv]
    have hqeq : qPow (1 / 6 - 1 / 12) τ * qPow (1 / 2) τ =
        (qPow (1 / 24) τ ^ 2)⁻¹ * qPow (2 / 3) τ := by
      rw [qPow_pow, ← qPow_neg, ← qPow_add, ← qPow_add]; congr 1; norm_num
    linear_combination (2 * (TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2)⁻¹) * hqeq
  set S : ℂ := ∑' p : ℤ × ℤ,
    qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ
  rw [show 2 * ((ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ * S) =
      (2 * ((ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ)) * S by ring, ← hpref]
  ring

/-- Twisted-sector orbifold character identity for $A_2 / \sqrt{2}$ and $\mathrm{Im}\,\tau > 0$:
$4 \chi_{\mathrm{orb}}(\tau) = \mathrm{UCPF}(\mathbf{G}_4; \frac{1}{2}(1, 1, 0, 0, 0, 1))$. -/
theorem theorem_A2lat_orb {τ : ℂ} (hτ : 0 < τ.im) :
    4 * chiA2_orb τ = ucpf matrixG4 ![(1 / 2 : ℚ), 1 / 2, 0, 0, 0, 1 / 2] (1 / 8 - 1 / 12) τ := by
  let q : ℂ := qPow (1 / 2) τ
  have hq0 : q ≠ 0 := qPow_ne_zero (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by dsimp only [q]; rw [qPow_pow]; norm_num
  rw [ucpf_def]
  have hlhs :
      (∑' N : Fin 6 → ℕ,
        qPow (ucpfExponent matrixG4 ![(1 / 2 : ℚ), 1 / 2, 0, 0, 0, 1 / 2] N) τ /
          ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
      (∑' N : Fin 6 → ℕ,
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          ∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    congr 1; dsimp only [q]; rw [qPow_pow]; congr 1
    rw [Nat.cast_sub (quadFormG4_ge_add_three N)]; push_cast; ring
  rw [hlhs, voa_2_identity hq0 hq, hq2, chiA2_orb_def, eta_eq_qPow_mul_eulerE hτ, eta_div_two_eq hτ]
  dsimp only [q]
  have hq24 : qPow (1 / 24) τ = qPow (1 / 48) τ ^ 2 := by rw [qPow_pow]; norm_num
  have hqdiff : qPow (1 / 8 - 1 / 12) τ = qPow (1 / 48) τ ^ 2 := by rw [qPow_pow]; norm_num
  have hEh : eulerE (qPow (1 / 2) τ) ≠ 0 := eulerE_qPow_ne_zero (by norm_num) hτ
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero (1 / 48) τ
  rw [hq24, hqdiff, zpow_neg, zpow_ofNat]
  field_simp [hEh, hq48]

end TheoremA2Lat

end Papers.arxiv_2403_03464
