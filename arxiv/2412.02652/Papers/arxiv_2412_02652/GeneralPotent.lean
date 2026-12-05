module

/- Source paper attribution (adapted work):
   Adapted from: Cristina Flaut and Andreea Baias, "The number of k-potent elements in the
   quaternion algebra HZp", arXiv:2412.02652 (v1), https://arxiv.org/abs/2412.02652.
   Copyright (c) 2024 Cristina Flaut and Andreea Baias. Licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0: https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode); provided without
   warranties (CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated
   Lean 4 formalization adapted from the arXiv preprint; no endorsement by the original
   authors or licensors is implied.
-/

public import Papers.arxiv_2412_02652.Preliminaries
public import Papers.arxiv_2412_02652.SumSquares

import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# General `k`-potent quaternion counts in `ℍ[ZMod p]`

This module formalizes Section 5 (*The number of $k$-potent elements in quaternion algebra
$\mathbb{H}_{\mathbb{Z}_p}$*, `main.tex` lines 785–909) of Cristina Flaut and Andreea Baias,
*"The number of $k$-potent elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$"*
(`arXiv:2412.02652v1`), proved under standard Lean axioms.

For an odd prime $p$ and integer $k$, Section 5 decomposes the $k$-potent elements of
$\mathbb{H}_{\mathbb{Z}_p} = \mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$ into Case 1 ($\mathbf{n}_x = 0$,
already counted as $\Theta_p(k)\,p(p + 1)$ in `Preliminaries.lean`) and Case 2 ($\mathbf{n}_x \neq
0$):
* **Case 2(i)** ($\mathbf{t}_x = 0$): pure $k$-potent quaternions of nonzero norm exist only when
  $k$ is odd and $k \ge 3$. Their norm set $S_{k-1}$ (`ZMod.pureKPotentNormSet`) consists of all
  $\alpha \in \mathbb{Z}_p^\times$ such that $-\alpha$ has multiplicative order $(k - 1) / 2$ in
  $(\mathbb{Z}/p\mathbb{Z})^\times$, has uniform quadratic character across $S_{k-1}$
  (`ZMod.gammaCount_eq_zero_or_deltaCount_eq_zero`), and contributes $\Psi_{k-1}$
  (`ZMod.psiCount`) $k$-potent quaternions.
* **Case 2(ii)** ($\mathbf{t}_x \neq 0$): repeated application of the quadratic Cayley–Hamilton
  identity $x^2 = \mathbf{t}_x x - \mathbf{n}_x$ reduces $x^{k-1}$ for $k \ge 4$ via the recursive
  polynomial pair $(A_j, B_{j-1})$ (`Quaternion.powRedPair`, `Quaternion.redCoeffA`,
  `Quaternion.redCoeffB`), yielding the ternary sum-of-squares fiber equation (9) alongside the
  $\Theta_p(k)$ scalar $k$-potent elements.

## Main declarations

* `Quaternion.odd_of_isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero`: pure $k$-potent
  quaternions of nonzero norm over `ZMod p` ($p$ an odd prime) exist only for odd $k$.
* `ZMod.pureKPotentNormSet`, `ZMod.gammaCount`, `ZMod.deltaCount`, `ZMod.psiCount`: the pure
  $k$-potent norm set $S_{k-1}$ and associated square/nonsquare/quaternion counts $\gamma_{k-1}$,
  $\delta_{k-1}$, and $\Psi_{k-1}$, together with `ZMod.mem_pureKPotentNormSet_iff_orderOf`,
  `ZMod.gammaCount_eq_zero_or_deltaCount_eq_zero`, two-branch trigonometric evaluations, and
  `Quaternion.card_isKPotent_and_normSq_ne_zero_and_reducedTrace_eq_zero`.
* `Quaternion.powRedPair`, `Quaternion.redCoeffA`, `Quaternion.redCoeffB`,
  `Quaternion.pow_sub_one_eq_redCoeff`, `Quaternion.pow_sub_one_eq_one_iff_redCoeff`,
  `Quaternion.normSq_eq_iff_im_sq_sum_eq`: recursive Cayley–Hamilton power reduction on `ℍ[R]`,
  non-scalar $x^{k-1} = 1$ polynomial system over a field, and equation (9) over `ZMod p`.
* `Quaternion.eqNineRawSet`, `Quaternion.eqNineRawCount`, `Quaternion.eqNineMinSet`,
  `Quaternion.eqNineMinCount`: raw solution set/count of the Case 2(ii) polynomial system and
  minimal non-scalar $k$-potent subset/count.
* `Quaternion.kPotentCount_eq_general`, `Quaternion.eqNineMinCount_eq_eqNineRawCount_of_prime`:
  repaired general counting formula
  $\mathcal{I}_p(k) = \Theta_p(k)(p^2 + p + 1) + \Psi_{k-1} + \mathcal{N}_{k-1}^{\mathrm{min}}$
  for all odd primes $p$ and $k \ge 4$, and coincidence
  $\mathcal{N}_{k-1}^{\mathrm{min}} = \mathcal{N}_{k-1}^{\mathrm{raw}}$ whenever $k - 1$ is prime
  and $k - 1 \neq p$.
* `Quaternion.thm21_missing_scalar_counterexample`,
  `Quaternion.thm21_raw_eqNine_three_four_counterexample`,
  `Quaternion.thm21_raw_eqNine_seven_seven_counterexample`,
  `Quaternion.kPotentCount_three_seven_eq_eight`: concrete separation benchmarks for equation (10)
  at $(p, k) \in \{(7, 4), (3, 4), (7, 7)\}$ and the $(p, k) = (3, 7)$ evaluation used in Section 6.

## Source correspondence

* Section 5, Case 1 summary (`main.tex` lines 795–810):
  `Quaternion.card_isKPotent_and_normSq_eq_zero` (in `Preliminaries.lean`).
* Section 5, Case 2(i), pure $k$-potent parity and norm set $S_{k-1}$, $\gamma_{k-1}$,
  $\delta_{k-1}$, $\Psi_{k-1}$ (`main.tex` lines 815–847):
  `Quaternion.odd_of_isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero`,
  `ZMod.pureKPotentNormSet`, `ZMod.mem_pureKPotentNormSet_iff_orderOf`, `ZMod.gammaCount`,
  `ZMod.deltaCount`, `ZMod.gammaCount_eq_zero_or_deltaCount_eq_zero`, `ZMod.psiCount`,
  `ZMod.psiCount_eq_of_deltaCount_eq_zero`, `ZMod.psiCount_eq_of_gammaCount_eq_zero`,
  `ZMod.coe_psiCount_eq_of_deltaCount_eq_zero`, `ZMod.coe_psiCount_eq_of_gammaCount_eq_zero`,
  `Quaternion.card_isKPotent_and_normSq_ne_zero_and_reducedTrace_eq_zero`.
* Section 5, Case 2(ii), polynomial reduction $(A_j, B_{j-1})$, equation (8), and equation (9)
  (`main.tex` lines 849–896): `Quaternion.powRedPair`, `Quaternion.redCoeffA`,
  `Quaternion.redCoeffB`, `Quaternion.pow_sub_one_eq_redCoeff`,
  `Quaternion.pow_sub_one_eq_one_iff_redCoeff`,
  `Quaternion.redCoeffA_ne_zero_of_mul_add_one_eq_zero`,
  `Quaternion.redCoeffB_ne_zero_of_system`, `Quaternion.eq_neg_inv_redCoeffA`,
  `Quaternion.eq_inv_redCoeffB_mul_of_system`, `Quaternion.normSq_eq_iff_im_sq_sum_eq`.
* Section 5, equation (10) (`main.tex` lines 897–909) and Section 6 Example 23(ii) (`main.tex`
  line 987): `Quaternion.eqNineRawSet`, `Quaternion.eqNineRawCount`, `Quaternion.eqNineMinSet`,
  `Quaternion.eqNineMinCount`, `Quaternion.kPotentCount_eq_general`,
  `Quaternion.eqNineMinCount_eq_eqNineRawCount_of_prime`,
  `Quaternion.thm21_missing_scalar_counterexample`,
  `Quaternion.thm21_raw_eqNine_three_four_counterexample`,
  `Quaternion.thm21_raw_eqNine_seven_seven_counterexample`,
  `Quaternion.kPotentCount_three_seven_eq_eight`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped _root_.Quaternion Papers.arxiv_2412_02652 Papers.arxiv_2412_02652.QuaternionAlgebra
open _root_.Quaternion _root_.QuaternionAlgebra

/-! ### 1. Pure `k`-potent quaternions and parity of `k` -/

namespace Quaternion

private lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one
  exact Nat.not_odd_iff_even.mpr (hp2 ▸ even_two) hp

section PurePowersCommRing

variable {R : Type*} [CommRing R]

private lemma sq_of_reducedTrace_eq_zero {x : ℍ[R]}
    (ht : QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x = 0) :
    x ^ 2 = algebraMap R ℍ[R] (-Quaternion.normSq x) := by
  rw [sq_eq_reducedTrace_mul_sub_normSq, ht, Quaternion.coe_zero, zero_mul, zero_sub,
    Quaternion.algebraMap_def, Quaternion.coe_neg]

private lemma pow_two_mul_of_reducedTrace_eq_zero {x : ℍ[R]}
    (ht : QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x = 0) (m : ℕ) :
    x ^ (2 * m) = algebraMap R ℍ[R] ((-Quaternion.normSq x) ^ m) := by
  rw [pow_mul, sq_of_reducedTrace_eq_zero ht, ← map_pow]

private lemma pow_two_mul_add_one_of_reducedTrace_eq_zero {x : ℍ[R]}
    (ht : QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x = 0) (m : ℕ) :
    x ^ (2 * m + 1) = ((-Quaternion.normSq x) ^ m) • x := by
  rw [pow_succ, pow_two_mul_of_reducedTrace_eq_zero ht, Algebra.smul_def]

end PurePowersCommRing

section PureKPotentZMod

private lemma not_mem_range_of_normSq_ne_zero_of_reducedTrace_eq_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {x : ℍ[ZMod p]} (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) :
    x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
  intro hx
  obtain ⟨hi, hj, hk⟩ := (mem_range_algebraMap_iff_im_eq_zero x).mp hx
  have hre : x.re = 0 := (reducedTrace_eq_zero_iff_re_eq_zero hp x).mp ht
  have hx0 : x = 0 := by ext <;> simp [hre, hi, hj, hk]
  exact hn (by simp [hx0])

private lemma pow_eq_one_iff_of_normSq_ne_zero_of_reducedTrace_eq_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {x : ℍ[ZMod p]} (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) (r : ℕ) :
    x ^ r = 1 ↔ Even r ∧ (-Quaternion.normSq x) ^ (r / 2) = 1 := by
  have hx_range : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) :=
    not_mem_range_of_normSq_ne_zero_of_reducedTrace_eq_zero hp hn ht
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) / 2 = m := by omega
    rw [show m + m = 2 * m by ring, pow_two_mul_of_reducedTrace_eq_zero ht,
      show (1 : ℍ[ZMod p]) = algebraMap (ZMod p) ℍ[ZMod p] 1 from (map_one _).symm,
      Quaternion.algebraMap_injective.eq_iff, show (2 * m) / 2 = m by omega]
    exact ⟨fun h ↦ ⟨even_two_mul m, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · refine ⟨fun hpow ↦ ?_, fun ⟨heven, _⟩ ↦ (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ heven).elim⟩
    rw [pow_two_mul_add_one_of_reducedTrace_eq_zero ht] at hpow
    have hlin : ((-Quaternion.normSq x) ^ m) • x + algebraMap (ZMod p) ℍ[ZMod p] (-1) = 0 := by
      rw [hpow, map_neg, map_one, add_neg_cancel]
    have h1 := ((smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx_range).mp hlin).2
    exact (neg_ne_zero.mpr (one_ne_zero (α := ZMod p)) h1).elim

/-- Over `ZMod p` for an odd prime `p`, a pure quaternion (`reducedTrace = 0`) of nonzero norm is
`k`-potent if and only if `k` is odd, `3 ≤ k`, and `-Quaternion.normSq x` has multiplicative order
`(k - 1) / 2` in `(ZMod p)ˣ`. -/
theorem isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero_iff {p k : ℕ} [Fact p.Prime]
    (hp : Odd p) {x : ℍ[ZMod p]} (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) :
    IsKPotent k x ↔
      Odd k ∧ 3 ≤ k ∧
        ∃ u : (ZMod p)ˣ, (u : ZMod p) = -Quaternion.normSq x ∧ orderOf u = (k - 1) / 2 := by
  let u₀ : (ZMod p)ˣ := Units.mk0 (-Quaternion.normSq x) (neg_ne_zero.mpr hn)
  have hx_unit : IsUnit x := by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm]
    exact hn.isUnit
  obtain ⟨w, hw⟩ := hx_unit
  have hw_pow : ∀ r : ℕ, w ^ r = 1 ↔ Even r ∧ u₀ ^ (r / 2) = 1 := by
    intro r
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hw, Units.val_one,
      pow_eq_one_iff_of_normSq_ne_zero_of_reducedTrace_eq_zero hp hn ht r,
      Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    rfl
  have hord_pos : 0 < orderOf u₀ := orderOf_pos u₀
  have hord_w : orderOf w = 2 * orderOf u₀ := by
    rw [orderOf_eq_iff (by omega : 0 < 2 * orderOf u₀)]
    refine ⟨(hw_pow (2 * orderOf u₀)).mpr ⟨even_two_mul _, ?_⟩, fun r hr_lt hr_pos hr1 ↦ ?_⟩
    · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_orderOf_eq_one]
    · obtain ⟨⟨m, rfl⟩, hum⟩ := (hw_pow r).mp hr1
      have hm_pos : 0 < m := by omega
      have hm_lt : m < orderOf u₀ := by omega
      rw [show (m + m) / 2 = m by omega] at hum
      exact not_le_of_gt hm_lt (orderOf_le_of_pow_eq_one hm_pos hum)
  refine ⟨fun hkp ↦ ?_, fun ⟨hk_odd, hk3, u, hu, hord_u⟩ ↦ ?_⟩
  · obtain ⟨w', hw', hord_w'⟩ := (isKPotent_of_normSq_ne_zero_iff hkp.one_lt hn).mp hkp
    have hww' : w' = w := Units.ext (hw'.trans hw.symm)
    rw [hww', hord_w] at hord_w'
    have hk_odd : Odd k := ⟨orderOf u₀, by omega⟩
    have hk3 : 3 ≤ k := by omega
    exact ⟨hk_odd, hk3, u₀, rfl, by omega⟩
  · have hu_eq : u = u₀ := Units.ext hu
    rw [hu_eq] at hord_u
    obtain ⟨m, rfl⟩ := hk_odd
    have hkm : 2 * orderOf u₀ = 2 * m + 1 - 1 := by omega
    exact (isKPotent_of_normSq_ne_zero_iff (by omega : 1 < 2 * m + 1) hn).mpr
      ⟨w, hw, hord_w.trans hkm⟩

/-- Over `ZMod p` for an odd prime `p`, every pure (`reducedTrace = 0`) `k`-potent quaternion of
nonzero norm has odd exponent `k`. -/
theorem odd_of_isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero {p k : ℕ} [Fact p.Prime]
    (hp : Odd p) {x : ℍ[ZMod p]} (hk : IsKPotent k x) (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) : Odd k :=
  ((isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero_iff hp hn ht).mp hk).1

end PureKPotentZMod

end Quaternion

/-! ### 2. Pure `k`-potent norm set $S_{k-1}$ and counts $\gamma_{k-1}, \delta_{k-1}, \Psi_{k-1}$ -/

namespace ZMod

/-- The finite set $S_{k-1}$ of nonzero norms `α : ZMod p` attained by pure (`reducedTrace = 0`)
`k`-potent quaternions in `ℍ[ZMod p]`. -/
noncomputable def pureKPotentNormSet (p k : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun α : ZMod p ↦
    α ≠ 0 ∧ ∃ x : ℍ[ZMod p],
      IsKPotent k x ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
        Quaternion.normSq x = α

/-- Definitional filter formula for `ZMod.pureKPotentNormSet`. -/
theorem pureKPotentNormSet_def (p k : ℕ) [NeZero p]
    [DecidablePred fun α : ZMod p ↦
      α ≠ 0 ∧ ∃ x : ℍ[ZMod p],
        IsKPotent k x ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
          Quaternion.normSq x = α] :
    pureKPotentNormSet p k =
      Finset.univ.filter fun α : ZMod p ↦
        α ≠ 0 ∧ ∃ x : ℍ[ZMod p],
          IsKPotent k x ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
            Quaternion.normSq x = α := by
  rw [pureKPotentNormSet]
  convert rfl

@[simp, grind =]
theorem mem_pureKPotentNormSet_iff {p k : ℕ} [NeZero p] {α : ZMod p} :
    α ∈ pureKPotentNormSet p k ↔
      α ≠ 0 ∧ ∃ x : ℍ[ZMod p],
        IsKPotent k x ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
          Quaternion.normSq x = α := by
  classical
  simp [pureKPotentNormSet_def]

private lemma exists_pure_quaternion_of_ne_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) {α : ZMod p}
    (hα : α ≠ 0) :
    ∃ x : ℍ[ZMod p],
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧ Quaternion.normSq x = α := by
  have hp_ge3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  have hcard_pos :
      0 < (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
          Quaternion.normSq x = α).card := by
    rw [Quaternion.card_reducedTrace_eq_zero_and_normSq_eq hp α]
    by_cases hsq : IsSquare α
    · rw [card_three_sq_eq_of_isSquare hp hα hsq,
        two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount hp]
      split_ifs <;> exact Nat.mul_pos (by omega) (by omega)
    · rw [card_three_sq_eq_of_not_isSquare hp hsq]
      rcases odd_prime_mod_four hp with h4 | h4
      · rw [twoSqNonzeroCount_of_mod_four_eq_one h4]
        exact Nat.mul_pos (by omega) (by omega)
      · rw [twoSqNonzeroCount_of_mod_four_eq_three h4]
        exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- For an odd prime `p` and any even `k`, `ZMod.pureKPotentNormSet p k` is empty. -/
theorem pureKPotentNormSet_eq_empty_of_even {p k : ℕ} [Fact p.Prime] (hp : Odd p) (hk : Even k) :
    pureKPotentNormSet p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨_, x, hkp, ht, hn⟩ := mem_pureKPotentNormSet_iff.mp hα
  have hn0 : Quaternion.normSq x ≠ 0 := by
    rw [hn]
    exact (mem_pureKPotentNormSet_iff.mp hα).1
  exact Nat.not_odd_iff_even.mpr hk
    (Quaternion.odd_of_isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero hp hkp hn0 ht)

/-- For an odd prime `p` and `k < 3`, `ZMod.pureKPotentNormSet p k` is empty. -/
theorem pureKPotentNormSet_eq_empty_of_lt_three {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    (hk : k < 3) : pureKPotentNormSet p k = ∅ := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact pureKPotentNormSet_eq_empty_of_even hp Even.zero
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    obtain ⟨_, _, hkp, _, _⟩ := mem_pureKPotentNormSet_iff.mp hα
    exact lt_irrefl 1 hkp.one_lt
  · exact pureKPotentNormSet_eq_empty_of_even hp even_two

/-- For an odd prime `p` and odd `k ≥ 3`, `α ∈ ZMod.pureKPotentNormSet p k` holds if and only if
`-α` is a unit in `(ZMod p)ˣ` of multiplicative order `(k - 1) / 2`. -/
theorem mem_pureKPotentNormSet_iff_orderOf {p k : ℕ} [Fact p.Prime] (hp : Odd p) (hk_odd : Odd k)
    (hk : 3 ≤ k) {α : ZMod p} :
    α ∈ pureKPotentNormSet p k ↔
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = -α ∧ orderOf u = (k - 1) / 2 := by
  rw [mem_pureKPotentNormSet_iff]
  refine ⟨fun ⟨hα0, x, hkp, ht, hnx⟩ ↦ ?_, fun ⟨u, hu, hord⟩ ↦ ?_⟩
  · have hn0 : Quaternion.normSq x ≠ 0 := hnx ▸ hα0
    obtain ⟨_, _, u, hu, hord⟩ :=
      (Quaternion.isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero_iff hp hn0 ht).mp hkp
    exact ⟨u, hnx ▸ hu, hord⟩
  · have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, neg_zero] at hu
      exact u.ne_zero hu
    obtain ⟨x, ht, hnx⟩ := exists_pure_quaternion_of_ne_zero hp hα0
    have hn0 : Quaternion.normSq x ≠ 0 := hnx ▸ hα0
    have hkp : IsKPotent k x :=
      (Quaternion.isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero_iff hp hn0 ht).mpr
        ⟨hk_odd, hk, u, hnx.symm ▸ hu, hord⟩
    exact ⟨hα0, x, hkp, ht, hnx⟩

/-- Number $\gamma_{k-1}$ of elements in `ZMod.pureKPotentNormSet p k` that are squares in
`ZMod p`. -/
noncomputable def gammaCount (p k : ℕ) [NeZero p] : ℕ := by
  classical
  exact ((pureKPotentNormSet p k).filter IsSquare).card

/-- Definitional formula for `ZMod.gammaCount`. -/
theorem gammaCount_def (p k : ℕ) [NeZero p] [DecidablePred (IsSquare : ZMod p → Prop)] :
    gammaCount p k = ((pureKPotentNormSet p k).filter IsSquare).card := by
  rw [gammaCount]
  congr 1
  convert rfl

/-- Number $\delta_{k-1}$ of elements in `ZMod.pureKPotentNormSet p k` that are not squares in
`ZMod p`. -/
noncomputable def deltaCount (p k : ℕ) [NeZero p] : ℕ := by
  classical
  exact ((pureKPotentNormSet p k).filter fun α ↦ ¬ IsSquare α).card

/-- Definitional formula for `ZMod.deltaCount`. -/
theorem deltaCount_def (p k : ℕ) [NeZero p]
    [DecidablePred fun α : ZMod p ↦ ¬ IsSquare α] :
    deltaCount p k = ((pureKPotentNormSet p k).filter fun α ↦ ¬ IsSquare α).card := by
  rw [deltaCount]
  congr 1
  convert rfl

/-- The square and nonsquare pure `k`-potent norm counts partition `pureKPotentNormSet p k`. -/
theorem gammaCount_add_deltaCount (p k : ℕ) [NeZero p] :
    gammaCount p k + deltaCount p k = (pureKPotentNormSet p k).card := by
  classical
  rw [gammaCount_def, deltaCount_def]
  exact Finset.card_filter_add_card_filter_not IsSquare

private lemma isSquare_iff_of_mem_pureKPotentNormSet {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    {α β : ZMod p} (hα : α ∈ pureKPotentNormSet p k) (hβ : β ∈ pureKPotentNormSet p k) :
    IsSquare α ↔ IsSquare β := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    rw [pureKPotentNormSet_eq_empty_of_lt_three hp (not_le.mp hlt)] at hα
    exact Finset.notMem_empty α hα
  have hk_odd : Odd k := by
    by_contra hnot
    rw [pureKPotentNormSet_eq_empty_of_even hp (Nat.not_odd_iff_even.mp hnot)] at hα
    exact Finset.notMem_empty α hα
  have hα0 : α ≠ 0 := (mem_pureKPotentNormSet_iff.mp hα).1
  have hβ0 : β ≠ 0 := (mem_pureKPotentNormSet_iff.mp hβ).1
  set m := (k - 1) / 2
  obtain ⟨u, hu, hord_u⟩ := (mem_pureKPotentNormSet_iff_orderOf hp hk_odd hk3).mp hα
  obtain ⟨v, hv, hord_v⟩ := (mem_pureKPotentNormSet_iff_orderOf hp hk_odd hk3).mp hβ
  have hm_u : orderOf u = m := hord_u
  have hm_v : orderOf v = m := hord_v
  have hdvd : m ∣ p - 1 := by
    rw [← ZMod.card_units p, ← hm_u]
    exact orderOf_dvd_card
  set q := (p - 1) / m
  have hp_sub : p - 1 = m * q := (Nat.mul_div_cancel' hdvd).symm
  have hp_even : p - 1 = 2 * (p / 2) := by
    obtain ⟨t, rfl⟩ := hp
    omega
  have huv_pow : u ^ (p / 2) = v ^ (p / 2) := by
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | hq_odd
    · have h2 : 2 * (p / 2) = 2 * (m * r) := by rw [← hp_even, hp_sub, hr]; ring
      have hp2 : p / 2 = m * r := by omega
      have hum1 : u ^ m = 1 := hm_u ▸ pow_orderOf_eq_one u
      have hvm1 : v ^ m = 1 := hm_v ▸ pow_orderOf_eq_one v
      rw [hp2, pow_mul, pow_mul, hum1, hvm1]
    · have hm_even : Even m := by
        have hmq_even : Even (m * q) := ⟨p / 2, by omega⟩
        exact (Nat.even_mul.mp hmq_even).resolve_right (Nat.not_even_iff_odd.mpr hq_odd)
      obtain ⟨l, hl⟩ := hm_even
      have hm_pos : 0 < m := by omega
      have hl_pos : 0 < l := by omega
      have h2l : m = 2 * l := by omega
      have hord_ul : orderOf (u ^ l) = 2 := by
        rw [orderOf_pow u, hm_u, h2l, Nat.gcd_mul_left_left, Nat.mul_div_left _ hl_pos]
      have hord_vl : orderOf (v ^ l) = 2 := by
        rw [orderOf_pow v, hm_v, h2l, Nat.gcd_mul_left_left, Nat.mul_div_left _ hl_pos]
      have hul : u ^ l = -1 := (orderOf_eq_two_iff hp (u ^ l)).mp hord_ul
      have hvl : v ^ l = -1 := (orderOf_eq_two_iff hp (v ^ l)).mp hord_vl
      have h2 : 2 * (p / 2) = 2 * (l * q) := by rw [← hp_even, hp_sub, h2l]; ring
      have hp2 : p / 2 = l * q := by omega
      rw [hp2, pow_mul, pow_mul, hul, hvl]
  have hneg_pow : (-α) ^ (p / 2) = (-β) ^ (p / 2) := by
    have hval := congrArg Units.val huv_pow
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using hval
  have hpow_eq : α ^ (p / 2) = β ^ (p / 2) := by
    calc α ^ (p / 2)
        = (-1 : ZMod p) ^ (p / 2) * (-α) ^ (p / 2) := by
          rw [← mul_pow, neg_one_mul, neg_neg]
      _ = (-1 : ZMod p) ^ (p / 2) * (-β) ^ (p / 2) := by rw [hneg_pow]
      _ = β ^ (p / 2) := by rw [← mul_pow, neg_one_mul, neg_neg]
  rw [ZMod.euler_criterion p hα0, ZMod.euler_criterion p hβ0, hpow_eq]

/-- Quadratic-character uniformity across $S_{k-1}$: for any odd prime `p` and any `k`, either all
elements of `pureKPotentNormSet p k` are non-squares (`gammaCount p k = 0`) or all are squares
(`deltaCount p k = 0`). -/
theorem gammaCount_eq_zero_or_deltaCount_eq_zero (p k : ℕ) [Fact p.Prime] (hp : Odd p) :
    gammaCount p k = 0 ∨ deltaCount p k = 0 := by
  classical
  by_cases hγ : gammaCount p k = 0
  · exact Or.inl hγ
  · right
    rw [gammaCount_def] at hγ
    obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hγ)
    obtain ⟨hα, hα_sq⟩ := Finset.mem_filter.mp hα_mem
    rw [deltaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro β hβ hnsq
    exact hnsq ((isSquare_iff_of_mem_pureKPotentNormSet hp hα hβ).mp hα_sq)

/-- Closed-form formula $\Psi_{k-1}$ combining `gammaCount p k` and `deltaCount p k` with binary
sum-of-squares counts (equal to the number of pure `k`-potent quaternions of nonzero norm in
`ℍ[ZMod p]` when `p` is an odd prime and `3 ≤ k`). -/
noncomputable def psiCount (p k : ℕ) [NeZero p] : ℕ :=
  gammaCount p k * (2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p) +
    deltaCount p k * (p * twoSqNonzeroCount p)

/-- Definitional formula for `ZMod.psiCount`. -/
theorem psiCount_def (p k : ℕ) [NeZero p] :
    psiCount p k =
      gammaCount p k * (2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p) +
        deltaCount p k * (p * twoSqNonzeroCount p) := by
  rfl

/-- For an odd prime `p` and even `k`, `ZMod.psiCount p k` vanishes. -/
theorem psiCount_eq_zero_of_even {p k : ℕ} [Fact p.Prime] (hp : Odd p) (hk : Even k) :
    psiCount p k = 0 := by
  classical
  rw [psiCount_def, gammaCount_def, deltaCount_def, pureKPotentNormSet_eq_empty_of_even hp hk]
  simp

/-- Square-branch evaluation of `ZMod.psiCount` when `deltaCount p k = 0`. -/
theorem psiCount_eq_of_deltaCount_eq_zero {p k : ℕ} [NeZero p] (hδ : deltaCount p k = 0) :
    psiCount p k = gammaCount p k * (2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p) := by
  rw [psiCount_def, hδ, zero_mul, add_zero]

/-- Nonsquare-branch evaluation of `ZMod.psiCount` when `gammaCount p k = 0`. -/
theorem psiCount_eq_of_gammaCount_eq_zero {p k : ℕ} [NeZero p] (hγ : gammaCount p k = 0) :
    psiCount p k = deltaCount p k * (p * twoSqNonzeroCount p) := by
  rw [psiCount_def, hγ, zero_mul, zero_add]

/-- Real-valued trigonometric formula for the square branch of $\Psi_{k-1}$ (`deltaCount p k = 0`)
over an odd prime `p`. -/
theorem coe_psiCount_eq_of_deltaCount_eq_zero {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    (hδ : deltaCount p k = 0) :
    (psiCount p k : ℝ) =
      (gammaCount p k : ℝ) *
        (2 * (twoSqZeroCount p : ℝ) +
          ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [psiCount_eq_of_deltaCount_eq_zero hδ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp2, Nat.cast_ofNat, coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- Real-valued trigonometric formula for the nonsquare branch of $\Psi_{k-1}$
(`gammaCount p k = 0`) over an odd prime `p`. -/
theorem coe_psiCount_eq_of_gammaCount_eq_zero {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    (hγ : gammaCount p k = 0) :
    (psiCount p k : ℝ) =
      (deltaCount p k : ℝ) * ((p : ℝ) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2))) := by
  rw [psiCount_eq_of_gammaCount_eq_zero hγ, Nat.cast_mul, Nat.cast_mul,
    coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- Combined two-branch real trigonometric evaluation of $\Psi_{k-1}$ for an odd prime `p`. -/
theorem coe_psiCount_eq_or (p k : ℕ) [Fact p.Prime] (hp : Odd p) :
    (deltaCount p k = 0 ∧
        (psiCount p k : ℝ) =
          (gammaCount p k : ℝ) *
            (2 * (twoSqZeroCount p : ℝ) +
              ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)))) ∨
      (gammaCount p k = 0 ∧
        (psiCount p k : ℝ) =
          (deltaCount p k : ℝ) * ((p : ℝ) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)))) := by
  rcases gammaCount_eq_zero_or_deltaCount_eq_zero p k hp with hγ | hδ
  · exact Or.inr ⟨hγ, coe_psiCount_eq_of_gammaCount_eq_zero hp hγ⟩
  · exact Or.inl ⟨hδ, coe_psiCount_eq_of_deltaCount_eq_zero hp hδ⟩

end ZMod

namespace Quaternion

/-- For an odd prime `p` and `k ≥ 3`, the number of `k`-potent quaternions in `ℍ[ZMod p]` of
nonzero norm and zero reduced trace equals `ZMod.psiCount p k`. -/
theorem card_isKPotent_and_normSq_ne_zero_and_reducedTrace_eq_zero (p : ℕ) [Fact p.Prime]
    (hp : Odd p) {k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent k x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0).card =
      ZMod.psiCount p k := by
  classical
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [ZMod.psiCount_eq_zero_of_even hp hk_even, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hkp, hn, ht⟩
    exact Nat.not_odd_iff_even.mpr hk_even
      (odd_of_isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero hp hkp hn ht)
  · let fib : ZMod p → Finset ℍ[ZMod p] := fun α ↦
      Finset.univ.filter fun x : ℍ[ZMod p] ↦
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧ Quaternion.normSq x = α
    have hbiUnion :
        (Finset.univ.filter fun x : ℍ[ZMod p] ↦
            IsKPotent k x ∧
              Quaternion.normSq x ≠ 0 ∧
              QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
          (ZMod.pureKPotentNormSet p k).biUnion fib := by
      ext x
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      refine ⟨fun ⟨hkp, hn, ht⟩ ↦ ⟨Quaternion.normSq x, ?_, ht, rfl⟩,
        fun ⟨α, hα, ht, hnx⟩ ↦ ?_⟩
      · exact ZMod.mem_pureKPotentNormSet_iff.mpr ⟨hn, x, hkp, ht, rfl⟩
      · have hα0 : α ≠ 0 := (ZMod.mem_pureKPotentNormSet_iff.mp hα).1
        have hn : Quaternion.normSq x ≠ 0 := hnx ▸ hα0
        obtain ⟨u, hu, hord⟩ := (ZMod.mem_pureKPotentNormSet_iff_orderOf hp hk_odd hk).mp hα
        have hkp : IsKPotent k x :=
          (isKPotent_of_normSq_ne_zero_of_reducedTrace_eq_zero_iff hp hn ht).mpr
            ⟨hk_odd, hk, u, hnx.symm ▸ hu, hord⟩
        exact ⟨hkp, hn, ht⟩
    have hdisj : Set.PairwiseDisjoint (ZMod.pureKPotentNormSet p k : Set (ZMod p)) fib := by
      intro α₁ _ α₂ _ hne
      simp only [fib, Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro x hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hpart := (Finset.sum_filter_add_sum_filter_not (ZMod.pureKPotentNormSet p k) IsSquare
      (fun α ↦ (fib α).card)).symm
    rw [hpart]
    have hsq_sum :
        (∑ α ∈ (ZMod.pureKPotentNormSet p k).filter IsSquare, (fib α).card) =
          ZMod.gammaCount p k *
            (2 * ZMod.twoSqZeroCount p + (p - 2) * ZMod.twoSqNonzeroCount p) := by
      have hcongr : ∀ α ∈ (ZMod.pureKPotentNormSet p k).filter IsSquare,
          (fib α).card = 2 * ZMod.twoSqZeroCount p + (p - 2) * ZMod.twoSqNonzeroCount p := by
        intro α hα
        obtain ⟨hα_mem, hsq⟩ := Finset.mem_filter.mp hα
        have hα0 : α ≠ 0 := (ZMod.mem_pureKPotentNormSet_iff.mp hα_mem).1
        simpa only [fib, card_reducedTrace_eq_zero_and_normSq_eq hp α] using
          ZMod.card_three_sq_eq_of_isSquare hp hα0 hsq
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, ZMod.gammaCount_def]
    have hnsq_sum :
        (∑ α ∈ (ZMod.pureKPotentNormSet p k).filter (fun α ↦ ¬ IsSquare α), (fib α).card) =
          ZMod.deltaCount p k * (p * ZMod.twoSqNonzeroCount p) := by
      have hcongr : ∀ α ∈ (ZMod.pureKPotentNormSet p k).filter (fun α ↦ ¬ IsSquare α),
          (fib α).card = p * ZMod.twoSqNonzeroCount p := by
        intro α hα
        have hnsq : ¬ IsSquare α := (Finset.mem_filter.mp hα).2
        simpa only [fib, card_reducedTrace_eq_zero_and_normSq_eq hp α] using
          ZMod.card_three_sq_eq_of_not_isSquare hp hnsq
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, ZMod.deltaCount_def]
    rw [hsq_sum, hnsq_sum, ZMod.psiCount_def]

/-! ### 3. Polynomial power reduction `(A_j, B_{j-1})` and Equation (9) -/

section PowerReductionCommRing

variable {R : Type*} [CommRing R]

/-- Recursive trace-norm coefficient pair `(A_{k-2-s}, B_{k-3-s})` reducing `x ^ (s + 2)` in `ℍ[R]`
to `(powRedPair t n s).1 • x + algebraMap R ℍ[R] (powRedPair t n s).2` via `x ^ 2 = t • x - n`. -/
def powRedPair (t n : R) : ℕ → R × R
  | 0 => (t, -n)
  | s + 1 =>
    let ab := powRedPair t n s
    (ab.1 * t + ab.2, -ab.1 * n)

@[simp, grind =]
theorem powRedPair_zero (t n : R) : powRedPair t n 0 = (t, -n) := by
  rfl

@[simp, grind =]
theorem powRedPair_succ (t n : R) (s : ℕ) :
    powRedPair t n (s + 1) =
      ((powRedPair t n s).1 * t + (powRedPair t n s).2, -(powRedPair t n s).1 * n) := by
  rfl

/-- First reduction step `(A_{k-3}, B_{k-4}) = (t ^ 2 - n, -t * n)`. -/
theorem powRedPair_one (t n : R) : powRedPair t n 1 = (t ^ 2 - n, -t * n) := by
  rw [powRedPair_succ, powRedPair_zero, Prod.mk.injEq]
  exact ⟨by ring, rfl⟩

/-- Terminal linear reduction coefficient $A_2$ (`(powRedPair t n (k - 4)).1`) for $x^{k-1}$. -/
def redCoeffA (k : ℕ) (t n : R) : R :=
  (powRedPair t n (k - 4)).1

/-- Definitional expansion of `Quaternion.redCoeffA`. -/
theorem redCoeffA_def (k : ℕ) (t n : R) : redCoeffA k t n = (powRedPair t n (k - 4)).1 := by
  rfl

/-- Terminal constant reduction coefficient $B_1$ (`(powRedPair t n (k - 4)).2`) for $x^{k-1}$. -/
def redCoeffB (k : ℕ) (t n : R) : R :=
  (powRedPair t n (k - 4)).2

/-- Definitional expansion of `Quaternion.redCoeffB`. -/
theorem redCoeffB_def (k : ℕ) (t n : R) : redCoeffB k t n = (powRedPair t n (k - 4)).2 := by
  rfl

/-- Universal Cayley–Hamilton power identity on `ℍ[R]`: for every `s : ℕ` and `x : ℍ[R]` with
reduced trace `t` and norm `n`, `x ^ (s + 2) = (powRedPair t n s).1 • x + algebraMap R ℍ[R]
(powRedPair t n s).2`. -/
theorem pow_add_two_eq_powRedPair (x : ℍ[R]) (s : ℕ) :
    x ^ (s + 2) =
      (powRedPair (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x) (Quaternion.normSq x) s).1 •
          x +
        algebraMap R ℍ[R]
          (powRedPair (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x)
            (Quaternion.normSq x) s).2 := by
  set t := QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x
  set n := Quaternion.normSq x
  have hsq : x ^ 2 = t • x - algebraMap R ℍ[R] n := by
    rw [← Quaternion.coe_mul_eq_smul, Quaternion.algebraMap_def]
    exact sq_eq_reducedTrace_mul_sub_normSq x
  induction s with
  | zero =>
    rw [Nat.zero_add, powRedPair_zero, hsq, map_neg, sub_eq_add_neg]
  | succ s ih =>
    calc x ^ (s + 1 + 2)
        = x ^ (s + 2) * x := by rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]
      _ = ((powRedPair t n s).1 • x + algebraMap R ℍ[R] (powRedPair t n s).2) * x := by rw [ih]
      _ = (powRedPair t n s).1 • x ^ 2 + (powRedPair t n s).2 • x := by
          rw [add_mul, smul_mul_assoc, ← sq, ← Algebra.smul_def]
      _ = (powRedPair t n s).1 • (t • x - algebraMap R ℍ[R] n) + (powRedPair t n s).2 • x := by
          rw [hsq]
      _ = ((powRedPair t n s).1 * t + (powRedPair t n s).2) • x +
            algebraMap R ℍ[R] (-(powRedPair t n s).1 * n) := by
          rw [smul_sub, smul_smul, add_smul, neg_mul, map_neg, map_mul, ← Algebra.smul_def,
            sub_eq_add_neg]
          abel
      _ = (powRedPair t n (s + 1)).1 • x + algebraMap R ℍ[R] (powRedPair t n (s + 1)).2 := by
          rw [powRedPair_succ]

/-- Universal Cayley–Hamilton reduction of `x ^ (k - 1)` in `ℍ[R]` for `4 ≤ k` in terms of
`Quaternion.redCoeffA` ($A_2$) and `Quaternion.redCoeffB` ($B_1$). -/
theorem pow_sub_one_eq_redCoeff {k : ℕ} (hk : 4 ≤ k) (x : ℍ[R]) :
    x ^ (k - 1) =
      (redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x) (Quaternion.normSq x) *
          QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x +
        redCoeffB k (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x) (Quaternion.normSq x)) •
        x -
      algebraMap R ℍ[R]
        (redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x) (Quaternion.normSq x) *
          Quaternion.normSq x) := by
  have hk_eq : k - 1 = (k - 4 + 1) + 2 := by omega
  rw [hk_eq, pow_add_two_eq_powRedPair, powRedPair_succ, ← redCoeffA_def, ← redCoeffB_def,
    neg_mul, map_neg, sub_eq_add_neg]

end PowerReductionCommRing

section PowerReductionField

variable {K : Type*} [Field K]

/-- Over a field `K`, for `2 ≤ m` and any non-scalar quaternion `x ∉ Set.range (algebraMap K ℍ[K])`,
`x ^ m = x` holds if and only if `(powRedPair t n (m - 2)).1 = 1` and
`(powRedPair t n (m - 2)).2 = 0`. -/
theorem pow_eq_self_iff_powRedPair_of_not_mem_range {m : ℕ} (hm : 2 ≤ m) {x : ℍ[K]}
    (hx : x ∉ Set.range (algebraMap K ℍ[K])) :
    x ^ m = x ↔
      (powRedPair (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x)
          (Quaternion.normSq x) (m - 2)).1 = 1 ∧
        (powRedPair (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x)
          (Quaternion.normSq x) (m - 2)).2 = 0 := by
  set p := powRedPair (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x) (Quaternion.normSq x)
    (m - 2)
  have hm_eq : m = (m - 2) + 2 := by omega
  conv_lhs => rw [hm_eq, pow_add_two_eq_powRedPair]
  rw [← sub_eq_zero, show (p.1 • x + algebraMap K ℍ[K] p.2) - x =
      (p.1 - 1) • x + algebraMap K ℍ[K] p.2 by rw [sub_smul, one_smul]; abel,
    smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx, sub_eq_zero]

/-- Over a field `K`, for `4 ≤ k` and any non-scalar quaternion `x ∉ Set.range (algebraMap K ℍ[K])`,
`x ^ (k - 1) = 1` holds if and only if `redCoeffA k t n * t + redCoeffB k t n = 0` and
`redCoeffA k t n * n + 1 = 0`. -/
theorem pow_sub_one_eq_one_iff_redCoeff {k : ℕ} (hk : 4 ≤ k) {x : ℍ[K]}
    (hx : x ∉ Set.range (algebraMap K ℍ[K])) :
    x ^ (k - 1) = 1 ↔
      redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x) (Quaternion.normSq x) *
          QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x +
        redCoeffB k (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x) (Quaternion.normSq x) = 0 ∧
      redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x) (Quaternion.normSq x) *
          Quaternion.normSq x + 1 = 0 := by
  set t := QuaternionAlgebra.reducedTrace (-1 : K) 0 (-1) x
  set n := Quaternion.normSq x
  rw [pow_sub_one_eq_redCoeff hk x, ← sub_eq_zero,
    show ((redCoeffA k t n * t + redCoeffB k t n) • x - algebraMap K ℍ[K] (redCoeffA k t n * n)) -
        1 =
      (redCoeffA k t n * t + redCoeffB k t n) • x +
        algebraMap K ℍ[K] (-(redCoeffA k t n * n + 1)) by
      rw [map_neg, map_add, map_one]
      abel,
    smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx, neg_eq_zero]

/-- Over a field `K`, `redCoeffA k t n * n + 1 = 0` forces `redCoeffA k t n ≠ 0`. -/
theorem redCoeffA_ne_zero_of_mul_add_one_eq_zero {k : ℕ} {t n : K}
    (hAn : redCoeffA k t n * n + 1 = 0) : redCoeffA k t n ≠ 0 := by
  intro hA0
  rw [hA0, zero_mul, zero_add] at hAn
  exact one_ne_zero hAn

/-- Over a field `K`, `redCoeffA k t n * n + 1 = 0` expresses `n` as `-(redCoeffA k t n)⁻¹`. -/
theorem eq_neg_inv_redCoeffA {k : ℕ} {t n : K} (hAn : redCoeffA k t n * n + 1 = 0) :
    n = -(redCoeffA k t n)⁻¹ := by
  have hA : redCoeffA k t n ≠ 0 := redCoeffA_ne_zero_of_mul_add_one_eq_zero hAn
  apply mul_left_cancel₀ hA
  rw [mul_neg, mul_inv_cancel₀ hA]
  linear_combination hAn

/-- Over a field `K`, if `t ≠ 0`, `redCoeffA k t n * t + redCoeffB k t n = 0`, and
`redCoeffA k t n * n + 1 = 0`, then `redCoeffB k t n ≠ 0`. -/
theorem redCoeffB_ne_zero_of_system {k : ℕ} {t n : K} (ht : t ≠ 0)
    (hAB : redCoeffA k t n * t + redCoeffB k t n = 0) (hAn : redCoeffA k t n * n + 1 = 0) :
    redCoeffB k t n ≠ 0 := by
  have hB : redCoeffB k t n = -(redCoeffA k t n * t) := by linear_combination hAB
  rw [hB, neg_ne_zero]
  exact mul_ne_zero (redCoeffA_ne_zero_of_mul_add_one_eq_zero hAn) ht

/-- Over a field `K`, if `t ≠ 0`, `redCoeffA k t n * t + redCoeffB k t n = 0`, and
`redCoeffA k t n * n + 1 = 0`, then `n = (redCoeffB k t n)⁻¹ * t`. -/
theorem eq_inv_redCoeffB_mul_of_system {k : ℕ} {t n : K} (ht : t ≠ 0)
    (hAB : redCoeffA k t n * t + redCoeffB k t n = 0) (hAn : redCoeffA k t n * n + 1 = 0) :
    n = (redCoeffB k t n)⁻¹ * t := by
  have hB0 : redCoeffB k t n ≠ 0 := redCoeffB_ne_zero_of_system ht hAB hAn
  apply mul_left_cancel₀ hB0
  rw [← mul_assoc, mul_inv_cancel₀ hB0, one_mul]
  linear_combination n * hAB - t * hAn

end PowerReductionField

section EquationNineZMod

/-- Ternary imaginary-part characterization over `ZMod p` for an odd prime `p`: whenever `(t, n)`
satisfies `t ≠ 0`, `redCoeffA k t n * t + redCoeffB k t n = 0`, and `redCoeffA k t n * n + 1 = 0`,
a quaternion `x : ℍ[ZMod p]` of reduced trace `t` has norm `n` if and only if
`x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = (redCoeffB k t n)⁻¹ * t - 4⁻¹ * t ^ 2`. -/
theorem normSq_eq_iff_im_sq_sum_eq {p k : ℕ} [Fact p.Prime] (hp : Odd p) {t n : ZMod p}
    (ht : t ≠ 0) (hAB : redCoeffA k t n * t + redCoeffB k t n = 0)
    (hAn : redCoeffA k t n * n + 1 = 0) {x : ℍ[ZMod p]}
    (htx : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t) :
    Quaternion.normSq x = n ↔
      x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = (redCoeffB k t n)⁻¹ * t - 4⁻¹ * t ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  rw [QuaternionAlgebra.reducedTrace_zero_middle] at htx
  have hre : x.re = 2⁻¹ * t := by rw [← htx, inv_mul_cancel_left₀ h2]
  have hre_sq : x.re ^ 2 = 4⁻¹ * t ^ 2 := by
    rw [hre, mul_pow, show (4 : ZMod p) = 2 ^ 2 by norm_num, inv_pow]
  have hn_eq : n = (redCoeffB k t n)⁻¹ * t := eq_inv_redCoeffB_mul_of_system ht hAB hAn
  conv_lhs => rw [Quaternion.normSq_def', hre_sq, hn_eq]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- For an odd prime `p`, `4 ≤ k`, and any non-scalar `x : ℍ[ZMod p]` of nonzero reduced trace `t`
satisfying `x ^ (k - 1) = 1`, the coefficients `redCoeffA k t n` and `redCoeffB k t n` (`n =
normSq x`) are nonzero and `x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = (redCoeffB k t n)⁻¹ * t -
4⁻¹ * t ^ 2`. -/
theorem im_sq_sum_eq_of_pow_sub_one_eq_one {p k : ℕ} [Fact p.Prime] (hp : Odd p) (hk : 4 ≤ k)
    {x : ℍ[ZMod p]} (hx : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]))
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0) (hpow : x ^ (k - 1) = 1) :
    let t := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
    let n := Quaternion.normSq x
    redCoeffA k t n ≠ 0 ∧
      redCoeffB k t n ≠ 0 ∧
      n = -(redCoeffA k t n)⁻¹ ∧
      n = (redCoeffB k t n)⁻¹ * t ∧
      x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = (redCoeffB k t n)⁻¹ * t - 4⁻¹ * t ^ 2 := by
  obtain ⟨hAB, hAn⟩ := (pow_sub_one_eq_one_iff_redCoeff hk hx).mp hpow
  exact ⟨redCoeffA_ne_zero_of_mul_add_one_eq_zero hAn,
    redCoeffB_ne_zero_of_system ht hAB hAn,
    eq_neg_inv_redCoeffA hAn,
    eq_inv_redCoeffB_mul_of_system ht hAB hAn,
    (normSq_eq_iff_im_sq_sum_eq hp ht hAB hAn rfl).mp rfl⟩

end EquationNineZMod

/-! ### 4. Equation (9) solution sets, repaired general count, and prime-order coincidence -/

section EqNineSetsAndGeneralCount

/-- Finite set of quaternions `x : ℍ[ZMod p]` whose reduced trace `t` and norm `n` are nonzero and
satisfy the power-reduction polynomial system `redCoeffA k t n * t + redCoeffB k t n = 0` and
`redCoeffA k t n * n + 1 = 0`. -/
def eqNineRawSet (p k : ℕ) [NeZero p] : Finset ℍ[ZMod p] :=
  Finset.univ.filter fun x : ℍ[ZMod p] ↦
    let t := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
    let n := Quaternion.normSq x
    t ≠ 0 ∧ n ≠ 0 ∧ redCoeffA k t n * t + redCoeffB k t n = 0 ∧ redCoeffA k t n * n + 1 = 0

/-- Definitional expansion of `Quaternion.eqNineRawSet`. -/
theorem eqNineRawSet_def (p k : ℕ) [NeZero p] :
    eqNineRawSet p k =
      Finset.univ.filter fun x : ℍ[ZMod p] ↦
        let t := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
        let n := Quaternion.normSq x
        t ≠ 0 ∧ n ≠ 0 ∧ redCoeffA k t n * t + redCoeffB k t n = 0 ∧
          redCoeffA k t n * n + 1 = 0 := by
  rfl

@[simp, grind =]
theorem mem_eqNineRawSet_iff {p k : ℕ} [NeZero p] {x : ℍ[ZMod p]} :
    x ∈ eqNineRawSet p k ↔
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
        Quaternion.normSq x ≠ 0 ∧
        redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x)
            (Quaternion.normSq x) *
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x +
          redCoeffB k (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x)
            (Quaternion.normSq x) = 0 ∧
        redCoeffA k (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x)
            (Quaternion.normSq x) *
            Quaternion.normSq x + 1 = 0 := by
  simp [eqNineRawSet_def]

/-- Cardinality `(eqNineRawSet p k).card` of the raw trace-norm power-reduction solution set
`Quaternion.eqNineRawSet p k`. -/
def eqNineRawCount (p k : ℕ) [NeZero p] : ℕ :=
  (eqNineRawSet p k).card

/-- Definitional expansion of `Quaternion.eqNineRawCount`. -/
theorem eqNineRawCount_def (p k : ℕ) [NeZero p] :
    eqNineRawCount p k = (eqNineRawSet p k).card := by
  rfl

/-- Subset of `Quaternion.eqNineRawSet p k` consisting of non-scalar quaternions of minimal
fixed-power exponent `k`. -/
noncomputable def eqNineMinSet (p k : ℕ) [NeZero p] : Finset ℍ[ZMod p] := by
  classical
  exact (eqNineRawSet p k).filter fun x ↦
    x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x

/-- Definitional expansion of `Quaternion.eqNineMinSet`. -/
theorem eqNineMinSet_def (p k : ℕ) [NeZero p]
    [DecidablePred fun x : ℍ[ZMod p] ↦
      x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x] :
    eqNineMinSet p k =
      (eqNineRawSet p k).filter fun x ↦
        x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x := by
  rw [eqNineMinSet]
  convert rfl

@[simp, grind =]
theorem mem_eqNineMinSet_iff {p k : ℕ} [NeZero p] {x : ℍ[ZMod p]} :
    x ∈ eqNineMinSet p k ↔
      x ∈ eqNineRawSet p k ∧
        x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) ∧
        ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x := by
  classical
  simp [eqNineMinSet_def]

/-- Cardinality `(eqNineMinSet p k).card` of the minimal-exponent non-scalar solution set
`Quaternion.eqNineMinSet p k`. -/
noncomputable def eqNineMinCount (p k : ℕ) [NeZero p] : ℕ :=
  (eqNineMinSet p k).card

/-- Definitional expansion of `Quaternion.eqNineMinCount`. -/
theorem eqNineMinCount_def (p k : ℕ) [NeZero p] :
    eqNineMinCount p k = (eqNineMinSet p k).card := by
  rfl

private lemma eqNineMinSet_eq_filter_isKPotent (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 4 ≤ k) :
    eqNineMinSet p k =
      Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent k x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
          x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
  classical
  ext x
  simp only [mem_eqNineMinSet_iff, mem_eqNineRawSet_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨⟨ht, hn, hAB, hAn⟩, hx_range, hmin⟩ ↦ ?_,
    fun ⟨hkp, hn, ht, hx_range⟩ ↦ ?_⟩
  · have hpow1 : x ^ (k - 1) = 1 :=
      (pow_sub_one_eq_one_iff_redCoeff hk hx_range).mpr ⟨hAB, hAn⟩
    have hpowk : x ^ k = x := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, hpow1, one_mul]
    exact ⟨isKPotent_iff.mpr ⟨by omega, hpowk, hmin⟩, hn, ht, hx_range⟩
  · obtain ⟨u, hu, hord⟩ := (isKPotent_of_normSq_ne_zero_iff (by omega : 1 < k) hn).mp hkp
    have hpow1 : x ^ (k - 1) = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
    obtain ⟨hAB, hAn⟩ := (pow_sub_one_eq_one_iff_redCoeff hk hx_range).mp hpow1
    exact ⟨⟨ht, hn, hAB, hAn⟩, hx_range, fun m hm1 hmk ↦ hkp.pow_ne hm1 hmk⟩

/-- Over `ZMod p` for a prime `p` and `4 ≤ k`, the number of non-scalar `k`-potent quaternions of
nonzero norm and nonzero reduced trace equals `Quaternion.eqNineMinCount p k`. -/
theorem card_isKPotent_nonscalar_nonzero_eq_eqNineMinCount (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : 4 ≤ k) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent k x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
          x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])).card =
      eqNineMinCount p k := by
  classical
  rw [eqNineMinCount_def, eqNineMinSet_eq_filter_isKPotent p hk]

/-- General `k`-potent counting formula in `ℍ[ZMod p]` for all odd primes `p` and `4 ≤ k`:
`kPotentCount p k = thetaCount p k * (p ^ 2 + p + 1) + psiCount p k + eqNineMinCount p k`. -/
theorem kPotentCount_eq_general (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : 4 ≤ k) :
    Quaternion.kPotentCount p k =
      ZMod.thetaCount p k * (p ^ 2 + p + 1) + ZMod.psiCount p k + eqNineMinCount p k := by
  classical
  have hk3 : 3 ≤ k := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  let S_nz := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x ≠ 0
  have hS_nz_part := Finset.card_filter_add_card_filter_not (s := S_nz)
    (fun x : ℍ[ZMod p] ↦ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0)
  have htr0 :
      (S_nz.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent k x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 := by
    ext x
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  let S_trnz := S_nz.filter fun x : ℍ[ZMod p] ↦
    ¬ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0
  have hS_trnz_part := Finset.card_filter_add_card_filter_not (s := S_trnz)
    (fun x : ℍ[ZMod p] ↦ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]))
  have hscal_eq :
      (S_trnz.filter fun x : ℍ[ZMod p] ↦ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent k x ∧ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
    ext x
    simp only [S_trnz, S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨⟨hkp, _⟩, _⟩, hmem⟩ ↦ ⟨hkp, hmem⟩, fun ⟨hkp, r, hr⟩ ↦ ?_⟩
    subst hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero] at hkp
      exact hkp.pow_ne (by decide : 1 < 2) (by omega : 2 < k) (by simp)
    have hnorm : Quaternion.normSq (algebraMap (ZMod p) ℍ[ZMod p] r) ≠ 0 := by
      rw [Quaternion.algebraMap_def, Quaternion.normSq_def']
      simpa [sq] using mul_ne_zero hr0 hr0
    have htr : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1)
        (algebraMap (ZMod p) ℍ[ZMod p] r) ≠ 0 := by
      rw [QuaternionAlgebra.reducedTrace_algebraMap]
      exact mul_ne_zero h2 hr0
    exact ⟨⟨⟨hkp, hnorm⟩, htr⟩, r, rfl⟩
  have hnonscal_eq :
      (S_trnz.filter fun x : ℍ[ZMod p] ↦ ¬ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent k x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
            x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
    ext x
    simp only [S_trnz, S_nz, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [hscal_eq, hnonscal_eq, card_isKPotent_and_mem_range_algebraMap p hk3,
    card_isKPotent_nonscalar_nonzero_eq_eqNineMinCount p hk] at hS_trnz_part
  rw [htr0, card_isKPotent_and_normSq_ne_zero_and_reducedTrace_eq_zero p hp hk3,
    ← hS_trnz_part] at hS_nz_part
  have htotal :
      Quaternion.kPotentCount p k =
        ZMod.thetaCount p k * (p * (p + 1)) + S_nz.card := by
    have hle := thetaCount_mul_le_kPotentCount p hp hk3
    have hsub : S_nz.card = Quaternion.kPotentCount p k - ZMod.thetaCount p k * (p * (p + 1)) :=
      card_isKPotent_and_normSq_ne_zero p hp hk3
    omega
  rw [htotal, ← hS_nz_part]
  ring

private lemma powRedPair_two_mul_sq {R : Type*} [CommRing R] (r : R) (s : ℕ) :
    powRedPair (2 * r) (r ^ 2) s =
      (((s + 2 : ℕ) : R) * r ^ (s + 1), -((s + 1 : ℕ) : R) * r ^ (s + 2)) := by
  induction s with
  | zero =>
    rw [powRedPair_zero]
    ext <;> simp [sq]
  | succ s ih =>
    rw [powRedPair_succ, ih]
    ext <;> · push_cast; ring

/-- When `4 ≤ k`, `(k - 1).Prime`, and `k - 1 ≠ p`, no scalar lies in `eqNineRawSet p k` and every
element of `eqNineRawSet p k` has minimal exponent `k`, so `eqNineMinSet p k =
eqNineRawSet p k`. -/
theorem eqNineMinSet_eq_eqNineRawSet_of_prime {p k : ℕ} [Fact p.Prime] (hk : 4 ≤ k)
    (hprime : (k - 1).Prime) (hne : k - 1 ≠ p) :
    eqNineMinSet p k = eqNineRawSet p k := by
  classical
  ext x
  rw [mem_eqNineMinSet_iff]
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨ht, hn, hAB, hAn⟩ := mem_eqNineRawSet_iff.mp hx
  have hx_range : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
    rintro ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hn
    have htr : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1)
        (algebraMap (ZMod p) ℍ[ZMod p] r) = 2 * r :=
      QuaternionAlgebra.reducedTrace_algebraMap r
    have hnm : Quaternion.normSq (algebraMap (ZMod p) ℍ[ZMod p] r) = r ^ 2 := by
      simp [Quaternion.normSq_def', sq]
    rw [htr, hnm, redCoeffA_def, redCoeffB_def, powRedPair_two_mul_sq] at hAB
    have hk_poly :
        (((k - 4 + 2 : ℕ) : ZMod p) * r ^ (k - 4 + 1)) * (2 * r) +
            (-((k - 4 + 1 : ℕ) : ZMod p) * r ^ (k - 4 + 2)) =
          ((k - 1 : ℕ) : ZMod p) * r ^ (k - 2) := by
      have hk1 : k - 1 = (k - 4) + 3 := by omega
      have hk2 : k - 2 = (k - 4) + 2 := by omega
      rw [hk1, hk2]
      push_cast
      ring
    rw [hk_poly] at hAB
    have hcast0 : ((k - 1 : ℕ) : ZMod p) = 0 :=
      (mul_eq_zero.mp hAB).resolve_right (pow_ne_zero (k - 2) hr0)
    have hdvd : p ∣ k - 1 := (ZMod.natCast_eq_zero_iff (k - 1) p).mp hcast0
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hprime).mp hdvd).symm
  have hpow1 : x ^ (k - 1) = 1 :=
    (pow_sub_one_eq_one_iff_redCoeff hk hx_range).mpr ⟨hAB, hAn⟩
  have hx_unit : IsUnit x := by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm]
    exact hn.isUnit
  obtain ⟨u, rfl⟩ := hx_unit
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact hx_range ⟨1, by simp⟩
  have hu_pow : u ^ (k - 1) = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow1)
  have hprime_fact : Fact (Nat.Prime (k - 1)) := ⟨hprime⟩
  have hord : orderOf u = k - 1 := orderOf_eq_prime_iff.mpr ⟨hu_pow, hu1⟩
  have hkp : IsKPotent k (u : ℍ[ZMod p]) := isKPotent_coe_unit_iff.mpr ⟨by omega, hord⟩
  exact ⟨hx_range, fun m hm1 hmk ↦ hkp.pow_ne hm1 hmk⟩

/-- When `4 ≤ k`, `(k - 1).Prime`, and `k - 1 ≠ p`, the minimal-exponent non-scalar solution count
coincides with the raw solution count: `eqNineMinCount p k = eqNineRawCount p k`. -/
theorem eqNineMinCount_eq_eqNineRawCount_of_prime {p k : ℕ} [Fact p.Prime] (hk : 4 ≤ k)
    (hprime : (k - 1).Prime) (hne : k - 1 ≠ p) :
    eqNineMinCount p k = eqNineRawCount p k := by
  rw [eqNineMinCount_def, eqNineRawCount_def,
    eqNineMinSet_eq_eqNineRawSet_of_prime hk hprime hne]

/-- For an odd prime `p` and `4 ≤ k` with `(k - 1).Prime` and `k - 1 ≠ p`,
`kPotentCount p k = thetaCount p k * (p ^ 2 + p + 1) + psiCount p k + eqNineRawCount p k`. -/
theorem kPotentCount_eq_of_prime_sub_one (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : 4 ≤ k)
    (hprime : (k - 1).Prime) (hne : k - 1 ≠ p) :
    Quaternion.kPotentCount p k =
      ZMod.thetaCount p k * (p ^ 2 + p + 1) + ZMod.psiCount p k + eqNineRawCount p k := by
  rw [kPotentCount_eq_general p hp hk, eqNineMinCount_eq_eqNineRawCount_of_prime hk hprime hne]

end EqNineSetsAndGeneralCount

/-! ### 5. Fast trace-norm fiber evaluations and concrete separation benchmarks -/

section ConcreteBenchmarks

private def threeSqClosedCount (p : ℕ) (g : ZMod p) : ℕ :=
  let n0 := if p % 4 = 1 then 2 * p - 1 else 1
  let nz := if p % 4 = 1 then p - 1 else p + 1
  if g = 0 then p ^ 2
  else if g ^ (p / 2) = 1 then 2 * n0 + (p - 2) * nz
  else p * nz

private lemma card_three_sq_eq_threeSqClosedCount {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (g : ZMod p) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card =
      threeSqClosedCount p g := by
  rw [threeSqClosedCount, ← ZMod.twoSqZeroCount_def p, ← ZMod.twoSqNonzeroCount_def p]
  split_ifs with hg0 heul
  · subst hg0
    exact ZMod.card_three_sq_eq_zero p hp
  · exact ZMod.card_three_sq_eq_of_isSquare hp hg0 ((ZMod.euler_criterion p hg0).mpr heul)
  · have hnsq : ¬ IsSquare g := mt (ZMod.euler_criterion p hg0).mp heul
    exact ZMod.card_three_sq_eq_of_not_isSquare hp hnsq

private def nonScalarThreeSqClosedCount (p : ℕ) (g : ZMod p) : ℕ :=
  if g = 0 then p ^ 2 - 1 else threeSqClosedCount p g

private lemma inv_two_eq_half_succ {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p)⁻¹ = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  apply mul_left_cancel₀ h2
  rw [mul_inv_cancel₀ h2]
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hm]
  have hp0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
  push_cast at hp0 ⊢
  linear_combination -hp0

private lemma card_reducedTrace_eq_and_normSq_eq_and_not_mem_range {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (t n : ZMod p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t ∧
          Quaternion.normSq x = n ∧
          ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0)).card =
      nonScalarThreeSqClosedCount p (n - (((p + 1) / 2 : ℕ) * t) ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  rw [← inv_two_eq_half_succ hp]
  set g := n - (2⁻¹ * t) ^ 2
  have hbij :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t ∧
            Quaternion.normSq x = n ∧
            ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0)).card =
        ((Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
            xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).erase (0, (0, 0))).card := by
    refine Finset.card_nbij' (fun x ↦ (x.imI, (x.imJ, x.imK)))
      (fun xyz ↦ ⟨2⁻¹ * t, xyz.1, xyz.2.1, xyz.2.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, Prod.mk.injEq] at hx ⊢
      obtain ⟨htr, hnorm, hnz⟩ := hx
      rw [QuaternionAlgebra.reducedTrace_zero_middle] at htr
      have hre : x.re = 2⁻¹ * t := by rw [← htr, inv_mul_cancel_left₀ h2]
      rw [Quaternion.normSq_def', hre] at hnorm
      exact ⟨hnz, by linear_combination hnorm⟩
    · intro xyz hxyz
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq] at hxyz ⊢
      refine ⟨?_, ?_, fun ⟨h1, h2, h3⟩ ↦ hxyz.1 (Prod.ext h1 (Prod.ext h2 h3))⟩
      · rw [QuaternionAlgebra.reducedTrace_zero_middle]
        exact mul_inv_cancel_left₀ h2 t
      · rw [Quaternion.normSq_def']
        dsimp only
        linear_combination hxyz.2
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have htr := hx.1
      rw [QuaternionAlgebra.reducedTrace_zero_middle] at htr
      have hre : 2⁻¹ * t = x.re := by rw [← htr, inv_mul_cancel_left₀ h2]
      ext <;> simp [hre]
    · intro xyz _
      rfl
  rw [hbij, nonScalarThreeSqClosedCount]
  split_ifs with hg0
  · have hmem : (0, (0, 0)) ∈ Finset.univ.filter
        (fun xyz : ZMod p × ZMod p × ZMod p ↦ xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g) := by
      simp [hg0]
    rw [Finset.card_erase_of_mem hmem, hg0, ZMod.card_three_sq_eq_zero p hp]
  · have hnotmem : (0, (0, 0)) ∉ Finset.univ.filter
        (fun xyz : ZMod p × ZMod p × ZMod p ↦ xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g) := by
      simp [Ne.symm hg0]
    rw [Finset.erase_eq_of_notMem hnotmem, card_three_sq_eq_threeSqClosedCount hp g]

private lemma sum_zmod_succ_eq_list (n : ℕ) (g : ZMod (n + 1) → ℕ) :
    (∑ a : ZMod (n + 1), g a) =
      ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦ g ((i : ℕ) : ZMod (n + 1))).sum := by
  let e : Fin (n + 1) ≃ ZMod (n + 1) :=
    { toFun := fun i ↦ ((i : ℕ) : ZMod (n + 1))
      invFun := fun a ↦ ⟨ZMod.val a, ZMod.val_lt a⟩
      left_inv := fun i ↦ by ext; exact ZMod.val_natCast_of_lt i.isLt
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  exact (Fintype.sum_equiv e (fun i : Fin (n + 1) ↦ g ((i : ℕ) : ZMod (n + 1))) g
    (fun _ ↦ rfl)).symm.trans
    (Fin.sum_univ_def fun i : Fin (n + 1) ↦ g ((i : ℕ) : ZMod (n + 1)))

private lemma sum_filter_zmod_prod_eq_list (n : ℕ)
    (P : ZMod (n + 1) × ZMod (n + 1) → Prop) [DecidablePred P]
    (f : ZMod (n + 1) × ZMod (n + 1) → ℕ) :
    (∑ tn ∈ Finset.univ.filter P, f tn) =
      ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
        ((List.finRange (n + 1)).map fun j : Fin (n + 1) ↦
          let a : ZMod (n + 1) := (i : ℕ)
          let b : ZMod (n + 1) := (j : ℕ)
          if P (a, b) then f (a, b) else 0).sum).sum := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, sum_zmod_succ_eq_list]
  simp only [sum_zmod_succ_eq_list]

private def thetaFourListSum (n : ℕ) : ℕ :=
  ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
    let a : ZMod (n + 1) := (i : ℕ)
    if a ^ 3 = 1 ∧ a ≠ 1 then 1 else 0).sum

private lemma thetaCount_four_zmod_succ_eq_list (n : ℕ) [Fact (Nat.Prime (n + 1))] :
    ZMod.thetaCount (n + 1) 4 = thetaFourListSum n := by
  rw [ZMod.thetaCount_four_eq_card_filter (n + 1)]
  have hbij :
      (Finset.univ.filter fun u : (ZMod (n + 1))ˣ ↦ u ^ 3 = 1 ∧ u ≠ 1).card =
        (Finset.univ.filter fun a : ZMod (n + 1) ↦ a ^ 3 = 1 ∧ a ≠ 1).card := by
    refine Finset.card_bij (fun u _ ↦ (u : ZMod (n + 1))) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨by rw [← Units.val_pow_eq_pow_val, hu.1, Units.val_one],
        fun h1 ↦ hu.2 (Units.ext h1)⟩
    · intro _ _ _ _ heq
      exact Units.ext heq
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        have h01 : (0 : ZMod (n + 1)) = 1 := by
          simpa [zero_pow (by decide : 3 ≠ 0)] using ha.1
        exact zero_ne_one h01
      refine ⟨Units.mk0 a ha0, ?_, Units.val_mk0 ha0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Units.ext (by simpa [Units.val_pow_eq_pow_val] using ha.1),
        fun h1 ↦ ha.2 (by simpa using congrArg Units.val h1)⟩
  rw [hbij, Finset.card_filter, thetaFourListSum]
  exact sum_zmod_succ_eq_list n (fun a : ZMod (n + 1) ↦ if a ^ 3 = 1 ∧ a ≠ 1 then 1 else 0)

private def isRawTraceNormPair {p : ℕ} (k : ℕ) (tn : ZMod p × ZMod p) : Prop :=
  tn.1 ≠ 0 ∧ tn.2 ≠ 0 ∧
    redCoeffA k tn.1 tn.2 * tn.1 + redCoeffB k tn.1 tn.2 = 0 ∧
    redCoeffA k tn.1 tn.2 * tn.2 + 1 = 0

private instance instDecidablePredIsRawTraceNormPair {p : ℕ} (k : ℕ) :
    DecidablePred (isRawTraceNormPair (p := p) k) := by
  intro tn
  unfold isRawTraceNormPair
  infer_instance

private def rawListSum (n k : ℕ) : ℕ :=
  ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
    ((List.finRange (n + 1)).map fun j : Fin (n + 1) ↦
      let a : ZMod (n + 1) := (i : ℕ)
      let b : ZMod (n + 1) := (j : ℕ)
      if isRawTraceNormPair k (a, b) then
        threeSqClosedCount (n + 1) (b - (((n + 2) / 2 : ℕ) * a) ^ 2)
      else 0).sum).sum

private lemma eqNineRawCount_eq_rawListSum (n k : ℕ) [Fact (Nat.Prime (n + 1))]
    (hp : Odd (n + 1)) :
    eqNineRawCount (n + 1) k = rawListSum n k := by
  let p := n + 1
  let fib : ZMod p × ZMod p → Finset ℍ[ZMod p] := fun tn ↦
    Finset.univ.filter fun x : ℍ[ZMod p] ↦
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = tn.1 ∧
        Quaternion.normSq x = tn.2
  let pairs := Finset.univ.filter (isRawTraceNormPair (p := p) k)
  have hbiUnion : eqNineRawSet p k = pairs.biUnion fib := by
    ext x
    simp only [mem_eqNineRawSet_iff, pairs, isRawTraceNormPair, fib, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ht, hn, hAB, hAn⟩ ↦ ⟨(_, _), ⟨ht, hn, hAB, hAn⟩, rfl, rfl⟩,
      fun ⟨⟨t, m⟩, ⟨ht, hm, hAB, hAn⟩, htx, hnx⟩ ↦ by subst htx hnx; exact ⟨ht, hm, hAB, hAn⟩⟩
  have hdisj : Set.PairwiseDisjoint (pairs : Set (ZMod p × ZMod p)) fib := by
    intro tn₁ _ tn₂ _ hne
    simp only [fib, Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro x hx1 hx2
    exact hne (Prod.ext (hx1.1.symm.trans hx2.1) (hx1.2.symm.trans hx2.2))
  have hsum :
      eqNineRawCount p k =
        ∑ tn ∈ pairs, threeSqClosedCount p (tn.2 - (((p + 1) / 2 : ℕ) * tn.1) ^ 2) := by
    rw [eqNineRawCount_def, hbiUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun tn _ ↦ ?_
    rw [show (fib tn).card = (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
          xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = tn.2 - (2⁻¹ * tn.1) ^ 2).card from
        card_reducedTrace_eq_and_normSq_eq hp tn.1 tn.2,
      inv_two_eq_half_succ hp, card_three_sq_eq_threeSqClosedCount hp]
  rw [hsum, rawListSum]
  exact sum_filter_zmod_prod_eq_list n (isRawTraceNormPair k)
    (fun tn ↦ threeSqClosedCount (n + 1) (tn.2 - (((n + 2) / 2 : ℕ) * tn.1) ^ 2))

private def isMinTraceNormPair {p : ℕ} (k : ℕ) (tn : ZMod p × ZMod p) : Prop :=
  isRawTraceNormPair k tn ∧
    ∀ m < k, 1 < m →
      ¬ ((powRedPair tn.1 tn.2 (m - 2)).1 = 1 ∧ (powRedPair tn.1 tn.2 (m - 2)).2 = 0)

private instance instDecidablePredIsMinTraceNormPair {p : ℕ} (k : ℕ) :
    DecidablePred (isMinTraceNormPair (p := p) k) := by
  intro tn
  unfold isMinTraceNormPair
  infer_instance

private def minListSum (n k : ℕ) : ℕ :=
  ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
    ((List.finRange (n + 1)).map fun j : Fin (n + 1) ↦
      let a : ZMod (n + 1) := (i : ℕ)
      let b : ZMod (n + 1) := (j : ℕ)
      if isMinTraceNormPair k (a, b) then
        nonScalarThreeSqClosedCount (n + 1) (b - (((n + 2) / 2 : ℕ) * a) ^ 2)
      else 0).sum).sum

private lemma eqNineMinCount_eq_minListSum (n k : ℕ) [Fact (Nat.Prime (n + 1))]
    (hp : Odd (n + 1)) :
    eqNineMinCount (n + 1) k = minListSum n k := by
  classical
  let p := n + 1
  let fib : ZMod p × ZMod p → Finset ℍ[ZMod p] := fun tn ↦
    Finset.univ.filter fun x : ℍ[ZMod p] ↦
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = tn.1 ∧
        Quaternion.normSq x = tn.2 ∧
        ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0)
  let pairs := Finset.univ.filter (isMinTraceNormPair (p := p) k)
  have hbiUnion : eqNineMinSet p k = pairs.biUnion fib := by
    ext x
    simp only [mem_eqNineMinSet_iff, mem_eqNineRawSet_iff, pairs, isMinTraceNormPair,
      isRawTraceNormPair, fib, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨ht, hn, hAB, hAn⟩, hx_range, hmin⟩ ↦ ?_,
      fun ⟨⟨t, m⟩, ⟨⟨ht, hm, hAB, hAn⟩, hmin_tn⟩, htx, hnx, him⟩ ↦ ?_⟩
    · refine ⟨(_, _), ⟨⟨ht, hn, hAB, hAn⟩, fun m hmk hm1 hpairs ↦ ?_⟩, rfl, rfl,
        mt (mem_range_algebraMap_iff_im_eq_zero x).mpr hx_range⟩
      exact hmin m hm1 hmk ((pow_eq_self_iff_powRedPair_of_not_mem_range hm1 hx_range).mpr hpairs)
    · subst htx hnx
      have hx_range : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) :=
        mt (mem_range_algebraMap_iff_im_eq_zero x).mp him
      refine ⟨⟨ht, hm, hAB, hAn⟩, hx_range, fun r hr1 hrk hxr ↦ ?_⟩
      exact hmin_tn r hrk hr1 ((pow_eq_self_iff_powRedPair_of_not_mem_range hr1 hx_range).mp hxr)
  have hdisj : Set.PairwiseDisjoint (pairs : Set (ZMod p × ZMod p)) fib := by
    intro tn₁ _ tn₂ _ hne
    simp only [fib, Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro x hx1 hx2
    exact hne (Prod.ext (hx1.1.symm.trans hx2.1) (hx1.2.1.symm.trans hx2.2.1))
  have hsum :
      (eqNineMinSet p k).card =
        ∑ tn ∈ @Finset.filter (ZMod p × ZMod p) (isMinTraceNormPair k)
            (instDecidablePredIsMinTraceNormPair k) Finset.univ,
          nonScalarThreeSqClosedCount p (tn.2 - (((p + 1) / 2 : ℕ) * tn.1) ^ 2) := by
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hfcongr :
        pairs =
          @Finset.filter (ZMod p × ZMod p) (isMinTraceNormPair k)
            (instDecidablePredIsMinTraceNormPair k) Finset.univ := by
      ext tn
      simp [pairs]
    rw [hfcongr]
    refine Finset.sum_congr rfl fun tn _ ↦ ?_
    exact card_reducedTrace_eq_and_normSq_eq_and_not_mem_range hp tn.1 tn.2
  rw [eqNineMinCount_def, hsum, minListSum]
  exact @sum_filter_zmod_prod_eq_list n (isMinTraceNormPair k)
    (instDecidablePredIsMinTraceNormPair k)
    (fun tn ↦ nonScalarThreeSqClosedCount (n + 1) (tn.2 - (((n + 2) / 2 : ℕ) * tn.1) ^ 2))

/-- Separation at `(p, k) = (7, 4)`: the sum
`thetaCount 7 4 * (7 * (7 + 1)) + psiCount 7 4 + eqNineRawCount 7 4` omitting scalar elements
evaluates to `280` (with `eqNineMinCount 7 4 = 168 = eqNineRawCount 7 4`), whereas
`kPotentCount 7 4 = 282` due to the two scalar `4`-potent elements in `(ZMod 7)ˣ` of order `3`. -/
theorem thm21_missing_scalar_counterexample :
    ZMod.thetaCount 7 4 * (7 * (7 + 1)) + ZMod.psiCount 7 4 + eqNineRawCount 7 4 = 280 ∧
      eqNineMinCount 7 4 = 168 ∧
      eqNineRawCount 7 4 = 168 ∧
      Quaternion.kPotentCount 7 4 = 282 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp7 : Odd 7 := by decide
  have htheta : ZMod.thetaCount 7 4 = 2 := by
    rw [thetaCount_four_zmod_succ_eq_list 6]
    decide
  have hpsi : ZMod.psiCount 7 4 = 0 :=
    ZMod.psiCount_eq_zero_of_even hp7 (by decide : Even 4)
  have hraw : eqNineRawCount 7 4 = 168 := by
    rw [eqNineRawCount_eq_rawListSum 6 4 hp7]
    decide
  have hmin : eqNineMinCount 7 4 = 168 := by
    rw [eqNineMinCount_eq_eqNineRawCount_of_prime (by decide : 4 ≤ 4) Nat.prime_three (by decide)]
    exact hraw
  have hkp : Quaternion.kPotentCount 7 4 = 282 := by
    rw [kPotentCount_eq_general 7 hp7 (by decide : 4 ≤ 4), htheta, hpsi, hmin]
    norm_num
  refine ⟨?_, hmin, hraw, hkp⟩
  rw [htheta, hpsi, hraw]

/-- Separation at `(p, k) = (3, 4)` when `p ∣ (k - 1)`: `eqNineRawCount 3 4 = 9` includes the
scalar identity `1 : ℍ[ZMod 3]`, whereas `eqNineMinCount 3 4 = 8`. -/
theorem thm21_raw_eqNine_three_four_counterexample :
    eqNineRawCount 3 4 = 9 ∧ eqNineMinCount 3 4 = 8 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp3 : Odd 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [eqNineRawCount_eq_rawListSum 2 4 hp3]
    decide
  · rw [eqNineMinCount_eq_minListSum 2 4 hp3]
    decide

/-- Separation at `(p, k) = (7, 7)` when `k - 1 = 6` is composite: `eqNineRawCount 7 7 = 672`
includes non-scalar `4`-potent elements (`x ^ 3 = 1`), whereas `eqNineMinCount 7 7 = 504`. -/
theorem thm21_raw_eqNine_seven_seven_counterexample :
    eqNineRawCount 7 7 = 672 ∧ eqNineMinCount 7 7 = 504 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp7 : Odd 7 := by decide
  refine ⟨?_, ?_⟩
  · rw [eqNineRawCount_eq_rawListSum 6 7 hp7]
    decide
  · rw [eqNineMinCount_eq_minListSum 6 7 hp7]
    decide

/-- At `(p, k) = (3, 7)`, `ℍ[ZMod 3]` has exactly `8` elements that are `7`-potent, and
`ZMod.thetaCount 3 7 = 0` (so all `8` have nonzero norm). -/
theorem kPotentCount_three_seven_eq_eight :
    Quaternion.kPotentCount 3 7 = 8 ∧ ZMod.thetaCount 3 7 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp3 : Odd 3 := by decide
  have hcard3 : Fintype.card (ZMod 3)ˣ = 2 := ZMod.card_units 3
  have htheta : ZMod.thetaCount 3 7 = 0 := by
    rw [ZMod.thetaCount_eq_card_filter 3 (by decide : 1 < 7), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro u _ hord
    have hdvd : orderOf u ∣ Fintype.card (ZMod 3)ˣ := orderOf_dvd_card
    rw [hcard3, hord] at hdvd
    omega
  have hpure_empty : ZMod.pureKPotentNormSet 3 7 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    obtain ⟨u, _, hord⟩ :=
      (ZMod.mem_pureKPotentNormSet_iff_orderOf hp3 (by decide : Odd 7) (by decide : 3 ≤ 7)).mp hα
    have hdvd : orderOf u ∣ Fintype.card (ZMod 3)ˣ := orderOf_dvd_card
    rw [hcard3, hord] at hdvd
    omega
  have hpsi : ZMod.psiCount 3 7 = 0 := by
    classical
    rw [ZMod.psiCount_def, ZMod.gammaCount_def, ZMod.deltaCount_def, hpure_empty]
    simp
  have hmin : eqNineMinCount 3 7 = 8 := by
    rw [eqNineMinCount_eq_minListSum 2 7 hp3]
    decide
  refine ⟨?_, htheta⟩
  rw [kPotentCount_eq_general 3 hp3 (by decide : 4 ≤ 7), htheta, hpsi, hmin]
  norm_num

end ConcreteBenchmarks

end Quaternion

end Papers.arxiv_2412_02652

end
