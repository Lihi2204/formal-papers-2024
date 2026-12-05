module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, Gábor Somlai, "Degree gap of
   polynomials of small range sum", arXiv:2409.16437, https://arxiv.org/abs/2409.16437. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16437.RangeSum

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Benchmark Constructions, Small-Prime Examples, and Cubic-Residue Families

This module formalizes under standard Lean axioms the explicit constructions of polynomials over
prime fields $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ whose integer range sum equals $p$, covering
the degree-$(p - 1)/2$ Lovász–Schrijver benchmark polynomials, the small-prime degree-$(p + 1)/2$
witnesses, and the degree-$2(p - 1)/3$ families for primes $p \equiv 1 \pmod{3}$, together with
counterexamples and repaired statements for the Section 4 typographical discrepancies.

## Main declarations

- `Papers.arxiv_2409_16437.lovaszSchrijverPoly1`,
  `Papers.arxiv_2409_16437.lovaszSchrijverPoly2`,
  `Papers.arxiv_2409_16437.natDegree_lovaszSchrijverPoly1`,
  `Papers.arxiv_2409_16437.rangeSum_lovaszSchrijverPoly1`,
  `Papers.arxiv_2409_16437.natDegree_lovaszSchrijverPoly2`,
  `Papers.arxiv_2409_16437.rangeSum_lovaszSchrijverPoly2`,
  `Papers.arxiv_2409_16437.lovaszSchrijverPoly1_comp_linear_ne_lovaszSchrijverPoly2`: the two
  Lovász–Schrijver benchmark polynomials $x^{(p-1)/2} + 1$ and $\frac{p+1}{2}(x^{(p-1)/2} + 1)$ of
  degree $(p - 1)/2$ and range sum $p$ for odd primes $p$, and affine inequivalence for $p \ge 5$.
- `Papers.arxiv_2409_16437.smallPrimePoly5`, `Papers.arxiv_2409_16437.smallPrimePoly7`,
  `Papers.arxiv_2409_16437.smallPrimePoly11`, `Papers.arxiv_2409_16437.smallPrimePoly19`,
  `Papers.arxiv_2409_16437.listedPoly13`,
  `Papers.arxiv_2409_16437.rangeSum_C_mul_listedPoly13_ne_thirteen`,
  `Papers.arxiv_2409_16437.repairedPoly13`: explicit degree-$(p + 1)/2$ polynomials for
  $p \in \{5, 7, 11, 13, 19\}$, including the disproof (`rangeSum = 26 ≠ 13`, and `≠ 13` for all
  scalar multiples) of the printed $p = 13$ formula and the repaired degree-$7$ `repairedPoly13`.
- `Papers.arxiv_2409_16437.cubicTypoPoly`,
  `Papers.arxiv_2409_16437.rangeSum_cubicTypoPoly_seven`,
  `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicTypoPoly_seven_ne`,
  `Papers.arxiv_2409_16437.rangeSum_literalMixedTypo_seven_ne`,
  `Papers.arxiv_2409_16437.rangeSum_factoredMixedTypo_seven_ne`: counterexamples at $p = 7$
  demonstrating that the literal printed exponent $(p - 1)/3$ on the third term in Section 4 gives
  degree $\le (p - 1)/3$ and range sum $\ne p$.
- `Papers.arxiv_2409_16437.cubicResiduePoly`,
  `Papers.arxiv_2409_16437.natDegree_cubicResiduePoly`,
  `Papers.arxiv_2409_16437.rangeSum_cubicResiduePoly`,
  `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_one`,
  `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_two`,
  `Papers.arxiv_2409_16437.mixedCubicQuadPoly`,
  `Papers.arxiv_2409_16437.natDegree_mixedCubicQuadPoly`,
  `Papers.arxiv_2409_16437.rangeSum_mixedCubicQuadPoly`,
  `Papers.arxiv_2409_16437.coeff_half_pred_mixedCubicQuadPoly_ne_zero`,
  `Papers.arxiv_2409_16437.exists_nontrivial_cubeRoot_and_three_divisors`,
  `Papers.arxiv_2409_16437.prime_lt_rangeSum_of_X_pow_half_pred_sub_one_dvd`: repaired general
  families $1 + \alpha x^{(p-1)/3} + \alpha^2 x^{2(p-1)/3}$ (with $\alpha^3 = 1$), their scalar
  multiples by $c_1 \equiv 3^{-1}$ and $c_2 \equiv 2 \cdot 3^{-1} \pmod{p}$, the mixed
  degree-$2(p - 1)/3$ family for every prime $p \equiv 1 \pmod{3}$, joint non-vacuity witness, and
  the `p < rangeSum f` exclusion (`p ≥ 11`) when $x^{(p-1)/2} - 1 \mid f$.

## Source correspondence

- Section 1, p. 1, line 130 (`lovaszSchrijverPoly1`, `lovaszSchrijverPoly2`): benchmark
  polynomials $x^{(p-1)/2} + 1$ and $\frac{p+1}{2}(x^{(p-1)/2} + 1)$ of degree $(p - 1)/2$ and
  range sum $p$.
- Section 1, p. 2, lines 176–178 & Section 4, p. 6, lines 506–514 (`smallPrimePoly5`,
  `smallPrimePoly7`, `smallPrimePoly11`, `listedPoly13`, `repairedPoly13`, `smallPrimePoly19`):
  small-prime degree-$(p + 1)/2$ examples.
- Section 1, p. 2, line 178 & Section 4, p. 6, lines 517–523 (`cubicTypoPoly`,
  `cubicResiduePoly`, `mixedCubicQuadPoly`): degree-$2(p - 1)/3$ constructions for primes
  $p = 3k + 1$.

## Formalization notes

1. `main.tex:513`: `listedPoly13` has degree $7$ (`natDegree_listedPoly13`) but range sum
   $26 = 2p \ne 13$ (`rangeSum_listedPoly13`, `rangeSum_C_mul_listedPoly13_ne_thirteen`);
   `repairedPoly13` restores degree $7$ and range sum $13$.
2. `main.tex:518` and `main.tex:523` (cf. `main.tex:178`): the third term repeats exponent
   $(p - 1)/3$ instead of $2(p - 1)/3$, refuted at $p = 7$ by `rangeSum_cubicTypoPoly_seven`,
   `rangeSum_C_mul_cubicTypoPoly_seven_ne`, `rangeSum_literalMixedTypo_seven_ne`, and
   `rangeSum_factoredMixedTypo_seven_ne`, and repaired for all $p \equiv 1 \pmod 3$ by
   `cubicResiduePoly` and `mixedCubicQuadPoly`.
-/

public section

namespace Papers.arxiv_2409_16437

/-! ### Lovász–Schrijver degree-`(p - 1) / 2` benchmark polynomials -/

/-- The first Lovász–Schrijver benchmark polynomial $x^{(p - 1)/2} + 1$ over `ZMod p`. -/
noncomputable def lovaszSchrijverPoly1 (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ ((p - 1) / 2) + 1

/-- Definitional unfolding of `lovaszSchrijverPoly1`. -/
theorem lovaszSchrijverPoly1_def (p : ℕ) :
    lovaszSchrijverPoly1 p = Polynomial.X ^ ((p - 1) / 2) + 1 := by
  rfl

/-- The second Lovász–Schrijver benchmark polynomial $\frac{p + 1}{2}(x^{(p - 1)/2} + 1)$ over
`ZMod p`. -/
noncomputable def lovaszSchrijverPoly2 (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.C (((p + 1) / 2 : ℕ) : ZMod p) * (Polynomial.X ^ ((p - 1) / 2) + 1)

/-- Definitional unfolding of `lovaszSchrijverPoly2`. -/
theorem lovaszSchrijverPoly2_def (p : ℕ) :
    lovaszSchrijverPoly2 p =
      Polynomial.C (((p + 1) / 2 : ℕ) : ZMod p) * (Polynomial.X ^ ((p - 1) / 2) + 1) := by
  rfl

private lemma odd_prime_facts {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    p % 2 = 1 ∧ 3 ≤ p ∧ 1 ≤ (p - 1) / 2 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact ⟨hp_odd, by omega, by omega⟩

private lemma half_succ_cast_eq_inv_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (((p + 1) / 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ ∧ (2 : ZMod p) ≠ 0 := by
  obtain ⟨hp_odd, hp3, _⟩ := odd_prime_facts hp
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨?_, htwo_ne⟩
  apply mul_left_cancel₀ htwo_ne
  rw [mul_inv_cancel₀ htwo_ne, show (2 : ZMod p) = (2 : ℕ) by norm_num, ← Nat.cast_mul,
    show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

/-- For every odd prime `p` (`p ≠ 2`), `lovaszSchrijverPoly1 p` has degree `(p - 1) / 2`. -/
theorem natDegree_lovaszSchrijverPoly1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (lovaszSchrijverPoly1 p).natDegree = (p - 1) / 2 := by
  obtain ⟨_, _, hdeg_pos⟩ := odd_prime_facts hp
  rw [lovaszSchrijverPoly1_def]
  have hlt : (1 : Polynomial (ZMod p)).natDegree <
      (Polynomial.X ^ ((p - 1) / 2) : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    exact hdeg_pos
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Disjoint union decomposition of `Finset.univ.erase 0` into quadratic residues and quadratic
nonresidues in `ZMod p`. -/
private lemma quadraticChar_partition (p : ℕ) [Fact p.Prime] :
    Disjoint
      (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1)
      (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1) ∧
    (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1) ∪
      (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1) =
      Finset.univ.erase 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    linarith [hx₁.2.2, hx₂.2.2]
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases quadraticChar_dichotomy hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩

/-- Partition of `ZMod p` for odd prime `p` into `{0}`, quadratic residues, and quadratic
nonresidues via `quadraticChar`. -/
private lemma card_quadraticChar_fibers {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1).card =
      (p - 1) / 2 ∧
    (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1).card =
      (p - 1) / 2 := by
  obtain ⟨hp_odd, hp3, _⟩ := odd_prime_facts hp
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨hdisj, hunion⟩ := quadraticChar_partition p
  let S₁ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1
  let S₂ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1
  have hcard_union : S₁.card + S₂.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsum_zero : (∑ x : ZMod p, quadraticChar (ZMod p) x) = 0 :=
    quadraticChar_sum_zero hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero, zero_add,
    ← hunion, Finset.sum_union hdisj] at hsum_zero
  have hsum₁ : (∑ x ∈ S₁, quadraticChar (ZMod p) x) = (S₁.card : ℤ) := by
    have hcongr : ∀ x ∈ S₁, quadraticChar (ZMod p) x = 1 := fun x hx ↦
      (Finset.mem_filter.mp hx).2.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum₂ : (∑ x ∈ S₂, quadraticChar (ZMod p) x) = -(S₂.card : ℤ) := by
    have hcongr : ∀ x ∈ S₂, quadraticChar (ZMod p) x = -1 := fun x hx ↦
      (Finset.mem_filter.mp hx).2.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcards_eq : (S₁.card : ℤ) = (S₂.card : ℤ) := by linarith [hsum_zero, hsum₁, hsum₂]
  have hcards_nat : S₁.card = S₂.card := Int.ofNat.inj hcards_eq
  change S₁.card = (p - 1) / 2 ∧ S₂.card = (p - 1) / 2
  omega

private lemma pow_half_pred_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : ZMod p) :
    x ^ ((p - 1) / 2) = (quadraticChar (ZMod p) x : ZMod p) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hdiv : Fintype.card (ZMod p) / 2 = (p - 1) / 2 := by
    obtain ⟨_, _, _⟩ := odd_prime_facts hp
    rw [ZMod.card]
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two' hchar x, hdiv]

/-- For every odd prime `p` (`p ≠ 2`), `lovaszSchrijverPoly1 p` has integer range sum `p`. -/
theorem rangeSum_lovaszSchrijverPoly1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    rangeSum (lovaszSchrijverPoly1 p) = p := by
  obtain ⟨hp_odd, hp3, hdeg_pos⟩ := odd_prime_facts hp
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  obtain ⟨hcard₁, _⟩ := card_quadraticChar_fibers hp
  obtain ⟨hdisj, hunion⟩ := quadraticChar_partition p
  let S₁ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1
  let S₂ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1
  rw [rangeSum_def, lovaszSchrijverPoly1_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ← hunion,
    Finset.sum_union hdisj]
  have h0 : (((Polynomial.X ^ ((p - 1) / 2) + 1 : Polynomial (ZMod p)).eval 0).val) = 1 := by
    simp [zero_pow (by omega : (p - 1) / 2 ≠ 0), ZMod.val_one]
  have hval₁ : ∀ x ∈ S₁,
      (((Polynomial.X ^ ((p - 1) / 2) + 1 : Polynomial (ZMod p)).eval x).val) = 2 := by
    intro x hx
    have hq : quadraticChar (ZMod p) x = 1 := (Finset.mem_filter.mp hx).2.2
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      pow_half_pred_eq_quadraticChar hp x, hq, Int.cast_one]
    rw [show (1 + 1 : ZMod p) = (2 : ℕ) by norm_num, ZMod.val_natCast_of_lt (by omega)]
  have hval₂ : ∀ x ∈ S₂,
      (((Polynomial.X ^ ((p - 1) / 2) + 1 : Polynomial (ZMod p)).eval x).val) = 0 := by
    intro x hx
    have hq : quadraticChar (ZMod p) x = -1 := (Finset.mem_filter.mp hx).2.2
    simp [pow_half_pred_eq_quadraticChar hp x, hq]
  rw [h0, Finset.sum_congr rfl hval₁, Finset.sum_congr rfl hval₂, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hcard₁]
  omega

/-- For every odd prime `p` (`p ≠ 2`), `lovaszSchrijverPoly2 p` has degree `(p - 1) / 2`. -/
theorem natDegree_lovaszSchrijverPoly2 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (lovaszSchrijverPoly2 p).natDegree = (p - 1) / 2 := by
  obtain ⟨hc_eq, htwo_ne⟩ := half_succ_cast_eq_inv_two hp
  have hc_ne : (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [hc_eq]
    exact inv_ne_zero htwo_ne
  rw [lovaszSchrijverPoly2_def, ← lovaszSchrijverPoly1_def,
    Polynomial.natDegree_C_mul hc_ne, natDegree_lovaszSchrijverPoly1 hp]

/-- For every odd prime `p` (`p ≠ 2`), `lovaszSchrijverPoly2 p` has integer range sum `p`. -/
theorem rangeSum_lovaszSchrijverPoly2 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    rangeSum (lovaszSchrijverPoly2 p) = p := by
  obtain ⟨hp_odd, hp3, hdeg_pos⟩ := odd_prime_facts hp
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  obtain ⟨hc_eq, htwo_ne⟩ := half_succ_cast_eq_inv_two hp
  obtain ⟨hcard₁, _⟩ := card_quadraticChar_fibers hp
  obtain ⟨hdisj, hunion⟩ := quadraticChar_partition p
  let S₁ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1
  let S₂ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1
  rw [rangeSum_def, lovaszSchrijverPoly2_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ← hunion,
    Finset.sum_union hdisj]
  have h0 : (((Polynomial.C (((p + 1) / 2 : ℕ) : ZMod p) *
      (Polynomial.X ^ ((p - 1) / 2) + 1)).eval 0).val) = (p + 1) / 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, zero_pow (by omega : (p - 1) / 2 ≠ 0), zero_add,
      mul_one]
    exact ZMod.val_natCast_of_lt (by omega)
  have hval₁ : ∀ x ∈ S₁, (((Polynomial.C (((p + 1) / 2 : ℕ) : ZMod p) *
      (Polynomial.X ^ ((p - 1) / 2) + 1)).eval x).val) = 1 := by
    intro x hx
    have hq : quadraticChar (ZMod p) x = 1 := (Finset.mem_filter.mp hx).2.2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, pow_half_pred_eq_quadraticChar hp x, hq,
      Int.cast_one, hc_eq, show (1 + 1 : ZMod p) = 2 by norm_num, inv_mul_cancel₀ htwo_ne,
      ZMod.val_one]
  have hval₂ : ∀ x ∈ S₂, (((Polynomial.C (((p + 1) / 2 : ℕ) : ZMod p) *
      (Polynomial.X ^ ((p - 1) / 2) + 1)).eval x).val) = 0 := by
    intro x hx
    have hq : quadraticChar (ZMod p) x = -1 := (Finset.mem_filter.mp hx).2.2
    simp [pow_half_pred_eq_quadraticChar hp x, hq]
  rw [h0, Finset.sum_congr rfl hval₁, Finset.sum_congr rfl hval₂, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, hcard₁]
  omega

/-- Refutation of Somlai's original affine-uniqueness conjecture (`main.tex` line 130): for every
prime `p ≥ 5` and all `a, b ∈ ZMod p`, `lovaszSchrijverPoly2 p` is not of the form
`(lovaszSchrijverPoly1 p).comp (C a * X + C b)`. -/
theorem lovaszSchrijverPoly1_comp_linear_ne_lovaszSchrijverPoly2 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (a b : ZMod p) :
    (lovaszSchrijverPoly1 p).comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠
      lovaszSchrijverPoly2 p := by
  have hp_ne2 : p ≠ 2 := by omega
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  obtain ⟨_, _, hdeg_pos⟩ := odd_prime_facts hp_ne2
  intro heq
  have heval := congrArg (fun q : Polynomial (ZMod p) ↦ (q.eval 0).val) heq
  have hrhs : ((lovaszSchrijverPoly2 p).eval 0).val = (p + 1) / 2 := by
    rw [lovaszSchrijverPoly2_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, zero_pow (by omega : (p - 1) / 2 ≠ 0), zero_add,
      mul_one]
    exact ZMod.val_natCast_of_lt (by omega)
  have hlhs_le :
      (((lovaszSchrijverPoly1 p).comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).eval 0).val
        ≤ 2 := by
    rw [lovaszSchrijverPoly1_def]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, mul_zero, zero_add,
      pow_half_pred_eq_quadraticChar hp_ne2 b]
    by_cases hb0 : b = 0
    · simp [hb0, ZMod.val_one]
    · rcases quadraticChar_dichotomy hb0 with hq1 | hqm1
      · simp only [hq1, Int.cast_one]
        rw [show (1 + 1 : ZMod p) = (2 : ℕ) by norm_num, ZMod.val_natCast_of_lt (by omega)]
      · simp [hqm1]
  rw [hrhs] at heval
  omega

/-! ### Small-prime degree-`(p + 1) / 2` constructions and `p = 13` errata -/

/-- Helper to compute the degree of `f * (X - C a)` over a domain. -/
private lemma natDegree_mul_X_sub_C' {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f ≠ 0) (a : R) :
    (f * (Polynomial.X - Polynomial.C a)).natDegree = f.natDegree + 1 :=
  (Polynomial.natDegree_mul hf (Polynomial.X_sub_C_ne_zero a)).trans
    (by rw [Polynomial.natDegree_X_sub_C])

/-- Helper for nonvanishing of `f * (X - C a)` over a domain. -/
private lemma mul_X_sub_C_ne_zero' {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f ≠ 0) (a : R) :
    f * (Polynomial.X - Polynomial.C a) ≠ 0 :=
  mul_ne_zero hf (Polynomial.X_sub_C_ne_zero a)

/-- Helper to compute the degree of `f * (C a - X)` over a domain. -/
private lemma natDegree_mul_C_sub_X' {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f ≠ 0) (a : R) :
    (f * (Polynomial.C a - Polynomial.X)).natDegree = f.natDegree + 1 := by
  have hneg : Polynomial.C a - Polynomial.X = -(Polynomial.X - Polynomial.C a) := by ring
  rw [hneg, mul_neg, Polynomial.natDegree_neg, natDegree_mul_X_sub_C' hf a]

/-- Helper for nonvanishing of `f * (C a - X)` over a domain. -/
private lemma mul_C_sub_X_ne_zero' {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f ≠ 0) (a : R) :
    f * (Polynomial.C a - Polynomial.X) ≠ 0 := by
  have hneg : Polynomial.C a - Polynomial.X = -(Polynomial.X - Polynomial.C a) := by ring
  rw [hneg, mul_neg, neg_ne_zero]
  exact mul_X_sub_C_ne_zero' hf a

/-- Degree-`3` polynomial $x(x - 1)(x - 2)$ over `ZMod 5` with range sum `5`. -/
noncomputable def smallPrimePoly5 : Polynomial (ZMod 5) :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)

/-- Definitional unfolding of `smallPrimePoly5`. -/
theorem smallPrimePoly5_def :
    smallPrimePoly5 = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  rfl

/-- `smallPrimePoly5` has degree `(5 + 1) / 2 = 3`. -/
@[simp]
theorem natDegree_smallPrimePoly5 : smallPrimePoly5.natDegree = (5 + 1) / 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [smallPrimePoly5_def]
  simp only [← Polynomial.C_1, ← Polynomial.C_ofNat]
  have h0 : (Polynomial.X : Polynomial (ZMod 5)) ≠ 0 := Polynomial.X_ne_zero
  have h1 := mul_X_sub_C_ne_zero' h0 1
  rw [natDegree_mul_X_sub_C' h1 2, natDegree_mul_X_sub_C' h0 1, Polynomial.natDegree_X]

/-- `smallPrimePoly5` has integer range sum `5`. -/
@[simp]
theorem rangeSum_smallPrimePoly5 : rangeSum smallPrimePoly5 = 5 := by
  rw [rangeSum_def, smallPrimePoly5_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  decide

/-- Intended-domain check: `smallPrimePoly5` has `3` distinct roots in `ZMod 5`. -/
theorem card_rootFinset_smallPrimePoly5 : (rootFinset smallPrimePoly5).card = 3 := by
  rw [rootFinset_def, smallPrimePoly5_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  decide

/-- Intended-domain check: `excessMultiset smallPrimePoly5` has total cardinality `3`. -/
theorem card_excessMultiset_smallPrimePoly5 : (excessMultiset smallPrimePoly5).card = 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [card_excessMultiset_eq_card_rootFinset rangeSum_smallPrimePoly5,
    card_rootFinset_smallPrimePoly5]

/-- Degree-`4` polynomial $x(x - 1)(x - 2)(x - 3)$ over `ZMod 7` with range sum `7`. -/
noncomputable def smallPrimePoly7 : Polynomial (ZMod 7) :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3)

/-- Definitional unfolding of `smallPrimePoly7`. -/
theorem smallPrimePoly7_def :
    smallPrimePoly7 =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) := by
  rfl

/-- `smallPrimePoly7` has degree `(7 + 1) / 2 = 4`. -/
@[simp]
theorem natDegree_smallPrimePoly7 : smallPrimePoly7.natDegree = (7 + 1) / 2 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [smallPrimePoly7_def]
  simp only [← Polynomial.C_1, ← Polynomial.C_ofNat]
  have h0 : (Polynomial.X : Polynomial (ZMod 7)) ≠ 0 := Polynomial.X_ne_zero
  have h1 := mul_X_sub_C_ne_zero' h0 1
  have h2 := mul_X_sub_C_ne_zero' h1 2
  rw [natDegree_mul_X_sub_C' h2 3, natDegree_mul_X_sub_C' h1 2,
    natDegree_mul_X_sub_C' h0 1, Polynomial.natDegree_X]

/-- `smallPrimePoly7` has integer range sum `7`. -/
@[simp]
theorem rangeSum_smallPrimePoly7 : rangeSum smallPrimePoly7 = 7 := by
  rw [rangeSum_def, smallPrimePoly7_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  decide

/-- Degree-`6` polynomial $2x(x - 1)(x - 3)(x - 5)(x - 7)(x - 9)$ over `ZMod 11` with range sum
`11`. -/
noncomputable def smallPrimePoly11 : Polynomial (ZMod 11) :=
  2 * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) * (Polynomial.X - 5) *
    (Polynomial.X - 7) * (Polynomial.X - 9)

/-- Definitional unfolding of `smallPrimePoly11`. -/
theorem smallPrimePoly11_def :
    smallPrimePoly11 =
      2 * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) * (Polynomial.X - 5) *
        (Polynomial.X - 7) * (Polynomial.X - 9) := by
  rfl

/-- `smallPrimePoly11` has degree `(11 + 1) / 2 = 6`. -/
@[simp]
theorem natDegree_smallPrimePoly11 : smallPrimePoly11.natDegree = (11 + 1) / 2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [smallPrimePoly11_def]
  simp only [← Polynomial.C_1, ← Polynomial.C_ofNat]
  have hc : (2 : ZMod 11) ≠ 0 := by decide
  have h0 : (Polynomial.C (2 : ZMod 11) * Polynomial.X) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Polynomial.X_ne_zero
  have h1 := mul_X_sub_C_ne_zero' h0 1
  have h2 := mul_X_sub_C_ne_zero' h1 3
  have h3 := mul_X_sub_C_ne_zero' h2 5
  have h4 := mul_X_sub_C_ne_zero' h3 7
  rw [natDegree_mul_X_sub_C' h4 9, natDegree_mul_X_sub_C' h3 7,
    natDegree_mul_X_sub_C' h2 5, natDegree_mul_X_sub_C' h1 3,
    natDegree_mul_X_sub_C' h0 1, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]

/-- `smallPrimePoly11` has integer range sum `11`. -/
@[simp]
theorem rangeSum_smallPrimePoly11 : rangeSum smallPrimePoly11 = 11 := by
  rw [rangeSum_def, smallPrimePoly11_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  decide

/-- The polynomial $x(2 - x)(4 - x)(6 - x)(7 - x)(8 - x)(10 - x)$ printed in the source list of
small-prime examples for `p = 13`. -/
noncomputable def listedPoly13 : Polynomial (ZMod 13) :=
  Polynomial.X * (2 - Polynomial.X) * (4 - Polynomial.X) * (6 - Polynomial.X) *
    (7 - Polynomial.X) * (8 - Polynomial.X) * (10 - Polynomial.X)

/-- Definitional unfolding of `listedPoly13`. -/
theorem listedPoly13_def :
    listedPoly13 =
      Polynomial.X * (2 - Polynomial.X) * (4 - Polynomial.X) * (6 - Polynomial.X) *
        (7 - Polynomial.X) * (8 - Polynomial.X) * (10 - Polynomial.X) := by
  rfl

/-- `listedPoly13` has degree `(13 + 1) / 2 = 7`. -/
theorem natDegree_listedPoly13 : listedPoly13.natDegree = (13 + 1) / 2 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [listedPoly13_def]
  simp only [← Polynomial.C_ofNat]
  have h0 : (Polynomial.X : Polynomial (ZMod 13)) ≠ 0 := Polynomial.X_ne_zero
  have h1 := mul_C_sub_X_ne_zero' h0 2
  have h2 := mul_C_sub_X_ne_zero' h1 4
  have h3 := mul_C_sub_X_ne_zero' h2 6
  have h4 := mul_C_sub_X_ne_zero' h3 7
  have h5 := mul_C_sub_X_ne_zero' h4 8
  rw [natDegree_mul_C_sub_X' h5 10, natDegree_mul_C_sub_X' h4 8,
    natDegree_mul_C_sub_X' h3 7, natDegree_mul_C_sub_X' h2 6,
    natDegree_mul_C_sub_X' h1 4, natDegree_mul_C_sub_X' h0 2, Polynomial.natDegree_X]

/-- Errata counterexample: the polynomial printed for `p = 13` has range sum `26` rather than `13`.
-/
theorem rangeSum_listedPoly13 : rangeSum listedPoly13 = 26 := by
  rw [rangeSum_def, listedPoly13_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat]
  decide

/-- `listedPoly13` does not have integer range sum `13`. -/
theorem rangeSum_listedPoly13_ne_thirteen : rangeSum listedPoly13 ≠ 13 := by
  rw [rangeSum_listedPoly13]
  decide

/-- No scalar multiple `C c * listedPoly13` over `ZMod 13` has integer range sum `13`. -/
theorem rangeSum_C_mul_listedPoly13_ne_thirteen (c : ZMod 13) :
    rangeSum (Polynomial.C c * listedPoly13) ≠ 13 := by
  rw [rangeSum_def, listedPoly13_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  fin_cases c <;> decide

/-- Repaired degree-`7` polynomial $4x(x - 2)(x - 4)(x - 5)(x - 6)(x - 7)(x - 8)$ over `ZMod 13`
having integer range sum `13`. -/
noncomputable def repairedPoly13 : Polynomial (ZMod 13) :=
  4 * Polynomial.X * (Polynomial.X - 2) * (Polynomial.X - 4) * (Polynomial.X - 5) *
    (Polynomial.X - 6) * (Polynomial.X - 7) * (Polynomial.X - 8)

/-- Definitional unfolding of `repairedPoly13`. -/
theorem repairedPoly13_def :
    repairedPoly13 =
      4 * Polynomial.X * (Polynomial.X - 2) * (Polynomial.X - 4) * (Polynomial.X - 5) *
        (Polynomial.X - 6) * (Polynomial.X - 7) * (Polynomial.X - 8) := by
  rfl

/-- `repairedPoly13` has degree `(13 + 1) / 2 = 7`. -/
@[simp]
theorem natDegree_repairedPoly13 : repairedPoly13.natDegree = (13 + 1) / 2 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [repairedPoly13_def]
  simp only [← Polynomial.C_ofNat]
  have hc : (4 : ZMod 13) ≠ 0 := by decide
  have h0 : (Polynomial.C (4 : ZMod 13) * Polynomial.X) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Polynomial.X_ne_zero
  have h1 := mul_X_sub_C_ne_zero' h0 2
  have h2 := mul_X_sub_C_ne_zero' h1 4
  have h3 := mul_X_sub_C_ne_zero' h2 5
  have h4 := mul_X_sub_C_ne_zero' h3 6
  have h5 := mul_X_sub_C_ne_zero' h4 7
  rw [natDegree_mul_X_sub_C' h5 8, natDegree_mul_X_sub_C' h4 7,
    natDegree_mul_X_sub_C' h3 6, natDegree_mul_X_sub_C' h2 5,
    natDegree_mul_X_sub_C' h1 4, natDegree_mul_X_sub_C' h0 2,
    Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]

/-- `repairedPoly13` has integer range sum `13`. -/
@[simp]
theorem rangeSum_repairedPoly13 : rangeSum repairedPoly13 = 13 := by
  rw [rangeSum_def, repairedPoly13_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat]
  decide

/-- Additional small-prime witness for `p = 19`: degree-`10` polynomial
$2x(x - 1)(x - 2)(x - 3)(x - 4)(x - 5)(x - 9)(x - 11)(x - 13)(x - 15)$ over `ZMod 19` with range
sum `19`. -/
noncomputable def smallPrimePoly19 : Polynomial (ZMod 19) :=
  2 * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) *
    (Polynomial.X - 4) * (Polynomial.X - 5) * (Polynomial.X - 9) * (Polynomial.X - 11) *
    (Polynomial.X - 13) * (Polynomial.X - 15)

/-- Definitional unfolding of `smallPrimePoly19`. -/
theorem smallPrimePoly19_def :
    smallPrimePoly19 =
      2 * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) *
        (Polynomial.X - 4) * (Polynomial.X - 5) * (Polynomial.X - 9) * (Polynomial.X - 11) *
        (Polynomial.X - 13) * (Polynomial.X - 15) := by
  rfl

/-- `smallPrimePoly19` has degree `(19 + 1) / 2 = 10`. -/
@[simp]
theorem natDegree_smallPrimePoly19 : smallPrimePoly19.natDegree = (19 + 1) / 2 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [smallPrimePoly19_def]
  simp only [← Polynomial.C_1, ← Polynomial.C_ofNat]
  have hc : (2 : ZMod 19) ≠ 0 := by decide
  have h0 : (Polynomial.C (2 : ZMod 19) * Polynomial.X) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Polynomial.X_ne_zero
  have h1 := mul_X_sub_C_ne_zero' h0 1
  have h2 := mul_X_sub_C_ne_zero' h1 2
  have h3 := mul_X_sub_C_ne_zero' h2 3
  have h4 := mul_X_sub_C_ne_zero' h3 4
  have h5 := mul_X_sub_C_ne_zero' h4 5
  have h6 := mul_X_sub_C_ne_zero' h5 9
  have h7 := mul_X_sub_C_ne_zero' h6 11
  have h8 := mul_X_sub_C_ne_zero' h7 13
  rw [natDegree_mul_X_sub_C' h8 15, natDegree_mul_X_sub_C' h7 13,
    natDegree_mul_X_sub_C' h6 11, natDegree_mul_X_sub_C' h5 9,
    natDegree_mul_X_sub_C' h4 5, natDegree_mul_X_sub_C' h3 4,
    natDegree_mul_X_sub_C' h2 3, natDegree_mul_X_sub_C' h1 2,
    natDegree_mul_X_sub_C' h0 1, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]

/-- `smallPrimePoly19` has integer range sum `19`. -/
@[simp]
theorem rangeSum_smallPrimePoly19 : rangeSum smallPrimePoly19 = 19 := by
  rw [rangeSum_def, smallPrimePoly19_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  decide

/-! ### Errata counterexamples at `p = 7` for the literal printed exponent `(p - 1) / 3` -/

/-- The literal polynomial $1 + \alpha x^{(p - 1)/3} + \alpha^2 x^{(p - 1)/3}$ with repeated
exponent `(p - 1) / 3` on both nonconstant terms. -/
noncomputable def cubicTypoPoly (p : ℕ) (α : ZMod p) : Polynomial (ZMod p) :=
  1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3) +
    Polynomial.C (α ^ 2) * Polynomial.X ^ ((p - 1) / 3)

/-- Definitional unfolding of `cubicTypoPoly`. -/
theorem cubicTypoPoly_def (p : ℕ) (α : ZMod p) :
    cubicTypoPoly p α =
      1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3) +
        Polynomial.C (α ^ 2) * Polynomial.X ^ ((p - 1) / 3) := by
  rfl

/-- Errata counterexample at `p = 7` (`7 % 3 = 1`): for every cube root of unity `α : ZMod 7`
(`α ^ 3 = 1`), the literal formula `cubicTypoPoly 7 α` has range sum `21 ≠ 7` and degree different
from `2 * (7 - 1) / 3 = 4`. -/
theorem rangeSum_cubicTypoPoly_seven (α : ZMod 7) (hα : α ^ 3 = 1) :
    rangeSum (cubicTypoPoly 7 α) = 21 ∧
      rangeSum (cubicTypoPoly 7 α) ≠ 7 ∧
      (cubicTypoPoly 7 α).natDegree ≠ 2 * (7 - 1) / 3 := by
  have hdeg_le : (cubicTypoPoly 7 α).natDegree ≤ 2 := by
    rw [cubicTypoPoly_def, show (7 - 1) / 3 = 2 by rfl]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_C_mul_X_pow_le α 2
    · exact Polynomial.natDegree_C_mul_X_pow_le (α ^ 2) 2
  have hdeg_ne : (cubicTypoPoly 7 α).natDegree ≠ 2 * (7 - 1) / 3 := by omega
  have hrs : rangeSum (cubicTypoPoly 7 α) = 21 := by
    rw [rangeSum_def, cubicTypoPoly_def]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    fin_cases α <;> revert hα <;> decide
  exact ⟨hrs, by omega, hdeg_ne⟩

/-- Even after multiplying by any scalar `c : ZMod 7` (in particular `c₁` with `3 * c₁ = 1` or
`c₂` with `3 * c₂ = 2` on `main.tex` lines 520–521), `C c * cubicTypoPoly 7 α` never has range
sum `7` for any `α : ZMod 7` with `α ^ 3 = 1`. -/
theorem rangeSum_C_mul_cubicTypoPoly_seven_ne (c α : ZMod 7) (hα : α ^ 3 = 1) :
    rangeSum (Polynomial.C c * cubicTypoPoly 7 α) ≠ 7 := by
  rw [rangeSum_def, cubicTypoPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X]
  fin_cases c <;> fin_cases α <;> revert hα <;> decide

private lemma inv_three_zmod_seven : (3 : ZMod 7)⁻¹ = 5 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  apply mul_left_cancel₀ h3
  rw [mul_inv_cancel₀ h3]
  decide

/-- Errata counterexample at `p = 7` for the literal unparenthesized mixed expression
`((7 + 1) * 3⁻¹ + X ^ 2 + X ^ 2) + 4 * (X ^ 3 + 1)`: its range sum is `14`, hence not `7`. -/
theorem rangeSum_literalMixedTypo_seven_ne :
    rangeSum
      ((Polynomial.C (((7 + 1 : ℕ) : ZMod 7) * (3 : ZMod 7)⁻¹) +
          Polynomial.X ^ 2 + Polynomial.X ^ 2) +
        Polynomial.C (4 : ZMod 7) * (Polynomial.X ^ 3 + 1)) ≠ 7 := by
  rw [rangeSum_def, inv_three_zmod_seven]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  decide

/-- Errata counterexample at `p = 7` for the factored-constant variant
`((7 + 1) * 3⁻¹) * (1 + X ^ 2 + X ^ 2) + 4 * (X ^ 3 + 1)` with the un-repaired exponent `2` on the
third term: its range sum is `21`, hence not `7`. -/
theorem rangeSum_factoredMixedTypo_seven_ne :
    rangeSum
      (Polynomial.C (((7 + 1 : ℕ) : ZMod 7) * (3 : ZMod 7)⁻¹) *
          (1 + Polynomial.X ^ 2 + Polynomial.X ^ 2) +
        Polynomial.C (4 : ZMod 7) * (Polynomial.X ^ 3 + 1)) ≠ 7 := by
  rw [rangeSum_def, inv_three_zmod_seven]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  decide

/-! ### Repaired degree-`2 * (p - 1) / 3` families for primes `p ≡ 1 (mod 3)` -/

/-- Repaired cubic-residue polynomial $1 + \alpha x^{(p - 1)/3} + \alpha^2 x^{2(p - 1)/3}$ over
`ZMod p`. -/
noncomputable def cubicResiduePoly (p : ℕ) (α : ZMod p) : Polynomial (ZMod p) :=
  1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3) +
    Polynomial.C (α ^ 2) * Polynomial.X ^ (2 * (p - 1) / 3)

/-- Definitional unfolding of `cubicResiduePoly`. -/
theorem cubicResiduePoly_def (p : ℕ) (α : ZMod p) :
    cubicResiduePoly p α =
      1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3) +
        Polynomial.C (α ^ 2) * Polynomial.X ^ (2 * (p - 1) / 3) := by
  rfl

/-- Mixed cubic-and-quadratic polynomial
$3^{-1}(1 + x^{(p - 1)/3} + x^{2(p - 1)/3}) + \frac{p + 1}{2}(x^{(p - 1)/2} + 1)$ over `ZMod p`. -/
noncomputable def mixedCubicQuadPoly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.C ((3 : ZMod p)⁻¹) * cubicResiduePoly p 1 + lovaszSchrijverPoly2 p

/-- Definitional unfolding of `mixedCubicQuadPoly`. -/
theorem mixedCubicQuadPoly_def (p : ℕ) :
    mixedCubicQuadPoly p =
      Polynomial.C ((3 : ZMod p)⁻¹) * cubicResiduePoly p 1 + lovaszSchrijverPoly2 p := by
  rfl

/-- Arithmetic structure of any prime `p` with `p % 3 = 1`: `p` is odd, `p ≥ 7`, and `p = 6 * m + 1`
for `m = (p - 1) / 6 ≥ 1`. -/
private lemma prime_mod_three_eq_one_facts {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    p ≠ 2 ∧ 7 ≤ p ∧ 1 ≤ (p - 1) / 6 ∧ p = 6 * ((p - 1) / 6) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_ne2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨hp_ne2, by omega, by omega, by omega⟩

private lemma three_ne_zero_of_prime_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (3 : ZMod p) ≠ 0 := by
  obtain ⟨_, hp7, _, _⟩ := prime_mod_three_eq_one_facts hp3
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For any prime `p` with `p % 3 = 1` and `α : ZMod p` satisfying `α ^ 3 = 1`, `cubicResiduePoly`
has degree `2 * (p - 1) / 3`. -/
theorem natDegree_cubicResiduePoly {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {α : ZMod p}
    (hα : α ^ 3 = 1) :
    (cubicResiduePoly p α).natDegree = 2 * (p - 1) / 3 := by
  obtain ⟨_, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have hα_ne : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hα2_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
  rw [cubicResiduePoly_def]
  have hfirst_le :
      (1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3)).natDegree ≤ (p - 1) / 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_C_mul_X_pow_le α ((p - 1) / 3)
  have hsecond :
      (Polynomial.C (α ^ 2) * Polynomial.X ^ (2 * (p - 1) / 3)).natDegree = 2 * (p - 1) / 3 :=
    Polynomial.natDegree_C_mul_X_pow (2 * (p - 1) / 3) (α ^ 2) hα2_ne
  have hlt : (1 + Polynomial.C α * Polynomial.X ^ ((p - 1) / 3)).natDegree <
      (Polynomial.C (α ^ 2) * Polynomial.X ^ (2 * (p - 1) / 3)).natDegree := by
    rw [hsecond]
    omega
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hsecond]

/-- For any nonzero scalar `c : ZMod p`, `C c * cubicResiduePoly p α` has degree
`2 * (p - 1) / 3`. -/
theorem natDegree_C_mul_cubicResiduePoly {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {α c : ZMod p}
    (hα : α ^ 3 = 1) (hc : c ≠ 0) :
    (Polynomial.C c * cubicResiduePoly p α).natDegree = 2 * (p - 1) / 3 := by
  rw [Polynomial.natDegree_C_mul hc, natDegree_cubicResiduePoly hp3 hα]

/-- Evaluation of `cubicResiduePoly p α` at `x : ZMod p`: when `x = 0` it equals `1`; when `x ≠ 0`
it equals `3` if `α * x ^ ((p - 1) / 3) = 1` and `0` otherwise. -/
private lemma eval_cubicResiduePoly_eq {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {α : ZMod p}
    (hα : α ^ 3 = 1) (x : ZMod p) :
    (cubicResiduePoly p α).eval x =
      if x = 0 then 1
      else if α * x ^ ((p - 1) / 3) = 1 then 3 else 0 := by
  obtain ⟨_, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have h2div : 2 * (p - 1) / 3 = 2 * ((p - 1) / 3) := by omega
  have hdiv_pos : (p - 1) / 3 ≠ 0 := by omega
  rw [cubicResiduePoly_def, h2div]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  split_ifs with hx0 hu1
  · subst hx0
    simp [zero_pow hdiv_pos, zero_pow (by omega : 2 * ((p - 1) / 3) ≠ 0)]
  · have hu2 : α ^ 2 * x ^ (2 * ((p - 1) / 3)) = (α * x ^ ((p - 1) / 3)) ^ 2 := by ring
    rw [hu2, hu1]
    norm_num
  · let u : ZMod p := α * x ^ ((p - 1) / 3)
    have hu_cube : u ^ 3 = 1 := by
      calc
        u ^ 3 = α ^ 3 * x ^ (3 * ((p - 1) / 3)) := by
          dsimp [u]
          ring
        _ = 1 * x ^ (p - 1) := by rw [hα, show 3 * ((p - 1) / 3) = p - 1 by omega]
        _ = 1 := by rw [one_mul, ZMod.pow_card_sub_one_eq_one hx0]
    have hfac : (u - 1) * (1 + u + u ^ 2) = 0 := by
      calc
        (u - 1) * (1 + u + u ^ 2) = u ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hu_cube
    have hsum0 : 1 + u + u ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
    have hrew : 1 + α * x ^ ((p - 1) / 3) + α ^ 2 * x ^ (2 * ((p - 1) / 3)) = 1 + u + u ^ 2 := by
      dsimp [u]
      ring
    rwa [hrew]

/-- Using a cyclic generator of `(ZMod p)ˣ`, for any `α` with `α ^ 3 = 1` there are exactly
`(p - 1) / 3` nonzero elements `x : ZMod p` satisfying `α * x ^ ((p - 1) / 3) = 1`, and among
those elements half are quadratic residues and half are quadratic nonresidues. -/
private lemma card_cubic_coset_and_quad_split {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {α : ZMod p} (hα : α ^ 3 = 1) :
    (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1).card =
      (p - 1) / 3 ∧
    (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = 1).card =
      (p - 1) / 6 ∧
    (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = -1).card =
      (p - 1) / 6 := by
  obtain ⟨hp_ne2, hp7, hm_pos, hp6⟩ := prime_mod_three_eq_one_facts hp3
  set m := (p - 1) / 6
  have hm_div3 : (p - 1) / 3 = 2 * m := by omega
  have hp1_eq : p - 1 = 6 * m := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  -- Bijection `Fin (p - 1) ≃ (ZMod p)ˣ` via `j ↦ g ^ j.val`.
  let φ : Fin (p - 1) → (ZMod p)ˣ := fun j ↦ g ^ j.val
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    ext
    exact (pow_injOn_Iio_orderOf.eq_iff (hord.symm ▸ i.isLt) (hord.symm ▸ j.isLt)).mp hij
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard_units]⟩
  -- Express `α⁻¹` as a unit `g ^ k` with `3 * k ≡ 0 (mod 6 * m)`, hence `k = 2 * m * r`.
  have hα_ne : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  let uα : (ZMod p)ˣ := Units.mk0 α⁻¹ (inv_ne_zero hα_ne)
  obtain ⟨j₀, hj₀⟩ := hφ_bij.surjective uα
  have huα_cube : uα ^ 3 = 1 := by
    ext
    simp [uα, inv_pow, hα]
  have hg_pow_cube : g ^ (3 * j₀.val) = 1 := by
    rw [mul_comm, pow_mul]
    exact (congrArg (· ^ 3) hj₀).trans huα_cube
  have hdvd_ord : orderOf g ∣ 3 * j₀.val := orderOf_dvd_iff_pow_eq_one.mpr hg_pow_cube
  rw [hord] at hdvd_ord
  have h2m_dvd : 2 * m ∣ j₀.val := by
    rcases hdvd_ord with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : 3 * j₀.val = 3 * (2 * m * t) := by
      calc
        3 * j₀.val = (p - 1) * t := ht
        _ = 6 * m * t := by rw [hp1_eq]
        _ = 3 * (2 * m * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
  rcases h2m_dvd with ⟨r, hr⟩
  have hr_lt : r < 3 := by
    have hj_lt : j₀.val < 6 * m := j₀.isLt.trans_eq hp1_eq
    rw [hr] at hj_lt
    have hmul_lt : 2 * m * r < 2 * m * 3 := by linarith
    exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
  -- Characterize `α * (φ j : ZMod p) ^ (2 * m) = 1` as `j.val % 3 = r`.
  have hcond_unit : ∀ j : Fin (p - 1),
      α * ((φ j : (ZMod p)ˣ) : ZMod p) ^ (2 * m) = 1 ↔ j.val % 3 = r := by
    intro j
    have heq_unit : α * ((φ j : (ZMod p)ˣ) : ZMod p) ^ (2 * m) = 1 ↔
        φ j ^ (2 * m) = uα := by
      rw [Units.ext_iff]
      simp only [Units.val_pow_eq_pow_val, uα, Units.val_mk0]
      constructor
      · intro h
        apply mul_left_cancel₀ hα_ne
        rw [h, mul_inv_cancel₀ hα_ne]
      · intro h
        rw [h, mul_inv_cancel₀ hα_ne]
    rw [heq_unit, ← hj₀]
    dsimp only [φ]
    rw [← pow_mul, pow_eq_pow_iff_modEq]
    have hmod_iff : j.val * (2 * m) ≡ j₀.val [MOD orderOf g] ↔ j.val % 3 = r := by
      set k := j.val
      rw [hord, hr, hp1_eq]
      constructor
      · intro hmod
        rw [Nat.ModEq] at hmod
        have h1 : k * (2 * m) = (2 * m) * k := by ring
        have h2 : 2 * m * r = (2 * m) * r := rfl
        have h3 : 6 * m = (2 * m) * 3 := by ring
        rw [h1, h2, h3, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
        have h2m_pos : 0 < 2 * m := by omega
        have heq_mod : k % 3 = r % 3 := Nat.eq_of_mul_eq_mul_left h2m_pos hmod
        rwa [Nat.mod_eq_of_lt hr_lt] at heq_mod
      · intro hmod3
        rw [Nat.ModEq]
        have hk : k = 3 * (k / 3) + r := by omega
        rw [hk]
        have hrew : (3 * (k / 3) + r) * (2 * m) = 2 * m * r + (k / 3) * (6 * m) := by ring
        rw [hrew, Nat.add_mul_mod_self_right]
    exact hmod_iff
  -- Characterize `quadraticChar (ZMod p) (φ j) = 1` as `j.val % 2 = 0`.
  have hg_pow_3m_ne_one : ((g ^ (3 * m) : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h1
    have hu1 : g ^ (3 * m) = 1 := Units.ext h1
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hg_pow_3m_sq : (((g ^ (3 * m) : (ZMod p)ˣ) : ZMod p)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 3 * m * 2 = orderOf g by omega,
      pow_orderOf_eq_one, Units.val_one]
  have hg_pow_3m_eq_neg_one : ((g ^ (3 * m) : (ZMod p)ˣ) : ZMod p) = -1 :=
    (sq_eq_one_iff.mp hg_pow_3m_sq).resolve_left hg_pow_3m_ne_one
  have hne_neg_one : (1 : ZMod p) ≠ -1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination h
    exact (half_succ_cast_eq_inv_two hp_ne2).2 h20
  have hquad_unit : ∀ j : Fin (p - 1),
      (quadraticChar (ZMod p) ((φ j : (ZMod p)ˣ) : ZMod p) = 1 ↔ j.val % 2 = 0) ∧
      (quadraticChar (ZMod p) ((φ j : (ZMod p)ˣ) : ZMod p) = -1 ↔ j.val % 2 = 1) := by
    intro j
    have hpow_j : (((φ j : (ZMod p)ˣ) : ZMod p)) ^ ((p - 1) / 2) =
        if j.val % 2 = 0 then 1 else -1 := by
      dsimp only [φ]
      set k := j.val
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show (p - 1) / 2 = 3 * m by omega]
      have hexp : k * (3 * m) = orderOf g * (k / 2) + (k % 2) * (3 * m) := by
        rw [hord, hp1_eq]
        have hk2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        calc
          k * (3 * m) = (2 * (k / 2) + k % 2) * (3 * m) := by rw [← hk2]
          _ = (6 * m) * (k / 2) + (k % 2) * (3 * m) := by ring
      rw [hexp, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      split_ifs with heven
      · simp [heven]
      · have hodd : k % 2 = 1 := by omega
        rw [hodd, one_mul, hg_pow_3m_eq_neg_one]
    have hq_cast := (pow_half_pred_eq_quadraticChar hp_ne2 ((φ j : (ZMod p)ˣ) : ZMod p)).symm.trans
      hpow_j
    have hnz : ((φ j : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    constructor
    · constructor
      · intro hq1
        rw [hq1, Int.cast_one] at hq_cast
        split_ifs at hq_cast with heven
        · exact heven
        · exact False.elim (hne_neg_one hq_cast)
      · intro heven
        rcases quadraticChar_dichotomy hnz with hq1 | hqm1
        · exact hq1
        · rw [hqm1, Int.cast_neg, Int.cast_one] at hq_cast
          simp only [heven, ↓reduceIte] at hq_cast
          exact False.elim (hne_neg_one hq_cast.symm)
    · constructor
      · intro hqm1
        rw [hqm1, Int.cast_neg, Int.cast_one] at hq_cast
        split_ifs at hq_cast with heven
        · exact False.elim (hne_neg_one hq_cast.symm)
        · omega
      · intro hodd
        rcases quadraticChar_dichotomy hnz with hq1 | hqm1
        · rw [hq1, Int.cast_one] at hq_cast
          have hne0 : j.val % 2 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hq_cast
          exact False.elim (hne_neg_one hq_cast)
        · exact hqm1
  -- Embed `Fin (p - 1) ↪ ZMod p` via `j ↦ (φ j : ZMod p)` to count filtered sets cleanly.
  let ψ : Fin (p - 1) ↪ ZMod p :=
    ⟨fun j ↦ ((φ j : (ZMod p)ˣ) : ZMod p), fun i j hij ↦ hφ_inj (Units.ext hij)⟩
  have hψ_apply : ∀ j : Fin (p - 1), ψ j = ((φ j : (ZMod p)ˣ) : ZMod p) := fun _ ↦ rfl
  have himage_ψ : Finset.univ.map ψ = Finset.univ.erase 0 := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩
      exact Units.ne_zero (φ j)
    · intro hx
      obtain ⟨j, hj⟩ := hφ_bij.surjective (Units.mk0 x hx)
      exact ⟨j, congrArg Units.val hj⟩
  -- Count `j : Fin (p - 1)` with `j.val % 3 = r` and fixed parity.
  have hcount_mod6 : ∀ b : ℕ, b < 2 →
      (Finset.univ.filter fun j : Fin (p - 1) ↦ j.val % 3 = r ∧ j.val % 2 = b).card = m := by
    intro b hb
    obtain ⟨c, hc6, hc3, hc2⟩ : ∃ c < 6, c % 3 = r ∧ c % 2 = b := by
      refine ⟨(4 * r + 3 * b) % 6, Nat.mod_lt _ (by decide), ?_, ?_⟩ <;> omega
    let κ : Fin m ↪ Fin (p - 1) :=
      ⟨fun t ↦ ⟨6 * t.val + c, by omega⟩, fun t₁ t₂ ht ↦ by
        simp only [Fin.mk.injEq] at ht
        ext
        omega⟩
    have hmap_eq : Finset.univ.map κ =
        Finset.univ.filter fun j : Fin (p - 1) ↦ j.val % 3 = r ∧ j.val % 2 = b := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, κ]
      constructor
      · rintro ⟨t, ht⟩
        have hval : j.val = 6 * t.val + c := congrArg Fin.val ht.symm
        omega
      · rintro ⟨hj3, hj2⟩
        have hj_mod6 : j.val % 6 = c := by omega
        refine ⟨⟨j.val / 6, by have := j.isLt; omega⟩, ?_⟩
        ext
        change 6 * (j.val / 6) + c = j.val
        omega
    rw [← hmap_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_even :
      (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = 1).card = m := by
    have hrew : (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = 1) =
        (Finset.univ.filter fun j : Fin (p - 1) ↦ j.val % 3 = r ∧ j.val % 2 = 0).map ψ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hx0, hcub, hq⟩
        have hmem : x ∈ Finset.univ.map ψ := by
          rw [himage_ψ]
          exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
        rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩
        rw [hψ_apply] at hcub hq
        refine ⟨j, ⟨?_, ?_⟩, rfl⟩
        · exact (hcond_unit j).mp (hm_div3 ▸ hcub)
        · exact (hquad_unit j).1.mp hq
      · rintro ⟨j, ⟨hj3, hj2⟩, rfl⟩
        rw [hψ_apply]
        refine ⟨Units.ne_zero (φ j), ?_, (hquad_unit j).1.mpr hj2⟩
        rw [hm_div3]
        exact (hcond_unit j).mpr hj3
    rw [hrew, Finset.card_map, hcount_mod6 0 (by decide)]
  have hcard_odd :
      (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = -1).card = m := by
    have hrew : (Finset.univ.filter fun x : ZMod p ↦
        x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = -1) =
        (Finset.univ.filter fun j : Fin (p - 1) ↦ j.val % 3 = r ∧ j.val % 2 = 1).map ψ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hx0, hcub, hq⟩
        have hmem : x ∈ Finset.univ.map ψ := by
          rw [himage_ψ]
          exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
        rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩
        rw [hψ_apply] at hcub hq
        refine ⟨j, ⟨?_, ?_⟩, rfl⟩
        · exact (hcond_unit j).mp (hm_div3 ▸ hcub)
        · exact (hquad_unit j).2.mp hq
      · rintro ⟨j, ⟨hj3, hj2⟩, rfl⟩
        rw [hψ_apply]
        refine ⟨Units.ne_zero (φ j), ?_, (hquad_unit j).2.mpr hj2⟩
        rw [hm_div3]
        exact (hcond_unit j).mpr hj3
    rw [hrew, Finset.card_map, hcount_mod6 1 (by decide)]
  have hcard_all :
      (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1).card = 2 * m := by
    let E := Finset.univ.filter fun x : ZMod p ↦
      x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = 1
    let O := Finset.univ.filter fun x : ZMod p ↦
      x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = -1
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      linarith [hx₁.2.2.2, hx₂.2.2.2]
    have hunion : E ∪ O =
        Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1 := by
      ext x
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hx0, hc, _⟩ | ⟨hx0, hc, _⟩) <;> exact ⟨hx0, hc⟩
      · rintro ⟨hx0, hc⟩
        exact (quadraticChar_dichotomy hx0).imp (fun h ↦ ⟨hx0, hc, h⟩) (fun h ↦ ⟨hx0, hc, h⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_even, hcard_odd]
    omega
  exact ⟨hm_div3.symm ▸ hcard_all, hcard_even, hcard_odd⟩

/-- General formula for `rangeSum (C c * cubicResiduePoly p α)` for any prime `p` with `p % 3 = 1`,
`α ^ 3 = 1`, and scalar `c : ZMod p`: it equals `c.val + ((p - 1) / 3) * (3 * c).val`. -/
private lemma rangeSum_C_mul_cubicResiduePoly_eq {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {α : ZMod p} (hα : α ^ 3 = 1) (c : ZMod p) :
    rangeSum (Polynomial.C c * cubicResiduePoly p α) =
      c.val + ((p - 1) / 3) * (3 * c).val := by
  obtain ⟨hcard_coset, _, _⟩ := card_cubic_coset_and_quad_split hp3 hα
  let C₁ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ α * x ^ ((p - 1) / 3) = 1
  let C₀ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ α * x ^ ((p - 1) / 3) ≠ 1
  have hdisj : Disjoint C₁ C₀ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hx₂.2.2 hx₁.2.2
  have hunion : C₁ ∪ C₀ = Finset.univ.erase 0 := by
    ext x
    simp only [C₁, C₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  rw [rangeSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ← hunion,
    Finset.sum_union hdisj]
  have h0 : (((Polynomial.C c * cubicResiduePoly p α).eval 0).val) = c.val := by
    simp [eval_cubicResiduePoly_eq hp3 hα 0]
  have hval₁ : ∀ x ∈ C₁,
      (((Polynomial.C c * cubicResiduePoly p α).eval x).val) = (3 * c).val := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hcub⟩
    simp [eval_cubicResiduePoly_eq hp3 hα x, hx0, hcub, mul_comm c 3]
  have hval₀ : ∀ x ∈ C₀, (((Polynomial.C c * cubicResiduePoly p α).eval x).val) = 0 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hcub⟩
    simp [eval_cubicResiduePoly_eq hp3 hα x, hx0, hcub]
  rw [h0, Finset.sum_congr rfl hval₁, Finset.sum_congr rfl hval₀, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hcard_coset]

/-- For every prime `p` with `p % 3 = 1` and every `α : ZMod p` with `α ^ 3 = 1`,
`cubicResiduePoly p α` has integer range sum `p`. -/
theorem rangeSum_cubicResiduePoly {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {α : ZMod p}
    (hα : α ^ 3 = 1) :
    rangeSum (cubicResiduePoly p α) = p := by
  obtain ⟨_, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  have h1 : cubicResiduePoly p α = Polynomial.C 1 * cubicResiduePoly p α := by simp
  rw [h1, rangeSum_C_mul_cubicResiduePoly_eq hp3 hα 1, ZMod.val_one, mul_one,
    show (3 : ZMod p) = (3 : ℕ) by norm_num, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- For every prime `p` with `p % 3 = 1`, `α ^ 3 = 1`, and `c₁ : ZMod p` solving `3 * c₁ = 1`,
`C c₁ * cubicResiduePoly p α` has integer range sum `p`. -/
theorem rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {α c₁ : ZMod p} (hα : α ^ 3 = 1) (hc₁ : 3 * c₁ = 1) :
    rangeSum (Polynomial.C c₁ * cubicResiduePoly p α) = p := by
  obtain ⟨_, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  have h3_ne : (3 : ZMod p) ≠ 0 := three_ne_zero_of_prime_mod_three_eq_one hp3
  have hc₁_eq : c₁ = (((2 * p + 1) / 3 : ℕ) : ZMod p) := by
    apply mul_left_cancel₀ h3_ne
    rw [hc₁, show (3 : ZMod p) = (3 : ℕ) by norm_num, ← Nat.cast_mul,
      show 3 * ((2 * p + 1) / 3) = 2 * p + 1 by omega]
    push_cast
    simp
  have hc₁_val : c₁.val = (2 * p + 1) / 3 := by
    rw [hc₁_eq]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [rangeSum_C_mul_cubicResiduePoly_eq hp3 hα c₁, hc₁, ZMod.val_one, mul_one, hc₁_val]
  omega

/-- For every prime `p` with `p % 3 = 1`, `α ^ 3 = 1`, and `c₂ : ZMod p` solving `3 * c₂ = 2`,
`C c₂ * cubicResiduePoly p α` has integer range sum `p`. -/
theorem rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_two {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {α c₂ : ZMod p} (hα : α ^ 3 = 1) (hc₂ : 3 * c₂ = 2) :
    rangeSum (Polynomial.C c₂ * cubicResiduePoly p α) = p := by
  obtain ⟨_, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have h3_ne : (3 : ZMod p) ≠ 0 := three_ne_zero_of_prime_mod_three_eq_one hp3
  have hc₂_eq : c₂ = (((p + 2) / 3 : ℕ) : ZMod p) := by
    apply mul_left_cancel₀ h3_ne
    rw [hc₂, show (3 : ZMod p) = (3 : ℕ) by norm_num, ← Nat.cast_mul,
      show 3 * ((p + 2) / 3) = p + 2 by omega]
    push_cast
    simp
  have hc₂_val : c₂.val = (p + 2) / 3 := by
    rw [hc₂_eq]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [rangeSum_C_mul_cubicResiduePoly_eq hp3 hα c₂, hc₂, hc₂_val,
    show (2 : ZMod p) = (2 : ℕ) by norm_num, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- For every prime `p` with `p % 3 = 1`, `mixedCubicQuadPoly p` has degree `2 * (p - 1) / 3`. -/
theorem natDegree_mixedCubicQuadPoly {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (mixedCubicQuadPoly p).natDegree = 2 * (p - 1) / 3 := by
  obtain ⟨hp_ne2, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have h3_inv_ne : ((3 : ZMod p)⁻¹) ≠ 0 :=
    inv_ne_zero (three_ne_zero_of_prime_mod_three_eq_one hp3)
  have hdeg₁ : (Polynomial.C ((3 : ZMod p)⁻¹) * cubicResiduePoly p 1).natDegree =
      2 * (p - 1) / 3 :=
    natDegree_C_mul_cubicResiduePoly hp3 (by norm_num) h3_inv_ne
  have hdeg₂ : (lovaszSchrijverPoly2 p).natDegree = (p - 1) / 2 :=
    natDegree_lovaszSchrijverPoly2 hp_ne2
  have hlt : (lovaszSchrijverPoly2 p).natDegree <
      (Polynomial.C ((3 : ZMod p)⁻¹) * cubicResiduePoly p 1).natDegree := by
    rw [hdeg₁, hdeg₂]
    omega
  rw [mixedCubicQuadPoly_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg₁]

/-- For every prime `p` with `p % 3 = 1`, `mixedCubicQuadPoly p` has integer range sum `p`. -/
theorem rangeSum_mixedCubicQuadPoly {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    rangeSum (mixedCubicQuadPoly p) = p := by
  obtain ⟨hp_ne2, hp7, hm_pos, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have hp1_fact : Fact (1 < p) := ⟨by omega⟩
  have h3_ne : (3 : ZMod p) ≠ 0 := three_ne_zero_of_prime_mod_three_eq_one hp3
  obtain ⟨hc_half, htwo_ne⟩ := half_succ_cast_eq_inv_two hp_ne2
  obtain ⟨_, hcard_qr_in, hcard_qnr_in⟩ :=
    card_cubic_coset_and_quad_split hp3 (α := (1 : ZMod p)) (by norm_num)
  obtain ⟨hcard_qr_all, _⟩ := card_quadraticChar_fibers hp_ne2
  -- Partition `Finset.univ.erase 0` into four disjoint pieces according to cubic & quadratic
  -- character values.
  let Q₁₁ := Finset.univ.filter fun x : ZMod p ↦
    x ≠ 0 ∧ (1 : ZMod p) * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = 1
  let Q₁₀ := Finset.univ.filter fun x : ZMod p ↦
    x ≠ 0 ∧ (1 : ZMod p) * x ^ ((p - 1) / 3) = 1 ∧ quadraticChar (ZMod p) x = -1
  let Q₀₁ := Finset.univ.filter fun x : ZMod p ↦
    x ≠ 0 ∧ (1 : ZMod p) * x ^ ((p - 1) / 3) ≠ 1 ∧ quadraticChar (ZMod p) x = 1
  let Q₀₀ := Finset.univ.filter fun x : ZMod p ↦
    x ≠ 0 ∧ (1 : ZMod p) * x ^ ((p - 1) / 3) ≠ 1 ∧ quadraticChar (ZMod p) x = -1
  have hcard_Q₀₁ : Q₀₁.card = 2 * ((p - 1) / 6) := by
    have hdisj_qr : Disjoint Q₁₁ Q₀₁ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hx₂.2.2.1 hx₁.2.2.1
    have hunion_qr : Q₁₁ ∪ Q₀₁ =
        Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = 1 := by
      ext x
      simp only [Q₁₁, Q₀₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum_qr : Q₁₁.card + Q₀₁.card = (p - 1) / 2 := by
      rw [← Finset.card_union_of_disjoint hdisj_qr, hunion_qr, hcard_qr_all]
    have hQ₁₁ : Q₁₁.card = (p - 1) / 6 := hcard_qr_in
    omega
  -- Evaluate `(mixedCubicQuadPoly p).eval 0`.
  have h0_eq : (3 : ZMod p)⁻¹ + (((p + 1) / 2 : ℕ) : ZMod p) =
      (((p + 5) / 6 : ℕ) : ZMod p) := by
    have h6_ne : (6 : ZMod p) ≠ 0 := by
      rw [show (6 : ZMod p) = 2 * 3 by norm_num]
      exact mul_ne_zero htwo_ne h3_ne
    apply mul_left_cancel₀ h6_ne
    rw [mul_add, hc_half,
      show (6 : ZMod p) * (3 : ZMod p)⁻¹ = 2 * (3 * (3 : ZMod p)⁻¹) by ring,
      mul_inv_cancel₀ h3_ne,
      show (6 : ZMod p) * (2 : ZMod p)⁻¹ = 3 * (2 * (2 : ZMod p)⁻¹) by ring,
      mul_inv_cancel₀ htwo_ne,
      show (6 : ZMod p) = (6 : ℕ) by norm_num, ← Nat.cast_mul,
      show 6 * ((p + 5) / 6) = p + 5 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
    norm_num
  have hval_0 : ((mixedCubicQuadPoly p).eval 0).val = (p + 5) / 6 := by
    rw [mixedCubicQuadPoly_def, lovaszSchrijverPoly2_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_cubicResiduePoly_eq hp3 (α := (1 : ZMod p)) (by norm_num) 0, ↓reduceIte, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow (by omega : (p - 1) / 2 ≠ 0), zero_add, h0_eq]
    exact ZMod.val_natCast_of_lt (by omega)
  -- Evaluate `(mixedCubicQuadPoly p).eval x` on each of the four nonzero strata.
  have heval_nz : ∀ x : ZMod p, x ≠ 0 →
      (mixedCubicQuadPoly p).eval x =
        (if (1 : ZMod p) * x ^ ((p - 1) / 3) = 1 then (1 : ZMod p) else 0) +
        (if quadraticChar (ZMod p) x = 1 then (1 : ZMod p) else 0) := by
    intro x hx0
    rw [mixedCubicQuadPoly_def, lovaszSchrijverPoly2_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_cubicResiduePoly_eq hp3 (α := (1 : ZMod p)) (by norm_num) x, hx0, ↓reduceIte,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      pow_half_pred_eq_quadraticChar hp_ne2 x, hc_half]
    congr 1
    · split_ifs with hc
      · exact inv_mul_cancel₀ h3_ne
      · exact mul_zero _
    · rcases quadraticChar_dichotomy hx0 with hq1 | hqm1
      · simp [hq1, show (1 + 1 : ZMod p) = 2 by norm_num, inv_mul_cancel₀ htwo_ne]
      · simp [hqm1]
  have hdisj₁ : Disjoint Q₁₁ Q₁₀ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    linarith [hx₁.2.2.2, hx₂.2.2.2]
  have hdisj₂ : Disjoint Q₀₁ Q₀₀ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    linarith [hx₁.2.2.2, hx₂.2.2.2]
  have hdisj_all : Disjoint (Q₁₁ ∪ Q₁₀) (Q₀₁ ∪ Q₀₀) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Q₁₁, Q₁₀, Q₀₁, Q₀₀, Finset.mem_union, Finset.mem_filter] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ <;>
      rcases hx₂ with ⟨_, _, hnc, _⟩ | ⟨_, _, hnc, _⟩ <;> exact hnc hc
  have hunion_all : (Q₁₁ ∪ Q₁₀) ∪ (Q₀₁ ∪ Q₀₀) = Finset.univ.erase 0 := by
    ext x
    simp only [Q₁₁, Q₁₀, Q₀₁, Q₀₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ((⟨hx0, _⟩ | ⟨hx0, _⟩) | (⟨hx0, _⟩ | ⟨hx0, _⟩)) <;> exact hx0
    · intro hx0
      by_cases hc : (1 : ZMod p) * x ^ ((p - 1) / 3) = 1 <;>
        rcases quadraticChar_dichotomy hx0 with hq1 | hqm1
      · exact Or.inl (Or.inl ⟨hx0, hc, hq1⟩)
      · exact Or.inl (Or.inr ⟨hx0, hc, hqm1⟩)
      · exact Or.inr (Or.inl ⟨hx0, hc, hq1⟩)
      · exact Or.inr (Or.inr ⟨hx0, hc, hqm1⟩)
  rw [rangeSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ← hunion_all,
    Finset.sum_union hdisj_all, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, hval_0]
  have hval_Q₁₁ : ∀ x ∈ Q₁₁, ((mixedCubicQuadPoly p).eval x).val = 2 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hc, hq⟩
    rw [heval_nz x hx0]
    simp only [hc, hq, ↓reduceIte]
    rw [show (1 + 1 : ZMod p) = (2 : ℕ) by norm_num, ZMod.val_natCast_of_lt (by omega)]
  have hval_Q₁₀ : ∀ x ∈ Q₁₀, ((mixedCubicQuadPoly p).eval x).val = 1 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hc, hq⟩
    have hq_ne : quadraticChar (ZMod p) x ≠ 1 := by linarith
    rw [heval_nz x hx0]
    simp only [hc, hq_ne, ↓reduceIte, add_zero, ZMod.val_one]
  have hval_Q₀₁ : ∀ x ∈ Q₀₁, ((mixedCubicQuadPoly p).eval x).val = 1 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hc, hq⟩
    rw [heval_nz x hx0]
    simp only [hc, hq, ↓reduceIte, zero_add, ZMod.val_one]
  have hval_Q₀₀ : ∀ x ∈ Q₀₀, ((mixedCubicQuadPoly p).eval x).val = 0 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hc, hq⟩
    have hq_ne : quadraticChar (ZMod p) x ≠ 1 := by linarith
    rw [heval_nz x hx0]
    simp only [hc, hq_ne, ↓reduceIte, add_zero, ZMod.val_zero]
  rw [Finset.sum_congr rfl hval_Q₁₁, Finset.sum_congr rfl hval_Q₁₀,
    Finset.sum_congr rfl hval_Q₀₁, Finset.sum_congr rfl hval_Q₀₀, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_zero, add_zero]
  have hQ₁₁ : Q₁₁.card = (p - 1) / 6 := hcard_qr_in
  have hQ₁₀ : Q₁₀.card = (p - 1) / 6 := hcard_qnr_in
  rw [hQ₁₁, hQ₁₀, hcard_Q₀₁]
  omega

/-- For every prime `p` with `p % 3 = 1`, `mixedCubicQuadPoly p` has nonzero `(p - 1) / 2`
coefficient, witnessing that it is distinct from every scalar multiple `C c * cubicResiduePoly p α`
(whose `(p - 1) / 2` coefficient vanishes since `(p - 1) / 3 < (p - 1) / 2 < 2 * (p - 1) / 3`). -/
theorem coeff_half_pred_mixedCubicQuadPoly_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (mixedCubicQuadPoly p).coeff ((p - 1) / 2) ≠ 0 := by
  obtain ⟨hp_ne2, hp7, _, hp6⟩ := prime_mod_three_eq_one_facts hp3
  obtain ⟨hc_half, htwo_ne⟩ := half_succ_cast_eq_inv_two hp_ne2
  have hne₀ : (p - 1) / 2 ≠ 0 := by omega
  have hne₁ : (p - 1) / 2 ≠ (p - 1) / 3 := by omega
  have hne₂ : (p - 1) / 2 ≠ 2 * (p - 1) / 3 := by omega
  rw [mixedCubicQuadPoly_def, cubicResiduePoly_def, lovaszSchrijverPoly2_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one,
    Polynomial.coeff_X_pow, hne₀, hne₁, hne₂, ↓reduceIte, mul_zero, add_zero,
    zero_add, mul_one, hc_half]
  exact inv_ne_zero htwo_ne

/-- Joint non-vacuity witness for the Section 4 `p ≡ 1 (mod 3)` families (`main.tex` lines
517–521): for every prime `p` with `p % 3 = 1`, there exist a nontrivial cube root of unity
`α ≠ 1` in `ZMod p` with `α ^ 3 = 1` and elements `c₁, c₂ : ZMod p` solving `3 * c₁ = 1` and
`3 * c₂ = 2`. -/
theorem exists_nontrivial_cubeRoot_and_three_divisors {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ α c₁ c₂ : ZMod p, α ≠ 1 ∧ α ^ 3 = 1 ∧ 3 * c₁ = 1 ∧ 3 * c₂ = 2 := by
  obtain ⟨_, hp7, hm_pos, hp6⟩ := prime_mod_three_eq_one_facts hp3
  have h3_ne : (3 : ZMod p) ≠ 0 := three_ne_zero_of_prime_mod_three_eq_one hp3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  let m := (p - 1) / 6
  let u : (ZMod p)ˣ := g ^ (2 * m)
  refine ⟨(u : ZMod p), (3 : ZMod p)⁻¹, 2 * (3 : ZMod p)⁻¹, ?_, ?_, mul_inv_cancel₀ h3_ne, ?_⟩
  · intro h1
    have hu1 : u = 1 := Units.ext h1
    have hdvd : orderOf g ∣ 2 * m := orderOf_dvd_iff_pow_eq_one.mpr hu1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · rw [← Units.val_pow_eq_pow_val]
    dsimp only [u]
    rw [← pow_mul, show 2 * m * 3 = orderOf g by omega, pow_orderOf_eq_one, Units.val_one]
  · rw [← mul_assoc, mul_comm 3 2, mul_assoc, mul_inv_cancel₀ h3_ne, mul_one]

private lemma sum_ge_choose_two_of_forall_pos :
    ∀ n : ℕ, ∀ U : Finset ℕ, U.card = n → (∀ k ∈ U, 1 ≤ k) →
      n * (n + 1) ≤ 2 * ∑ k ∈ U, k
  | 0, _, _, _ => by simp
  | n + 1, U, hcard, hpos => by
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    let m := U.max' hne
    have hm_mem : m ∈ U := Finset.max'_mem U hne
    have hsub : U ⊆ Finset.Icc 1 m := fun k hk ↦
      Finset.mem_Icc.mpr ⟨hpos k hk, Finset.le_max' U k hk⟩
    have hm_ge : n + 1 ≤ m := by
      have hc := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at hc
      omega
    have herase_card : (U.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      rfl
    have ih := sum_ge_choose_two_of_forall_pos n (U.erase m) herase_card
      fun k hk ↦ hpos k (Finset.mem_of_mem_erase hk)
    have hsum := Finset.add_sum_erase U id hm_mem
    dsimp only [id] at hsum
    nlinarith

private lemma eleven_lt_rangeSum_mod11 :
    ∀ u v : ZMod 11, u ≠ 0 → 11 < ∑ x : ZMod 11, ((x ^ 5 - 1) * (u * x + v)).val := by
  decide

/-- Divisibility exclusion from `main.tex` line 435: for every prime `p ≥ 11` and every polynomial
`f` over `ZMod p` of degree `(p + 1) / 2` divisible by `X ^ ((p - 1) / 2) - 1`, `p < rangeSum f`
(whereas at `p = 5` and `p = 7`, `X * (X ^ ((p - 1) / 2) - 1)` achieves `rangeSum = p`). -/
theorem prime_lt_rangeSum_of_X_pow_half_pred_sub_one_dvd {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    {f : Polynomial (ZMod p)} (hd : f.natDegree = (p + 1) / 2)
    (hdvd : (Polynomial.X ^ ((p - 1) / 2) - 1) ∣ f) :
    p < rangeSum f := by
  have hp_ne2 : p ≠ 2 := by omega
  obtain ⟨hp_odd, _, hdeg_pos⟩ := odd_prime_facts hp_ne2
  obtain ⟨_, htwo_ne⟩ := half_succ_cast_eq_inv_two hp_ne2
  rcases hdvd with ⟨q, rfl⟩
  set g : Polynomial (ZMod p) := Polynomial.X ^ ((p - 1) / 2) - 1 with hg_def
  have hg_monic : g.Monic := by
    rw [hg_def, ← Polynomial.C_1]
    exact Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hg_deg : g.natDegree = (p - 1) / 2 := by
    rw [hg_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hdeg_pos),
      Polynomial.natDegree_X_pow]
  have hq_ne : q ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Polynomial.natDegree_zero] at hd
    omega
  have hq_deg : q.natDegree = 1 := by
    have hmul_deg := hg_monic.natDegree_mul' hq_ne
    omega
  obtain ⟨a, ha, b, hq_eq⟩ := Polynomial.natDegree_eq_one.mp hq_deg
  rw [← hq_eq]
  by_cases hp11_eq : p = 11
  · subst hp11_eq
    rw [rangeSum_def, hg_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_C]
    exact eleven_lt_rangeSum_mod11 a b ha
  · have hp13 : 13 ≤ p := by
      rcases (by omega : p = 12 ∨ 13 ≤ p) with rfl | h13
      · exfalso
        exact (by decide : ¬ Nat.Prime 12) Fact.out
      · exact h13
    obtain ⟨_, hcard₂⟩ := card_quadraticChar_fibers hp_ne2
    let S₂ := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ quadraticChar (ZMod p) x = -1
    let ψ : ZMod p → ZMod p := fun x ↦ (-2 : ZMod p) * (a * x + b)
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      dsimp only [ψ] at hxy
      have h1 := mul_left_cancel₀ (neg_ne_zero.mpr htwo_ne) hxy
      have h2 : a * x = a * y := by linear_combination h1
      exact mul_left_cancel₀ ha h2
    have heval_S₂ : ∀ x ∈ S₂,
        ((g * (Polynomial.C a * Polynomial.X + Polynomial.C b)).eval x).val = (ψ x).val := by
      intro x hx
      have hq := (Finset.mem_filter.mp hx).2.2
      rw [hg_def]
      dsimp only [ψ]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_C,
        pow_half_pred_eq_quadraticChar hp_ne2 x, hq, Int.cast_neg, Int.cast_one]
      congr 2
      ring
    set T : Finset (ZMod p) := (S₂.image ψ).erase 0 with hT_def
    have hT_card : (p - 3) / 2 ≤ T.card := by
      have himg : (S₂.image ψ).card = (p - 1) / 2 := by
        rw [Finset.card_image_of_injective S₂ hψ_inj, hcard₂]
      have her := Finset.pred_card_le_card_erase (s := S₂.image ψ) (a := 0)
      rw [← hT_def] at her
      omega
    let U : Finset ℕ := T.image ZMod.val
    have hU_card : U.card = T.card :=
      Finset.card_image_of_injective T (ZMod.val_injective p)
    have hU_pos : ∀ k ∈ U, 1 ≤ k := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      rw [hT_def] at hy
      exact Nat.pos_of_ne_zero ((ZMod.val_eq_zero y).not.mpr (Finset.ne_of_mem_erase hy))
    have hsum_U := sum_ge_choose_two_of_forall_pos U.card U rfl hU_pos
    have hsum_eq : ∑ k ∈ U, k = ∑ x ∈ S₂, (ψ x).val := by
      rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ ZMod.val_injective p h)]
      have h0 : ∑ y ∈ T, y.val = ∑ y ∈ S₂.image ψ, y.val := by
        by_cases hmem0 : (0 : ZMod p) ∈ S₂.image ψ
        · have hadd := Finset.add_sum_erase (S₂.image ψ) ZMod.val hmem0
          rw [ZMod.val_zero, zero_add, ← hT_def] at hadd
          exact hadd
        · rw [hT_def, Finset.erase_eq_of_notMem hmem0]
      rw [h0, Finset.sum_image (fun x₁ _ x₂ _ h ↦ hψ_inj h)]
    have hle_rs : ∑ x ∈ S₂, (ψ x).val ≤
        rangeSum (g * (Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
      rw [← Finset.sum_congr rfl heval_S₂, rangeSum_def]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ S₂)
    rw [hU_card, hsum_eq] at hsum_U
    have hquad_r : 2 * p < T.card * (T.card + 1) := by
      have : 5 ≤ (p - 3) / 2 := by omega
      have : p = 2 * ((p - 3) / 2) + 3 := by omega
      nlinarith
    omega

/-- Small-prime sharpness witness at `p = 5` (`main.tex` line 435): `(X ^ 2 - 1) * X` over `ZMod 5`
has `natDegree = (5 + 1) / 2`, is divisible by `X ^ ((5 - 1) / 2) - 1`, yet `rangeSum = 5`. -/
theorem exists_dvd_X_pow_half_pred_sub_one_rangeSum_eq_five :
    ∃ f : Polynomial (ZMod 5),
      f.natDegree = (5 + 1) / 2 ∧ (Polynomial.X ^ ((5 - 1) / 2) - 1) ∣ f ∧ rangeSum f = 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1) * Polynomial.X, ?_, dvd_mul_right _ _, ?_⟩
  · have hm : (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 5)).Monic :=
      Polynomial.C_1 (R := ZMod 5) ▸ Polynomial.monic_X_pow_sub_C 1 (by decide)
    have hd2 : (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 5)).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide),
        Polynomial.natDegree_X_pow]
    rw [hm.natDegree_mul Polynomial.monic_X, hd2, Polynomial.natDegree_X]
  · rw [rangeSum_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    decide

end Papers.arxiv_2409_16437
