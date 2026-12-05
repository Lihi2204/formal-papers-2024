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

public import Papers.arxiv_2412_02652.Defs
public import Papers.arxiv_2412_02652.SumSquares

import Papers.arxiv_2412_02652.Preliminaries

/-!
# Explicit counts of `3`-potent and `4`-potent elements in `ℍ[ZMod p]`

This module formalizes Section 2 ($3$-potent / tripotent elements) and Section 3 ($4$-potent
elements) of Cristina Flaut and Andreea Baias, *"The number of $k$-potent elements in the
quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$"* (`arXiv:2412.02652v1`), proved in Lean with
standard axioms.

In Section 2, decomposing $3$-potent elements into the norm-zero Case 1 ($p(p + 1)$ elements) and
the nonzero-norm Case 2 ($x = -1$ for nonzero trace and $p(p + 1)$ pure roots of $-1$ for zero
trace) yields the closed-form count $\mathcal{I}_p(3) = 2p^2 + 2p + 1$ for every odd prime $p$.

In Section 3, combining the cubic Cayley–Hamilton identity
$x^3 = (\mathbf{t}_x^2 - \mathbf{n}_x)x - \mathbf{t}_x \mathbf{n}_x$ with linear independence of
non-scalar quaternions from $1$ isolates the non-scalar unit locus $\mathbf{n}_x = \mathbf{t}_x^2$,
$\mathbf{t}_x^3 = -1$. For primes $p > 3$, every solution of $\mathbf{n}_x = \mathbf{t}_x^2$ and
$\mathbf{t}_x^3 = -1$ is non-scalar and each trace slice has constant cardinality
$\mathfrak{N}_4$ (`ZMod.nFour p`), establishing $\mathcal{I}_p(4) = \Theta_p(4)(p^2 + p + 1) +
\Upsilon_p(4)\mathfrak{N}_4$. At $p = 3$, the condition $3\mathbf{t}_x^2 = 0$ collapses the
imaginary fiber to the zero fiber of size $3^2 = 9$ and includes the scalar idempotent $1$,
leaving $9 - 1 = 8$ $4$-potent elements as recorded in Example 18(i).

## Main declarations

* `Quaternion.card_isKPotent_three_and_normSq_eq_zero`,
  `Quaternion.isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero_iff`,
  `Quaternion.card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero`,
  `Quaternion.isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff`,
  `Quaternion.card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero`,
  `Quaternion.kPotentCount_three`, `Quaternion.kPotentCount_three_seven`: Section 2 case analysis,
  closed-form formula $\mathcal{I}_p(3) = 2p^2 + 2p + 1$, and $p = 7$ benchmark $\mathcal{I}_7(3) =
  113$.
* `ZMod.upsilonFour`, `ZMod.isSquare_three_mul_sq_iff_isSquare_three`,
  `ZMod.isSquare_three_mul_sq_iff`, `ZMod.nFour`, `ZMod.nFour_of_isSquare`,
  `ZMod.nFour_of_not_isSquare`, `ZMod.coe_nFour_of_isSquare`, `ZMod.coe_nFour_of_not_isSquare`,
  `ZMod.nFour_of_isSquare_three_mul_sq`, `ZMod.nFour_of_not_isSquare_three_mul_sq`: count
  $\Upsilon_p(4)$ of roots of $t^3 = -1$ in `ZMod p`, invariance of quadratic-residue character of
  $3a^2$, and trace-slice fiber count $\mathfrak{N}_4$.
* `Quaternion.card_isKPotent_four_and_normSq_eq_zero`,
  `Quaternion.not_isKPotent_four_of_normSq_ne_zero_of_reducedTrace_eq_zero`,
  `Quaternion.card_isKPotent_four_of_normSq_eq_sq_reducedTrace`,
  `Quaternion.kPotentCount_four_of_ne_three`, `Quaternion.prop16_three_counterexample`,
  `Quaternion.thm17_three_counterexample`, `Quaternion.kPotentCount_four`: Section 3 case analysis,
  symbolic formulas for $p \neq 3$, $p = 3$ boundary analysis, and unified formula for all odd
  primes $p$.
* `Quaternion.kPotentCount_four_three`, `Quaternion.kPotentCount_four_five`,
  `Quaternion.kPotentCount_four_seven`, `Quaternion.kPotentCount_four_eleven`,
  `Quaternion.kPotentCount_four_thirteen`, `Quaternion.kPotentCount_four_seventeen`,
  `Quaternion.kPotentCount_four_nineteen`, `Quaternion.kPotentCount_four_twenty_three`,
  `Quaternion.kPotentCount_four_twenty_nine`: explicit evaluations of $\mathcal{I}_p(4)$ for
  $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29\}$.

## Source correspondence

* Section 2, Case 1 & Case 2 (`main.tex` lines 293–342):
  `Quaternion.card_isKPotent_three_and_normSq_eq_zero`,
  `Quaternion.isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero_iff`,
  `Quaternion.card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero`,
  `Quaternion.isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff`,
  `Quaternion.card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero`.
* Section 2, Theorem 14 & Conclusions C++ check (`main.tex` lines 344–352, 1044):
  `Quaternion.kPotentCount_three`, `Quaternion.kPotentCount_three_seven`.
* Section 3, Case 1 & Case 2(i) (`main.tex` lines 370–394):
  `Quaternion.card_isKPotent_four_and_normSq_eq_zero`,
  `Quaternion.not_isKPotent_four_of_normSq_ne_zero_of_reducedTrace_eq_zero`.
* Section 3, Case 2(ii) & Remark 15 (`main.tex` lines 416–452): `ZMod.upsilonFour`,
  `ZMod.isSquare_three_mul_sq_iff_isSquare_three`, `ZMod.isSquare_three_mul_sq_iff`, `ZMod.nFour`,
  `ZMod.coe_nFour_of_isSquare`, `ZMod.coe_nFour_of_not_isSquare`,
  `ZMod.nFour_of_isSquare_three_mul_sq`, `ZMod.nFour_of_not_isSquare_three_mul_sq`.
* Section 3, Proposition 16 & Theorem 17 (`main.tex` lines 454–471):
  `Quaternion.card_isKPotent_four_of_normSq_eq_sq_reducedTrace`,
  `Quaternion.kPotentCount_four_of_ne_three`, `Quaternion.kPotentCount_four`.
* Section 3, Example 18(i)–(vii) & Conclusions C++ check (`main.tex` lines 473–590, 1076):
  `Quaternion.kPotentCount_four_three`, `Quaternion.kPotentCount_four_five`,
  `Quaternion.kPotentCount_four_seven`, `Quaternion.kPotentCount_four_eleven`,
  `Quaternion.kPotentCount_four_thirteen`, `Quaternion.kPotentCount_four_seventeen`,
  `Quaternion.kPotentCount_four_nineteen`, `Quaternion.kPotentCount_four_twenty_three`,
  `Quaternion.kPotentCount_four_twenty_nine`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped _root_.Quaternion Papers.arxiv_2412_02652 Papers.arxiv_2412_02652.QuaternionAlgebra
open _root_.Quaternion _root_.QuaternionAlgebra

/-! ### 1. Section 2: Explicit count of `3`-potent elements in `ℍ[ZMod p]` -/

namespace Quaternion

private lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one
  exact Nat.not_odd_iff_even.mpr (hp2 ▸ even_two) hp

private lemma isKPotent_three_and_normSq_ne_zero_iff {p : ℕ} [Fact p.Prime] (x : ℍ[ZMod p]) :
    IsKPotent 3 x ∧ Quaternion.normSq x ≠ 0 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
  refine ⟨fun ⟨hkp, hn⟩ ↦ ?_, fun ⟨hsq, hne1⟩ ↦ ?_⟩
  · obtain ⟨u, hu, hord⟩ := (isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 3) hn).mp hkp
    have hu2 : u ^ 2 = 1 := by
      rw [show (2 : ℕ) = 3 - 1 from rfl, ← hord, pow_orderOf_eq_one]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord
      omega
    refine ⟨?_, ?_⟩
    · rw [← hu, ← Units.val_pow_eq_pow_val, hu2, Units.val_one]
    · intro hx1
      apply hu_ne1
      apply Units.ext
      rw [hu, hx1, Units.val_one]
  · have hn : Quaternion.normSq x ≠ 0 := by
      intro hn0
      have h1 : Quaternion.normSq (x ^ 2) = 0 := by rw [map_pow, hn0, sq, mul_zero]
      rw [hsq, map_one] at h1
      exact one_ne_zero h1
    refine ⟨isKPotent_three_iff.mpr ⟨?_, ?_⟩, hn⟩
    · rw [pow_succ, hsq, one_mul]
    · intro h2
      exact hne1 (hsq.symm.trans h2).symm

section ThreePotent

/-- For an odd prime `p`, the number of `3`-potent quaternions in `ℍ[ZMod p]` with vanishing norm
`normSq x = 0` is `p * (p + 1)`. -/
theorem card_isKPotent_three_and_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 3 x ∧ Quaternion.normSq x = 0).card =
      p * (p + 1) := by
  rw [card_isKPotent_and_normSq_eq_zero p hp (by decide : 3 ≤ 3), ZMod.thetaCount_three p hp,
    one_mul]

/-- For an odd prime `p`, a quaternion `x : ℍ[ZMod p]` is `3`-potent with nonzero norm and nonzero
reduced trace if and only if `x = -1`. -/
theorem isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero_iff {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (x : ℍ[ZMod p]) :
    IsKPotent 3 x ∧
        Quaternion.normSq x ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ↔
      x = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  rw [← and_assoc, isKPotent_three_and_normSq_ne_zero_iff]
  refine ⟨fun ⟨⟨hsq, hne1⟩, htr⟩ ↦ ?_, fun hx ↦ ?_⟩
  · set t : ZMod p := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
    set n : ZMod p := Quaternion.normSq x
    have hch := sq_eq_reducedTrace_mul_sub_normSq x
    rw [hsq] at hch
    have htx : t • x = algebraMap (ZMod p) ℍ[ZMod p] (1 + n) := by
      rw [← Quaternion.coe_mul_eq_smul, Quaternion.algebraMap_def, Quaternion.coe_add,
        Quaternion.coe_one]
      exact sub_eq_iff_eq_add.mp hch.symm
    have hx_alg : x = algebraMap (ZMod p) ℍ[ZMod p] (t⁻¹ * (1 + n)) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul, ← Algebra.algebraMap_eq_smul_one, ← htx,
        smul_smul, inv_mul_cancel₀ htr, one_smul]
    set r : ZMod p := t⁻¹ * (1 + n)
    have hr_sq : r ^ 2 = 1 := by
      apply Quaternion.algebraMap_injective
      rw [map_pow, ← hx_alg, hsq, map_one]
    rcases sq_eq_one_iff.mp hr_sq with hr1 | hr_neg1
    · exfalso
      apply hne1
      rw [hx_alg, hr1, map_one]
    · rw [hx_alg, hr_neg1, map_neg, map_one]
  · subst hx
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · intro hneg1
      have hre := congrArg QuaternionAlgebra.re hneg1
      simp only [Quaternion.re_neg, Quaternion.re_one] at hre
      exact h2 (by linear_combination -hre)
    · rw [QuaternionAlgebra.reducedTrace_zero_middle]
      simp only [Quaternion.re_neg, Quaternion.re_one, mul_neg, mul_one, neg_ne_zero]
      exact h2

/-- For an odd prime `p`, there is a unique `3`-potent quaternion in `ℍ[ZMod p]` with nonzero norm
and nonzero reduced trace (namely `-1`). -/
theorem card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero (p : ℕ) [Fact p.Prime]
    (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 3 x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0).card = 1 := by
  have heq :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 3 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0) = {-1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero_iff hp]
  rw [heq, Finset.card_singleton]

/-- For an odd prime `p`, a quaternion `x : ℍ[ZMod p]` is `3`-potent with nonzero norm and zero
reduced trace if and only if `x.re = 0` and `1 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0`. -/
theorem isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (x : ℍ[ZMod p]) :
    IsKPotent 3 x ∧
        Quaternion.normSq x ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ↔
      x.re = 0 ∧ 1 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 := by
  rw [← and_assoc, isKPotent_three_and_normSq_ne_zero_iff]
  refine ⟨fun ⟨⟨hsq, _⟩, htr⟩ ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hre : x.re = 0 := (reducedTrace_eq_zero_iff_re_eq_zero hp x).mp htr
    have hch := sq_eq_reducedTrace_mul_sub_normSq x
    rw [hsq, htr, Quaternion.coe_zero, zero_mul, zero_sub] at hch
    have hn_neg1 : Quaternion.normSq x = -1 := by
      have hre_ch := congrArg QuaternionAlgebra.re hch
      simp only [Quaternion.re_one, Quaternion.re_neg, Quaternion.re_coe] at hre_ch
      linear_combination hre_ch
    rw [Quaternion.normSq_def', hre, sq, mul_zero, zero_add] at hn_neg1
    exact ⟨hre, by linear_combination hn_neg1⟩
  · have htr : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 :=
      (reducedTrace_eq_zero_iff_re_eq_zero hp x).mpr hre
    have hn : Quaternion.normSq x = -1 := by
      rw [Quaternion.normSq_def', hre]
      linear_combination him
    refine ⟨⟨?_, ?_⟩, htr⟩
    · rw [sq_eq_reducedTrace_mul_sub_normSq, htr, hn, Quaternion.coe_zero, zero_mul, zero_sub,
      Quaternion.coe_neg,
        Quaternion.coe_one, neg_neg]
    · intro hx1
      have hre1 := congrArg QuaternionAlgebra.re hx1
      rw [hre, Quaternion.re_one] at hre1
      exact zero_ne_one hre1

/-- For an odd prime `p`, the number of `3`-potent quaternions in `ℍ[ZMod p]` with nonzero norm and
zero reduced trace is `p * (p + 1)`. -/
theorem card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero (p : ℕ) [Fact p.Prime]
    (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 3 x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0).card =
      p * (p + 1) := by
  have hfilter :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 3 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
            Quaternion.normSq x = -1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff hp,
      reducedTrace_eq_zero_iff_re_eq_zero hp]
    refine ⟨fun ⟨hre, him⟩ ↦ ⟨hre, ?_⟩, fun ⟨hre, hn⟩ ↦ ⟨hre, ?_⟩⟩
    · rw [Quaternion.normSq_def', hre]
      linear_combination him
    · rw [Quaternion.normSq_def', hre] at hn
      linear_combination hn
  rw [hfilter, card_reducedTrace_eq_zero_and_normSq_eq hp (-1), ZMod.card_three_sq_eq_neg_one p hp]

/-- For an odd prime `p`, the total number of `3`-potent (tripotent) elements in `ℍ[ZMod p]` is
`2 * p ^ 2 + 2 * p + 1`. -/
theorem kPotentCount_three (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Quaternion.kPotentCount p 3 = 2 * p ^ 2 + 2 * p + 1 := by
  rw [kPotentCount_eq_card_filter]
  let S := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 3 x
  have hpart1 := Finset.card_filter_add_card_filter_not (s := S)
    (fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0)
  have h0 :
      (S.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 3 x ∧ Quaternion.normSq x = 0 := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  let S_nz := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 3 x ∧ Quaternion.normSq x ≠ 0
  have hnz : (S.filter fun x : ℍ[ZMod p] ↦ ¬ Quaternion.normSq x = 0) = S_nz := by
    ext x
    simp only [S, S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart2 := Finset.card_filter_add_card_filter_not (s := S_nz)
    (fun x : ℍ[ZMod p] ↦ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0)
  have htr0 :
      (S_nz.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 3 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 := by
    ext x
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have htr_nz :
      (S_nz.filter fun x : ℍ[ZMod p] ↦
          ¬ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 3 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 := by
    ext x
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [htr0, htr_nz,
    card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_eq_zero p hp,
    card_isKPotent_three_and_normSq_ne_zero_and_reducedTrace_ne_zero p hp] at hpart2
  rw [h0, hnz, card_isKPotent_three_and_normSq_eq_zero p hp, ← hpart2] at hpart1
  rw [← hpart1]
  ring

/-- Concrete benchmark at `p = 7`: `ℍ[ZMod 7]` has `113` tripotent elements. -/
theorem kPotentCount_three_seven : Quaternion.kPotentCount 7 3 = 113 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [kPotentCount_three 7 (by decide)]
  rfl

end ThreePotent

end Quaternion

/-! ### 2. Section 3 arithmetic invariants `ZMod.upsilonFour` and `ZMod.nFour` -/

namespace ZMod

/-- Number $\Upsilon_p(4)$ of solutions `t : ZMod p` to the cubic equation `t ^ 3 = -1`. -/
noncomputable def upsilonFour (p : ℕ) : ℕ :=
  Nat.card {t : ZMod p // t ^ 3 = -1}

/-- Definitional expansion of `ZMod.upsilonFour`. -/
theorem upsilonFour_def (p : ℕ) :
    upsilonFour p = Nat.card {t : ZMod p // t ^ 3 = -1} := by
  rfl

/-- For nonzero `p`, `ZMod.upsilonFour p` equals the cardinality of the `Finset.univ` filter of
roots of `t ^ 3 = -1` in `ZMod p`. -/
theorem upsilonFour_eq_card_filter (p : ℕ) [NeZero p] :
    upsilonFour p = (Finset.univ.filter fun t : ZMod p ↦ t ^ 3 = -1).card := by
  rw [upsilonFour_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Over a prime field `ZMod p`, `3 * a ^ 2` is a square for nonzero `a : ZMod p` if and only if `3`
is a square in `ZMod p`. -/
theorem isSquare_three_mul_sq_iff_isSquare_three {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) : IsSquare (3 * a ^ 2) ↔ IsSquare (3 : ZMod p) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r * a⁻¹, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s * a, ?_⟩⟩
  · have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    apply mul_right_cancel₀ ha2
    linear_combination hr - (r ^ 2 * (a⁻¹ * a + 1)) * h1
  · rw [hs]
    ring

/-- Over a prime field `ZMod p`, for any two nonzero elements `a, b : ZMod p`, `3 * a ^ 2` is a
square if and only if `3 * b ^ 2` is a square. -/
theorem isSquare_three_mul_sq_iff {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) : IsSquare (3 * a ^ 2) ↔ IsSquare (3 * b ^ 2) :=
  (isSquare_three_mul_sq_iff_isSquare_three ha).trans
    (isSquare_three_mul_sq_iff_isSquare_three hb).symm

/-- Closed-form ternary trace-slice formula $\mathfrak{N}_4$ (giving the `4`-potent trace-slice
fiber count for odd primes `p ≠ 3`): `2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p` when
`3` is a square in `ZMod p`, and `p * twoSqNonzeroCount p` otherwise. -/
noncomputable def nFour (p : ℕ) : ℕ := by
  classical
  exact if IsSquare (3 : ZMod p) then
    2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p
  else
    p * twoSqNonzeroCount p

/-- Definitional expansion of `ZMod.nFour` under any `Decidable (IsSquare (3 : ZMod p))`
instance. -/
theorem nFour_def (p : ℕ) [Decidable (IsSquare (3 : ZMod p))] :
    nFour p =
      if IsSquare (3 : ZMod p) then
        2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p
      else
        p * twoSqNonzeroCount p := by
  rw [nFour]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Evaluation of `ZMod.nFour p` when `3` is a square in `ZMod p`. -/
theorem nFour_of_isSquare {p : ℕ} (h : IsSquare (3 : ZMod p)) :
    nFour p = 2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p := by
  classical
  rw [nFour_def, ite_eq_left_iff]
  exact fun hn ↦ (hn h).elim

/-- Evaluation of `ZMod.nFour p` when `3` is not a square in `ZMod p`. -/
theorem nFour_of_not_isSquare {p : ℕ} (h : ¬ IsSquare (3 : ZMod p)) :
    nFour p = p * twoSqNonzeroCount p := by
  classical
  rw [nFour_def, ite_eq_right_iff]
  exact fun hs ↦ (h hs).elim

/-- Real-valued trigonometric formula for `ZMod.nFour p` when `3` is a square in `ZMod p` (`p` an
odd prime). -/
theorem coe_nFour_of_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p) (h : IsSquare (3 : ZMod p)) :
    (nFour p : ℝ) =
      2 * (twoSqZeroCount p : ℝ) +
        ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [nFour_of_isSquare h, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp2,
    Nat.cast_ofNat, coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- Real-valued trigonometric formula for `ZMod.nFour p` when `3` is not a square in `ZMod p` (`p`
an odd prime). -/
theorem coe_nFour_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (h : ¬ IsSquare (3 : ZMod p)) :
    (nFour p : ℝ) = (p : ℝ) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)) := by
  rw [nFour_of_not_isSquare h, Nat.cast_mul, coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- Evaluation of `ZMod.nFour p` when `3 * t ^ 2` is a square for nonzero `t : ZMod p`. -/
theorem nFour_of_isSquare_three_mul_sq {p : ℕ} [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (h : IsSquare (3 * t ^ 2)) :
    nFour p = 2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p :=
  nFour_of_isSquare ((isSquare_three_mul_sq_iff_isSquare_three ht).mp h)

/-- Evaluation of `ZMod.nFour p` when `3 * t ^ 2` is not a square in `ZMod p`. -/
theorem nFour_of_not_isSquare_three_mul_sq {p : ℕ} [Fact p.Prime] {t : ZMod p}
    (h : ¬ IsSquare (3 * t ^ 2)) :
    nFour p = p * twoSqNonzeroCount p := by
  refine nFour_of_not_isSquare fun ⟨s, hs⟩ ↦ h ⟨s * t, ?_⟩
  rw [hs]
  ring

end ZMod

/-! ### 3. Section 3: Explicit count of `4`-potent elements in `ℍ[ZMod p]` -/

namespace Quaternion

private lemma cube_eq_reducedTrace_normSq {R : Type*} [CommRing R] (x : ℍ[R]) :
    x ^ 3 =
      (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x ^ 2 - Quaternion.normSq x) • x +
        algebraMap R ℍ[R]
          (-(QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x * Quaternion.normSq x)) := by
  set t : R := QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x
  set n : R := Quaternion.normSq x
  have hsq : x ^ 2 = (t : ℍ[R]) * x - ((n : R) : ℍ[R]) := sq_eq_reducedTrace_mul_sub_normSq x
  calc x ^ 3 = x ^ 2 * x := pow_succ x 2
    _ = ((t : ℍ[R]) * x - ((n : R) : ℍ[R])) * x := by rw [hsq]
    _ = (t : ℍ[R]) * (x * x) - ((n : R) : ℍ[R]) * x := by
        rw [sub_mul, mul_assoc]
    _ = (t : ℍ[R]) * ((t : ℍ[R]) * x - ((n : R) : ℍ[R])) - ((n : R) : ℍ[R]) * x := by
        rw [← sq, hsq]
    _ = ((t ^ 2 - n : R) : ℍ[R]) * x + ((-(t * n) : R) : ℍ[R]) := by
        rw [mul_sub, ← mul_assoc, ← Quaternion.coe_mul, ← sq, ← Quaternion.coe_mul,
          Quaternion.coe_sub, sub_mul, Quaternion.coe_neg]
        abel
    _ = (t ^ 2 - n) • x + algebraMap R ℍ[R] (-(t * n)) := by
        rw [Quaternion.coe_mul_eq_smul, Quaternion.algebraMap_def]

private lemma isKPotent_four_and_normSq_ne_zero_iff {p : ℕ} [Fact p.Prime] (x : ℍ[ZMod p]) :
    IsKPotent 4 x ∧ Quaternion.normSq x ≠ 0 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
  refine ⟨fun ⟨hkp, hn⟩ ↦ ?_, fun ⟨hcube, hne1⟩ ↦ ?_⟩
  · obtain ⟨u, hu, hord⟩ := (isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 4) hn).mp hkp
    have hu3 : u ^ 3 = 1 := by
      rw [show (3 : ℕ) = 4 - 1 from rfl, ← hord, pow_orderOf_eq_one]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord
      omega
    refine ⟨?_, ?_⟩
    · rw [← hu, ← Units.val_pow_eq_pow_val, hu3, Units.val_one]
    · intro hx1
      apply hu_ne1
      apply Units.ext
      rw [hu, hx1, Units.val_one]
  · have hn : Quaternion.normSq x ≠ 0 := by
      intro hn0
      have h1 : Quaternion.normSq (x ^ 3) = 0 := by rw [map_pow, hn0]; simp
      rw [hcube, map_one] at h1
      exact one_ne_zero h1
    refine ⟨isKPotent_four_iff.mpr ⟨?_, ?_, ?_⟩, hn⟩
    · rw [pow_succ, hcube, one_mul]
    · intro h2
      have hx3_eq_x : x ^ 3 = x := by
        rw [pow_succ, h2, ← sq, h2]
      exact hne1 (hcube.symm.trans hx3_eq_x).symm
    · intro h3
      exact hne1 (hcube.symm.trans h3).symm

private lemma nonScalar_isKPotent_four_iff {p : ℕ} [Fact p.Prime] {x : ℍ[ZMod p]}
    (hx : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) :
    IsKPotent 4 x ∧ Quaternion.normSq x ≠ 0 ↔
      Quaternion.normSq x = QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 ∧
        Quaternion.normSq x * QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = -1 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 3 = -1 := by
  set t : ZMod p := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
  set n : ZMod p := Quaternion.normSq x
  rw [isKPotent_four_and_normSq_ne_zero_iff]
  have hne1 : x ≠ 1 := fun h1 ↦ hx ⟨1, by simpa using h1.symm⟩
  rw [and_iff_left hne1]
  refine ⟨fun hcube ↦ ?_, fun ⟨hn_eq, hnt, _⟩ ↦ ?_⟩
  · have hlin : (t ^ 2 - n) • x + algebraMap (ZMod p) ℍ[ZMod p] (-(t * n) - 1) = 0 := by
      rw [map_sub, map_one, ← add_sub_assoc, ← cube_eq_reducedTrace_normSq x, hcube, sub_self]
    obtain ⟨ht2n, htn⟩ := (smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx).mp hlin
    have hn_eq : n = t ^ 2 := (sub_eq_zero.mp ht2n).symm
    have hnt : n * t = -1 := by linear_combination -htn
    have ht3 : t ^ 3 = -1 := by
      calc t ^ 3 = t ^ 2 * t := by ring
        _ = n * t := by rw [hn_eq]
        _ = -1 := hnt
    exact ⟨hn_eq, hnt, ht3⟩
  · have htn : -(t * n) = 1 := by rw [mul_comm, hnt, neg_neg]
    rw [cube_eq_reducedTrace_normSq]
    change (t ^ 2 - n) • x + algebraMap (ZMod p) ℍ[ZMod p] (-(t * n)) = 1
    rw [htn, hn_eq, sub_self, zero_smul, zero_add, map_one]

private lemma not_mem_range_of_normSq_eq_sq_reducedTrace {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {x : ℍ[ZMod p]}
    (hn : Quaternion.normSq x = QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2)
    (ht3 : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 3 = -1) :
    x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
  rintro ⟨r, rfl⟩
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hp_eq : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
      (Fact.out : p.Prime).ne_one
    exact hp3 hp_eq
  rw [QuaternionAlgebra.reducedTrace_algebraMap] at hn ht3
  rw [Quaternion.algebraMap_def, Quaternion.normSq_coe] at hn
  have hr2 : (3 : ZMod p) * r ^ 2 = 0 := by linear_combination -hn
  have hr0 : r = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr2).resolve_left h3_ne)
  rw [hr0, mul_zero, zero_pow (by decide : 3 ≠ 0)] at ht3
  exact neg_ne_zero.mpr one_ne_zero ht3.symm

section FourPotent

/-- For an odd prime `p`, the number of `4`-potent quaternions in `ℍ[ZMod p]` with vanishing norm
`normSq x = 0` equals `ZMod.thetaCount p 4 * (p * (p + 1))`. -/
theorem card_isKPotent_four_and_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 4 x ∧ Quaternion.normSq x = 0).card =
      ZMod.thetaCount p 4 * (p * (p + 1)) :=
  card_isKPotent_and_normSq_eq_zero p hp (by decide : 3 ≤ 4)

/-- For an odd prime `p`, no quaternion `x : ℍ[ZMod p]` with nonzero norm and vanishing reduced
trace can be `4`-potent. -/
theorem not_isKPotent_four_of_normSq_ne_zero_of_reducedTrace_eq_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {x : ℍ[ZMod p]} (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) :
    ¬ IsKPotent 4 x := by
  intro hkp
  obtain ⟨u, hu, hord⟩ := (isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 4) hn).mp hkp
  have hx3 : x ^ 3 = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, show (3 : ℕ) = 4 - 1 from rfl, ← hord,
      pow_orderOf_eq_one, Units.val_one]
  have hn3 : Quaternion.normSq x ^ 3 = 1 := by
    rw [← map_pow, hx3, map_one]
  have hx3' : x ^ 3 = (-Quaternion.normSq x) • x := by
    rw [cube_eq_reducedTrace_normSq, ht, sq, mul_zero, zero_sub, zero_mul, neg_zero, map_zero,
      add_zero]
  have hnx : ((-Quaternion.normSq x : ZMod p) : ℍ[ZMod p]) * x = 1 := by
    rw [Quaternion.coe_mul_eq_smul, ← hx3', hx3]
  have hneg_n3 : (-Quaternion.normSq x) ^ 3 = 1 := by
    apply Quaternion.coe_injective
    rw [Quaternion.coe_pow, Quaternion.coe_one]
    calc ((-Quaternion.normSq x : ZMod p) : ℍ[ZMod p]) ^ 3
        = ((-Quaternion.normSq x : ZMod p) : ℍ[ZMod p]) ^ 3 * x ^ 3 := by rw [hx3, mul_one]
      _ = (((-Quaternion.normSq x : ZMod p) : ℍ[ZMod p]) * x) ^ 3 :=
          ((Quaternion.coe_commute (-Quaternion.normSq x) x).mul_pow 3).symm
      _ = 1 := by rw [hnx, one_pow]
  have h2_zero : (2 : ZMod p) = 0 := by
    have hneg : -(Quaternion.normSq x ^ 3) = 1 := by linear_combination hneg_n3
    linear_combination -hn3 - hneg
  exact two_ne_zero_of_odd_prime hp h2_zero

/-- For any odd prime `p ≠ 3`, the number of `4`-potent quaternions `x : ℍ[ZMod p]` satisfying
`normSq x = reducedTrace x ^ 2`, `normSq x * reducedTrace x = -1`, and `reducedTrace x ^ 3 = -1`
equals `ZMod.upsilonFour p * ZMod.nFour p`. -/
theorem card_isKPotent_four_of_normSq_eq_sq_reducedTrace {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (hp3 : p ≠ 3) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 4 x ∧
          Quaternion.normSq x =
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 ∧
          Quaternion.normSq x *
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = -1 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 3 = -1).card =
      ZMod.upsilonFour p * ZMod.nFour p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one)
  let T := Finset.univ.filter fun t : ZMod p ↦ t ^ 3 = -1
  let fiber (t : ZMod p) : Finset ℍ[ZMod p] :=
    Finset.univ.filter fun x : ℍ[ZMod p] ↦
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t ∧
        Quaternion.normSq x = t ^ 2
  have hbiUnion :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 4 x ∧
            Quaternion.normSq x =
              QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 ∧
            Quaternion.normSq x *
              QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = -1 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 3 = -1) =
        T.biUnion fiber := by
    ext x
    simp only [T, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun ⟨_, hn_eq, _, ht3⟩ ↦ ⟨_, ht3, rfl, hn_eq⟩, fun ⟨t, ht3, htr, hn_eq⟩ ↦ ?_⟩
    rw [← htr] at hn_eq ht3
    have hnt :
        Quaternion.normSq x * QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = -1 := by
      rw [hn_eq, ← pow_succ, ht3]
    have hx_nsc : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) :=
      not_mem_range_of_normSq_eq_sq_reducedTrace hp3 hn_eq ht3
    have hkp : IsKPotent 4 x :=
      ((nonScalar_isKPotent_four_iff hx_nsc).mpr ⟨hn_eq, hnt, ht3⟩).1
    exact ⟨hkp, hn_eq, hnt, ht3⟩
  have hdisj : Set.PairwiseDisjoint (T : Set (ZMod p)) fiber := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, fiber, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro x hx1 hx2
    exact hne (hx1.1.symm.trans hx2.1)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hfib_card : ∀ t ∈ T, (fiber t).card = ZMod.nFour p := by
    intro t ht
    have ht3 : t ^ 3 = -1 := (Finset.mem_filter.mp ht).2
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at ht3
      exact neg_ne_zero.mpr one_ne_zero ht3.symm
    have ha0 : (2 : ZMod p)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero h2) ht0
    have htarget : t ^ 2 - (2⁻¹ * t) ^ 2 = 3 * (2⁻¹ * t) ^ 2 := by
      have h4 : (4 : ZMod p) * (2⁻¹ * t) ^ 2 = t ^ 2 := by
        calc (4 : ZMod p) * (2⁻¹ * t) ^ 2
            = (2 * (2 : ZMod p)⁻¹) ^ 2 * t ^ 2 := by ring
          _ = 1 ^ 2 * t ^ 2 := by rw [mul_inv_cancel₀ h2]
          _ = t ^ 2 := by rw [one_pow, one_mul]
      linear_combination -h4
    rw [card_reducedTrace_eq_and_normSq_eq hp t (t ^ 2), htarget]
    by_cases hsq3 : IsSquare (3 : ZMod p)
    · have hsq_a : IsSquare (3 * (2⁻¹ * t) ^ 2) :=
        (ZMod.isSquare_three_mul_sq_iff_isSquare_three ha0).mpr hsq3
      have h3a_ne : (3 : ZMod p) * (2⁻¹ * t) ^ 2 ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 ha0)
      rw [ZMod.card_three_sq_eq_of_isSquare hp h3a_ne hsq_a, ZMod.nFour_of_isSquare hsq3]
    · have hnsq_a : ¬ IsSquare (3 * (2⁻¹ * t) ^ 2) :=
        mt (ZMod.isSquare_three_mul_sq_iff_isSquare_three ha0).mp hsq3
      rw [ZMod.card_three_sq_eq_of_not_isSquare hp hnsq_a, ZMod.nFour_of_not_isSquare hsq3]
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
    ZMod.upsilonFour_eq_card_filter p]

/-- For any odd prime `p ≠ 3`, the number of `4`-potent elements in `ℍ[ZMod p]` is
`ZMod.thetaCount p 4 * (p ^ 2 + p + 1) + ZMod.upsilonFour p * ZMod.nFour p`. -/
theorem kPotentCount_four_of_ne_three {p : ℕ} [Fact p.Prime] (hp : Odd p) (hp3 : p ≠ 3) :
    Quaternion.kPotentCount p 4 =
      ZMod.thetaCount p 4 * (p ^ 2 + p + 1) + ZMod.upsilonFour p * ZMod.nFour p := by
  rw [kPotentCount_eq_card_filter]
  let S := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 4 x
  have hpart1 := Finset.card_filter_add_card_filter_not (s := S)
    (fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0)
  have h0 :
      (S.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 4 x ∧ Quaternion.normSq x = 0 := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  let S_nz := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 4 x ∧ Quaternion.normSq x ≠ 0
  have hnz : (S.filter fun x : ℍ[ZMod p] ↦ ¬ Quaternion.normSq x = 0) = S_nz := by
    ext x
    simp only [S, S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart2 := Finset.card_filter_add_card_filter_not (s := S_nz)
    (fun x : ℍ[ZMod p] ↦ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]))
  have hsc :
      (S_nz.filter fun x : ℍ[ZMod p] ↦ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 4 x ∧ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
    ext x
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hkp, _⟩, hmem⟩ ↦ ⟨hkp, hmem⟩, fun ⟨hkp, r, hr⟩ ↦ ⟨⟨hkp, ?_⟩, r, hr⟩⟩
    intro hn0
    rw [← hr, Quaternion.algebraMap_def, Quaternion.normSq_coe] at hn0
    have hr0 : r = 0 := eq_zero_of_pow_eq_zero hn0
    rw [hr0, map_zero] at hr
    rw [← hr] at hkp
    exact hkp.pow_ne (by decide : 1 < 2) (by decide : 2 < 4) (by simp)
  have hnsc :
      (S_nz.filter fun x : ℍ[ZMod p] ↦ x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 4 x ∧
            Quaternion.normSq x =
              QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 ∧
            Quaternion.normSq x *
              QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = -1 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 3 = -1 := by
    ext x
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hkp, hn⟩, hx_nsc⟩ ↦ ?_, fun ⟨hkp, hn_eq, hnt, ht3⟩ ↦ ?_⟩
    · obtain ⟨hn_eq, hnt, ht3⟩ := (nonScalar_isKPotent_four_iff hx_nsc).mp ⟨hkp, hn⟩
      exact ⟨hkp, hn_eq, hnt, ht3⟩
    · have hx_nsc := not_mem_range_of_normSq_eq_sq_reducedTrace hp3 hn_eq ht3
      have hn : Quaternion.normSq x ≠ 0 := by
        intro hn0
        rw [hn0, zero_mul] at hnt
        exact neg_ne_zero.mpr one_ne_zero hnt.symm
      exact ⟨⟨hkp, hn⟩, hx_nsc⟩
  rw [hsc, hnsc, card_isKPotent_and_mem_range_algebraMap p (by decide : 3 ≤ 4),
    card_isKPotent_four_of_normSq_eq_sq_reducedTrace hp hp3] at hpart2
  rw [h0, hnz, card_isKPotent_four_and_normSq_eq_zero p hp, ← hpart2] at hpart1
  rw [← hpart1]
  ring

private lemma card_prop16_set_three :
    (Finset.univ.filter fun x : ℍ[ZMod 3] ↦
        IsKPotent 4 x ∧
          Quaternion.normSq x =
            QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 2 ∧
          Quaternion.normSq x *
            QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 3 = -1).card = 8 := by
  have hcube_zmod : ∀ a : ZMod 3, a ^ 3 = -1 → a = -1 := by decide
  have hm1_cube : (-1 : ZMod 3) ^ 3 = -1 := by decide
  have h2_eq_m1 : (2 : ZMod 3) = -1 := by decide
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  have htarget0 : (1 : ZMod 3) - (2 * (-1)) ^ 2 = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Odd 3 := by decide
  let fib := Finset.univ.filter fun x : ℍ[ZMod 3] ↦
    QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 ∧
      Quaternion.normSq x = 1
  have heq :
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦
          IsKPotent 4 x ∧
            Quaternion.normSq x =
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 2 ∧
            Quaternion.normSq x *
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 3 = -1) =
        fib.erase 1 := by
    ext x
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨fun ⟨hkp, hn_eq, _, ht3⟩ ↦ ?_, fun ⟨hne1, ht, hn⟩ ↦ ?_⟩
    · have hne1 : x ≠ 1 := fun h1 ↦ by
        rw [h1] at hkp
        exact hkp.pow_ne (by decide : 1 < 2) (by decide : 2 < 4) (one_pow 2)
      have ht_eq : QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 :=
        hcube_zmod _ ht3
      rw [ht_eq] at hn_eq
      exact ⟨hne1, ht_eq, by simpa using hn_eq⟩
    · have hn_eq :
          Quaternion.normSq x = QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 2 := by
        rw [hn, ht, neg_sq, one_pow]
      have hnt :
          Quaternion.normSq x * QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 := by
        rw [hn, ht, one_mul]
      have ht3 : QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 3 = -1 := by
        rw [ht]
        exact hm1_cube
      have hcube : x ^ 3 = 1 := by
        rw [cube_eq_reducedTrace_normSq, ht, hn, neg_sq, one_pow, sub_self, zero_smul, zero_add,
          mul_one, neg_neg, map_one]
      have hkp : IsKPotent 4 x :=
        ((isKPotent_four_and_normSq_ne_zero_iff x).mpr ⟨hcube, hne1⟩).1
      exact ⟨hkp, hn_eq, hnt, ht3⟩
  have h1_mem : (1 : ℍ[ZMod 3]) ∈ fib := by
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, map_one, and_true]
    rw [QuaternionAlgebra.reducedTrace_one]
    exact h2_eq_m1
  have hfib_card : fib.card = 9 := by
    have h2inv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right h22
    rw [card_reducedTrace_eq_and_normSq_eq hp (-1) 1, h2inv, htarget0,
      ZMod.card_three_sq_eq_zero 3 hp]
    rfl
  rw [heq, Finset.card_erase_of_mem h1_mem, hfib_card]

/-- Exact evaluation at `p = 3`: `ℍ[ZMod 3]` has `8` `4`-potent elements. -/
theorem kPotentCount_four_three : Quaternion.kPotentCount 3 4 = 8 := by
  have htheta : ZMod.thetaCount 3 4 = 0 := by
    rw [ZMod.thetaCount_four_eq_card_filter]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Odd 3 := by decide
  have h0_empty :
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ IsKPotent 4 x ∧ Quaternion.normSq x = 0) = ∅ := by
    rw [← Finset.card_eq_zero, card_isKPotent_four_and_normSq_eq_zero 3 hp, htheta, zero_mul]
  have hsc_empty :
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦
          IsKPotent 4 x ∧ x ∈ Set.range (algebraMap (ZMod 3) ℍ[ZMod 3])) = ∅ := by
    rw [← Finset.card_eq_zero, card_isKPotent_and_mem_range_algebraMap 3 (by decide : 3 ≤ 4),
      htheta]
  rw [kPotentCount_eq_card_filter, ← card_prop16_set_three]
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hkp ↦ ?_, fun h ↦ h.1⟩
  have hn : Quaternion.normSq x ≠ 0 := by
    intro hn0
    have hmem : x ∈ Finset.univ.filter
        (fun w : ℍ[ZMod 3] ↦ IsKPotent 4 w ∧ Quaternion.normSq w = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hkp, hn0⟩
    rw [h0_empty] at hmem
    exact Finset.notMem_empty x hmem
  have hx_nsc : x ∉ Set.range (algebraMap (ZMod 3) ℍ[ZMod 3]) := by
    intro hsc
    have hmem : x ∈ Finset.univ.filter
        (fun w : ℍ[ZMod 3] ↦ IsKPotent 4 w ∧ w ∈ Set.range (algebraMap (ZMod 3) ℍ[ZMod 3])) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hkp, hsc⟩
    rw [hsc_empty] at hmem
    exact Finset.notMem_empty x hmem
  obtain ⟨hn_eq, hnt, ht3⟩ := (nonScalar_isKPotent_four_iff hx_nsc).mp ⟨hkp, hn⟩
  exact ⟨hkp, hn_eq, hnt, ht3⟩

/-- Boundary discrepancy at `p = 3` for the non-scalar `4`-potent locus: `3` is an odd prime for
which the locus `normSq x = reducedTrace x ^ 2`, `normSq x * reducedTrace x = -1`,
`reducedTrace x ^ 3 = -1` of `4`-potent elements has cardinality `8`, whereas
`ZMod.upsilonFour 3 * ZMod.nFour 3 = 6` (and the non-square branch evaluates to `12`). -/
theorem prop16_three_counterexample :
    Nat.Prime 3 ∧
      Odd 3 ∧
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦
          IsKPotent 4 x ∧
            Quaternion.normSq x =
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 2 ∧
            Quaternion.normSq x *
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 3 = -1).card = 8 ∧
      ZMod.upsilonFour 3 * ZMod.nFour 3 = 6 ∧
      ZMod.upsilonFour 3 * (3 * ZMod.twoSqNonzeroCount 3) = 12 ∧
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦
          IsKPotent 4 x ∧
            Quaternion.normSq x =
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 2 ∧
            Quaternion.normSq x *
              QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x = -1 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x ^ 3 = -1).card ≠
        ZMod.upsilonFour 3 * ZMod.nFour 3 := by
  have hupsilon : ZMod.upsilonFour 3 = 1 := by
    rw [ZMod.upsilonFour_eq_card_filter]
    decide
  have hsq3 : IsSquare (3 : ZMod 3) := ⟨0, by decide⟩
  have hnFour : ZMod.nFour 3 = 6 := by
    rw [ZMod.nFour_of_isSquare hsq3, ZMod.twoSqZeroCount_def, ZMod.twoSqNonzeroCount_def]
    decide
  have hnsq_branch : ZMod.upsilonFour 3 * (3 * ZMod.twoSqNonzeroCount 3) = 12 := by
    rw [hupsilon, ZMod.twoSqNonzeroCount_def]
    decide
  have hprod : ZMod.upsilonFour 3 * ZMod.nFour 3 = 6 := by
    rw [hupsilon, hnFour]
  exact ⟨Nat.prime_three, by decide, card_prop16_set_three, hprod, hnsq_branch, by
    rw [card_prop16_set_three, hprod]
    decide⟩

/-- Boundary discrepancy at `p = 3` for the unguarded total `4`-potent formula: `kPotentCount 3 4 =
8`, whereas `ZMod.thetaCount 3 4 * (3 ^ 2 + 3 + 1) + ZMod.upsilonFour 3 * ZMod.nFour 3 = 6`. -/
theorem thm17_three_counterexample :
    Nat.Prime 3 ∧
      Odd 3 ∧
      Quaternion.kPotentCount 3 4 = 8 ∧
      ZMod.thetaCount 3 4 * (3 ^ 2 + 3 + 1) + ZMod.upsilonFour 3 * ZMod.nFour 3 = 6 ∧
      Quaternion.kPotentCount 3 4 ≠
        ZMod.thetaCount 3 4 * (3 ^ 2 + 3 + 1) + ZMod.upsilonFour 3 * ZMod.nFour 3 := by
  have htheta : ZMod.thetaCount 3 4 = 0 := by
    rw [ZMod.thetaCount_four_eq_card_filter]
    decide
  have hprod : ZMod.upsilonFour 3 * ZMod.nFour 3 = 6 := prop16_three_counterexample.2.2.2.1
  have hrhs : ZMod.thetaCount 3 4 * (3 ^ 2 + 3 + 1) + ZMod.upsilonFour 3 * ZMod.nFour 3 = 6 := by
    rw [htheta, hprod]
    decide
  exact ⟨Nat.prime_three, by decide, kPotentCount_four_three, hrhs, by
    rw [kPotentCount_four_three, hrhs]
    decide⟩

/-- Complete closed-form count of `4`-potent elements in `ℍ[ZMod p]` valid for every odd prime `p`:
`8` when `p = 3`, and `ZMod.thetaCount p 4 * (p ^ 2 + p + 1) + ZMod.upsilonFour p * ZMod.nFour p`
when `p ≠ 3`. -/
theorem kPotentCount_four (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Quaternion.kPotentCount p 4 =
      if p = 3 then 8
      else ZMod.thetaCount p 4 * (p ^ 2 + p + 1) + ZMod.upsilonFour p * ZMod.nFour p := by
  split_ifs with hp3
  · subst hp3
    exact kPotentCount_four_three
  · exact kPotentCount_four_of_ne_three hp hp3

/-! ### 4. Explicit prime evaluations for `p ∈ {5, 7, 11, 13, 17, 19, 23, 29}` -/

private def kPotentFourComputableRHS (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ 3 = 1 ∧ u ≠ 1).card * (p ^ 2 + p + 1) +
    (Finset.univ.filter fun t : ZMod p ↦ t ^ 3 = -1).card *
      if IsSquare (3 : ZMod p) then
        2 * (if p % 4 = 1 then 2 * p - 1 else 1) +
          (p - 2) * (if p % 4 = 1 then p - 1 else p + 1)
      else
        p * (if p % 4 = 1 then p - 1 else p + 1)

private lemma kPotentCount_four_of_rhs (p n : ℕ) [NeZero p] (hprime : Nat.Prime p) (hp : Odd p)
    (hp3 : p ≠ 3) (hrhs : kPotentFourComputableRHS p = n) :
    Quaternion.kPotentCount p 4 = n := by
  let _ : Fact p.Prime := ⟨hprime⟩
  rw [kPotentCount_four_of_ne_three hp hp3, ← hrhs, kPotentFourComputableRHS,
    ZMod.thetaCount_four_eq_card_filter, ZMod.upsilonFour_eq_card_filter, ZMod.nFour_def,
    ZMod.twoSqZeroCount_def, ZMod.twoSqNonzeroCount_def]

/-- Exact evaluation at `p = 5`: `ℍ[ZMod 5]` has `20` `4`-potent elements. -/
theorem kPotentCount_four_five : Quaternion.kPotentCount 5 4 = 20 :=
  kPotentCount_four_of_rhs 5 20 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 7`: `ℍ[ZMod 7]` has `282` `4`-potent elements. -/
theorem kPotentCount_four_seven : Quaternion.kPotentCount 7 4 = 282 :=
  kPotentCount_four_of_rhs 7 282 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 11`: `ℍ[ZMod 11]` has `110` `4`-potent elements. -/
theorem kPotentCount_four_eleven : Quaternion.kPotentCount 11 4 = 110 :=
  kPotentCount_four_of_rhs 11 110 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 13`: `ℍ[ZMod 13]` has `912` `4`-potent elements. -/
theorem kPotentCount_four_thirteen : Quaternion.kPotentCount 13 4 = 912 :=
  kPotentCount_four_of_rhs 13 912 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 17`: `ℍ[ZMod 17]` has `272` `4`-potent elements. -/
theorem kPotentCount_four_seventeen : Quaternion.kPotentCount 17 4 = 272 :=
  kPotentCount_four_of_rhs 17 272 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 19`: `ℍ[ZMod 19]` has `1902` `4`-potent elements. -/
theorem kPotentCount_four_nineteen : Quaternion.kPotentCount 19 4 = 1902 :=
  kPotentCount_four_of_rhs 19 1902 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 23`: `ℍ[ZMod 23]` has `506` `4`-potent elements. -/
theorem kPotentCount_four_twenty_three : Quaternion.kPotentCount 23 4 = 506 :=
  kPotentCount_four_of_rhs 23 506 (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation at `p = 29`: `ℍ[ZMod 29]` has `812` `4`-potent elements. -/
theorem kPotentCount_four_twenty_nine : Quaternion.kPotentCount 29 4 = 812 :=
  kPotentCount_four_of_rhs 29 812 (by decide) (by decide) (by decide) (by decide)

end FourPotent

end Quaternion

end Papers.arxiv_2412_02652

end
