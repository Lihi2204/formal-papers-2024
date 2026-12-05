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
# The Number of `5`-Potent Elements in the Quaternion Algebra `ℍ[ZMod p]`

This module formalizes Section 4 (and the accompanying `p = 13` verification in the concluding
section) of Cristina Flaut and Andreea Baias, *"The number of $k$-potent elements in the quaternion
algebra $\mathbb{H}_{\mathbb{Z}_p}$"* (`arXiv:2412.02652v1`), proved unconditionally in Lean with
standard axioms for every odd prime `p`.

We introduce the quartic trace-root count `ZMod.upsilonFive` ($\Upsilon_p(5) =
|\{t \in \mathbb{Z}_p : t^4 = -4\}|$) and the ternary nonzero-square fiber count `ZMod.nFive`
($\mathfrak{N}_5 = 2\mathcal{N}_0 + (p - 2)(p - \sin(p\pi / 2))$), carry out the complete
exhaustion of $5$-potent quaternions in `ℍ[ZMod p]` across zero norm (Case 1), nonzero norm with
zero trace (Case 2(i)), and nonzero norm with nonzero trace (Case 2(ii), separating the empty
branch $t^2 = n$, the scalar branch of cardinality $\Theta_p(5)$, and the non-scalar branch
$t^4 = -4 \wedge n = 2^{-1} t^2$ of cardinality $\Upsilon_p(5)\,\mathfrak{N}_5$), establish the
closed-form formula
$$\mathcal{I}_p(5) = \Theta_p(5)(p^2 + p + 1) + (\Upsilon_p(5) + 1)\,\mathfrak{N}_5,$$
and evaluate $\mathcal{I}_p(5)$ at all nine odd primes $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29\}$
featured in the source examples (recording the arithmetic correction $\mathcal{I}_{29}(5) = 6092
\neq 4872$ at $p = 29$).

## Main declarations

* `ZMod.upsilonFive`, `ZMod.upsilonFive_def`, `ZMod.upsilonFive_eq_card_filter`: count
  $\Upsilon_p(5)$ of roots of $t^4 = -4$ in `ZMod p`.
* `ZMod.nFive`, `ZMod.nFive_def`, `ZMod.nFive_eq_ite`, `ZMod.coe_nFive_eq_sin`: fiber count
  $\mathfrak{N}_5 = 2\mathcal{N}_0 + (p - 2)(p - \sin(p\pi / 2))$ for nonzero squares in `ZMod p`,
  simplified to $p(p + 1)$ when $p \equiv 1 \pmod 4$ and $p(p - 1)$ when $p \equiv 3 \pmod 4$.
* `Quaternion.card_isKPotent_five_and_normSq_eq_zero`: Case 1 count $\Theta_p(5)\,p(p + 1)$ of
  $5$-potent quaternions of zero norm.
* `Quaternion.isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff`,
  `Quaternion.card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero`: Case 2(i)
  characterization ($x_0 = 0 \wedge x_1^2 + x_2^2 + x_3^2 = 1$) and count $\mathfrak{N}_5$ of
  pure $5$-potent quaternions of nonzero norm.
* `Quaternion.not_isKPotent_five_of_normSq_ne_zero_of_reducedTrace_ne_zero_of_sq_eq`: Case 2(ii)
  impossibility of $5$-potent quaternions with $n \neq 0$, $t \neq 0$, and $t^2 = n$.
* `Quaternion.card_isKPotent_five_and_mem_range_algebraMap`: Case 2(ii) scalar $5$-potent count
  $\Theta_p(5)$.
* `Quaternion.isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range_iff`,
  `Quaternion.card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range`:
  Case 2(ii) non-scalar characterization ($t^4 = -4 \wedge n = 2^{-1} t^2$) and count
  $\Upsilon_p(5)\,\mathfrak{N}_5$.
* `Quaternion.kPotentCount_five`, `Quaternion.coe_kPotentCount_five_eq_sin`: unconditional formula
  for $\mathcal{I}_p(5)$ across all odd primes $p$ in `ℕ` and in `ℝ`.
* `Quaternion.kPotentCount_five_three`, `Quaternion.kPotentCount_five_five`,
  `Quaternion.kPotentCount_five_seven`, `Quaternion.kPotentCount_five_eleven`,
  `Quaternion.kPotentCount_five_thirteen`, `Quaternion.kPotentCount_five_seventeen`,
  `Quaternion.kPotentCount_five_nineteen`, `Quaternion.kPotentCount_five_twentyThree`,
  `Quaternion.kPotentCount_five_twentyNine`: evaluations of $\mathcal{I}_p(5)$ for
  $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29\}$.

## Source correspondence

* `main.tex`, Section 4, Case 1 (`main.tex` lines 607--623):
  `Quaternion.card_isKPotent_five_and_normSq_eq_zero`.
* `main.tex`, Section 4, Case 2(i) (`main.tex` lines 628--644):
  `Quaternion.isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff`,
  `Quaternion.card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero`.
* `main.tex`, Section 4, Case 2(ii), subbranch $\mathbf{t}_x^2 -
  \mathbf{n}_x = 0$ (`main.tex` lines 653--668):
  `Quaternion.not_isKPotent_five_of_normSq_ne_zero_of_reducedTrace_ne_zero_of_sq_eq`.
* `main.tex`, Section 4, Case 2(ii), scalar and non-scalar
  subbranches (`main.tex` lines 670--714): `ZMod.upsilonFive`, `ZMod.upsilonFive_def`,
  `ZMod.upsilonFive_eq_card_filter`, `ZMod.nFive`, `ZMod.nFive_def`, `ZMod.nFive_eq_ite`,
  `ZMod.coe_nFive_eq_sin`, `Quaternion.card_isKPotent_five_and_mem_range_algebraMap`,
  `Quaternion.isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range_iff`,
  `Quaternion.card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range`.
* `main.tex`, Section 4, Theorem 19 (`main.tex` lines 716--729):
  `Quaternion.kPotentCount_five`, `Quaternion.coe_kPotentCount_five_eq_sin`.
* `main.tex`, Section 4, Example 20(i)--(vii) and Conclusions C++
  output (`main.tex` lines 731--779, 1108): `Quaternion.kPotentCount_five_three`,
  `Quaternion.kPotentCount_five_five`, `Quaternion.kPotentCount_five_seven`,
  `Quaternion.kPotentCount_five_eleven`, `Quaternion.kPotentCount_five_thirteen`,
  `Quaternion.kPotentCount_five_seventeen`, `Quaternion.kPotentCount_five_nineteen`,
  `Quaternion.kPotentCount_five_twentyThree`, `Quaternion.kPotentCount_five_twentyNine`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped _root_.Quaternion Papers.arxiv_2412_02652 Papers.arxiv_2412_02652.QuaternionAlgebra
open _root_.Quaternion _root_.QuaternionAlgebra

/-! ### 1. Auxiliary parameters `ZMod.upsilonFive` and `ZMod.nFive` -/

namespace ZMod

/-- Number $\Upsilon_p(5)$ of solutions `t : ZMod p` to the quartic equation `t ^ 4 = -4`. -/
noncomputable def upsilonFive (p : ℕ) : ℕ :=
  Nat.card {t : ZMod p // t ^ 4 = -4}

/-- Definitional expansion of `ZMod.upsilonFive`. -/
theorem upsilonFive_def (p : ℕ) :
    upsilonFive p = Nat.card {t : ZMod p // t ^ 4 = -4} := by
  rfl

/-- For nonzero `p`, `ZMod.upsilonFive p` equals the cardinality of the `Finset.univ` filter of
elements `t : ZMod p` satisfying `t ^ 4 = -4`. -/
theorem upsilonFive_eq_card_filter (p : ℕ) [NeZero p] :
    upsilonFive p = (Finset.univ.filter fun t : ZMod p ↦ t ^ 4 = -4).card := by
  rw [upsilonFive_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Closed-form ternary sum-of-squares formula $\mathfrak{N}_5$: `2 * twoSqZeroCount p + (p - 2) *
twoSqNonzeroCount p` (giving the number of solutions to $x^2 + y^2 + z^2 = g$ for any nonzero
square `g : ZMod p` when `p` is an odd prime). -/
def nFive (p : ℕ) : ℕ :=
  2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p

/-- Definitional expansion of `ZMod.nFive`. -/
theorem nFive_def (p : ℕ) :
    nFive p = 2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p := by
  rfl

/-- Closed-form modulo-`4` evaluation of `ZMod.nFive p` for an odd prime `p`: `p * (p + 1)` when
`p % 4 = 1`, and `p * (p - 1)` otherwise. -/
theorem nFive_eq_ite {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    nFive p = if p % 4 = 1 then p * (p + 1) else p * (p - 1) := by
  rw [nFive_def, two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount hp]

/-- Real-valued trigonometric formula for `ZMod.nFive p` at an odd prime `p`:
`2 * twoSqZeroCount p + (p - 2) * (p - Real.sin (p * Real.pi / 2))`. -/
theorem coe_nFive_eq_sin (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (nFive p : ℝ) =
      2 * (twoSqZeroCount p : ℝ) +
        ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [nFive_def, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp2, Nat.cast_ofNat,
    coe_twoSqNonzeroCount_eq_sub_sin p hp]

end ZMod

/-! ### 2. Case analysis of `5`-potent elements in `ℍ[ZMod p]` and unconditional count formula -/

namespace Quaternion

private lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := hp
  omega

/-- Universal fourth-power Cayley–Hamilton reduction in `ℍ[R]` over any commutative ring `R`:
`x ^ 4 = (t ^ 3 - 2 * t * n) • x + algebraMap R ℍ[R] (n ^ 2 - t ^ 2 * n)` where `t` is the reduced
trace and `n` is the norm of `x`. -/
private lemma pow_four_eq_smul_add_algebraMap {R : Type*} [CommRing R] (x : ℍ[R]) :
    x ^ 4 =
      (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x ^ 3 -
          2 * QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x * Quaternion.normSq x) • x +
        algebraMap R ℍ[R]
          (Quaternion.normSq x ^ 2 -
            QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x ^ 2 * Quaternion.normSq x) := by
  set t : R := QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x
  set n : R := Quaternion.normSq x
  have hsq : x ^ 2 = t • x - algebraMap R ℍ[R] n := by
    rw [sq_eq_reducedTrace_mul_sub_normSq, Quaternion.coe_mul_eq_smul, Quaternion.algebraMap_def]
  have h3 : x ^ 3 = (t ^ 2 - n) • x - algebraMap R ℍ[R] (t * n) := by
    calc x ^ 3 = x ^ 2 * x := by rw [pow_succ]
      _ = (t • x - algebraMap R ℍ[R] n) * x := by rw [hsq]
      _ = t • x ^ 2 - n • x := by
        rw [sub_mul, smul_mul_assoc, ← sq, ← Algebra.smul_def]
      _ = t • (t • x - algebraMap R ℍ[R] n) - n • x := by rw [hsq]
      _ = (t ^ 2 - n) • x - algebraMap R ℍ[R] (t * n) := by
        rw [smul_sub, smul_smul, ← sq, Algebra.smul_def t (algebraMap R ℍ[R] n), ← map_mul,
          sub_right_comm, ← sub_smul]
  calc x ^ 4 = x ^ 3 * x := by rw [pow_succ]
    _ = ((t ^ 2 - n) • x - algebraMap R ℍ[R] (t * n)) * x := by rw [h3]
    _ = (t ^ 2 - n) • (t • x - algebraMap R ℍ[R] n) - (t * n) • x := by
      rw [sub_mul, smul_mul_assoc, ← sq, hsq, ← Algebra.smul_def]
    _ = ((t ^ 2 - n) * t - t * n) • x - algebraMap R ℍ[R] ((t ^ 2 - n) * n) := by
      rw [smul_sub, smul_smul, Algebra.smul_def (t ^ 2 - n) (algebraMap R ℍ[R] n), ← map_mul,
        sub_right_comm, ← sub_smul]
    _ = (t ^ 3 - 2 * t * n) • x + algebraMap R ℍ[R] (n ^ 2 - t ^ 2 * n) := by
      rw [sub_eq_add_neg, ← map_neg]
      congr 2 <;> ring

private lemma orderOf_eq_four_iff {G : Type*} [Group G] (u : G) :
    orderOf u = 4 ↔ u ^ 4 = 1 ∧ u ^ 2 ≠ 1 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨fun ⟨h4, hmin⟩ ↦ ⟨h4, hmin 2 (by decide) (by decide)⟩, fun ⟨h4, h2⟩ ↦ ⟨h4, ?_⟩⟩
  intro m hm4 hm0
  obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  · intro h1
    rw [pow_one] at h1
    exact h2 (by rw [h1, one_pow])
  · exact h2
  · intro h3
    have hu1 : u = 1 := by
      calc u = 1 * u := (one_mul u).symm
        _ = u ^ 3 * u := by rw [h3]
        _ = u ^ 4 := (pow_succ u 3).symm
        _ = 1 := h4
    exact h2 (by rw [hu1, one_pow])

private lemma isKPotent_five_of_normSq_ne_zero_iff {p : ℕ} [Fact p.Prime] {x : ℍ[ZMod p]}
    (hn : Quaternion.normSq x ≠ 0) :
    IsKPotent 5 x ↔ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
  rw [isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 5) hn]
  refine ⟨fun ⟨u, hu, hord⟩ ↦ ?_, fun ⟨hx4, hx2⟩ ↦ ?_⟩
  · obtain ⟨hu4, hu2⟩ := (orderOf_eq_four_iff u).mp hord
    rw [← hu]
    exact ⟨by simpa only [← Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu4,
      fun h2 ↦ hu2 (Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h2))⟩
  · have hunit : IsUnit x := by
      rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm]
      exact hn.isUnit
    obtain ⟨u, rfl⟩ := hunit
    refine ⟨u, rfl, (orderOf_eq_four_iff u).mpr ⟨?_, ?_⟩⟩
    · exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hx4)
    · intro hu2
      exact hx2 (by
        simpa only [← Units.val_pow_eq_pow_val, Units.val_one] using (congrArg Units.val hu2))

section CaseOne

/-- For an odd prime `p`, the number of `5`-potent quaternions `x : ℍ[ZMod p]` of vanishing norm
`Quaternion.normSq x = 0` is `ZMod.thetaCount p 5 * (p * (p + 1))`. -/
theorem card_isKPotent_five_and_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 5 x ∧ Quaternion.normSq x = 0).card =
      ZMod.thetaCount p 5 * (p * (p + 1)) :=
  card_isKPotent_and_normSq_eq_zero p hp (by decide : 3 ≤ 5)

end CaseOne

section CaseTwoZeroTrace

/-- Over `ZMod p` for an odd prime `p`, a quaternion `x : ℍ[ZMod p]` is `5`-potent with nonzero norm
and zero reduced trace if and only if `x.re = 0` and `x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1`. -/
theorem isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (x : ℍ[ZMod p]) :
    IsKPotent 5 x ∧
        Quaternion.normSq x ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ↔
      x.re = 0 ∧ x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  refine ⟨fun ⟨hkp, hn, ht⟩ ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · obtain ⟨hx4, hx2⟩ := (isKPotent_five_of_normSq_ne_zero_iff hn).mp hkp
    have hre : x.re = 0 := (reducedTrace_eq_zero_iff_re_eq_zero hp x).mp ht
    have hsq_eq : x ^ 2 = algebraMap (ZMod p) ℍ[ZMod p] (-Quaternion.normSq x) := by
      rw [sq_eq_reducedTrace_mul_sub_normSq, ht, Quaternion.coe_zero, zero_mul, zero_sub,
        Quaternion.algebraMap_def,
        Quaternion.coe_neg]
    have hpow4 : algebraMap (ZMod p) ℍ[ZMod p] (Quaternion.normSq x ^ 2) = 1 := by
      calc algebraMap (ZMod p) ℍ[ZMod p] (Quaternion.normSq x ^ 2)
          = algebraMap (ZMod p) ℍ[ZMod p] (-Quaternion.normSq x) *
              algebraMap (ZMod p) ℍ[ZMod p] (-Quaternion.normSq x) := by
            rw [← map_mul]
            congr 1
            ring
        _ = x ^ 2 * x ^ 2 := by rw [← hsq_eq]
        _ = x ^ 4 := by rw [← pow_add]
        _ = 1 := hx4
    have hnsq2 : Quaternion.normSq x ^ 2 = 1 :=
      Quaternion.algebraMap_injective (by simpa only [map_one] using hpow4)
    have hnsq1 : Quaternion.normSq x = 1 := by
      rcases sq_eq_one_iff.mp hnsq2 with h1 | hneg1
      · exact h1
      · exfalso
        apply hx2
        rw [hsq_eq, hneg1, neg_neg, map_one]
    refine ⟨hre, ?_⟩
    rw [Quaternion.normSq_def', hre] at hnsq1
    linear_combination hnsq1
  · have ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 :=
      (reducedTrace_eq_zero_iff_re_eq_zero hp x).mpr hre
    have hnsq1 : Quaternion.normSq x = 1 := by
      rw [Quaternion.normSq_def', hre]
      linear_combination him
    have hn : Quaternion.normSq x ≠ 0 := by
      rw [hnsq1]
      exact one_ne_zero
    have hsq_neg1 : x ^ 2 = -1 := by
      rw [sq_eq_reducedTrace_mul_sub_normSq, ht, hnsq1, Quaternion.coe_zero, zero_mul,
        Quaternion.coe_one, zero_sub]
    have hx4 : x ^ 4 = 1 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by rw [← pow_add]
        _ = (-1) * (-1) := by rw [hsq_neg1]
        _ = 1 := by simp
    have hx2 : x ^ 2 ≠ 1 := by
      rw [hsq_neg1]
      intro heq
      have hre_eq : (-1 : ZMod p) = 1 := by simpa using congrArg QuaternionAlgebra.re heq
      exact h2 (by linear_combination -hre_eq)
    exact ⟨(isKPotent_five_of_normSq_ne_zero_iff hn).mpr ⟨hx4, hx2⟩, hn, ht⟩

/-- For an odd prime `p`, the number of `5`-potent quaternions `x : ℍ[ZMod p]` with nonzero norm and
zero reduced trace equals `ZMod.nFive p`. -/
theorem card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero (p : ℕ) [Fact p.Prime]
    (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 5 x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0).card =
      ZMod.nFive p := by
  have hfilter :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 5 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
            Quaternion.normSq x = 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero_iff hp,
      reducedTrace_eq_zero_iff_re_eq_zero hp]
    refine ⟨fun ⟨hre, him⟩ ↦ ⟨hre, ?_⟩, fun ⟨hre, hnorm⟩ ↦ ⟨hre, ?_⟩⟩
    · rw [Quaternion.normSq_def', hre]
      linear_combination him
    · rw [Quaternion.normSq_def', hre] at hnorm
      linear_combination hnorm
  rw [hfilter, card_reducedTrace_eq_zero_and_normSq_eq hp 1, ZMod.nFive_def,
    ZMod.card_three_sq_eq_of_isSquare hp one_ne_zero IsSquare.one]

end CaseTwoZeroTrace

section CaseTwoNonzeroTrace

/-- Over `ZMod p` for an odd prime `p`, no quaternion `x : ℍ[ZMod p]` with nonzero norm, nonzero
reduced trace, and `reducedTrace x ^ 2 = normSq x` can be `5`-potent. -/
theorem not_isKPotent_five_of_normSq_ne_zero_of_reducedTrace_ne_zero_of_sq_eq {p : ℕ}
    [Fact p.Prime] (hp : Odd p) {x : ℍ[ZMod p]} (hn : Quaternion.normSq x ≠ 0)
    (ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0)
    (htn : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 = Quaternion.normSq x) :
    ¬ IsKPotent 5 x := by
  intro hkp
  set t : ZMod p := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
  set n : ZMod p := Quaternion.normSq x
  obtain ⟨hx4, _⟩ := (isKPotent_five_of_normSq_ne_zero_iff hn).mp hkp
  have hpow4 := pow_four_eq_smul_add_algebraMap x
  have hcoef1 : t ^ 3 - 2 * t * n = -(t * n) := by linear_combination t * htn
  have hcoef2 : n ^ 2 - t ^ 2 * n = 0 := by linear_combination -n * htn
  rw [hx4, hcoef1, hcoef2, map_zero, add_zero] at hpow4
  have htn_ne : t * n ≠ 0 := mul_ne_zero ht hn
  have hx_scalar : x = algebraMap (ZMod p) ℍ[ZMod p] (-(t * n)⁻¹) := by
    calc x = (1 : ZMod p) • x := (one_smul _ x).symm
      _ = ((-(t * n)⁻¹ : ZMod p) * -(t * n)) • x := by rw [neg_mul_neg, inv_mul_cancel₀ htn_ne]
      _ = (-(t * n)⁻¹ : ZMod p) • (-(t * n) • x) := mul_smul _ _ x
      _ = (-(t * n)⁻¹ : ZMod p) • 1 := by rw [← hpow4]
      _ = algebraMap (ZMod p) ℍ[ZMod p] (-(t * n)⁻¹) := (Algebra.algebraMap_eq_smul_one _).symm
  set r : ZMod p := -(t * n)⁻¹
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (inv_ne_zero htn_ne)
  have ht_eq : t = 2 * r := by
    change QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 2 * r
    rw [hx_scalar, QuaternionAlgebra.reducedTrace_algebraMap]
  have hn_eq : n = r ^ 2 := by
    change Quaternion.normSq x = r ^ 2
    rw [hx_scalar, Quaternion.algebraMap_def, Quaternion.normSq_coe]
  have h3r2 : (3 : ZMod p) * r ^ 2 = 0 := by
    linear_combination htn - (t + 2 * r) * ht_eq + hn_eq
  have h3_zero : (3 : ZMod p) = 0 := (mul_eq_zero.mp h3r2).resolve_right (pow_ne_zero 2 hr0)
  have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3_zero
  have hp_le_3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd_3
  have hp_ge_2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases ZMod.odd_prime_mod_four hp with h4 | h4
  · omega
  · have hr_kp : IsKPotent 5 ((Units.mk0 r hr0 : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_mk0, isKPotent_iff]
      rw [hx_scalar, isKPotent_iff] at hkp
      simpa only [← map_pow, Quaternion.algebraMap_injective.eq_iff,
        Quaternion.algebraMap_injective.ne_iff] using hkp
    have hord4 : orderOf (Units.mk0 r hr0) = 4 := (isKPotent_coe_unit_iff.mp hr_kp).2
    have hdvd_card : 4 ∣ Fintype.card (ZMod p)ˣ := hord4 ▸ orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out] at hdvd_card
    omega

/-- Over `ZMod p` for any prime `p`, the number of scalar `5`-potent quaternions
`x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])` equals `ZMod.thetaCount p 5`. -/
theorem card_isKPotent_five_and_mem_range_algebraMap (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 5 x ∧ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])).card =
      ZMod.thetaCount p 5 :=
  card_isKPotent_and_mem_range_algebraMap p (by decide : 3 ≤ 5)

/-- Over `ZMod p` for an odd prime `p`, a non-scalar quaternion `x : ℍ[ZMod p]` is `5`-potent with
nonzero norm and nonzero reduced trace if and only if its reduced trace `t` and norm `n` satisfy
`t ^ 4 = -4` and `n = 2⁻¹ * t ^ 2`. -/
theorem isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range_iff
    {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℍ[ZMod p]) :
    IsKPotent 5 x ∧
        Quaternion.normSq x ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
        x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) ↔
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 4 = -4 ∧
        Quaternion.normSq x =
          2⁻¹ * QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ^ 2 := by
  set t : ZMod p := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
  set n : ZMod p := Quaternion.normSq x
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have h2_inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨fun ⟨hkp, hn, ht, hx_nsc⟩ ↦ ?_, fun ⟨ht4, hn_eq⟩ ↦ ?_⟩
  · obtain ⟨hx4, _⟩ := (isKPotent_five_of_normSq_ne_zero_iff hn).mp hkp
    have hlin : (t ^ 3 - 2 * t * n) • x + algebraMap (ZMod p) ℍ[ZMod p] (n ^ 2 - t ^ 2 * n - 1) =
        0 := by
      rw [map_sub, map_one, ← add_sub_assoc, ← pow_four_eq_smul_add_algebraMap x, hx4, sub_self]
    obtain ⟨hc1, hc2⟩ := (smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx_nsc).mp hlin
    have ht2_eq : t ^ 2 = 2 * n := by
      have hfac : t * (t ^ 2 - 2 * n) = 0 := by linear_combination hc1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ht)
    have hn_half : n = 2⁻¹ * t ^ 2 := by
      rw [ht2_eq, inv_mul_cancel_left₀ h2]
    have hn2_eq : n ^ 2 = -1 := by
      linear_combination -hc2 - n * ht2_eq
    have ht4 : t ^ 4 = -4 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (2 * n) ^ 2 := by rw [ht2_eq]
        _ = 4 * n ^ 2 := by ring
        _ = -4 := by rw [hn2_eq]; ring
    exact ⟨ht4, hn_half⟩
  · have h4_ne : (-4 : ZMod p) ≠ 0 := by
      have h4_eq : (-4 : ZMod p) = -(2 * 2) := by ring
      rw [h4_eq, neg_ne_zero]
      exact mul_ne_zero h2 h2
    have ht : t ≠ 0 := fun ht0 ↦ h4_ne (by rw [← ht4, ht0, zero_pow (by decide)])
    have hn : n ≠ 0 := by
      rw [hn_eq]
      exact mul_ne_zero (inv_ne_zero h2) (pow_ne_zero 2 ht)
    have hx_nsc : x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) := by
      rintro ⟨r, hxr⟩
      have ht_r : t = 2 * r := by
        change QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 2 * r
        rw [← hxr, QuaternionAlgebra.reducedTrace_algebraMap]
      have hn_r : n = r ^ 2 := by
        change Quaternion.normSq x = r ^ 2
        rw [← hxr, Quaternion.algebraMap_def, Quaternion.normSq_coe]
      have hr2_zero : r ^ 2 = 0 := by
        have hsub : r ^ 2 = 2⁻¹ * (2 * r) ^ 2 := by rw [← hn_r, ← ht_r, hn_eq]
        field_simp at hsub
        linear_combination -hsub
      exact hn (hn_r.trans hr2_zero)
    have ht2_eq : t ^ 2 = 2 * n := by
      rw [hn_eq, mul_inv_cancel_left₀ h2]
    have hx4 : x ^ 4 = 1 := by
      rw [pow_four_eq_smul_add_algebraMap]
      have hc1 : t ^ 3 - 2 * t * n = 0 := by linear_combination t * ht2_eq
      have hc2 : n ^ 2 - t ^ 2 * n = 1 := by
        have h4n2 : 4 * n ^ 2 = -4 := by
          calc 4 * n ^ 2 = (2 * n) ^ 2 := by ring
            _ = (t ^ 2) ^ 2 := by rw [← ht2_eq]
            _ = t ^ 4 := by ring
            _ = -4 := ht4
        have h4_inv : (2⁻¹ : ZMod p) ^ 2 * 4 = 1 := by
          calc (2⁻¹ : ZMod p) ^ 2 * 4 = (2 * 2⁻¹) ^ 2 := by ring
            _ = 1 := by rw [h2_inv, one_pow]
        linear_combination -n * ht2_eq - (2⁻¹ : ZMod p) ^ 2 * h4n2 + (n ^ 2 + 1) * h4_inv
      rw [hc1, hc2, zero_smul, zero_add, map_one]
    have hx2 : x ^ 2 ≠ 1 := by
      intro hx2_eq
      have hlin : t • x + algebraMap (ZMod p) ℍ[ZMod p] (-n - 1) = 0 := by
        have hsq := sq_eq_reducedTrace_mul_sub_normSq x
        rw [hx2_eq, Quaternion.coe_mul_eq_smul, ← Quaternion.algebraMap_def] at hsq
        rw [sub_eq_add_neg, map_add, map_neg, map_neg, map_one, ← add_assoc, hsq]
        abel
      exact ht ((smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx_nsc).mp hlin).1
    exact ⟨(isKPotent_five_of_normSq_ne_zero_iff hn).mpr ⟨hx4, hx2⟩, hn, ht, hx_nsc⟩

/-- For an odd prime `p`, the number of non-scalar `5`-potent quaternions `x : ℍ[ZMod p]` with
nonzero norm and nonzero reduced trace equals `ZMod.upsilonFive p * ZMod.nFive p`. -/
theorem card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range
    (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent 5 x ∧
          Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
          x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])).card =
      ZMod.upsilonFive p * ZMod.nFive p := by
  let U₄ := Finset.univ.filter fun t : ZMod p ↦ t ^ 4 = -4
  let fib : ZMod p → Finset ℍ[ZMod p] := fun t ↦
    Finset.univ.filter fun x : ℍ[ZMod p] ↦
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t ∧
        Quaternion.normSq x = 2⁻¹ * t ^ 2
  have hbiUnion :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          IsKPotent 5 x ∧
            Quaternion.normSq x ≠ 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
            x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])) =
        U₄.biUnion fib := by
    ext x
    simp only [U₄, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range_iff hp]
    exact ⟨fun ⟨ht4, hn_eq⟩ ↦ ⟨_, ht4, rfl, hn_eq⟩,
      fun ⟨t, ht4, htr, hn_eq⟩ ↦ ⟨htr ▸ ht4, htr ▸ hn_eq⟩⟩
  have hdisj : Set.PairwiseDisjoint (U₄ : Set (ZMod p)) fib := by
    intro t₁ _ t₂ _ hne
    simp only [fib, Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro x hx1 hx2
    exact hne (hx1.1.symm.trans hx2.1)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have hfib_card : ∀ t ∈ U₄, (fib t).card = ZMod.nFive p := by
    intro t ht_mem
    have ht4 : t ^ 4 = -4 := (Finset.mem_filter.mp ht_mem).2
    have h4_ne : (-4 : ZMod p) ≠ 0 := by
      have h4_eq : (-4 : ZMod p) = -(2 * 2) := by ring
      rw [h4_eq, neg_ne_zero]
      exact mul_ne_zero h2 h2
    have ht0 : t ≠ 0 := fun h0 ↦ h4_ne (by rw [← ht4, h0, zero_pow (by decide)])
    have h2t_ne : (2⁻¹ * t : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero h2) ht0
    have hrhs : (2⁻¹ * t ^ 2 - (2⁻¹ * t) ^ 2 : ZMod p) = (2⁻¹ * t) ^ 2 := by
      field_simp
      ring
    dsimp only [fib]
    rw [card_reducedTrace_eq_and_normSq_eq hp t (2⁻¹ * t ^ 2), hrhs, ZMod.nFive_def,
      ZMod.card_three_sq_eq_of_isSquare hp (pow_ne_zero 2 h2t_ne) (IsSquare.sq (2⁻¹ * t))]
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
    ← ZMod.upsilonFive_eq_card_filter p]

end CaseTwoNonzeroTrace

section MainFormula

/-- Unconditional formula for the number of `5`-potent elements in `ℍ[ZMod p]` for any odd prime
`p`: `thetaCount p 5 * (p ^ 2 + p + 1) + (upsilonFive p + 1) * nFive p`. -/
theorem kPotentCount_five (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Quaternion.kPotentCount p 5 =
      ZMod.thetaCount p 5 * (p ^ 2 + p + 1) + (ZMod.upsilonFive p + 1) * ZMod.nFive p := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  let S := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 5 x
  let S₁ := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent 5 x ∧ Quaternion.normSq x = 0
  let S₂ := Finset.univ.filter fun x : ℍ[ZMod p] ↦
    IsKPotent 5 x ∧
      Quaternion.normSq x ≠ 0 ∧
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0
  let S₃ := Finset.univ.filter fun x : ℍ[ZMod p] ↦
    IsKPotent 5 x ∧ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])
  let S₄ := Finset.univ.filter fun x : ℍ[ZMod p] ↦
    IsKPotent 5 x ∧
      Quaternion.normSq x ≠ 0 ∧
      QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
      x ∉ Set.range (algebraMap (ZMod p) ℍ[ZMod p])
  have hscalar_nz : ∀ x : ℍ[ZMod p],
      IsKPotent 5 x → x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) →
        Quaternion.normSq x ≠ 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 := by
    rintro x hkp ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero] at hkp
      exact hkp.pow_ne (by decide : 1 < 2) (by decide : 2 < 5) (by simp)
    refine ⟨?_, ?_⟩
    · rw [Quaternion.algebraMap_def, Quaternion.normSq_coe]
      exact pow_ne_zero 2 hr0
    · rw [QuaternionAlgebra.reducedTrace_algebraMap]
      exact mul_ne_zero h2 hr0
  have hcover : S = S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)) := by
    ext x
    simp only [S, S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hkp ↦ ?_, ?_⟩
    · by_cases hn : Quaternion.normSq x = 0
      · exact Or.inl ⟨hkp, hn⟩
      · by_cases ht : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0
        · exact Or.inr (Or.inl ⟨hkp, hn, ht⟩)
        · by_cases hsc : x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])
          · exact Or.inr (Or.inr (Or.inl ⟨hkp, hsc⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hkp, hn, ht, hsc⟩))
    · rintro (h | h | h | h) <;> exact h.1
  have hd34 : Disjoint S₃ S₄ := by
    rw [Finset.disjoint_left]
    intro x hx3 hx4
    exact (Finset.mem_filter.mp hx4).2.2.2.2 (Finset.mem_filter.mp hx3).2.2
  have hd2_34 : Disjoint S₂ (S₃ ∪ S₄) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx34
    have ht0 : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 :=
      (Finset.mem_filter.mp hx2).2.2.2
    rcases Finset.mem_union.mp hx34 with hx3 | hx4
    · obtain ⟨hkp, hsc⟩ := (Finset.mem_filter.mp hx3).2
      exact (hscalar_nz x hkp hsc).2 ht0
    · exact (Finset.mem_filter.mp hx4).2.2.2.1 ht0
  have hd1_234 : Disjoint S₁ (S₂ ∪ (S₃ ∪ S₄)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx234
    have hn0 : Quaternion.normSq x = 0 := (Finset.mem_filter.mp hx1).2.2
    rcases Finset.mem_union.mp hx234 with hx2 | hx34
    · exact (Finset.mem_filter.mp hx2).2.2.1 hn0
    · rcases Finset.mem_union.mp hx34 with hx3 | hx4
      · obtain ⟨hkp, hsc⟩ := (Finset.mem_filter.mp hx3).2
        exact (hscalar_nz x hkp hsc).1 hn0
      · exact (Finset.mem_filter.mp hx4).2.2.1 hn0
  rw [kPotentCount_eq_card_filter p 5]
  change S.card = _
  rw [hcover, Finset.card_union_of_disjoint hd1_234, Finset.card_union_of_disjoint hd2_34,
    Finset.card_union_of_disjoint hd34]
  have hc1 : S₁.card = ZMod.thetaCount p 5 * (p * (p + 1)) :=
    card_isKPotent_five_and_normSq_eq_zero p hp
  have hc2 : S₂.card = ZMod.nFive p :=
    card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_eq_zero p hp
  have hc3 : S₃.card = ZMod.thetaCount p 5 :=
    card_isKPotent_five_and_mem_range_algebraMap p
  have hc4 : S₄.card = ZMod.upsilonFive p * ZMod.nFive p :=
    card_isKPotent_five_and_normSq_ne_zero_and_reducedTrace_ne_zero_and_not_mem_range p hp
  rw [hc1, hc2, hc3, hc4]
  ring

/-- Real-valued trigonometric formula for `Quaternion.kPotentCount p 5` at any odd prime `p`. -/
theorem coe_kPotentCount_five_eq_sin (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Quaternion.kPotentCount p 5 : ℝ) =
      (ZMod.thetaCount p 5 : ℝ) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) +
        ((ZMod.upsilonFive p : ℝ) + 1) *
          (2 * (ZMod.twoSqZeroCount p : ℝ) +
            ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2))) := by
  rw [kPotentCount_five p hp]
  push_cast
  rw [ZMod.coe_nFive_eq_sin p hp]

end MainFormula

/-! ### 3. Concrete prime evaluations (`p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29}`) -/

private lemma thetaCount_five_eq_card_filter_zmod (p : ℕ) [Fact p.Prime] :
    ZMod.thetaCount p 5 =
      (Finset.univ.filter fun a : ZMod p ↦ a ^ 4 = 1 ∧ a ^ 2 ≠ 1).card := by
  rw [ZMod.thetaCount_five_eq_card_filter p]
  refine Finset.card_bij (fun u _ ↦ (u : ZMod p)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simpa only [← Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu.1,
      fun h2 ↦ hu.2 (Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h2))⟩
  · intro u₁ _ u₂ _ heq
    exact Units.ext heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have h01 : (0 : ZMod p) = 1 := by simpa using ha.1
      exact zero_ne_one h01
    refine ⟨Units.mk0 a ha0, ?_, Units.val_mk0 ha0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        using ha.1),
      fun h2 ↦ ha.2 (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        using (congrArg Units.val h2))⟩

private lemma kPotentCount_five_eq_zmod_filters (p : ℕ) [NeZero p] (hp_prime : p.Prime)
    (hp : Odd p) :
    Quaternion.kPotentCount p 5 =
      (Finset.univ.filter fun a : ZMod p ↦ a ^ 4 = 1 ∧ a ^ 2 ≠ 1).card * (p ^ 2 + p + 1) +
        ((Finset.univ.filter fun t : ZMod p ↦ t ^ 4 = -4).card + 1) *
          (if p % 4 = 1 then p * (p + 1) else p * (p - 1)) := by
  let _ : Fact p.Prime := ⟨hp_prime⟩
  rw [kPotentCount_five p hp, thetaCount_five_eq_card_filter_zmod p,
    ZMod.upsilonFive_eq_card_filter p, ZMod.nFive_eq_ite hp]

section Examples

/-- In `ℍ[ZMod 3]`, there are `6` elements that are `5`-potent. -/
theorem kPotentCount_five_three : Quaternion.kPotentCount 3 5 = 6 := by
  rw [kPotentCount_five_eq_zmod_filters 3 Nat.prime_three (by decide)]
  decide

/-- In `ℍ[ZMod 5]`, there are `212` elements that are `5`-potent. -/
theorem kPotentCount_five_five : Quaternion.kPotentCount 5 5 = 212 := by
  rw [kPotentCount_five_eq_zmod_filters 5 Nat.prime_five (by decide)]
  decide

/-- In `ℍ[ZMod 7]`, there are `42` elements that are `5`-potent. -/
theorem kPotentCount_five_seven : Quaternion.kPotentCount 7 5 = 42 := by
  rw [kPotentCount_five_eq_zmod_filters 7 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 11]`, there are `110` elements that are `5`-potent. -/
theorem kPotentCount_five_eleven : Quaternion.kPotentCount 11 5 = 110 := by
  rw [kPotentCount_five_eq_zmod_filters 11 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 13]`, there are `1276` elements that are `5`-potent. -/
theorem kPotentCount_five_thirteen : Quaternion.kPotentCount 13 5 = 1276 := by
  rw [kPotentCount_five_eq_zmod_filters 13 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 17]`, there are `2144` elements that are `5`-potent. -/
theorem kPotentCount_five_seventeen : Quaternion.kPotentCount 17 5 = 2144 := by
  rw [kPotentCount_five_eq_zmod_filters 17 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 19]`, there are `342` elements that are `5`-potent. -/
theorem kPotentCount_five_nineteen : Quaternion.kPotentCount 19 5 = 342 := by
  rw [kPotentCount_five_eq_zmod_filters 19 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 23]`, there are `506` elements that are `5`-potent. -/
theorem kPotentCount_five_twentyThree : Quaternion.kPotentCount 23 5 = 506 := by
  rw [kPotentCount_five_eq_zmod_filters 23 (by decide) (by decide)]
  decide

/-- In `ℍ[ZMod 29]`, there are `6092` elements that are `5`-potent, correcting the value `4872`
printed in the source text (`2 * (29 ^ 2 + 29 + 1) + 5 * (29 * 30) = 6092 ≠ 4872`). -/
theorem kPotentCount_five_twentyNine :
    Quaternion.kPotentCount 29 5 = 6092 ∧ Quaternion.kPotentCount 29 5 ≠ 4872 := by
  have h29 : Quaternion.kPotentCount 29 5 = 6092 := by
    rw [kPotentCount_five_eq_zmod_filters 29 (by decide) (by decide)]
    decide
  exact ⟨h29, by rw [h29]; decide⟩

end Examples

end Quaternion

end Papers.arxiv_2412_02652

end
