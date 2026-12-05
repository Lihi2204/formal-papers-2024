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

import Papers.arxiv_2412_02652.SumSquares

/-!
# Preliminary fiber counts, nilpotents, zero divisors, and idempotents in `ℍ[ZMod p]`

This module formalizes the Section 1 counting results on the quaternion algebra
$\mathbb{H}_{\mathbb{Z}_p} = \mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$ for odd primes $p$, together with
the general Case 1 (zero-norm) and scalar Case 2 $k$-potent counting reductions used across
Sections 2–6 of Cristina Flaut and Andreea Baias, *"The number of $k$-potent elements in the
quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$"* (`arXiv:2412.02652v1`), proved in Lean with
standard axioms.

Reducing joint trace-and-norm fibers in `ℍ[ZMod p]` to ternary sum-of-squares fibers over `ZMod p`
yields unconditional proofs of the nilpotent count $p^2$, the constant cardinality $p(p + 1)$ of
every nonzero-trace slice of the norm-zero cone, the count $p(p - 1)(p + 1) = p^3 - p$ of norm-zero
elements of nonzero trace, the zero-divisor count $p^3 + p^2 - p$ (alongside the nonzero
zero-divisor count $p^3 + p^2 - p - 1$), the idempotent count $p^2 + p + 2$, and the exact Case 1
zero-norm $k$-potent count $\Theta_p(k)\,p(p + 1)$ for $k \ge 3$.

## Main declarations

* `instDecidableIsIdempotentElem`, `Quaternion.instDecidableIsNilpotentZMod`: computable
  `Decidable` instances for `IsIdempotentElem x` and `IsNilpotent x` on `ℍ[ZMod p]`.
* `Quaternion.reducedTrace_eq_zero_iff_re_eq_zero`,
  `Quaternion.card_reducedTrace_eq_and_normSq_eq`,
  `Quaternion.card_reducedTrace_eq_zero_and_normSq_eq`: reduction of joint reduced-trace and norm
  fibers in `ℍ[ZMod p]` to ternary sum-of-squares fibers in `ZMod p × ZMod p × ZMod p`.
* `Quaternion.card_filter_isNilpotent`, `Quaternion.card_isNilpotent`,
  `Quaternion.card_ne_zero_and_isNilpotent`: count $p^2$ of nilpotent elements (and $p^2 - 1$
  nonzero nilpotents) in `ℍ[ZMod p]`.
* `Quaternion.zeroNormTraceSet`, `Quaternion.zeroNormSameTraceSet`,
  `Quaternion.card_zeroNormTraceSet`, `Quaternion.card_zeroNormSameTraceSet_eq`,
  `Quaternion.card_zeroNormSameTraceSet_eq_card`,
  `Quaternion.exists_pair_zeroNorm_ne_reducedTrace`: norm-zero fixed-trace slices $A_x, B_y$ of
  cardinality $p(p + 1)$ for nonzero trace and joint non-vacuity for all odd primes $p$.
* `Quaternion.card_normSq_eq_zero_and_reducedTrace_ne_zero`,
  `Quaternion.card_normSq_eq_zero_and_reducedTrace_ne_zero_eq_sub`: count
  $p(p - 1)(p + 1) = p^3 - p$ of quaternions with zero norm and nonzero trace.
* `Quaternion.card_normSq_eq_zero`, `Quaternion.card_not_mem_nonZeroDivisors`,
  `Quaternion.card_ne_zero_and_normSq_eq_zero`,
  `Quaternion.card_ne_zero_and_not_mem_nonZeroDivisors`,
  `Quaternion.card_ne_zero_and_normSq_eq_zero_three`: inclusive zero-divisor count $p^3 + p^2 - p$
  and nonzero zero-divisor count $p^3 + p^2 - p - 1$ (with explicit $p = 3$ separation).
* `Quaternion.card_filter_isIdempotentElem`, `Quaternion.card_isIdempotentElem`,
  `Quaternion.kPotentCount_two`: idempotent ($2$-potent) count $p^2 + p + 2$ in `ℍ[ZMod p]`.
* `Quaternion.card_isKPotent_and_normSq_eq_zero`,
  `Quaternion.thetaCount_mul_le_kPotentCount`,
  `Quaternion.card_isKPotent_and_normSq_ne_zero`,
  `Quaternion.card_isKPotent_and_mem_range_algebraMap`: reusable Case 1 zero-norm count
  $\Theta_p(k)\,p(p + 1)$, nonzero-norm complementary count
  $\mathcal{I}_p(k) - \Theta_p(k)\,p(p + 1)$, and scalar $k$-potent count $\Theta_p(k)$ for
  $k \ge 3$.

## Source correspondence

* Section 1, Proposition 2(i) (`main.tex` lines 154–164): `Quaternion.card_normSq_eq_zero`,
  `Quaternion.card_not_mem_nonZeroDivisors`, `Quaternion.card_ne_zero_and_normSq_eq_zero`,
  `Quaternion.card_ne_zero_and_not_mem_nonZeroDivisors`,
  `Quaternion.card_ne_zero_and_normSq_eq_zero_three`.
* Section 1, Proposition 2(ii) (`main.tex` lines 165–169):
  `Quaternion.card_filter_isIdempotentElem`, `Quaternion.card_isIdempotentElem`,
  `Quaternion.kPotentCount_two`.
* Section 1, Proposition 4 (`main.tex` lines 179–181): `Quaternion.card_filter_isNilpotent`,
  `Quaternion.card_isNilpotent`, `Quaternion.card_ne_zero_and_isNilpotent`.
* Section 1, Remark 6 (`main.tex` lines 198–201):
  `Quaternion.card_normSq_eq_zero_and_reducedTrace_ne_zero`,
  `Quaternion.card_normSq_eq_zero_and_reducedTrace_ne_zero_eq_sub`.
* Section 1, Proposition 7 (`main.tex` lines 203–232): `Quaternion.zeroNormTraceSet`,
  `Quaternion.zeroNormSameTraceSet`, `Quaternion.card_zeroNormTraceSet`,
  `Quaternion.card_zeroNormSameTraceSet_eq`, `Quaternion.card_zeroNormSameTraceSet_eq_card`,
  `Quaternion.exists_pair_zeroNorm_ne_reducedTrace`.
* Sections 2–6, Case 1 & scalar Case 2 reductions (`main.tex` lines 298–320, 370–386, 403–407,
  607–623, 683–686, 795–810, 877–878, 948–953):
  `Quaternion.card_isKPotent_and_normSq_eq_zero`, `Quaternion.thetaCount_mul_le_kPotentCount`,
  `Quaternion.card_isKPotent_and_normSq_ne_zero`,
  `Quaternion.card_isKPotent_and_mem_range_algebraMap`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped _root_.Quaternion Papers.arxiv_2412_02652 Papers.arxiv_2412_02652.QuaternionAlgebra
open _root_.Quaternion _root_.QuaternionAlgebra

/-- Computable `Decidable` instance for `IsIdempotentElem x` whenever `M` has decidable equality. -/
scoped instance instDecidableIsIdempotentElem {M : Type*} [Mul M] [DecidableEq M] (x : M) :
    Decidable (IsIdempotentElem x) :=
  decidable_of_iff (x * x = x) isIdempotentElem_iff.symm

namespace Quaternion

private lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one
  exact Nat.not_odd_iff_even.mpr (hp2 ▸ even_two) hp

private lemma filter_algebraMap_iff_isKPotent {p k : ℕ} {r : ZMod p} :
    IsKPotent k (algebraMap (ZMod p) ℍ[ZMod p] r) ↔ IsKPotent k r := by
  simp only [isKPotent_iff, ← map_pow, Quaternion.algebraMap_injective.eq_iff,
    Quaternion.algebraMap_injective.ne_iff]

/-! ### 1. Trace and norm coordinate fiber reductions -/

section TraceNormFibers

/-- Computable `Decidable` instance for `IsNilpotent x` on `ℍ[ZMod p]` (`p` prime) via
`x ^ 2 = 0`. -/
scoped instance instDecidableIsNilpotentZMod {p : ℕ} [Fact p.Prime]
    (x : ℍ[ZMod p]) : Decidable (IsNilpotent x) :=
  decidable_of_iff (x ^ 2 = 0) isNilpotent_iff_sq_eq_zero.symm

/-- Over `ZMod p` for an odd prime `p`, a quaternion `x : ℍ[ZMod p]` has vanishing reduced trace if
and only if its real part `x.re` vanishes. -/
theorem reducedTrace_eq_zero_iff_re_eq_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℍ[ZMod p]) :
    QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ↔ x.re = 0 := by
  rw [QuaternionAlgebra.reducedTrace_zero_middle, mul_eq_zero]
  exact or_iff_right (two_ne_zero_of_odd_prime hp)

/-- Over `ZMod p` for an odd prime `p`, the joint fiber of quaternions `x : ℍ[ZMod p]` with reduced
trace `t` and norm `n` has the same cardinality as the ternary sum-of-squares fiber
`x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = n - (2⁻¹ * t) ^ 2` in `ZMod p × ZMod p × ZMod p`. -/
theorem card_reducedTrace_eq_and_normSq_eq {p : ℕ} [Fact p.Prime] (hp : Odd p) (t n : ZMod p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = t ∧
          Quaternion.normSq x = n).card =
      (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = n - (2⁻¹ * t) ^ 2).card := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  refine Finset.card_nbij' (fun x ↦ (x.imI, (x.imJ, x.imK)))
    (fun xyz ↦ ⟨2⁻¹ * t, xyz.1, xyz.2.1, xyz.2.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨htr, hnorm⟩ := hx
    rw [QuaternionAlgebra.reducedTrace_zero_middle] at htr
    have hre : x.re = 2⁻¹ * t := by
      rw [← htr, inv_mul_cancel_left₀ h2]
    rw [Quaternion.normSq_def', hre] at hnorm
    linear_combination hnorm
  · intro xyz hxyz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxyz ⊢
    refine ⟨?_, ?_⟩
    · rw [QuaternionAlgebra.reducedTrace_zero_middle]
      exact mul_inv_cancel_left₀ h2 t
    · rw [Quaternion.normSq_def']
      dsimp only
      linear_combination hxyz
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have htr := hx.1
    rw [QuaternionAlgebra.reducedTrace_zero_middle] at htr
    have hre : 2⁻¹ * t = x.re := by
      rw [← htr, inv_mul_cancel_left₀ h2]
    ext <;> simp [hre]
  · intro xyz _
    rfl

/-- Over `ZMod p` for an odd prime `p`, the joint fiber of pure quaternions (`reducedTrace = 0`) of
norm `g` has the same cardinality as the ternary sum-of-squares fiber `x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = g`
in `ZMod p × ZMod p × ZMod p`. -/
theorem card_reducedTrace_eq_zero_and_normSq_eq {p : ℕ} [Fact p.Prime] (hp : Odd p) (g : ZMod p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
          Quaternion.normSq x = g).card =
      (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card := by
  simpa using card_reducedTrace_eq_and_normSq_eq hp 0 g

end TraceNormFibers

/-! ### 2. Cardinality of nilpotent elements in `ℍ[ZMod p]` -/

section Nilpotents

/-- For an odd prime `p`, there are exactly `p ^ 2` nilpotent elements in `ℍ[ZMod p]`. -/
theorem card_filter_isNilpotent (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsNilpotent x).card = p ^ 2 := by
  have hfilter :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsNilpotent x) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 ∧
            Quaternion.normSq x = 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isNilpotent_iff_normSq_and_reducedTrace, and_comm]
  rw [hfilter, card_reducedTrace_eq_zero_and_normSq_eq hp 0, ZMod.card_three_sq_eq_zero p hp]

/-- Type-level cardinality `Nat.card {x : ℍ[ZMod p] // IsNilpotent x} = p ^ 2` for an odd prime
`p`. -/
theorem card_isNilpotent (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nat.card {x : ℍ[ZMod p] // IsNilpotent x} = p ^ 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_isNilpotent p hp]

/-- For an odd prime `p`, there are `p ^ 2 - 1` nonzero nilpotent elements in `ℍ[ZMod p]`. -/
theorem card_ne_zero_and_isNilpotent (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ x ≠ 0 ∧ IsNilpotent x).card = p ^ 2 - 1 := by
  have herase :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦ x ≠ 0 ∧ IsNilpotent x) =
        (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsNilpotent x).erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : (0 : ℍ[ZMod p]) ∈ Finset.univ.filter (fun x : ℍ[ZMod p] ↦ IsNilpotent x) := by
    simp [IsNilpotent.zero]
  rw [herase, Finset.card_erase_of_mem hmem, card_filter_isNilpotent p hp]

end Nilpotents

/-! ### 3. Norm-zero fixed-trace slices `zeroNormTraceSet` and `zeroNormSameTraceSet` -/

section ZeroNormTraceSets

/-- The finite set of quaternions `w : ℍ[ZMod p]` having vanishing norm `normSq w = 0` and
prescribed reduced trace `t`. -/
def zeroNormTraceSet (p : ℕ) [NeZero p] (t : ZMod p) : Finset ℍ[ZMod p] :=
  Finset.univ.filter fun w : ℍ[ZMod p] ↦
    Quaternion.normSq w = 0 ∧ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) w = t

/-- The finite set $A_x$ of quaternions `w : ℍ[ZMod p]` having vanishing norm `normSq w = 0` and the
same reduced trace as `x`. -/
def zeroNormSameTraceSet {p : ℕ} [NeZero p] (x : ℍ[ZMod p]) : Finset ℍ[ZMod p] :=
  zeroNormTraceSet p (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x)

/-- Definitional expansion of `Quaternion.zeroNormTraceSet`. -/
theorem zeroNormTraceSet_def (p : ℕ) [NeZero p] (t : ZMod p) :
    zeroNormTraceSet p t =
      Finset.univ.filter fun w : ℍ[ZMod p] ↦
        Quaternion.normSq w = 0 ∧ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) w = t := by
  rfl

/-- Definitional expansion of `Quaternion.zeroNormSameTraceSet`. -/
theorem zeroNormSameTraceSet_def {p : ℕ} [NeZero p] (x : ℍ[ZMod p]) :
    zeroNormSameTraceSet x =
      zeroNormTraceSet p (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x) := by
  rfl

@[simp, grind =]
theorem mem_zeroNormTraceSet_iff {p : ℕ} [NeZero p] {t : ZMod p} {w : ℍ[ZMod p]} :
    w ∈ zeroNormTraceSet p t ↔
      Quaternion.normSq w = 0 ∧ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) w = t := by
  simp [zeroNormTraceSet_def]

@[simp, grind =]
theorem mem_zeroNormSameTraceSet_iff {p : ℕ} [NeZero p] {x w : ℍ[ZMod p]} :
    w ∈ zeroNormSameTraceSet x ↔
      Quaternion.normSq w = 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) w =
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x := by
  rw [zeroNormSameTraceSet_def, mem_zeroNormTraceSet_iff]

/-- For an odd prime `p` and any nonzero trace `t : ZMod p`, `zeroNormTraceSet p t` has cardinality
`p * (p + 1)`. -/
theorem card_zeroNormTraceSet {p : ℕ} [Fact p.Prime] (hp : Odd p) {t : ZMod p} (ht : t ≠ 0) :
    (zeroNormTraceSet p t).card = p * (p + 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have ha : (2 : ZMod p)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero h2) ht
  have hfilter :
      zeroNormTraceSet p t =
        Finset.univ.filter fun w : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) w = t ∧
            Quaternion.normSq w = 0 := by
    ext w
    rw [mem_zeroNormTraceSet_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_comm]
  rw [hfilter, card_reducedTrace_eq_and_normSq_eq hp t 0, zero_sub,
    ZMod.card_three_sq_eq_neg_sq_of_ne_zero hp ha]

/-- For an odd prime `p` and any two quaternions `x, y : ℍ[ZMod p]` of nonzero reduced trace, both
`zeroNormSameTraceSet x` and `zeroNormSameTraceSet y` have cardinality `p * (p + 1)`. -/
theorem card_zeroNormSameTraceSet_eq {p : ℕ} [Fact p.Prime] (hp : Odd p) {x y : ℍ[ZMod p]}
    (htx : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0)
    (hty : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) y ≠ 0) :
    (zeroNormSameTraceSet x).card = p * (p + 1) ∧
      (zeroNormSameTraceSet y).card = p * (p + 1) := by
  rw [zeroNormSameTraceSet_def, zeroNormSameTraceSet_def]
  exact ⟨card_zeroNormTraceSet hp htx, card_zeroNormTraceSet hp hty⟩

/-- For an odd prime `p` and any two quaternions `x, y : ℍ[ZMod p]` of nonzero reduced trace,
`zeroNormSameTraceSet x` and `zeroNormSameTraceSet y` have equal cardinality. -/
theorem card_zeroNormSameTraceSet_eq_card {p : ℕ} [Fact p.Prime] (hp : Odd p) {x y : ℍ[ZMod p]}
    (htx : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0)
    (hty : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) y ≠ 0) :
    (zeroNormSameTraceSet x).card = (zeroNormSameTraceSet y).card := by
  have h := card_zeroNormSameTraceSet_eq hp htx hty
  exact h.1.trans h.2.symm

/-- Joint non-vacuity for every odd prime `p`: there exist `x, y : ℍ[ZMod p]` with `x ≠ y`,
`normSq x = 0`, `normSq y = 0`, and distinct nonzero reduced traces. -/
theorem exists_pair_zeroNorm_ne_reducedTrace (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    ∃ x y : ℍ[ZMod p],
      x ≠ y ∧
        Quaternion.normSq x = 0 ∧
        Quaternion.normSq y = 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) y ≠ 0 ∧
        QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) y := by
  have hp_pos : 0 < p * (p + 1) := Nat.mul_pos (Fact.out : p.Prime).pos (Nat.succ_pos p)
  have hne : (zeroNormTraceSet p 1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := card_zeroNormTraceSet hp (one_ne_zero (α := ZMod p))
    rw [hemp, Finset.card_empty] at hcard
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hnx, htx⟩ := mem_zeroNormTraceSet_iff.mp hx
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have htr_neg : QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) (-x) = -1 := by
    rw [map_neg, htx]
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := fun heq ↦ h2 (by linear_combination heq)
  refine ⟨x, -x, ?_, hnx, ?_, ?_, ?_, ?_⟩
  · intro hxy
    have htr_eq := congrArg (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1)) hxy
    rw [htx, htr_neg] at htr_eq
    exact h1_ne_neg1 htr_eq
  · rw [Quaternion.normSq_neg, hnx]
  · rw [htx]
    exact one_ne_zero
  · rw [htr_neg]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [htx, htr_neg]
    exact h1_ne_neg1

end ZeroNormTraceSets

/-! ### 4. Count of quaternions with zero norm and nonzero trace -/

section ZeroNormNonzeroTrace

/-- For an odd prime `p`, the number of quaternions `x : ℍ[ZMod p]` with `normSq x = 0` and nonzero
reduced trace is `p * (p - 1) * (p + 1)`. -/
theorem card_normSq_eq_zero_and_reducedTrace_ne_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        Quaternion.normSq x = 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0).card =
      p * (p - 1) * (p + 1) := by
  have hbiUnion :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦
          Quaternion.normSq x = 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0) =
        ((Finset.univ : Finset (ZMod p)).erase 0).biUnion (zeroNormTraceSet p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, mem_zeroNormTraceSet_iff]
    exact ⟨fun ⟨hn, ht⟩ ↦ ⟨_, ⟨ht, trivial⟩, hn, rfl⟩,
      fun ⟨t, ⟨ht, _⟩, hn, htr⟩ ↦ ⟨hn, htr ▸ ht⟩⟩
  have hdisj :
      Set.PairwiseDisjoint ↑((Finset.univ : Finset (ZMod p)).erase 0) (zeroNormTraceSet p) := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    exact hne ((mem_zeroNormTraceSet_iff.mp hw1).2.symm.trans (mem_zeroNormTraceSet_iff.mp hw2).2)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hfib : ∀ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (zeroNormTraceSet p t).card = p * (p + 1) := by
    intro t ht
    exact card_zeroNormTraceSet hp (Finset.mem_erase.mp ht).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

/-- Expanded polynomial form `p ^ 3 - p` for the count of quaternions `x : ℍ[ZMod p]` with
`normSq x = 0` and nonzero reduced trace (`p` an odd prime). -/
theorem card_normSq_eq_zero_and_reducedTrace_ne_zero_eq_sub (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        Quaternion.normSq x = 0 ∧
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0).card =
      p ^ 3 - p := by
  rw [card_normSq_eq_zero_and_reducedTrace_ne_zero p hp]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp3 : p ≤ p ^ 3 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right hp1 (by decide)
  zify [hp1, hp3]
  ring

end ZeroNormNonzeroTrace

/-! ### 5. Zero divisors and idempotent elements in `ℍ[ZMod p]` -/

section ZeroDivisorsAndIdempotents

/-- For an odd prime `p`, the number of quaternions `x : ℍ[ZMod p]` with `normSq x = 0` (the
inclusive zero divisors of `ℍ[ZMod p]`) is `p ^ 3 + p ^ 2 - p`. -/
theorem card_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0).card =
      p ^ 3 + p ^ 2 - p := by
  let S := Finset.univ.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0
  have hpart := Finset.card_filter_add_card_filter_not (s := S)
    (fun x : ℍ[ZMod p] ↦ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0)
  have htr0 :
      (S.filter fun x : ℍ[ZMod p] ↦
          QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsNilpotent x := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      isNilpotent_iff_normSq_and_reducedTrace]
  have htr_ne :
      (S.filter fun x : ℍ[ZMod p] ↦
          ¬ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦
          Quaternion.normSq x = 0 ∧
            QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ≠ 0 := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [htr0, htr_ne, card_filter_isNilpotent p hp,
    card_normSq_eq_zero_and_reducedTrace_ne_zero_eq_sub p hp] at hpart
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp3 : p ≤ p ^ 3 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right hp1 (by decide)
  have hp32 : p ≤ p ^ 3 + p ^ 2 := le_trans hp3 (Nat.le_add_right _ _)
  rw [← hpart]
  zify [hp3, hp32]
  ring

/-- Type-level cardinality `Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} =
p ^ 3 + p ^ 2 - p` for an odd prime `p`. -/
theorem card_not_mem_nonZeroDivisors (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} = p ^ 3 + p ^ 2 - p := by
  have heqv :
      {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} ≃
        {x : ℍ[ZMod p] // Quaternion.normSq x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [QuaternionAlgebra.mem_nonZeroDivisors_iff, ← Quaternion.normSq_eq_normForm,
        mem_nonZeroDivisors_iff_ne_zero, not_not]
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_normSq_eq_zero p hp]

/-- For an odd prime `p`, the number of nonzero quaternions `x : ℍ[ZMod p]` with `normSq x = 0` is
`p ^ 3 + p ^ 2 - p - 1`. -/
theorem card_ne_zero_and_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ x ≠ 0 ∧ Quaternion.normSq x = 0).card =
      p ^ 3 + p ^ 2 - p - 1 := by
  have herase :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦ x ≠ 0 ∧ Quaternion.normSq x = 0) =
        (Finset.univ.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0).erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : (0 : ℍ[ZMod p]) ∈ Finset.univ.filter (fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0) :=
    by simp
  rw [herase, Finset.card_erase_of_mem hmem, card_normSq_eq_zero p hp]

/-- Type-level cardinality `Nat.card {x : ℍ[ZMod p] // x ≠ 0 ∧ x ∉ nonZeroDivisors ℍ[ZMod p]} =
p ^ 3 + p ^ 2 - p - 1` for an odd prime `p`. -/
theorem card_ne_zero_and_not_mem_nonZeroDivisors (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nat.card {x : ℍ[ZMod p] // x ≠ 0 ∧ x ∉ nonZeroDivisors ℍ[ZMod p]} =
      p ^ 3 + p ^ 2 - p - 1 := by
  have heqv :
      {x : ℍ[ZMod p] // x ≠ 0 ∧ x ∉ nonZeroDivisors ℍ[ZMod p]} ≃
        {x : ℍ[ZMod p] // x ≠ 0 ∧ Quaternion.normSq x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ and_congr_right fun _ ↦ by
      rw [QuaternionAlgebra.mem_nonZeroDivisors_iff, ← Quaternion.normSq_eq_normForm,
        mem_nonZeroDivisors_iff_ne_zero, not_not]
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_ne_zero_and_normSq_eq_zero p hp]

/-- Concrete separation at `p = 3`: `ℍ[ZMod 3]` has exactly `32` nonzero elements of zero norm,
distinguishing the nonzero zero-divisor count `32` from the inclusive count `3 ^ 3 + 3 ^ 2 - 3 =
33`. -/
theorem card_ne_zero_and_normSq_eq_zero_three :
    (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ x ≠ 0 ∧ Quaternion.normSq x = 0).card = 32 ∧
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ x ≠ 0 ∧ Quaternion.normSq x = 0).card ≠
        3 ^ 3 + 3 ^ 2 - 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h32 :
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ x ≠ 0 ∧ Quaternion.normSq x = 0).card = 32 := by
    rw [card_ne_zero_and_normSq_eq_zero 3 (by decide)]
    decide
  exact ⟨h32, by rw [h32]; decide⟩

private lemma isIdempotentElem_zmod_iff {p : ℕ} [Fact p.Prime] (x : ℍ[ZMod p]) :
    IsIdempotentElem x ↔ x = 0 ∨ x = 1 ∨ x ∈ zeroNormTraceSet p 1 := by
  refine ⟨fun hidem ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])
    · obtain ⟨r, rfl⟩ := hx
      have hr : r * r = r :=
        Quaternion.algebraMap_injective (by simpa [IsIdempotentElem] using hidem)
      have hr' : r * (r - 1) = 0 := by linear_combination hr
      rcases mul_eq_zero.mp hr' with rfl | hr1
      · exact Or.inl (map_zero _)
      · rw [sub_eq_zero.mp hr1, map_one]
        exact Or.inr (Or.inl rfl)
    · right
      right
      rw [mem_zeroNormTraceSet_iff]
      have hsq : x ^ 2 = x := by simpa [sq, IsIdempotentElem] using hidem
      have hlin :
          (QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x - 1) • x +
            algebraMap (ZMod p) ℍ[ZMod p] (-Quaternion.normSq x) = 0 := by
        rw [sub_smul, one_smul, map_neg, ← Quaternion.coe_mul_eq_smul, Quaternion.algebraMap_def]
        have hch := sq_eq_reducedTrace_mul_sub_normSq x
        rw [hsq] at hch
        nth_rw 3 [hch]
        abel
      obtain ⟨ht, hn⟩ := (smul_add_algebraMap_eq_zero_iff_of_not_mem_range hx).mp hlin
      exact ⟨neg_eq_zero.mp hn, sub_eq_zero.mp ht⟩
  · rcases h with rfl | rfl | hx
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · obtain ⟨hn, ht⟩ := mem_zeroNormTraceSet_iff.mp hx
      rw [IsIdempotentElem, ← sq, sq_eq_reducedTrace_mul_sub_normSq, ht, hn, Quaternion.coe_one,
        one_mul,
        Quaternion.coe_zero, sub_zero]

/-- For an odd prime `p`, there are exactly `p ^ 2 + p + 2` idempotent elements (including `0` and
`1`) in `ℍ[ZMod p]`. -/
theorem card_filter_isIdempotentElem (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsIdempotentElem x).card = p ^ 2 + p + 2 := by
  have heq :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsIdempotentElem x) =
        insert 0 (insert 1 (zeroNormTraceSet p 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      isIdempotentElem_zmod_iff]
  have h1_not_mem : (1 : ℍ[ZMod p]) ∉ zeroNormTraceSet p 1 := by
    rw [mem_zeroNormTraceSet_iff]
    intro ⟨hn1, _⟩
    simp at hn1
  have h0_not_mem : (0 : ℍ[ZMod p]) ∉ insert (1 : ℍ[ZMod p]) (zeroNormTraceSet p 1) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨zero_ne_one, ?_⟩
    rw [mem_zeroNormTraceSet_iff]
    intro ⟨_, ht0⟩
    simp at ht0
  rw [heq, Finset.card_insert_of_notMem h0_not_mem, Finset.card_insert_of_notMem h1_not_mem,
    card_zeroNormTraceSet hp (one_ne_zero (α := ZMod p))]
  ring

/-- Type-level cardinality `Nat.card {x : ℍ[ZMod p] // IsIdempotentElem x} = p ^ 2 + p + 2` for an
odd prime `p`. -/
theorem card_isIdempotentElem (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nat.card {x : ℍ[ZMod p] // IsIdempotentElem x} = p ^ 2 + p + 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_isIdempotentElem p hp]

/-- For an odd prime `p`, the number of `2`-potent elements in `ℍ[ZMod p]` is `p ^ 2 + p + 2`. -/
theorem kPotentCount_two (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Quaternion.kPotentCount p 2 = p ^ 2 + p + 2 := by
  rw [kPotentCount_eq_card_filter, ← card_filter_isIdempotentElem p hp]
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isKPotent_two_iff]

end ZeroDivisorsAndIdempotents

/-! ### 6. Reusable Case 1 (zero-norm) and scalar Case 2 `k`-potent counts for `k ≥ 3` -/

section CaseOneAndScalarCounts

/-- For an odd prime `p` and `k ≥ 3`, the number of `k`-potent quaternions `x : ℍ[ZMod p]` of
vanishing norm `normSq x = 0` equals `ZMod.thetaCount p k * (p * (p + 1))`. -/
theorem card_isKPotent_and_normSq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ}
    (hk : 3 ≤ k) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x = 0).card =
      ZMod.thetaCount p k * (p * (p + 1)) := by
  let U := Finset.univ.filter fun u : (ZMod p)ˣ ↦ orderOf u = k - 1
  have hbiUnion :
      (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x = 0) =
        U.biUnion (fun u : (ZMod p)ˣ ↦ zeroNormTraceSet p (u : ZMod p)) := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_zeroNormTraceSet_iff]
    refine ⟨fun ⟨hkp, hn⟩ ↦ ?_, fun ⟨u, hu, hn, htr⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hord⟩ := (isKPotent_of_normSq_eq_zero_iff hk hn).mp hkp
      exact ⟨u, hord, hn, hu.symm⟩
    · exact ⟨(isKPotent_of_normSq_eq_zero_iff hk hn).mpr ⟨u, htr.symm, hu⟩, hn⟩
  have hdisj :
      Set.PairwiseDisjoint (U : Set (ZMod p)ˣ)
        (fun u : (ZMod p)ˣ ↦ zeroNormTraceSet p (u : ZMod p)) := by
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have hval : (u₁ : ZMod p) = (u₂ : ZMod p) :=
      (mem_zeroNormTraceSet_iff.mp hw1).2.symm.trans (mem_zeroNormTraceSet_iff.mp hw2).2
    exact hne (Units.ext hval)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hfib : ∀ u ∈ U, (zeroNormTraceSet p (u : ZMod p)).card = p * (p + 1) := by
    intro u _
    exact card_zeroNormTraceSet hp u.ne_zero
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    ZMod.thetaCount_eq_card_filter p (by omega : 1 < k)]

/-- For an odd prime `p` and `k ≥ 3`, the zero-norm `k`-potent count
`ZMod.thetaCount p k * (p * (p + 1))` is bounded above by `Quaternion.kPotentCount p k`. -/
theorem thetaCount_mul_le_kPotentCount (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : 3 ≤ k) :
    ZMod.thetaCount p k * (p * (p + 1)) ≤ Quaternion.kPotentCount p k := by
  rw [← card_isKPotent_and_normSq_eq_zero p hp hk, kPotentCount_eq_card_filter]
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1

/-- For an odd prime `p` and `k ≥ 3`, the number of `k`-potent quaternions `x : ℍ[ZMod p]` of
nonzero norm `normSq x ≠ 0` equals `Quaternion.kPotentCount p k - ZMod.thetaCount p k * (p *
(p + 1))`. -/
theorem card_isKPotent_and_normSq_ne_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ}
    (hk : 3 ≤ k) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x ≠ 0).card =
      Quaternion.kPotentCount p k - ZMod.thetaCount p k * (p * (p + 1)) := by
  let S := Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x
  have hpart := Finset.card_filter_add_card_filter_not (s := S)
    (fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0)
  have h0 :
      (S.filter fun x : ℍ[ZMod p] ↦ Quaternion.normSq x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x = 0 := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne :
      (S.filter fun x : ℍ[ZMod p] ↦ ¬ Quaternion.normSq x = 0) =
        Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x ∧ Quaternion.normSq x ≠ 0 := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hS : S.card = Quaternion.kPotentCount p k := (kPotentCount_eq_card_filter p k).symm
  rw [h0, hne, card_isKPotent_and_normSq_eq_zero p hp hk, hS] at hpart
  omega

/-- Over `ZMod p` for any prime `p` and `k ≥ 3`, the number of scalar `k`-potent quaternions
`x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])` equals `ZMod.thetaCount p k`. -/
theorem card_isKPotent_and_mem_range_algebraMap (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ.filter fun x : ℍ[ZMod p] ↦
        IsKPotent k x ∧ x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p])).card =
      ZMod.thetaCount p k := by
  rw [ZMod.thetaCount_eq_card_filter p (by omega : 1 < k)]
  refine Finset.card_bij (fun x hx ↦ ?_) ?_ ?_ ?_
  · have hr_mem : x ∈ Set.range (algebraMap (ZMod p) ℍ[ZMod p]) :=
      (Finset.mem_filter.mp hx).2.2
    let r : ZMod p := x.re
    have hxr : algebraMap (ZMod p) ℍ[ZMod p] r = x := by
      obtain ⟨s, rfl⟩ := hr_mem
      simp [r]
    have hr_kp : IsKPotent k r :=
      filter_algebraMap_iff_isKPotent.mp (hxr ▸ (Finset.mem_filter.mp hx).2.1)
    have hr0 : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr_kp
      exact hr_kp.pow_ne (by decide : 1 < 2) (by omega : 2 < k) (by simp)
    exact Units.mk0 r hr0
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hx_kp, s, rfl⟩ := hx
    have hs_kp : IsKPotent k s := filter_algebraMap_iff_isKPotent.mp hx_kp
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs_kp.pow_ne (by decide : 1 < 2) (by omega : 2 < k) (by simp)
    have hmk :
        Units.mk0 (algebraMap (ZMod p) ℍ[ZMod p] s).re (by simpa using hs0) =
          Units.mk0 s hs0 := by
      ext
      simp
    rw [hmk]
    exact (isKPotent_coe_unit_iff.mp (by simpa using hs_kp)).2
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, s₁, rfl⟩ := (Finset.mem_filter.mp hx₁).2
    obtain ⟨_, s₂, rfl⟩ := (Finset.mem_filter.mp hx₂).2
    have hval := congrArg Units.val heq
    simp only [Units.val_mk0, Quaternion.algebraMap_def, Quaternion.re_coe] at hval
    rw [hval]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu_kp : IsKPotent k (algebraMap (ZMod p) ℍ[ZMod p] (u : ZMod p)) :=
      filter_algebraMap_iff_isKPotent.mpr (isKPotent_coe_unit_iff.mpr ⟨by omega, hu⟩)
    refine ⟨algebraMap (ZMod p) ℍ[ZMod p] (u : ZMod p), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu_kp, u, rfl⟩
    · ext
      simp

end CaseOneAndScalarCounts

end Quaternion

end Papers.arxiv_2412_02652

end
