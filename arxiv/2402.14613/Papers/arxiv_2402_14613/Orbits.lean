module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.GeneralizedCRT
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2402_14613.ComposedProduct

import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Frobenius Orbits, Generalized CRT, and Conjugate Cancellation

This module formalizes integer-power Frobenius actions, simultaneous congruence criteria,
Frobenius conjugate-pair orbits on $\mathbb{Z}_m \times \mathbb{Z}_n$, and the definitions and
structural properties of conjugate cancellation and weak cancellation from Sections 1 and 2 of
Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of composed products*,
`arXiv:2402.14613v1`).

## Main declarations

- `Papers.arxiv_2402_14613.frobZPow`: integer iterates of the $|F|$-power Frobenius automorphism
  on an algebraic extension $K / F$, with full group/congruence API (`frobZPow_add`, `frobZPow_op`,
  `frobZPow_eq_iff_modEq`).
- `Papers.arxiv_2402_14613.generalizedCRT_iff`, `generalizedCRT_unique`: Generalized Chinese
  Remainder Theorem solvability and uniqueness modulo $\mathrm{lcm}(m, n)$.
- `Papers.arxiv_2402_14613.diagSubgroup`, `natCard_diagSubgroup`,
  `natCard_quotient_diagSubgroup`, `SameOrbit`, `sameOrbit_iff_quotient_diagSubgroup`,
  `orbit_determined_by_reps`, `orbit_rep_zero_left`, `orbit_rep_zero_right`, `sameOrbit_iff`,
  `sameOrbit_add_counterexample`: orbit structure via cosets of $\langle(1, 1)\rangle \le
  \mathbb{Z}_m \times \mathbb{Z}_n$, canonical orbit representatives, the repaired divisibility
  criterion $\gcd(m, n) \mid (u - i) - (v - j)$, and a counterexample to the printed sign
  $(u - i) + (v - j)$.
- `Papers.arxiv_2402_14613.SatisfiesOrigConjugateCancellation`,
  `SatisfiesConjugateCancellation`, `SatisfiesConjugateCancellationFor`,
  `SatisfiesWeakCancellation`, `example_cc_not_weak_setup`: original and general conjugate
  cancellation, weak cancellation, their logical relationships, and separation over $\mathbb{F}_2$.

## Source correspondence

- `conjugate-cancellation.tex` lines 94–116:
  weak cancellation and original conjugate cancellation.
- `conjugate-cancellation.tex` lines 155–197: Frobenius orbits, cosets of $U = \langle(1, 1)\rangle$
  in $\mathbb{Z}_m \times \mathbb{Z}_n$, Generalized Chinese Remainder Theorem, and canonical
  representatives.
- `conjugate-cancellation.tex` lines 221–240:
  conjugate cancellation on arbitrary Frobenius-invariant sets and Example 2.4.

## Formalization Notes

- In Lemma 2.2(ii) (, `conjugate-cancellation.tex:195`, `arXiv:2402.14613v1`),
  the printed divisibility condition reads $\gcd(m, n) \mid (u - i) + (v - j)$; the valid orbit
  criterion is $\gcd(m, n) \mid (u - i) - (v - j)$ (`sameOrbit_iff`), with compiling counterexample
  `sameOrbit_add_counterexample` at $(m, n) = (3, 6)$, $(u, v) = (1, 1)$, $(i, j) = (0, 0)$ over
  $\mathbb{F}_2$. See `README.md#formalization-notes`.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Integer-Power Frobenius Automorphisms -/

section FrobeniusZPow

/-- The `k`-th integer iterate of the `Nat.card F`-power Frobenius `F`-algebra automorphism on an
algebraic field extension `K / F`. -/
noncomputable def frobZPow (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k : ℤ) : K ≃ₐ[F] K :=
  let _ := Fintype.ofFinite F
  (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ k

/-- Definitional unfolding of `frobZPow`. -/
theorem frobZPow_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k : ℤ) :
    frobZPow F K k =
      let _ := Fintype.ofFinite F
      (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ k := by
  rfl

@[simp]
theorem frobZPow_zero_algEquiv (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] :
    frobZPow F K 0 = 1 := by
  let instF : Fintype F := Fintype.ofFinite F
  rw [frobZPow_def]
  exact zpow_zero _

/-- Applying `frobZPow F K 0` fixes every element `x : K`. -/
theorem frobZPow_zero (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (x : K) :
    frobZPow F K 0 x = x := by
  simp

@[simp]
theorem frobZPow_one (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (x : K) :
    frobZPow F K 1 x = x ^ Nat.card F := by
  let instF : Fintype F := Fintype.ofFinite F
  rw [frobZPow_def, zpow_one, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    Nat.card_eq_fintype_card]

/-- Composition law `frobZPow F K (a + b) = frobZPow F K a * frobZPow F K b`. -/
theorem frobZPow_add_algEquiv (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (a b : ℤ) :
    frobZPow F K (a + b) = frobZPow F K a * frobZPow F K b := by
  let instF : Fintype F := Fintype.ofFinite F
  rw [frobZPow_def, frobZPow_def, frobZPow_def, zpow_add]

@[simp]
theorem frobZPow_add (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (a b : ℤ) (x : K) :
    frobZPow F K (a + b) x = frobZPow F K a (frobZPow F K b x) := by
  rw [frobZPow_add_algEquiv, AlgEquiv.mul_apply]

@[simp]
theorem frobZPow_natCast (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (n : ℕ) (x : K) :
    frobZPow F K (n : ℤ) x = x ^ Nat.card F ^ n := by
  let instF : Fintype F := Fintype.ofFinite F
  rw [frobZPow_def, zpow_natCast, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]

private lemma pow_pow_mul_eq_self_local {K : Type*} [Field K] {x : K} {q d : ℕ}
    (hx : x ^ q ^ d = x) (k : ℕ) :
    x ^ q ^ (d * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

/-- If `α ∈ IntermediateField.frobeniusPow F K m` and `j ≡ k [ZMOD m]`, then
`frobZPow F K j α = frobZPow F K k α`. -/
theorem frobZPow_eq_of_modEq {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {m : ℕ} {α : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m) {j k : ℤ} (hjk : j ≡ k [ZMOD m]) :
    frobZPow F K j α = frobZPow F K k α := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · rw [Nat.cast_zero, Int.modEq_zero_iff] at hjk
    rw [hjk]
  · rw [Int.modEq_iff_dvd] at hjk
    obtain ⟨q, hq⟩ := hjk
    have hj : k = j + (m : ℤ) * q := by linarith
    have hm_fix : frobZPow F K (m : ℤ) α = α := by
      rw [frobZPow_natCast, IntermediateField.mem_frobeniusPow.mp hα]
    have hmq_fix : ∀ z : ℤ, frobZPow F K ((m : ℤ) * z) α = α := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, add_comm ((m : ℤ) * (n : ℤ)) (m : ℤ), frobZPow_add, ih, hm_fix]
      | pred n ih =>
        have hsub : (m : ℤ) + (m : ℤ) * (-(n : ℤ) - 1) = (m : ℤ) * -(n : ℤ) := by ring
        apply (frobZPow F K (m : ℤ)).injective
        rw [← frobZPow_add, hsub, ih, hm_fix]
    rw [hj, frobZPow_add, hmq_fix q]

/-- For `0 < m` and `α ∈ IntermediateField.frobeniusPow F K m`, `frobZPow F K k α` reduces to
`α ^ Nat.card F ^ (k % (m : ℤ)).toNat`. -/
theorem frobZPow_eq_pow_of_mem_frobeniusPow {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {m : ℕ} (hm : 0 < m) {α : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m) (k : ℤ) :
    frobZPow F K k α = α ^ Nat.card F ^ (k % (m : ℤ)).toNat := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hnonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm0
  have hmod : ((k % (m : ℤ)).toNat : ℤ) ≡ k [ZMOD m] := by
    rw [Int.toNat_of_nonneg hnonneg]
    exact Int.mod_modEq k m
  rw [← frobZPow_natCast F K (k % (m : ℤ)).toNat α]
  exact (frobZPow_eq_of_modEq hα hmod).symm

/-- For `0 < m` and `α ∈ primitiveElements F K m`, `frobZPow F K j α = frobZPow F K k α` if and
only if `j ≡ k [ZMOD m]`. -/
theorem frobZPow_eq_iff_modEq {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) {α : K}
    (hα : α ∈ primitiveElements F K m) (j k : ℤ) :
    frobZPow F K j α = frobZPow F K k α ↔ j ≡ k [ZMOD m] := by
  refine ⟨fun hjk ↦ ?_, fun hjk ↦ frobZPow_eq_of_modEq (mem_primitiveElements.mp hα).1 hjk⟩
  have hdiff : frobZPow F K (k - j) α = α := by
    apply (frobZPow F K j).injective
    rw [← frobZPow_add, add_sub_cancel, hjk.symm]
  rw [frobZPow_eq_pow_of_mem_frobeniusPow hm (mem_primitiveElements.mp hα).1 (k - j)] at hdiff
  set r := ((k - j) % (m : ℤ)).toNat with hr_def
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hr_lt : r < m := by
    rw [hr_def, ← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)]
    exact Int.emod_lt_of_pos (k - j) (Int.natCast_pos.mpr hm)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    have hmem_r : α ∈ IntermediateField.frobeniusPow F K r :=
      IntermediateField.mem_frobeniusPow.mpr hdiff
    have hle_m : IntermediateField.frobeniusPow F K m ≤ IntermediateField.frobeniusPow F K r := by
      rw [← (mem_primitiveElements.mp hα).2]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem_r)
    have hfd_r : FiniteDimensional F ↥(IntermediateField.frobeniusPow F K r) :=
      finiteDimensional_frobeniusPow_of_pos F K hr_pos
    have hfin_le := finrank_le_of_intermediateField_le hle_m
    rw [finrank_frobeniusPow_eq hm, finrank_frobeniusPow_eq hr_pos] at hfin_le
    omega
  have hmod0 : (k - j) % (m : ℤ) = 0 := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (k - j) hm0)
    rw [← hr_def, hr0, Nat.cast_zero] at h1
    exact h1.symm
  rw [Int.modEq_iff_dvd]
  exact Int.dvd_of_emod_eq_zero hmod0

/-- Membership in a Frobenius-invariant subset of an algebraic extension is preserved by
`frobZPow F K k` for every integer `k : ℤ`. -/
theorem IsFrobeniusInvariant.frobZPow_mem {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {A : Set K} (hA : IsFrobeniusInvariant F K A)
    {α : K} (hα : α ∈ A) (k : ℤ) :
    frobZPow F K k α ∈ A := by
  have hint : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  let d := (minpoly F α).natDegree
  have hd : 0 < d := minpoly.natDegree_pos hint
  let instF : Fintype F := Fintype.ofFinite F
  have hmem_d : α ∈ IntermediateField.frobeniusPow F K d := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]
    exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hint
  rw [frobZPow_eq_pow_of_mem_frobeniusPow hd hmem_d k]
  exact hA.pow_natCard_pow hα _

/-- Membership in `primitiveElements F K m` is preserved by `frobZPow F K k` for every `k : ℤ`. -/
theorem frobZPow_mem_primitiveElements {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {m : ℕ} {α : K}
    (hα : α ∈ primitiveElements F K m) (k : ℤ) :
    frobZPow F K k α ∈ primitiveElements F K m :=
  (isFrobeniusInvariant_primitiveElements F K m).frobZPow_mem hα k

/-- On Frobenius-invariant sets in an algebraic extension `K / F`, every integer iterate
`frobZPow F K k` commutes with a diamond product `op`. -/
theorem frobZPow_op {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {A B : Set K} (hA : IsFrobeniusInvariant F K A)
    (hB : IsFrobeniusInvariant F K B) {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {α β : K} (hα : α ∈ A) (hβ : β ∈ B) (k : ℤ) :
    frobZPow F K k (op α β) = op (frobZPow F K k α) (frobZPow F K k β) := by
  have hintα : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  have hintβ : IsIntegral F β := (Algebra.IsAlgebraic.isAlgebraic (R := F) β).isIntegral
  let m := (minpoly F α).natDegree
  let n := (minpoly F β).natDegree
  have hm : 0 < m := minpoly.natDegree_pos hintα
  have hn : 0 < n := minpoly.natDegree_pos hintβ
  let M := m * n
  have hM : 0 < M := Nat.mul_pos hm hn
  let instF : Fintype F := Fintype.ofFinite F
  have hα_fix : α ^ Nat.card F ^ M = α := by
    have hm_fix : α ^ Nat.card F ^ m = α := by
      rw [Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hintα
    exact pow_pow_mul_eq_self_local hm_fix n
  have hβ_fix : β ^ Nat.card F ^ M = β := by
    have hn_fix : β ^ Nat.card F ^ n = β := by
      rw [Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hintβ
    change β ^ Nat.card F ^ (m * n) = β
    rw [mul_comm m n]
    exact pow_pow_mul_eq_self_local hn_fix m
  have hop_fix : op α β ^ Nat.card F ^ M = op α β := by
    rw [hop.pow_natCard_pow hA hB hα hβ M, hα_fix, hβ_fix]
  have hmemα : α ∈ IntermediateField.frobeniusPow F K M :=
    IntermediateField.mem_frobeniusPow.mpr hα_fix
  have hmemβ : β ∈ IntermediateField.frobeniusPow F K M :=
    IntermediateField.mem_frobeniusPow.mpr hβ_fix
  have hmem_op : op α β ∈ IntermediateField.frobeniusPow F K M :=
    IntermediateField.mem_frobeniusPow.mpr hop_fix
  let s : ℕ := Int.natAbs k + 1
  have hnonneg : 0 ≤ k + (s * M : ℕ) := by
    have h1 : -((Int.natAbs k : ℕ) : ℤ) ≤ k := neg_le_of_abs_le (by simp)
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hs : (s : ℤ) ≤ (s : ℤ) * (M : ℤ) := le_mul_of_one_le_right (Int.natCast_nonneg s) hM1
    push_cast
    dsimp [s] at *
    linarith
  let N := (k + (s * M : ℕ)).toNat
  have hNk : (N : ℤ) ≡ k [ZMOD M] := by
    have hN_eq : (N : ℤ) = k + (s : ℤ) * (M : ℤ) := by
      change ((k + (s * M : ℕ)).toNat : ℤ) = k + (s : ℤ) * (M : ℤ)
      rw [Int.toNat_of_nonneg hnonneg]
      push_cast
      rfl
    rw [hN_eq, Int.modEq_iff_dvd]
    refine ⟨-(s : ℤ), ?_⟩
    ring
  rw [← frobZPow_eq_of_modEq hmem_op hNk,
    ← frobZPow_eq_of_modEq hmemα hNk,
    ← frobZPow_eq_of_modEq hmemβ hNk,
    frobZPow_natCast, frobZPow_natCast, frobZPow_natCast]
  exact hop.pow_natCard_pow hA hB hα hβ N

end FrobeniusZPow

/-! ### 2. Generalized CRT, Diagonal Cosets, and Frobenius Orbits -/

section OrbitsAndCRT

/-- **Generalized Chinese Remainder Theorem (Solvability Criterion)**: simultaneous congruences
`x ≡ a₁ [ZMOD m]` and `x ≡ a₂ [ZMOD n]` admit an integer solution iff `Nat.gcd m n ∣ a₁ - a₂`. -/
theorem generalizedCRT_iff (a₁ a₂ : ℤ) (m n : ℕ) :
    (∃ x : ℤ, x ≡ a₁ [ZMOD m] ∧ x ≡ a₂ [ZMOD n]) ↔ (Nat.gcd m n : ℤ) ∣ a₁ - a₂ :=
  Int.exists_modEq_and_modEq_iff_gcd_dvd a₁ a₂ m n

/-- **Generalized Chinese Remainder Theorem (Uniqueness)**: any two integer solutions to
`x ≡ a₁ [ZMOD m]` and `x ≡ a₂ [ZMOD n]` are congruent modulo `Nat.lcm m n`. -/
theorem generalizedCRT_unique {x y a₁ a₂ : ℤ} {m n : ℕ}
    (hx₁ : x ≡ a₁ [ZMOD m]) (hx₂ : x ≡ a₂ [ZMOD n])
    (hy₁ : y ≡ a₁ [ZMOD m]) (hy₂ : y ≡ a₂ [ZMOD n]) :
    x ≡ y [ZMOD Nat.lcm m n] :=
  Int.modEq_lcm_of_modEq_and_modEq hx₁ hx₂ hy₁ hy₂

/-- The cyclic diagonal subgroup $U = \langle(1, 1)\rangle \le \mathbb{Z}_m \times \mathbb{Z}_n$. -/
def diagSubgroup (m n : ℕ) : AddSubgroup (ZMod m × ZMod n) :=
  AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n)

/-- Definitional unfolding of `diagSubgroup`. -/
theorem diagSubgroup_def (m n : ℕ) :
    diagSubgroup m n = AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) := by
  rfl

/-- For `0 < m` and `0 < n`, the diagonal subgroup `diagSubgroup m n` has cardinality
`Nat.lcm m n`. -/
theorem natCard_diagSubgroup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card (diagSubgroup m n) = Nat.lcm m n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [diagSubgroup_def, Nat.card_zmultiples]
  have hdiv : ∀ k : ℕ, k • ((1, 1) : ZMod m × ZMod n) = 0 ↔ Nat.lcm m n ∣ k := by
    intro k
    simp only [Prod.smul_mk, nsmul_one, Prod.mk_eq_zero, ZMod.natCast_eq_zero_iff, Nat.lcm_dvd_iff]
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (hdiv (Nat.lcm m n)).mpr dvd_rfl
  · exact (hdiv _).mp (addOrderOf_nsmul_eq_zero _)

/-- For `0 < m` and `0 < n`, the quotient `(ZMod m × ZMod n) ⧸ diagSubgroup m n` has cardinality
`Nat.gcd m n` (the number of Frobenius orbits). -/
theorem natCard_quotient_diagSubgroup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card ((ZMod m × ZMod n) ⧸ diagSubgroup m n) = Nat.gcd m n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (diagSubgroup m n)
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, natCard_diagSubgroup hm hn] at hlag
  have hgcd_lcm : m * n = Nat.gcd m n * Nat.lcm m n := (Nat.gcd_mul_lcm m n).symm
  have hlcm_pos : 0 < Nat.lcm m n := Nat.lcm_pos hm hn
  exact Nat.eq_of_mul_eq_mul_right hlcm_pos (hlag.symm.trans hgcd_lcm)

/-- Two index pairs `(u, v)` and `(i, j)` belong to the same Frobenius orbit for `(α, β)` if
there exists an integer `t` such that `frobZPow F K t (frobZPow F K i α) = frobZPow F K u α` and
`frobZPow F K t (frobZPow F K j β) = frobZPow F K v β`. -/
def SameOrbit (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (α β : K) (u v i j : ℤ) : Prop :=
  ∃ t : ℤ, frobZPow F K t (frobZPow F K i α) = frobZPow F K u α ∧
    frobZPow F K t (frobZPow F K j β) = frobZPow F K v β

/-- Definitional unfolding of `SameOrbit`. -/
theorem sameOrbit_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (α β : K) (u v i j : ℤ) :
    SameOrbit F K α β u v i j =
      (∃ t : ℤ, frobZPow F K t (frobZPow F K i α) = frobZPow F K u α ∧
        frobZPow F K t (frobZPow F K j β) = frobZPow F K v β) := by
  rfl

/-- For `α ∈ primitiveElements F K m` (`0 < m`) and `β ∈ primitiveElements F K n` (`0 < n`),
`SameOrbit F K α β u v i j` holds iff `(u, v)` and `(i, j)` lie in the same coset of
`diagSubgroup m n` in `ZMod m × ZMod n`. -/
theorem sameOrbit_iff_quotient_diagSubgroup {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n)
    (u v i j : ℤ) :
    SameOrbit F K α β u v i j ↔
      (QuotientAddGroup.mk ((u : ZMod m), (v : ZMod n)) :
          (ZMod m × ZMod n) ⧸ diagSubgroup m n) =
        QuotientAddGroup.mk ((i : ZMod m), (j : ZMod n)) := by
  rw [sameOrbit_def,
    eq_comm (a := (QuotientAddGroup.mk ((u : ZMod m), (v : ZMod n)) :
      (ZMod m × ZMod n) ⧸ diagSubgroup m n)),
    QuotientAddGroup.eq, diagSubgroup_def, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun t ↦ ?_
  rw [← frobZPow_add, ← frobZPow_add, add_comm t i, add_comm t j,
    frobZPow_eq_iff_modEq hm hα, frobZPow_eq_iff_modEq hn hβ]
  simp only [Prod.smul_mk, zsmul_one, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq]
  rw [← ZMod.intCast_eq_intCast_iff (i + t) u m, ← ZMod.intCast_eq_intCast_iff (j + t) v n]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **Orbit Criterion** (repaired Lemma 2.2(ii)): for `α ∈ primitiveElements F K m` and
`β ∈ primitiveElements F K n`, `SameOrbit F K α β u v i j` holds if and only if `Nat.gcd m n`
divides `(u - i) - (v - j)`. -/
theorem sameOrbit_iff {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n)
    (u v i j : ℤ) :
    SameOrbit F K α β u v i j ↔ (Nat.gcd m n : ℤ) ∣ (u - i) - (v - j) := by
  rw [sameOrbit_def]
  have hcongr : (∃ t : ℤ, frobZPow F K t (frobZPow F K i α) = frobZPow F K u α ∧
      frobZPow F K t (frobZPow F K j β) = frobZPow F K v β) ↔
      ∃ t : ℤ, i + t ≡ u [ZMOD m] ∧ j + t ≡ v [ZMOD n] := by
    refine exists_congr fun t ↦ ?_
    rw [← frobZPow_add, ← frobZPow_add, add_comm t i, add_comm t j,
      frobZPow_eq_iff_modEq hm hα, frobZPow_eq_iff_modEq hn hβ]
  exact hcongr.trans (Int.exists_add_modEq_iff_gcd_dvd u v i j m n)

/-- **Counterexample to the printed `+` sign in Lemma 2.2(ii)** (`conjugate-cancellation.tex:195`,
`arXiv:2402.14613v1`): at `F = ZMod 2`, `K = AlgebraicClosure (ZMod 2)`, `m = 3`, `n = 6`,
`(u, v) = (1, 1)`, and `(i, j) = (0, 0)`, `SameOrbit F K α β 1 1 0 0` holds via `t = 1`, whereas
`Nat.gcd 3 6 = 3` does not divide `(1 - 0) + (1 - 0) = 2`. -/
theorem sameOrbit_add_counterexample :
    ∃ α ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 3,
      ∃ β ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 6,
        SameOrbit (ZMod 2) (AlgebraicClosure (ZMod 2)) α β 1 1 0 0 ∧
          ¬ ((Nat.gcd 3 6 : ℤ) ∣ (1 - 0) + (1 - 0)) := by
  obtain ⟨α, hα⟩ :=
    primitiveElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (by decide : 0 < 3)
  obtain ⟨β, hβ⟩ :=
    primitiveElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (by decide : 0 < 6)
  refine ⟨α, hα, β, hβ, ?_, by decide⟩
  rw [sameOrbit_iff (by decide : 0 < 3) (by decide : 0 < 6) hα hβ]
  decide

/-- Two diamond products on `A × B` that agree on a set of orbit representatives `R` for `(α, β)`
agree on all Frobenius conjugate pairs `(frobZPow F K u α, frobZPow F K v β)`. -/
theorem orbit_determined_by_reps {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {A B : Set K} (hA : IsFrobeniusInvariant F K A)
    (hB : IsFrobeniusInvariant F K B) {op₁ op₂ : K → K → K}
    (hop₁ : IsDiamondProduct F K A B op₁) (hop₂ : IsDiamondProduct F K A B op₂)
    {α β : K} (hα : α ∈ A) (hβ : β ∈ B) (R : Set (ℤ × ℤ))
    (hcov : ∀ u v : ℤ, ∃ p ∈ R, SameOrbit F K α β u v p.1 p.2)
    (hagree : ∀ p ∈ R,
      op₁ (frobZPow F K p.1 α) (frobZPow F K p.2 β) =
        op₂ (frobZPow F K p.1 α) (frobZPow F K p.2 β))
    (u v : ℤ) :
    op₁ (frobZPow F K u α) (frobZPow F K v β) =
      op₂ (frobZPow F K u α) (frobZPow F K v β) := by
  obtain ⟨⟨i, j⟩, hpR, t, ht₁, ht₂⟩ := hcov u v
  rw [← ht₁, ← ht₂,
    ← frobZPow_op hA hB hop₁ (hA.frobZPow_mem hα i) (hB.frobZPow_mem hβ j) t,
    ← frobZPow_op hA hB hop₂ (hA.frobZPow_mem hα i) (hB.frobZPow_mem hβ j) t,
    hagree (i, j) hpR]

/-- **Left-Zero Canonical Orbit Representatives**: for `α ∈ primitiveElements F K m` (`0 < m`) and
`β ∈ primitiveElements F K n` (`0 < n`), every index pair `(i, j)` lies in the same orbit as a
unique `(0, r)` with `r < Nat.gcd m n`. -/
theorem orbit_rep_zero_left {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n)
    (i j : ℤ) :
    ∃! r : ℕ, r < Nat.gcd m n ∧ SameOrbit F K α β 0 (r : ℤ) i j := by
  have hcongr : ∀ r : ℕ,
      (r < Nat.gcd m n ∧ SameOrbit F K α β 0 (r : ℤ) i j) ↔
        (r < Nat.gcd m n ∧ ∃ t : ℤ, i + t ≡ 0 [ZMOD m] ∧ j + t ≡ (r : ℤ) [ZMOD n]) := by
    intro r
    refine and_congr_right fun _ ↦ ?_
    rw [sameOrbit_def]
    refine exists_congr fun t ↦ ?_
    rw [← frobZPow_add, ← frobZPow_add, add_comm t i, add_comm t j,
      frobZPow_eq_iff_modEq hm hα, frobZPow_eq_iff_modEq hn hβ]
  simp_rw [hcongr]
  exact Int.existsUnique_add_modEq_zero_left hm hn i j

/-- **Right-Zero Canonical Orbit Representatives**: for `α ∈ primitiveElements F K m` (`0 < m`)
and `β ∈ primitiveElements F K n` (`0 < n`), every index pair `(i, j)` lies in the same orbit as
a unique `(r, 0)` with `r < Nat.gcd m n`. -/
theorem orbit_rep_zero_right {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n)
    (i j : ℤ) :
    ∃! r : ℕ, r < Nat.gcd m n ∧ SameOrbit F K α β (r : ℤ) 0 i j := by
  have hcongr : ∀ r : ℕ,
      (r < Nat.gcd m n ∧ SameOrbit F K α β (r : ℤ) 0 i j) ↔
        (r < Nat.gcd m n ∧ ∃ t : ℤ, i + t ≡ (r : ℤ) [ZMOD m] ∧ j + t ≡ 0 [ZMOD n]) := by
    intro r
    refine and_congr_right fun _ ↦ ?_
    rw [sameOrbit_def]
    refine exists_congr fun t ↦ ?_
    rw [← frobZPow_add, ← frobZPow_add, add_comm t i, add_comm t j,
      frobZPow_eq_iff_modEq hm hα, frobZPow_eq_iff_modEq hn hβ]
  simp_rw [hcongr]
  exact Int.existsUnique_add_modEq_zero_right hm hn i j

end OrbitsAndCRT

/-! ### 3. Conjugate Cancellation, Weak Cancellation, and Separation Example -/

section ConjugateCancellation

/-- Original (unrestricted-exponent) conjugate cancellation on `primitiveSlice F K A m ×
primitiveSlice F K B n`: for every `k : ℤ`, `op α β = op (frobZPow F K k α) β →
α = frobZPow F K k α` and `op α β = op α (frobZPow F K k β) → β = frobZPow F K k β`. -/
def SatisfiesOrigConjugateCancellation (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) : Prop :=
  ∀ k : ℤ, ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
    ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
      (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
      (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β)

/-- Definitional unfolding of `SatisfiesOrigConjugateCancellation`. -/
theorem satisfiesOrigConjugateCancellation_def (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) :
    SatisfiesOrigConjugateCancellation F K A B op m n =
      (∀ k : ℤ, ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
        ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
          (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
          (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β)) := by
  rfl

/-- Conjugate cancellation on `primitiveSlice F K A m × primitiveSlice F K B n`: for every
`k : ℤ` divisible by `Nat.gcd m n`, `op α β = op (frobZPow F K k α) β → α = frobZPow F K k α`
and `op α β = op α (frobZPow F K k β) → β = frobZPow F K k β`. -/
def SatisfiesConjugateCancellation (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) : Prop :=
  ∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
    ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
      ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
        (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
        (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β)

/-- Definitional unfolding of `SatisfiesConjugateCancellation`. -/
theorem satisfiesConjugateCancellation_def (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) :
    SatisfiesConjugateCancellation F K A B op m n =
      (∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
        ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
          ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
            (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
            (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β)) := by
  rfl

/-- Conjugate cancellation for a specific pair `(α, β)` of degrees `(m, n)`: conjugate cancellation
holds on the Frobenius orbits `{α ^ Nat.card F ^ i | i : ℕ}` and
`{β ^ Nat.card F ^ j | j : ℕ}`. -/
def SatisfiesConjugateCancellationFor (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (op : K → K → K) (m n : ℕ) (α β : K) : Prop :=
  SatisfiesConjugateCancellation F K
    (Set.range fun i : ℕ ↦ α ^ Nat.card F ^ i)
    (Set.range fun j : ℕ ↦ β ^ Nat.card F ^ j) op m n

/-- Definitional unfolding of `SatisfiesConjugateCancellationFor`. -/
theorem satisfiesConjugateCancellationFor_def (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    (op : K → K → K) (m n : ℕ) (α β : K) :
    SatisfiesConjugateCancellationFor F K op m n α β =
      SatisfiesConjugateCancellation F K
        (Set.range fun i : ℕ ↦ α ^ Nat.card F ^ i)
        (Set.range fun j : ℕ ↦ β ^ Nat.card F ^ j) op m n := by
  rfl

/-- Weak cancellation on `primitiveSlice F K A m × primitiveSlice F K B n`: `op α β = op α' β →
α = α'` and `op α β = op α β' → β = β'` for all elements in the respective primitive slices. -/
def SatisfiesWeakCancellation (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) : Prop :=
  (∀ ⦃α α' : K⦄, α ∈ primitiveSlice F K A m → α' ∈ primitiveSlice F K A m →
    ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n → op α β = op α' β → α = α') ∧
  (∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
    ∀ ⦃β β' : K⦄, β ∈ primitiveSlice F K B n → β' ∈ primitiveSlice F K B n →
    op α β = op α β' → β = β')

/-- Definitional unfolding of `SatisfiesWeakCancellation`. -/
theorem satisfiesWeakCancellation_def (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A B : Set K) (op : K → K → K) (m n : ℕ) :
    SatisfiesWeakCancellation F K A B op m n =
      ((∀ ⦃α α' : K⦄, α ∈ primitiveSlice F K A m → α' ∈ primitiveSlice F K A m →
        ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n → op α β = op α' β → α = α') ∧
      (∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
        ∀ ⦃β β' : K⦄, β ∈ primitiveSlice F K B n → β' ∈ primitiveSlice F K B n →
        op α β = op α β' → β = β')) := by
  rfl

/-- When `Nat.Coprime m n`, conjugate cancellation coincides with original (unrestricted-exponent)
conjugate cancellation. -/
theorem satisfiesConjugateCancellation_iff_orig
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A B : Set K) (op : K → K → K) {m n : ℕ} (hcop : Nat.Coprime m n) :
    SatisfiesConjugateCancellation F K A B op m n ↔
      SatisfiesOrigConjugateCancellation F K A B op m n := by
  rw [satisfiesConjugateCancellation_def, satisfiesOrigConjugateCancellation_def]
  simp [hcop.gcd_eq_one]

/-- On Frobenius-invariant sets `A` and `B`, conjugate cancellation holds on `A × B` at degrees
`(m, n)` if and only if it holds for every pair `(α, β) ∈ primitiveSlice F K A m ×
primitiveSlice F K B n`. -/
theorem satisfiesConjugateCancellation_iff_for
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    (op : K → K → K) (m n : ℕ) :
    SatisfiesConjugateCancellation F K A B op m n ↔
      ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m →
        ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
          SatisfiesConjugateCancellationFor F K op m n α β := by
  rw [satisfiesConjugateCancellation_def]
  constructor
  · intro hcc α hα β hβ
    rw [satisfiesConjugateCancellationFor_def, satisfiesConjugateCancellation_def]
    intro k hk α' hα' β' hβ'
    rw [mem_primitiveSlice] at hα hβ hα' hβ'
    rcases hα'.1 with ⟨i, rfl⟩
    rcases hβ'.1 with ⟨j, rfl⟩
    have hα'A : α ^ Nat.card F ^ i ∈ A := hA.pow_natCard_pow hα.1 i
    have hβ'B : β ^ Nat.card F ^ j ∈ B := hB.pow_natCard_pow hβ.1 j
    exact hcc k hk (mem_primitiveSlice.mpr ⟨hα'A, hα'.2⟩)
      (mem_primitiveSlice.mpr ⟨hβ'B, hβ'.2⟩)
  · intro hfor k hk α hα β hβ
    have hα_orb : α ∈ primitiveSlice F K (Set.range fun i : ℕ ↦ α ^ Nat.card F ^ i) m :=
      mem_primitiveSlice.mpr ⟨⟨0, by simp⟩, (mem_primitiveSlice.mp hα).2⟩
    have hβ_orb : β ∈ primitiveSlice F K (Set.range fun j : ℕ ↦ β ^ Nat.card F ^ j) n :=
      mem_primitiveSlice.mpr ⟨⟨0, by simp⟩, (mem_primitiveSlice.mp hβ).2⟩
    have hfor' := hfor hα hβ
    rw [satisfiesConjugateCancellationFor_def, satisfiesConjugateCancellation_def] at hfor'
    exact hfor' k hk hα_orb hβ_orb

/-- Weak cancellation implies original conjugate cancellation (and hence conjugate cancellation). -/
theorem SatisfiesWeakCancellation.to_satisfiesOrigConjugateCancellation
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} {m n : ℕ} (hw : SatisfiesWeakCancellation F K A B op m n) :
    SatisfiesOrigConjugateCancellation F K A B op m n := by
  rw [satisfiesOrigConjugateCancellation_def]
  rw [satisfiesWeakCancellation_def] at hw
  intro k α hα β hβ
  have hα_mem := mem_primitiveSlice.mp hα
  have hβ_mem := mem_primitiveSlice.mp hβ
  have hkα : frobZPow F K k α ∈ primitiveSlice F K A m :=
    mem_primitiveSlice.mpr ⟨hA.frobZPow_mem hα_mem.1 k, frobZPow_mem_primitiveElements hα_mem.2 k⟩
  have hkβ : frobZPow F K k β ∈ primitiveSlice F K B n :=
    mem_primitiveSlice.mpr ⟨hB.frobZPow_mem hβ_mem.1 k, frobZPow_mem_primitiveElements hβ_mem.2 k⟩
  exact ⟨fun heq ↦ hw.1 hα hkα hβ heq, fun heq ↦ hw.2 hα hβ hkβ heq⟩

private lemma example_cc_not_weak_aux (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] [CharP F 2] (hcard : Nat.card F = 2) :
    let op : K → K → K := fun x y ↦ x * (y * (y + 1))
    IsDiamondProduct F K Set.univ Set.univ op ∧
      ¬ SatisfiesWeakCancellation F K Set.univ Set.univ op 2 3 ∧
      ∃ α ∈ primitiveElements F K 2, ∃ β ∈ primitiveElements F K 3,
        β + 1 ∈ primitiveElements F K 3 ∧ β ≠ β + 1 ∧ op α β = op α (β + 1) := by
  intro op
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_sq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := CharTwo.add_sq
  have hop_diamond : IsDiamondProduct F K Set.univ Set.univ op := by
    rw [isDiamondProduct_def]
    intro x _ y _
    rw [hcard]
    dsimp [op]
    rw [mul_pow, mul_pow, hadd_sq y 1, one_pow]
  obtain ⟨α, hα⟩ := primitiveElements_nonempty F K (by decide : 0 < 2)
  obtain ⟨β, hβ⟩ := primitiveElements_nonempty F K (by decide : 0 < 3)
  have hβ1_mem : β + 1 ∈ IntermediateField.frobeniusPow F K 3 := by
    rw [IntermediateField.mem_frobeniusPow, hcard]
    have hβ_pow : β ^ 2 ^ 3 = β := by
      have h1 := IntermediateField.mem_frobeniusPow.mp (mem_primitiveElements.mp hβ).1
      rwa [hcard] at h1
    calc
      (β + 1) ^ 2 ^ 3
        = (((β + 1) ^ 2) ^ 2) ^ 2 := by ring
      _ = (((β ^ 2 + 1) ^ 2) ^ 2) := by rw [hadd_sq, one_pow]
      _ = ((β ^ 4 + 1) ^ 2) := by
          have h24 : (β ^ 2) ^ 2 = β ^ 4 := by ring
          rw [hadd_sq, h24, one_pow]
      _ = β ^ 2 ^ 3 + 1 := by
          have h48 : (β ^ 4) ^ 2 = β ^ 2 ^ 3 := by ring
          rw [hadd_sq, h48, one_pow]
      _ = β + 1 := by rw [hβ_pow]
  have hβ1_adj : IntermediateField.adjoin F {β + 1} = IntermediateField.frobeniusPow F K 3 := by
    rw [← (mem_primitiveElements.mp hβ).2]
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      exact add_mem (IntermediateField.mem_adjoin_simple_self F β) (one_mem _)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      have hmem_sub : (β + 1) - 1 ∈ IntermediateField.adjoin F {β + 1} :=
        sub_mem (IntermediateField.mem_adjoin_simple_self F (β + 1)) (one_mem _)
      rwa [add_sub_cancel_right] at hmem_sub
  have hβ1 : β + 1 ∈ primitiveElements F K 3 := mem_primitiveElements.mpr ⟨hβ1_mem, hβ1_adj⟩
  have hne : β ≠ β + 1 := by
    intro h
    have h01 : (0 : K) = 1 := by
      calc
        (0 : K) = β - β := (sub_self β).symm
        _ = (β + 1) - β := by nth_rw 1 [h]
        _ = 1 := add_sub_cancel_left β 1
    exact zero_ne_one h01
  have hop_eq : op α β = op α (β + 1) := by
    dsimp [op]
    have h11 : (1 : K) + 1 = 0 := by
      calc
        (1 : K) + 1 = (2 : K) := by norm_num
        _ = 0 := htwo
    calc
      α * (β * (β + 1))
        = α * ((β + 1) * β) := by ring
      _ = α * ((β + 1) * (β + (1 + 1))) := by rw [h11, add_zero]
      _ = α * ((β + 1) * ((β + 1) + 1)) := by rw [add_assoc]
  have hnot_weak : ¬ SatisfiesWeakCancellation F K Set.univ Set.univ op 2 3 := by
    rw [satisfiesWeakCancellation_def]
    intro hw
    have hα_sl : α ∈ primitiveSlice F K Set.univ 2 :=
      mem_primitiveSlice.mpr ⟨Set.mem_univ α, hα⟩
    have hβ_sl : β ∈ primitiveSlice F K Set.univ 3 :=
      mem_primitiveSlice.mpr ⟨Set.mem_univ β, hβ⟩
    have hβ1_sl : β + 1 ∈ primitiveSlice F K Set.univ 3 :=
      mem_primitiveSlice.mpr ⟨Set.mem_univ (β + 1), hβ1⟩
    exact hne (hw.2 hα_sl hβ_sl hβ1_sl hop_eq)
  exact ⟨hop_diamond, hnot_weak, α, hα, β, hβ, hβ1, hne, hop_eq⟩

/-- **Separation of Conjugate Cancellation and Weak Cancellation** (Example 2.4): over `F = ZMod 2`
and `K = AlgebraicClosure (ZMod 2)`, the operation `op x y = x * (y * (y + 1))` is a diamond
product on `Set.univ × Set.univ` for which weak cancellation fails on
`primitiveElements F K 2 × primitiveElements F K 3`. -/
theorem example_cc_not_weak_setup :
    let op : AlgebraicClosure (ZMod 2) → AlgebraicClosure (ZMod 2) → AlgebraicClosure (ZMod 2) :=
      fun x y ↦ x * (y * (y + 1))
    IsDiamondProduct (ZMod 2) (AlgebraicClosure (ZMod 2)) Set.univ Set.univ op ∧
      ¬ SatisfiesWeakCancellation (ZMod 2) (AlgebraicClosure (ZMod 2)) Set.univ Set.univ op 2 3 ∧
      ∃ α ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 2,
        ∃ β ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 3,
          β + 1 ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 3 ∧
            β ≠ β + 1 ∧ op α β = op α (β + 1) :=
  example_cc_not_weak_aux (ZMod 2) (AlgebraicClosure (ZMod 2)) (Nat.card_zmod 2)

end ConjugateCancellation

end Papers.arxiv_2402_14613
