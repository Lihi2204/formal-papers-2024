module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.RadicalAffine
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.InformationTheory.Coding.CyclicEvaluation
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Defining Sets, Generator Polynomials, Duals, Multipliers, and BCH Bounds for Binary Cyclic Codes

This module formalizes Section 2.1 of *Quantum CSS Duadic and Triadic Codes: New Insights and
Properties* (`arXiv:2407.07753v1`), establishing the defining-set theory of binary cyclic codes of
odd length $n$:

1. **Unions of $2$-cyclotomic cosets (`IsTwoCosetUnion`)**: characterization via multiplication by
   $2$ modulo $n$, and closure under $\emptyset$, $\mathbb{Z}/n\mathbb{Z}$, union, intersection,
   set difference, complement, negation, and scalar multiplication.
2. **Defining-set cyclic codes (`cyclicCodeOfDefiningSet`)**: the binary linear code
   $\{c \in \mathbb{F}_2^n \mid \forall s \in A,\, c(\alpha^s) = 0\}$, existence of a primitive
   $n$-th root of unity over $\mathbb{F}_2$ for odd $n$, generator polynomial bridge
   $g(x) = \prod_{s \in A} (x - \alpha^s)$, dimension $n - |A|$, cyclicity, and lattice duality
   between defining sets and subcodes.
3. **Euclidean dual defining set**:
   $C^\perp$ has defining set $(\mathbb{Z}/n\mathbb{Z}) \setminus (-A)$.
4. **Coordinate multipliers (`multiplierPerm`, `multiplierLinearEquiv`)**: action of $\mu_b$ for
   $\gcd(n, b) = 1$ on codewords, Hamming weight/distance preservation, and transformation of the
   defining set to $b^{-1} A$.
5. **Dual-containment criterion (Theorem 2.1)**: $C^\perp \subseteq C \iff A \cap (-A) = \emptyset$.
6. **BCH minimum distance bound (Theorem 2.2)**: $[a, b] \subseteq A \implies d(C) \ge (b - a) + 2$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2407_07753

/-! ### 1. Unions of $2$-cyclotomic cosets modulo $n$ -/

/-- A subset `A : Finset (ZMod n)` is a **union of $2$-cyclotomic cosets** modulo `n` if it
contains the $2$-cyclotomic coset of every element `s ∈ A`. -/
def IsTwoCosetUnion (n : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ s ∈ A, ZMod.cyclotomicCoset n 2 s ⊆ A

/-- Definitional unfolding of `IsTwoCosetUnion`. -/
lemma isTwoCosetUnion_def (n : ℕ) (A : Finset (ZMod n)) :
    IsTwoCosetUnion n A ↔ ∀ s ∈ A, ZMod.cyclotomicCoset n 2 s ⊆ A := Iff.rfl

/-- For odd `n`, a subset `A ⊆ ZMod n` is a union of $2$-cyclotomic cosets if and only if it is
closed under multiplication by `2`. -/
theorem isTwoCosetUnion_iff_mul_two {n : ℕ} (hn : Odd n) (A : Finset (ZMod n)) :
    IsTwoCosetUnion n A ↔ ∀ s ∈ A, (2 : ZMod n) * s ∈ A := by
  cases n with
  | zero => simp at hn
  | succ m =>
    refine ⟨fun hA s hs ↦ hA s hs ?_, fun h2 s hs x hx ↦ ?_⟩
    · simpa using
        ZMod.natCast_mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset (m + 1) 2 s)
    · obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hx
      clear hx
      induction k with
      | zero => simpa using hs
      | succ k ih =>
        have hrew : s * ((2 : ℕ) : ZMod (m + 1)) ^ (k + 1) =
            (2 : ZMod (m + 1)) * (s * ((2 : ℕ) : ZMod (m + 1)) ^ k) := by
          rw [pow_succ, ← mul_assoc, mul_comm _ ((2 : ℕ) : ZMod (m + 1))]; simp
        rw [hrew]; exact h2 _ ih

/-- The empty set is a union of $2$-cyclotomic cosets. -/
theorem isTwoCosetUnion_empty (n : ℕ) : IsTwoCosetUnion n ∅ := fun _ hs ↦ by simp at hs

/-- When `ZMod n` is finite, `Finset.univ : Finset (ZMod n)` is a union of $2$-cyclotomic cosets.
-/
theorem isTwoCosetUnion_univ (n : ℕ) [Fintype (ZMod n)] : IsTwoCosetUnion n Finset.univ :=
  fun _ _ _ _ ↦ Finset.mem_univ _

/-- Every single $2$-cyclotomic coset modulo odd `n` is a union of $2$-cyclotomic cosets. -/
theorem isTwoCosetUnion_cyclotomicCoset {n : ℕ} (hn : Odd n) (s : ZMod n) :
    IsTwoCosetUnion n (ZMod.cyclotomicCoset n 2 s) := by
  cases n with
  | zero => simp at hn
  | succ m => exact fun _ hx ↦ ZMod.cyclotomicCoset_subset_of_mem hx

/-- Unions of $2$-cyclotomic cosets are closed under `∪`. -/
theorem IsTwoCosetUnion.union {n : ℕ} {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) : IsTwoCosetUnion n (A ∪ B) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hsA | hsB
  · exact (hA s hsA).trans Finset.subset_union_left
  · exact (hB s hsB).trans Finset.subset_union_right

/-- Unions of $2$-cyclotomic cosets are closed under `∩`. -/
theorem IsTwoCosetUnion.inter {n : ℕ} {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) : IsTwoCosetUnion n (A ∩ B) := by
  intro s hs
  rcases Finset.mem_inter.mp hs with ⟨hsA, hsB⟩
  exact Finset.subset_inter (hA s hsA) (hB s hsB)

/-- For odd `n`, unions of $2$-cyclotomic cosets are closed under set difference `\`. -/
theorem IsTwoCosetUnion.sdiff {n : ℕ} (hn : Odd n) {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) : IsTwoCosetUnion n (A \ B) := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hcop : Nat.Coprime 2 (m + 1) := Nat.coprime_two_left.mpr hn
    have hA2 := (isTwoCosetUnion_iff_mul_two hn A).mp hA
    rw [isTwoCosetUnion_iff_mul_two hn]
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsB⟩
    refine Finset.mem_sdiff.mpr ⟨hA2 s hsA, fun h2sB ↦ hsB ?_⟩
    have hinv := ZMod.inv_mul_mem_cyclotomicCoset hcop
      (ZMod.self_mem_cyclotomicCoset (m + 1) 2 ((2 : ZMod (m + 1)) * s))
    have hu : IsUnit (2 : ZMod (m + 1)) := (ZMod.isUnit_iff_coprime 2 (m + 1)).mpr hcop
    have h2eq : ((2 : ℕ) : ZMod (m + 1)) = (2 : ZMod (m + 1)) := by norm_num
    rw [h2eq, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
    exact hB _ h2sB hinv

/-- For odd `n`, the complement `Finset.univ \ A` of a union of $2$-cyclotomic cosets is again
a union of $2$-cyclotomic cosets. -/
theorem IsTwoCosetUnion.compl {n : ℕ} [Fintype (ZMod n)] (hn : Odd n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) : IsTwoCosetUnion n (Finset.univ \ A) :=
  (isTwoCosetUnion_univ n).sdiff hn hA

/-- For odd `n`, negating a union of $2$-cyclotomic cosets produces a union of $2$-cyclotomic
cosets. -/
theorem IsTwoCosetUnion.neg {n : ℕ} (hn : Odd n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) : IsTwoCosetUnion n (A.image (-·)) := by
  rw [isTwoCosetUnion_iff_mul_two hn] at hA ⊢
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hsA, rfl⟩
  exact Finset.mem_image.mpr ⟨(2 : ZMod n) * s, hA s hsA, by ring⟩

/-- For odd `n` and any `b : ZMod n`, scaling a union of $2$-cyclotomic cosets by `b` produces a
union of $2$-cyclotomic cosets. -/
theorem IsTwoCosetUnion.smul {n : ℕ} (hn : Odd n) (b : ZMod n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) : IsTwoCosetUnion n (A.image (b * ·)) := by
  rw [isTwoCosetUnion_iff_mul_two hn] at hA ⊢
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hsA, rfl⟩
  exact Finset.mem_image.mpr ⟨(2 : ZMod n) * s, hA s hsA, by ring⟩

/-! ### 2. Binary cyclic codes defined by a defining set -/

/-- The binary linear code of length `n` with **defining set** `A ⊆ ZMod n` relative to `α ∈ E`,
consisting of all words `c : Fin n → ZMod 2` whose associated polynomial vanishes at `α ^ s.val`
for every `s ∈ A`. -/
noncomputable def cyclicCodeOfDefiningSet {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (A : Finset (ZMod n)) : TauCeti.LinearCode (ZMod 2) (Fin n) where
  carrier := {c : Fin n → ZMod 2 |
    ∀ s ∈ A, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv s hs := by rw [map_add, map_add, hu s hs, hv s hs, add_zero]
  smul_mem' a {v} hv s hs := by rw [map_smul, map_smul, hv s hs, smul_zero]

/-- Membership characterization for `cyclicCodeOfDefiningSet`. -/
@[simp, grind =]
theorem mem_cyclicCodeOfDefiningSet {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} {A : Finset (ZMod n)} {c : Fin n → ZMod 2} :
    c ∈ cyclicCodeOfDefiningSet α A ↔
      ∀ s ∈ A, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0 := Iff.rfl

/-- For every odd positive integer `n`, there exists a finite field extension `E` of `ZMod 2`
containing a primitive `n`-th root of unity. -/
theorem exists_primitiveRoot_zmod_two {n : ℕ} (hn : Odd n) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : FiniteDimensional (ZMod 2) E)
      (α : E), IsPrimitiveRoot α n := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hn2 : ((m + 1 : ℕ) : ZMod 2) ≠ 0 := by
      rcases hn with ⟨k, hk⟩
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      have h1 : ((1 : ℕ) : ZMod 2) = 1 := rfl
      rw [hk, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, h1]
      exact (by decide : (1 : ZMod 2) ≠ 0)
    obtain ⟨α, hα⟩ := Polynomial.exists_isPrimitiveRoot_splittingField_X_pow_sub_C
      (n := m + 1) hn2 (by decide : (1 : ZMod 2) ≠ 0)
    exact ⟨_, inferInstance, inferInstance, inferInstance, α, hα⟩

/-! ### 3. Generator polynomial bridge, dimension, cyclicity, and lattice properties -/

private lemma aeval_pow_two_pow_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (p : (ZMod 2)[X]) (x : E) (hx : Polynomial.aeval x p = 0) (k : ℕ) :
    Polynomial.aeval (x ^ (2 ^ k)) p = 0 := by
  have htwo : (2 : E) = 0 := by
    have h : algebraMap (ZMod 2) E (2 : ZMod 2) = algebraMap (ZMod 2) E 0 :=
      congrArg (algebraMap (ZMod 2) E) (by decide)
    simpa only [map_ofNat, map_zero] using h
  have hsq : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by linear_combination htwo * a * b
  have hstep : ∀ y : E, Polynomial.aeval y p = 0 → Polynomial.aeval (y ^ 2) p = 0 := by
    intro y hy
    have hev : (Polynomial.aeval y p) ^ 2 = Polynomial.aeval (y ^ 2) p := by
      refine Polynomial.induction_on' p (fun q r ihq ihr ↦ ?_) (fun m c ↦ ?_)
      · rw [map_add, map_add, hsq, ihq, ihr]
      · simp only [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm m 2]
        have hc : c ^ 2 = c := by fin_cases c <;> rfl
        rw [← map_pow, hc]
    rw [← hev, hy, zero_pow two_ne_zero]
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, pow_mul]; exact hstep _ ih

private lemma isPrimitiveRoot_sub_of_mem {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) :
    IsPrimitiveRoot (⟨α, IntermediateField.subset_adjoin (ZMod 2) ({α} : Set E)
      (Set.mem_singleton α)⟩ : IntermediateField.adjoin (ZMod 2) ({α} : Set E)) n := by
  rw [IsPrimitiveRoot.iff_def] at hα ⊢
  exact ⟨Subtype.ext hα.1, fun l hl ↦ hα.2 l (congrArg Subtype.val hl)⟩

/-- **Generator polynomial of a defining-set binary cyclic code**: for odd `n`, a primitive `n`-th
root of unity `α ∈ E`, and a union `A` of $2$-cyclotomic cosets modulo `n`, there exists a monic
polynomial `g ∈ (ZMod 2)[X]` dividing `X ^ n - 1` of degree `#A` whose roots in `E` are precisely
`{α ^ s.val | s ∈ A}`, and `cyclicCodeOfDefiningSet α A = TauCeti.cyclicCodeOfGenPoly n g`. -/
theorem exists_genPoly_cyclicCodeOfDefiningSet {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) :
    ∃ g : (ZMod 2)[X],
      g.Monic ∧
      g ∣ Polynomial.X ^ n - 1 ∧
      g.natDegree = #A ∧
      g.map (algebraMap (ZMod 2) E) =
        ∏ s ∈ A, (Polynomial.X - Polynomial.C (α ^ s.val)) ∧
      cyclicCodeOfDefiningSet α A = TauCeti.cyclicCodeOfGenPoly n g := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hcop2 : Nat.Coprime 2 (m + 1) := Nat.coprime_two_left.mpr hn
    let K := IntermediateField.adjoin (ZMod 2) ({α} : Set E)
    let α₀ : K :=
      ⟨α, IntermediateField.subset_adjoin (ZMod 2) ({α} : Set E) (Set.mem_singleton α)⟩
    have hα₀ : IsPrimitiveRoot α₀ (m + 1) := isPrimitiveRoot_sub_of_mem hα
    have hint : IsIntegral (ZMod 2) α :=
      ⟨Polynomial.X ^ (m + 1) - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero m),
        by simp [hα.pow_eq_one]⟩
    have : FiniteDimensional (ZMod 2) K := IntermediateField.adjoin.finiteDimensional hint
    have : Algebra.IsAlgebraic (ZMod 2) K := Algebra.IsAlgebraic.of_finite (ZMod 2) K
    let Cosets : Finset (Finset (ZMod (m + 1))) := A.image (ZMod.cyclotomicCoset (m + 1) 2)
    have hCosets_spec : ∀ C : Cosets, ∃ s ∈ A, ZMod.cyclotomicCoset (m + 1) 2 s = C.1 :=
      fun C ↦ Finset.mem_image.mp C.2
    let rep : Cosets → ZMod (m + 1) := fun C ↦ (hCosets_spec C).choose
    have hrep_mem : ∀ C : Cosets, rep C ∈ A := fun C ↦ (hCosets_spec C).choose_spec.1
    have hrep_coset : ∀ C : Cosets, ZMod.cyclotomicCoset (m + 1) 2 (rep C) = C.1 :=
      fun C ↦ (hCosets_spec C).choose_spec.2
    have hCosets_disj : (Cosets.attach : Set Cosets).PairwiseDisjoint (fun C ↦ C.1) := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [← hrep_coset C₁, ← hrep_coset C₂]
      rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop2 (rep C₁) (rep C₂) with heq | hdisj
      · exact absurd (Subtype.ext ((hrep_coset C₁).symm.trans (heq.trans (hrep_coset C₂)))) hne
      · exact hdisj
    have hCosets_biUnion : Cosets.attach.biUnion (fun C ↦ C.1) = A := by
      ext x
      rw [Finset.mem_biUnion]
      refine ⟨?_, fun hxA ↦ ?_⟩
      · rintro ⟨C, _, hxC⟩
        rw [← hrep_coset C] at hxC
        exact hA (rep C) (hrep_mem C) hxC
      · exact ⟨⟨ZMod.cyclotomicCoset (m + 1) 2 x, Finset.mem_image_of_mem _ hxA⟩,
          Finset.mem_attach _ _, ZMod.self_mem_cyclotomicCoset (m + 1) 2 x⟩
    let polyC : Cosets → (ZMod 2)[X] := fun C ↦ minpoly (ZMod 2) (α₀ ^ (rep C).val)
    have hm_int : ∀ s : ZMod (m + 1), IsIntegral (ZMod 2) (α₀ ^ s.val) := fun s ↦
      ⟨Polynomial.X ^ (m + 1) - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero m), by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
        rw [← pow_mul, mul_comm s.val (m + 1), pow_mul, hα₀.pow_eq_one, one_pow, sub_self]⟩
    have hm_monic : ∀ C ∈ Cosets.attach, (polyC C).Monic :=
      fun C _ ↦ minpoly.monic (hm_int (rep C))
    have hm_irred : ∀ C ∈ Cosets.attach, Irreducible (polyC C) :=
      fun C _ ↦ minpoly.irreducible (hm_int (rep C))
    have hm_dvd_Xn : ∀ C ∈ Cosets.attach, polyC C ∣ Polynomial.X ^ (m + 1) - 1 := fun C _ ↦ by
      apply minpoly.dvd (ZMod 2) (α₀ ^ (rep C).val)
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_one]
      rw [← pow_mul, mul_comm (rep C).val (m + 1), pow_mul, hα₀.pow_eq_one, one_pow, sub_self]
    have hm_map : ∀ C : Cosets,
        (polyC C).map (algebraMap (ZMod 2) E) =
          ∏ i ∈ C.1, (Polynomial.X - Polynomial.C (α ^ i.val)) := by
      intro C
      have hK : (polyC C).map (algebraMap (ZMod 2) K) =
          ∏ i ∈ ZMod.cyclotomicCoset (m + 1) 2 (rep C),
            (Polynomial.X - Polynomial.C (α₀ ^ i.val)) := by
        simpa [polyC, ZMod.card] using
          ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset (ZMod 2) hα₀ (rep C)
      have hcomp : K.val.toRingHom.comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) E := rfl
      rw [← hcomp, ← Polynomial.map_map, hK, Polynomial.map_prod, hrep_coset C]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [α₀]
    have hm_deg : ∀ C : Cosets, (polyC C).natDegree = #C.1 := by
      intro C
      simpa [polyC, ZMod.card, hrep_coset C] using
        ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (ZMod 2) hα₀ (rep C)
    let g : (ZMod 2)[X] := ∏ C ∈ Cosets.attach, polyC C
    have hg_monic : g.Monic := Polynomial.monic_prod_of_monic Cosets.attach polyC hm_monic
    have hm_coprime : (Cosets.attach : Set Cosets).Pairwise
        (fun C₁ C₂ ↦ IsCoprime (polyC C₁) (polyC C₂)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [(hm_irred C₁ hC₁).coprime_iff_not_dvd]
      intro hdvd
      have heq : polyC C₁ = polyC C₂ :=
        Polynomial.eq_of_monic_of_associated (hm_monic C₁ hC₁) (hm_monic C₂ hC₂)
          ((hm_irred C₁ hC₁).associated_of_dvd (hm_irred C₂ hC₂) hdvd)
      have hmem : rep C₁ ∈ ZMod.cyclotomicCoset (m + 1) 2 (rep C₂) := by
        rw [← ZMod.card 2]
        exact (ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod 2) hα₀).mp heq
      have hcos_eq := ZMod.cyclotomicCoset_eq_of_mem hcop2 hmem
      rw [hrep_coset C₁, hrep_coset C₂] at hcos_eq
      exact hne (Subtype.ext hcos_eq)
    have hg_dvd : g ∣ Polynomial.X ^ (m + 1) - 1 :=
      Finset.prod_dvd_of_coprime hm_coprime hm_dvd_Xn
    have hg_deg : g.natDegree = #A := by
      rw [Polynomial.natDegree_prod_of_monic Cosets.attach polyC hm_monic, ← hCosets_biUnion,
        Finset.card_biUnion hCosets_disj]
      exact Finset.sum_congr rfl fun C _ ↦ hm_deg C
    have hg_map : g.map (algebraMap (ZMod 2) E) =
        ∏ s ∈ A, (Polynomial.X - Polynomial.C (α ^ s.val)) := by
      rw [Polynomial.map_prod, ← hCosets_biUnion, Finset.prod_biUnion hCosets_disj]
      exact Finset.prod_congr rfl fun C _ ↦ hm_map C
    have haev_coe : ∀ (C : Cosets) (c : Fin (m + 1) → ZMod 2),
        (Polynomial.aeval (α₀ ^ (rep C).val) (TauCeti.codewordToPoly c) : E) =
          Polynomial.aeval (α ^ (rep C).val) (TauCeti.codewordToPoly c) := fun C c ↦ by
      simpa [α₀] using
        (Polynomial.aeval_algHom_apply K.val (α₀ ^ (rep C).val)
          (TauCeti.codewordToPoly c)).symm
    have hcode : cyclicCodeOfDefiningSet α A = TauCeti.cyclicCodeOfGenPoly (m + 1) g := by
      ext c
      rw [mem_cyclicCodeOfDefiningSet, TauCeti.mem_cyclicCodeOfGenPoly]
      have hdvd_iff : g ∣ TauCeti.codewordToPoly c ↔
          ∀ C ∈ Cosets.attach, polyC C ∣ TauCeti.codewordToPoly c :=
        ⟨fun hdvd C hC ↦ dvd_trans (Finset.dvd_prod_of_mem polyC hC) hdvd,
          Finset.prod_dvd_of_coprime hm_coprime⟩
      rw [hdvd_iff]
      refine ⟨fun hA_root C _ ↦ ?_, fun hC_dvd s hsA ↦ ?_⟩
      · rw [minpoly.dvd_iff]
        apply Subtype.val_injective
        rw [haev_coe, ZeroMemClass.coe_zero]
        exact hA_root (rep C) (hrep_mem C)
      · let C : Cosets := ⟨ZMod.cyclotomicCoset (m + 1) 2 s, Finset.mem_image_of_mem _ hsA⟩
        have hsC : s ∈ ZMod.cyclotomicCoset (m + 1) 2 (rep C) := by
          rw [hrep_coset C]; exact ZMod.self_mem_cyclotomicCoset (m + 1) 2 s
        obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hsC
        have hroot_rep :
            Polynomial.aeval (α ^ (rep C).val) (TauCeti.codewordToPoly c) = 0 := by
          have h0 := (minpoly.dvd_iff).mp (hC_dvd C (Finset.mem_attach _ _))
          rw [← haev_coe, h0, ZeroMemClass.coe_zero]
        have hpow_eq : α ^ s.val = (α ^ (rep C).val) ^ (2 ^ k) := by
          have h2k : (((2 : ℕ) : ZMod (m + 1)) ^ k).val = (2 ^ k) % (m + 1) := by
            rw [← Nat.cast_pow, ZMod.val_natCast]
          have hdiv := Nat.mod_add_div ((rep C).val * 2 ^ k) (m + 1)
          rw [hk, ZMod.val_mul, h2k, Nat.mul_mod_mod, ← pow_mul]
          conv_rhs => rw [← hdiv]
          rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
        rw [hpow_eq]
        exact aeval_pow_two_pow_eq_zero (TauCeti.codewordToPoly c)
          (α ^ (rep C).val) hroot_rep k
    exact ⟨g, hg_monic, hg_dvd, hg_deg, hg_map, hcode⟩

/-- **Dimension formula**: for odd `n`, a primitive `n`-th root of unity `α ∈ E`, and a union `A`
of $2$-cyclotomic cosets modulo `n`, `Module.finrank (ZMod 2) (cyclicCodeOfDefiningSet α A) =
n - #A`. -/
theorem finrank_cyclicCodeOfDefiningSet {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) :
    Module.finrank (ZMod 2) (cyclicCodeOfDefiningSet α A) = n - #A := by
  cases n with
  | zero => simp at hn
  | succ m =>
    obtain ⟨g, _, hg_dvd, hg_deg, _, hcode⟩ := exists_genPoly_cyclicCodeOfDefiningSet hn hα hA
    rw [hcode, TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd, hg_deg]

/-- Every defining-set code `cyclicCodeOfDefiningSet α A` (for odd `n` and a union `A` of
$2$-cyclotomic cosets) is a cyclic linear code. -/
theorem isCyclicCode_cyclicCodeOfDefiningSet {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) :
    TauCeti.IsCyclicCode (cyclicCodeOfDefiningSet α A) := by
  cases n with
  | zero => simp at hn
  | succ m =>
    obtain ⟨g, _, hg_dvd, _, _, hcode⟩ := exists_genPoly_cyclicCodeOfDefiningSet hn hα hA
    rw [hcode]
    exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg_dvd

/-- The empty defining set produces the full word space `⊤`. -/
@[simp]
theorem cyclicCodeOfDefiningSet_empty {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) :
    cyclicCodeOfDefiningSet α (∅ : Finset (ZMod n)) = ⊤ := by
  ext c; simp

/-- For odd `n`, the full defining set `Finset.univ : Finset (ZMod n)` produces the zero code `⊥`.
-/
@[simp]
theorem cyclicCodeOfDefiningSet_univ {n : ℕ} [Fintype (ZMod n)] (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    cyclicCodeOfDefiningSet α (Finset.univ : Finset (ZMod n)) = ⊥ := by
  cases n with
  | zero => simp at hn
  | succ m =>
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_cyclicCodeOfDefiningSet hn hα (isTwoCosetUnion_univ (m + 1)), Finset.card_univ,
      ZMod.card, Nat.sub_self]

/-- `cyclicCodeOfDefiningSet α` reverses inclusion: `A ⊆ B` implies `C_B ≤ C_A`. -/
theorem cyclicCodeOfDefiningSet_anti {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) {A B : Finset (ZMod n)} (hAB : A ⊆ B) :
    cyclicCodeOfDefiningSet α B ≤ cyclicCodeOfDefiningSet α A :=
  fun _ hc s hs ↦ hc s (hAB hs)

/-- The code defined by `A ∪ B` is the intersection `C_A ⊓ C_B`. -/
theorem cyclicCodeOfDefiningSet_union {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (A B : Finset (ZMod n)) :
    cyclicCodeOfDefiningSet α (A ∪ B) =
      cyclicCodeOfDefiningSet α A ⊓ cyclicCodeOfDefiningSet α B := by
  ext c
  simp only [mem_cyclicCodeOfDefiningSet, Finset.mem_union, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun ⟨hA, hB⟩ s hs ↦ hs.elim (hA s) (hB s)⟩

/-- For unions `A, B` of $2$-cyclotomic cosets modulo odd `n`, `A ⊆ B` if and only if
`cyclicCodeOfDefiningSet α B ≤ cyclicCodeOfDefiningSet α A`. -/
theorem cyclicCodeOfDefiningSet_subset_iff {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) :
    A ⊆ B ↔ cyclicCodeOfDefiningSet α B ≤ cyclicCodeOfDefiningSet α A := by
  cases n with
  | zero => simp at hn
  | succ m =>
    refine ⟨cyclicCodeOfDefiningSet_anti α, fun hle ↦ ?_⟩
    have hunion_eq : cyclicCodeOfDefiningSet α (A ∪ B) = cyclicCodeOfDefiningSet α B := by
      rw [cyclicCodeOfDefiningSet_union]; exact inf_eq_right.mpr hle
    have hdim := congrArg (fun C : TauCeti.LinearCode (ZMod 2) (Fin (m + 1)) ↦
      Module.finrank (ZMod 2) C) hunion_eq
    rw [finrank_cyclicCodeOfDefiningSet hn hα (hA.union hB),
      finrank_cyclicCodeOfDefiningSet hn hα hB] at hdim
    have hcard_le : #(A ∪ B) ≤ m + 1 :=
      (Finset.card_le_univ (A ∪ B)).trans (by simp [ZMod.card])
    have hsub : B = A ∪ B :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hsub.symm ▸ Finset.subset_union_left

/-- For unions `A, B` of $2$-cyclotomic cosets modulo odd `n`, the code defined by `A ∩ B` is the
sum `C_A ⊔ C_B`. -/
theorem cyclicCodeOfDefiningSet_inter {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) :
    cyclicCodeOfDefiningSet α (A ∩ B) =
      cyclicCodeOfDefiningSet α A ⊔ cyclicCodeOfDefiningSet α B := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hle : cyclicCodeOfDefiningSet α A ⊔ cyclicCodeOfDefiningSet α B ≤
        cyclicCodeOfDefiningSet α (A ∩ B) :=
      sup_le (cyclicCodeOfDefiningSet_anti α Finset.inter_subset_left)
        (cyclicCodeOfDefiningSet_anti α Finset.inter_subset_right)
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (cyclicCodeOfDefiningSet α A) (cyclicCodeOfDefiningSet α B)
    rw [← cyclicCodeOfDefiningSet_union, finrank_cyclicCodeOfDefiningSet hn hα (hA.union hB),
      finrank_cyclicCodeOfDefiningSet hn hα hA, finrank_cyclicCodeOfDefiningSet hn hα hB] at hmod
    rw [finrank_cyclicCodeOfDefiningSet hn hα (hA.inter hB)]
    have hcard := Finset.card_union_add_card_inter A B
    have hunion_le : #(A ∪ B) ≤ m + 1 :=
      (Finset.card_le_univ (A ∪ B)).trans (by simp [ZMod.card])
    have hAle : #A ≤ #(A ∪ B) := Finset.card_le_card Finset.subset_union_left
    have hBle : #B ≤ #(A ∪ B) := Finset.card_le_card Finset.subset_union_right
    have hinter_le : #(A ∩ B) ≤ #(A ∪ B) := Finset.card_le_card Finset.inter_subset_union
    omega

/-! ### 4. Euclidean dual defining set -/

private lemma X_pow_sub_one_eq_prod_primitiveRoot {m : ℕ} {E : Type*} [Field E]
    {α : E} (hα : IsPrimitiveRoot α (m + 1)) :
    (Polynomial.X ^ (m + 1) - 1 : E[X]) =
      ∏ s : ZMod (m + 1), (Polynomial.X - Polynomial.C (α ^ s.val)) := by
  have hlin : ∀ s : ZMod (m + 1),
      (Polynomial.X - Polynomial.C (α ^ s.val)) ∣ (Polynomial.X ^ (m + 1) - 1 : E[X]) := by
    intro s
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_X_pow, Polynomial.eval_one, ← pow_mul, mul_comm s.val (m + 1), pow_mul,
      hα.pow_eq_one, one_pow, sub_self]
  have hcop : ((Finset.univ : Finset (ZMod (m + 1))) : Set (ZMod (m + 1))).Pairwise
      (fun s t ↦ IsCoprime (Polynomial.X - Polynomial.C (α ^ s.val))
        (Polynomial.X - Polynomial.C (α ^ t.val))) := fun s _ t _ hst ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hst)))
  have hdvd : (∏ s : ZMod (m + 1), (Polynomial.X - Polynomial.C (α ^ s.val))) ∣
      (Polynomial.X ^ (m + 1) - 1 : E[X]) :=
    Finset.prod_dvd_of_coprime hcop (fun s _ ↦ hlin s)
  have hmon_prod : (∏ s : ZMod (m + 1), (Polynomial.X - Polynomial.C (α ^ s.val))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ (fun s _ ↦ Polynomial.monic_X_sub_C _)
  have hmon_Xn : (Polynomial.X ^ (m + 1) - 1 : E[X]).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : E) (Nat.succ_ne_zero m)
  have hdeg_prod : (∏ s : ZMod (m + 1), (Polynomial.X - Polynomial.C (α ^ s.val))).natDegree =
      m + 1 := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun s _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one]
  have hdeg_Xn : (Polynomial.X ^ (m + 1) - 1 : E[X]).natDegree = m + 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  rw [← Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_Xn hdvd
    (by rw [hdeg_Xn, hdeg_prod])]

private lemma reverse_prod_X_sub_C_pow_val {m : ℕ} {E : Type*} [Field E]
    {α : E} (hα : IsPrimitiveRoot α (m + 1)) (S : Finset (ZMod (m + 1))) :
    (∏ s ∈ S, (Polynomial.X - Polynomial.C (α ^ s.val))).reverse =
      Polynomial.C (∏ s ∈ S, -(α ^ s.val)) *
        ∏ s ∈ S.image (-·), (Polynomial.X - Polynomial.C (α ^ s.val)) := by
  have hα0 : α ≠ 0 := hα.ne_zero (Nat.succ_ne_zero m)
  have hterm : ∀ s : ZMod (m + 1),
      (Polynomial.X - Polynomial.C (α ^ s.val)).reverse =
        Polynomial.C (-(α ^ s.val)) * (Polynomial.X - Polynomial.C (α ^ (-s).val)) := by
    intro s
    have hpow_neg : α ^ (-s).val = (α ^ s.val)⁻¹ := by
      apply mul_left_cancel₀ (pow_ne_zero s.val hα0)
      rw [mul_inv_cancel₀ (pow_ne_zero s.val hα0), ← pow_add]
      have ha : s.val < m + 1 := s.val_lt
      have hb : (-s).val < m + 1 := (-s).val_lt
      have hmod : (s.val + (-s).val) % (m + 1) = 0 := by
        rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      rcases k with _ | _ | k
      · rw [hk, mul_zero, pow_zero]
      · rw [hk, zero_add, mul_one, hα.pow_eq_one]
      · have hge : (m + 1) * 2 ≤ (m + 1) * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    have hrevX : (Polynomial.X : E[X]).reverse = 1 := by
      rw [← pow_one (Polynomial.X : E[X]), ← one_mul (Polynomial.X ^ 1 : E[X]),
        Polynomial.reverse_mul_X_pow, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    have hlin : (Polynomial.X - Polynomial.C (α ^ s.val)).reverse =
        1 + Polynomial.C (-(α ^ s.val)) * Polynomial.X := by
      rw [sub_eq_add_neg, ← map_neg, Polynomial.reverse_add_C, hrevX, Polynomial.natDegree_X,
        pow_one]
    rw [hlin, hpow_neg, mul_sub, ← map_mul, neg_mul,
      mul_inv_cancel₀ (pow_ne_zero s.val hα0), map_neg, map_neg, map_one, sub_neg_eq_add,
      add_comm]
  have hrev_prod : (∏ s ∈ S, (Polynomial.X - Polynomial.C (α ^ s.val))).reverse =
      ∏ s ∈ S, (Polynomial.X - Polynomial.C (α ^ s.val)).reverse := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih, Finset.prod_insert ha]
  rw [hrev_prod]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_image (fun _ _ _ _ h ↦ neg_injective h)]

/-- **Euclidean dual defining set**: for odd `n`, a primitive `n`-th root of unity `α ∈ E`, and a
union `A` of $2$-cyclotomic cosets modulo `n`, the Euclidean dual of `cyclicCodeOfDefiningSet α A`
has defining set `Finset.univ \ A.image (-·)`. -/
theorem euclideanDual_cyclicCodeOfDefiningSet {n : ℕ} [NeZero n] (hn : Odd n) {E : Type*}
    [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) :
    Submodule.euclideanDual (cyclicCodeOfDefiningSet α A) =
      cyclicCodeOfDefiningSet α (Finset.univ \ A.image (-·)) := by
  cases n with
  | zero => simp at hn
  | succ m =>
    let A' : Finset (ZMod (m + 1)) := Finset.univ \ A.image (-·)
    have hA' : IsTwoCosetUnion (m + 1) A' := (hA.neg hn).compl hn
    obtain ⟨g, hg_monic, hg_dvd, _, hg_map, hcode⟩ :=
      exists_genPoly_cyclicCodeOfDefiningSet hn hα hA
    obtain ⟨g', hg'_monic, _, _, hg'_map, hcode'⟩ :=
      exists_genPoly_cyclicCodeOfDefiningSet hn hα hA'
    let f : (ZMod 2)[X] := (Polynomial.X ^ (m + 1) - 1) / g
    have hfg : f * g = Polynomial.X ^ (m + 1) - 1 := by
      rw [mul_comm]
      exact EuclideanDomain.mul_div_cancel' (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd) hg_dvd
    have hf_dvd : f ∣ Polynomial.X ^ (m + 1) - 1 := ⟨g, hfg.symm⟩
    have hf_monic : f.Monic := by
      have hXn_monic : (f * g).Monic := by
        rw [hfg]; simpa only [Polynomial.C_1] using
          Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (Nat.succ_ne_zero m)
      exact hg_monic.of_mul_monic_right hXn_monic
    have hf_map : f.map (algebraMap (ZMod 2) E) =
        ∏ s ∈ Finset.univ \ A, (Polynomial.X - Polynomial.C (α ^ s.val)) := by
      have hsplit : (∏ s : ZMod (m + 1), (Polynomial.X - Polynomial.C (α ^ s.val))) =
          (∏ s ∈ A, (Polynomial.X - Polynomial.C (α ^ s.val))) *
            (∏ s ∈ Finset.univ \ A, (Polynomial.X - Polynomial.C (α ^ s.val))) := by
        rw [mul_comm]; exact (Finset.prod_sdiff (Finset.subset_univ A)).symm
      have hfg_map : (f.map (algebraMap (ZMod 2) E)) * (g.map (algebraMap (ZMod 2) E)) =
          (Polynomial.X ^ (m + 1) - 1 : E[X]) := by
        simpa using congrArg (Polynomial.map (algebraMap (ZMod 2) E)) hfg
      rw [hg_map, X_pow_sub_one_eq_prod_primitiveRoot hα] at hfg_map
      rw [hsplit, mul_comm (∏ s ∈ A, _)] at hfg_map
      exact mul_right_cancel₀
        (Finset.prod_ne_zero_iff.mpr fun s _ ↦ Polynomial.X_sub_C_ne_zero _) hfg_map
    have hsdiff_eq : (Finset.univ \ A).image (-·) = A' := by
      ext x
      simp only [A', Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨?_, fun hx ↦ ⟨-x, fun hnegA ↦ hx ⟨-x, hnegA, neg_neg x⟩, neg_neg x⟩⟩
      rintro ⟨s, hsA, rfl⟩ ⟨t, htA, hts⟩
      exact hsA (neg_injective hts ▸ htA)
    have hfrev_monic : f.reverse.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hf_dvd,
        Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero]
      have hc0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf_dvd
      generalize f.eval 0 = v at hc0 ⊢
      fin_cases v
      · exact absurd rfl hc0
      · rfl
    have hrev_map : f.reverse.map (algebraMap (ZMod 2) E) =
        (f.map (algebraMap (ZMod 2) E)).reverse := by
      ext k; simp [Polynomial.coeff_map, Polynomial.coeff_reverse,
        hf_monic.natDegree_map (algebraMap (ZMod 2) E)]
    have hfrev_map : f.reverse.map (algebraMap (ZMod 2) E) =
        g'.map (algebraMap (ZMod 2) E) := by
      have hprod_id : f.reverse.map (algebraMap (ZMod 2) E) =
          Polynomial.C (∏ s ∈ Finset.univ \ A, -(α ^ s.val)) *
            (g'.map (algebraMap (ZMod 2) E)) := by
        rw [hrev_map, hf_map, reverse_prod_X_sub_C_pow_val hα, hsdiff_eq, ← hg'_map]
      have hlc := congrArg Polynomial.leadingCoeff hprod_id
      rw [(hfrev_monic.map (algebraMap (ZMod 2) E)).leadingCoeff, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (hg'_monic.map (algebraMap (ZMod 2) E)).leadingCoeff,
        mul_one] at hlc
      rw [hprod_id, ← hlc, map_one, one_mul]
    have hfrev_eq : f.reverse = g' :=
      Polynomial.map_injective (algebraMap (ZMod 2) E) (algebraMap (ZMod 2) E).injective hfrev_map
    have hA'_eq : A' = Finset.univ \ A.image (-·) := rfl
    rw [hcode, TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hfg, hfrev_eq, ← hcode', hA'_eq]

/-! ### 5. Coordinate multipliers $\mu_b$ and their action on defining sets -/

/-- The coordinate permutation `multiplierPerm n hnb : Equiv.Perm (Fin n)` induced by multiplication
by `b` modulo `n` (`i ↦ (b * i) mod n`) when `Nat.Coprime n b`. -/
@[expose] def multiplierPerm (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨((b : ZMod n) * (i : ZMod n)).val, ZMod.val_lt _⟩
  invFun i :=
    ⟨((((ZMod.unitOfCoprime b hnb.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * (i : ZMod n)).val,
      ZMod.val_lt _⟩
  left_inv i := by
    ext; dsimp only
    have hb : (b : ZMod n) = (ZMod.unitOfCoprime b hnb.symm : ZMod n) :=
      (ZMod.coe_unitOfCoprime b hnb.symm).symm
    rw [ZMod.natCast_zmod_val, ← mul_assoc, hb, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext; dsimp only
    have hb : (b : ZMod n) = (ZMod.unitOfCoprime b hnb.symm : ZMod n) :=
      (ZMod.coe_unitOfCoprime b hnb.symm).symm
    rw [ZMod.natCast_zmod_val, ← mul_assoc, hb, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

/-- Evaluation of `multiplierPerm n hnb` as residue multiplication in `ZMod n`. -/
@[simp, grind =]
theorem multiplierPerm_apply_coe (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b) (i : Fin n) :
    ((multiplierPerm n hnb i : ℕ) : ZMod n) = (b : ZMod n) * (i : ZMod n) :=
  ZMod.natCast_zmod_val _

/-- Evaluation of `(multiplierPerm n hnb).symm` as inverse residue multiplication in `ZMod n`. -/
@[simp, grind =]
theorem multiplierPerm_symm_apply_coe (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b)
    (i : Fin n) :
    (((multiplierPerm n hnb).symm i : ℕ) : ZMod n) =
      (((ZMod.unitOfCoprime b hnb.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * (i : ZMod n) :=
  ZMod.natCast_zmod_val _

/-- The `ZMod 2`-linear coordinate permutation `(Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)`
induced by the multiplier $\mu_b$ (`v ↦ v ∘ (multiplierPerm n hnb).symm`). -/
@[expose] def multiplierLinearEquiv (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (multiplierPerm n hnb).symm

/-- Definitional unfolding of `multiplierLinearEquiv`. -/
lemma multiplierLinearEquiv_def (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b) :
    multiplierLinearEquiv n hnb =
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (multiplierPerm n hnb).symm := rfl

/-- Coordinate evaluation of `multiplierLinearEquiv n hnb`. -/
@[simp, grind =]
theorem multiplierLinearEquiv_apply (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b)
    (v : Fin n → ZMod 2) (i : Fin n) :
    multiplierLinearEquiv n hnb v i = v ((multiplierPerm n hnb).symm i) := rfl

/-- Coordinate evaluation of `(multiplierLinearEquiv n hnb).symm`. -/
@[simp, grind =]
theorem multiplierLinearEquiv_symm_apply (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b)
    (v : Fin n → ZMod 2) (i : Fin n) :
    (multiplierLinearEquiv n hnb).symm v i = v (multiplierPerm n hnb i) := rfl

/-- `multiplierLinearEquiv n hnb` belongs to `TauCeti.permutationGroup (ZMod 2) (Fin n)`. -/
theorem multiplierLinearEquiv_mem_permutationGroup (n : ℕ) [NeZero n] {b : ℕ}
    (hnb : Nat.Coprime n b) :
    multiplierLinearEquiv n hnb ∈ TauCeti.permutationGroup (ZMod 2) (Fin n) :=
  TauCeti.funCongrLeft_mem_permutationGroup (multiplierPerm n hnb)

/-- `multiplierLinearEquiv n hnb` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_multiplierLinearEquiv (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b)
    (v : Fin n → ZMod 2) :
    hammingNorm (multiplierLinearEquiv n hnb v) = hammingNorm v :=
  TauCeti.hammingNorm_apply_of_mem_permutationGroup
    (multiplierLinearEquiv_mem_permutationGroup n hnb) v

/-- `multiplierLinearEquiv n hnb` preserves Hamming distance. -/
@[simp]
theorem hammingDist_multiplierLinearEquiv (n : ℕ) [NeZero n] {b : ℕ} (hnb : Nat.Coprime n b)
    (u v : Fin n → ZMod 2) :
    hammingDist (multiplierLinearEquiv n hnb u) (multiplierLinearEquiv n hnb v) =
      hammingDist u v :=
  TauCeti.hammingDist_apply_of_mem_permutationGroup
    (multiplierLinearEquiv_mem_permutationGroup n hnb) u v

private lemma aeval_codewordToPoly_multiplierLinearEquiv {n : ℕ} [NeZero n] {b : ℕ}
    (hnb : Nat.Coprime n b) {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : IsPrimitiveRoot α n) (v : Fin n → ZMod 2) (t : ZMod n) :
    Polynomial.aeval (α ^ t.val) (TauCeti.codewordToPoly (multiplierLinearEquiv n hnb v)) =
      Polynomial.aeval (α ^ ((b : ZMod n) * t).val) (TauCeti.codewordToPoly v) := by
  rw [TauCeti.aeval_codewordToPoly, TauCeti.aeval_codewordToPoly]
  have hterm : ∀ i : Fin n,
      algebraMap (ZMod 2) E (multiplierLinearEquiv n hnb v i) * (α ^ t.val) ^ (i : ℕ) =
        algebraMap (ZMod 2) E (v ((multiplierPerm n hnb).symm i)) *
          (α ^ ((b : ZMod n) * t).val) ^ (((multiplierPerm n hnb).symm i : Fin n) : ℕ) := by
    intro i
    rw [multiplierLinearEquiv_apply]
    congr 1
    set j := (multiplierPerm n hnb).symm i
    have hval_i : ((i : ℕ) : ZMod n) = (b : ZMod n) * (j : ZMod n) := by
      rw [← Equiv.apply_symm_apply (multiplierPerm n hnb) i, multiplierPerm_apply_coe]
    have hmod : (t.val * (i : ℕ)) % n = (((b : ZMod n) * t).val * (j : ℕ)) % n := by
      rw [← ZMod.val_natCast, ← ZMod.val_natCast]
      congr 1; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hval_i]; ring
    rw [← pow_mul, ← pow_mul, ← Nat.mod_add_div (t.val * (i : ℕ)) n,
      ← Nat.mod_add_div (((b : ZMod n) * t).val * (j : ℕ)) n,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one, hmod]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact Equiv.sum_comp (multiplierPerm n hnb).symm
    (fun j : Fin n ↦ algebraMap (ZMod 2) E (v j) * (α ^ ((b : ZMod n) * t).val) ^ (j : ℕ))

/-- **Action of a multiplier $\mu_b$ on the defining set**: if `C` is the binary cyclic code with
defining set `A`, then `μ_b(C)` has defining set `b⁻¹ • A`. -/
theorem map_multiplierLinearEquiv_cyclicCodeOfDefiningSet {n : ℕ} [NeZero n] {b : ℕ}
    (hnb : Nat.Coprime n b) {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : IsPrimitiveRoot α n) (A : Finset (ZMod n)) :
    (cyclicCodeOfDefiningSet α A).map (multiplierLinearEquiv n hnb).toLinearMap =
      cyclicCodeOfDefiningSet α
        (A.image ((((ZMod.unitOfCoprime b hnb.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·)) := by
  let u := ZMod.unitOfCoprime b hnb.symm
  have hmul_inv : ∀ s : ZMod n, (b : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * s) = s := by
    intro s
    have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b hnb.symm).symm
    rw [hb, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  ext w
  rw [Submodule.mem_map]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩ t ht
    rcases Finset.mem_image.mp ht with ⟨s, hsA, rfl⟩
    change Polynomial.aeval (α ^ (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * s).val)
      (TauCeti.codewordToPoly (multiplierLinearEquiv n hnb v)) = 0
    rw [aeval_codewordToPoly_multiplierLinearEquiv hnb hα, hmul_inv]
    exact hv s hsA
  · refine ⟨(multiplierLinearEquiv n hnb).symm w, fun s hsA ↦ ?_,
      (multiplierLinearEquiv n hnb).apply_symm_apply w⟩
    have hw_root := hw _ (Finset.mem_image_of_mem _ hsA)
    have hstep := aeval_codewordToPoly_multiplierLinearEquiv hnb hα
      ((multiplierLinearEquiv n hnb).symm w) (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * s)
    rw [(multiplierLinearEquiv n hnb).apply_symm_apply w, hw_root, hmul_inv] at hstep
    exact hstep.symm

/-- Binary cyclic codes whose defining sets differ by a coprime multiplier `b` are permutation
equivalent. -/
theorem isPermutationEquivalent_cyclicCodeOfDefiningSet_smul {n : ℕ} [NeZero n] {b : ℕ}
    (hnb : Nat.Coprime n b) {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : IsPrimitiveRoot α n) (A : Finset (ZMod n)) :
    TauCeti.IsPermutationEquivalent (cyclicCodeOfDefiningSet α A)
      (cyclicCodeOfDefiningSet α (A.image ((b : ZMod n) * ·))) := by
  let u := ZMod.unitOfCoprime b hnb.symm
  have hmap := map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hnb hα (A.image ((b : ZMod n) * ·))
  have himg : (A.image ((b : ZMod n) * ·)).image (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) = A := by
    have hinv_mul : ∀ s : ZMod n, (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((b : ZMod n) * s)) = s := by
      intro s
      have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b hnb.symm).symm
      rw [hb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    ext s; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, haA, rfl⟩, rfl⟩; rw [hinv_mul]; exact haA,
      fun hs ↦ ⟨(b : ZMod n) * s, ⟨s, hs, rfl⟩, hinv_mul s⟩⟩
  rw [himg] at hmap
  exact (TauCeti.isPermutationEquivalent_iff.mpr ⟨multiplierPerm n hnb, hmap⟩).symm

/-- Binary cyclic codes with defining sets `A` and `-A` are permutation equivalent. -/
theorem isPermutationEquivalent_cyclicCodeOfDefiningSet_neg {n : ℕ} (hn : Odd n) {E : Type*}
    [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) (A : Finset (ZMod n)) :
    TauCeti.IsPermutationEquivalent (cyclicCodeOfDefiningSet α A)
      (cyclicCodeOfDefiningSet α (A.image (-·))) := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hnb : Nat.Coprime (m + 1) m := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)
    have hcast : ((m : ℕ) : ZMod (m + 1)) = (-1 : ZMod (m + 1)) := by
      have h0 : ((m : ℕ) : ZMod (m + 1)) + 1 = 0 := by norm_cast; exact ZMod.natCast_self (m + 1)
      exact eq_neg_of_add_eq_zero_left h0
    have himg : A.image (((m : ℕ) : ZMod (m + 1)) * ·) = A.image (-·) := by ext x; simp [hcast]
    rw [← himg]
    exact isPermutationEquivalent_cyclicCodeOfDefiningSet_smul hnb hα A

/-! ### 6. Theorem 2.1: Dual-containment criterion -/

/-- **Theorem 2.1**: Let $C \subseteq \mathbb{F}_2^n$ be a binary cyclic code
of odd length $n$ with defining set $A$. Then $C^\perp \subseteq C$ if and only if
$A \cap (-A) = \emptyset$. -/
theorem dual_le_cyclicCodeOfDefiningSet_iff {n : ℕ} (hn : Odd n) {E : Type*}
    [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) :
    Submodule.euclideanDual (cyclicCodeOfDefiningSet α A) ≤ cyclicCodeOfDefiningSet α A ↔
      Disjoint A (A.image (-·)) := by
  cases n with
  | zero => simp at hn
  | succ m =>
    rw [euclideanDual_cyclicCodeOfDefiningSet hn hα hA,
      ← cyclicCodeOfDefiningSet_subset_iff hn hα hA ((hA.neg hn).compl hn),
      Finset.subset_sdiff, and_iff_right (Finset.subset_univ A)]

/-! ### 7. Theorem 2.2: BCH minimum distance bound -/

private lemma zpow_eq_pow_val_intCast {n : ℕ} [NeZero n] {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α n) (m : ℤ) :
    α ^ m = α ^ (m : ZMod n).val := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmod_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn_pos.ne'
  have hval : (m : ZMod n).val = (m % (n : ℤ)).toNat := by
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  calc
    α ^ m = α ^ ((n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ)) := by rw [Int.mul_ediv_add_emod]
    _ = (α ^ (n : ℤ)) ^ (m / (n : ℤ)) * α ^ (m % (n : ℤ)) := by rw [zpow_add₀ hα0, zpow_mul]
    _ = 1 ^ (m / (n : ℤ)) * α ^ (((m % (n : ℤ)).toNat : ℕ) : ℤ) := by
      rw [zpow_natCast, hα.pow_eq_one, Int.toNat_of_nonneg hmod_nonneg]
    _ = α ^ (m : ZMod n).val := by rw [one_zpow, one_mul, zpow_natCast, hval]

/-- **Theorem 2.2 (BCH bound)**: Let $C$ be a nonzero binary cyclic code of odd length $n$ with
defining set $A$. If $[a, b] \subseteq A$ (modulo $n$), then $d(C) \ge (b - a) + 2$. -/
theorem bch_bound_cyclicCodeOfDefiningSet {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) {a b : ℤ} (hab : a ≤ b)
    (hsub : ∀ k ∈ Finset.Icc a b, (k : ZMod n) ∈ A)
    (hne : cyclicCodeOfDefiningSet α A ≠ ⊥) :
    ((b - a).toNat + 2) ≤
      (cyclicCodeOfDefiningSet α A : Set (Fin n → ZMod 2)).hammingMinDist := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨g, _, _, _, hg_map, hcode⟩ := exists_genPoly_cyclicCodeOfDefiningSet hn hα hA
  rw [hcode] at hne ⊢
  refine TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly hne hα a (by omega) fun j hj ↦ ?_
  have hj_le : (j : ℤ) ≤ b - a := by omega
  have hsA : ((a + (j : ℤ) : ℤ) : ZMod n) ∈ A :=
    hsub _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [zpow_eq_pow_val_intCast hα, Polynomial.aeval_def, ← Polynomial.eval_map, hg_map,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero hsA (by simp)

end Papers.arxiv_2407_07753
