module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Constructions
public import Papers.arxiv_2403_04600.DefiningSets
public import Papers.arxiv_2403_04600.SmallFields
public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

import Papers.arxiv_2403_04600.QuantumBridge
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Tactic.FinCases

/-!
# Concrete Constacyclic, Linear, and Binary Quantum Codes (Examples 5.1–5.4)

Formalization of Examples 5.1–5.4 and the corresponding entries of Tables 1 and 2
in Section 5 of Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi
(`arXiv:2403.04600v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) (the Lean declaration prefixes `example_4_1_*`–`example_4_4_*` are retained):

1. **Example 5.1 (Table 1 L921)**: `[145, 116, d]_3` cyclic code over `ZMod 3`
   (`2`-constacyclic equivalence and shortenings `[145 - i, 116 - i, d]_3` for `0 ≤ i ≤ 4`).
2. **Example 5.2 (Table 1 L923)**: `ω`-constacyclic codes `C₂ < C₁` of length `39`
   over `GaloisField 2 2` (`dim C₁ = 27`, `dim C₂ = 24`), Construction X with `[3, 3, 1]_4`
   yielding `[42, 27, ≥ 8]_4`, and shortenings `[42 - i, 27 - i, d]_4` for `0 ≤ i ≤ 2`.
3. **Example 5.3 (Table 1 L924–929 & L931, Table 2 L1005)**: `[109, 73, d]_4` cyclic
   code over `GaloisField 2 2`, strict Hermitian dual containment `C^{⊥_H} < C`, binary quantum
   stabilizer code `[[109, 37, ≥ d]]_2`, and all 7 derived classical rows in Table 1.
4. **Example 5.4 (Table 1 L934–939)**: cyclic codes `C₃ < C₂, C₁` with
   `C₃ = C₁ ⊓ C₂` of length `87` over `ZMod 5` (shortenings and Construction X codes
   `[88, 43, ≥ 24]_5` and `[90, 44, ≥ 24]_5`), plus `[101, 75, d]_5` cyclic code and its
   shortenings `[101 - i, 75 - i, d]_5` for `0 ≤ i ≤ 22`.

All algebraic facts (equivalence-graph reductions, cyclotomic coset listings and cardinalities,
constacyclicity, exact dimensions, strict inclusions, intersections, Hermitian dual containment,
and splitting-field root existence) are proved unconditionally; parameter-propagation theorems take
explicit minimum-distance lower bounds matching the Magma computations reported in the paper.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 5, Example 5.1 (lines 751–763), Example 5.2 (lines 765–779),
  Example 5.3 (lines 781–805), Example 5.4 (lines 807–847), Table 1 (lines 921, 923–929, 931,
  934–939), Table 2 (line 1005).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Polynomial Submodule TauCeti CodingTheory QuantumCode _root_.Matrix

open scoped Papers.arxiv_2403_04600

private local instance instFactPrimeTwoExamplesA : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Private `List.all` and parameter-propagation helpers -/

section Helpers

private lemma forall_mem_toFinset_lt {L : List ℕ} {N : ℕ}
    (h : L.all (fun x ↦ decide (x < N)) = true) : ∀ x ∈ L.toFinset, x < N := fun x hx ↦
  of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))

private lemma forall_mem_toFinset_closed {L : List ℕ} {q N : ℕ}
    (h : L.all (fun x ↦ decide ((x * q) % N ∈ L)) = true) :
    ∀ x ∈ L.toFinset, (x * q) % N ∈ L.toFinset := fun x hx ↦
  List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx)))

private lemma toFinset_subset_constacyclicRootSetMod {L : List ℕ} {t n : ℕ}
    (ht : 0 < t) (hn : 0 < n)
    (h : L.all (fun x ↦ decide (x < t * n ∧ x % t = 1 % t)) = true) :
    L.toFinset ⊆ constacyclicRootSetMod t n := fun s hs ↦
  (mem_constacyclicRootSetMod ht hn).mpr
    (of_decide_eq_true (List.all_eq_true.mp h s (List.mem_toFinset.mp hs)))

private lemma forall_mem_toFinset_add_two_mul_ne_zero {L : List ℕ} {N : ℕ}
    (h : L.all (fun s ↦ L.all (fun a₀ ↦ decide ((s + 2 * a₀) % N ≠ 0))) = true) :
    ∀ s ∈ L.toFinset, ∀ a₀ ∈ L.toFinset, (s + 2 * a₀) % N ≠ 0 := fun s hs a₀ ha₀ ↦
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h s (List.mem_toFinset.mp hs)) a₀ (List.mem_toFinset.mp ha₀))

private lemma toFinset_ssubset_of_all {L₁ L₂ : List ℕ}
    (hsub : L₁.all (fun x ↦ decide (x ∈ L₂)) = true)
    {w : ℕ} (hw2 : w ∈ L₂) (hw1 : w ∉ L₁) : L₁.toFinset ⊂ L₂.toFinset :=
  Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ List.mem_toFinset.mpr
        (of_decide_eq_true (List.all_eq_true.mp hsub x (List.mem_toFinset.mp hx))),
      fun heq ↦ hw1 (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hw2))⟩

private lemma cast_splitting_root {F : Type*} [Field F] {n M N : ℕ} {a : Fˣ} (hMN : M = N)
    (h : ∃ α : (X ^ M - 1 : F[X]).SplittingField,
      IsPrimitiveRoot α M ∧ α ^ n = algebraMap F _ (a : F)) :
    ∃ α : (X ^ N - 1 : F[X]).SplittingField,
      IsPrimitiveRoot α N ∧ α ^ n = algebraMap F _ (a : F) := by
  subst hMN; exact h

private lemma cyclic_code_structure_of_list {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n q k : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {A : Finset ℕ} {L : List ℕ} (hAL : A = L.toFinset) (hk : A.card = k)
    (hq : Fintype.card F = q)
    (hlt : L.all (fun x ↦ decide (x < n)) = true)
    (hclosed : L.all (fun x ↦ decide ((x * q) % n ∈ L)) = true) :
    IsConstacyclicCode (1 : Fˣ) (constacyclicCodeOfDefiningSet (F := F) n α A) ∧
      Module.finrank F (constacyclicCodeOfDefiningSet (F := F) n α A) = n - k := by
  have hroot : ∀ s ∈ A, (α ^ s) ^ n = algebraMap F K ((1 : Fˣ) : F) := fun s _ ↦ by
    rw [← pow_mul, mul_comm s n, pow_mul, hα.pow_eq_one, one_pow, Units.val_one, map_one]
  refine ⟨isConstacyclicCode_constacyclicCodeOfDefiningSet hroot, ?_⟩
  rw [finrank_constacyclicCodeOfDefiningSet hα (hAL ▸ forall_mem_toFinset_lt hlt)
    (hq ▸ hAL ▸ forall_mem_toFinset_closed hclosed) hroot, hk]

private lemma cyclic_strictAnti_of_list {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n q : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {A B : Finset ℕ} {LA LB : List ℕ} (hA : A = LA.toFinset) (hB : B = LB.toFinset)
    (hq : Fintype.card F = q) (hBn : B.card ≤ n)
    (hltA : LA.all (fun x ↦ decide (x < n)) = true)
    (hltB : LB.all (fun x ↦ decide (x < n)) = true)
    (hclA : LA.all (fun x ↦ decide ((x * q) % n ∈ LA)) = true)
    (hclB : LB.all (fun x ↦ decide ((x * q) % n ∈ LB)) = true)
    (hsub : LA.all (fun x ↦ decide (x ∈ LB)) = true) {w : ℕ} (hwB : w ∈ LB) (hwA : w ∉ LA) :
    constacyclicCodeOfDefiningSet (F := F) n α B <
      constacyclicCodeOfDefiningSet (F := F) n α A := by
  have hroot : ∀ {S : Finset ℕ}, ∀ s ∈ S,
      (α ^ s) ^ n = algebraMap F K ((1 : Fˣ) : F) := fun _ _ ↦ by
    rw [← pow_mul, mul_comm _ n, pow_mul, hα.pow_eq_one, one_pow, Units.val_one, map_one]
  exact constacyclicCodeOfDefiningSet_strictAnti (a := (1 : Fˣ)) hα
    (hA ▸ hB ▸ toFinset_ssubset_of_all hsub hwB hwA) hBn
    (hA ▸ forall_mem_toFinset_lt hltA) (hB ▸ forall_mem_toFinset_lt hltB)
    (hq ▸ hA ▸ forall_mem_toFinset_closed hclA) (hq ▸ hB ▸ forall_mem_toFinset_closed hclB)
    hroot hroot

private lemma exists_subcode_shorten_parameters {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) {k' i : ℕ} (hk' : k' ≤ Module.finrank F C) (hi : i < k') :
    ∃ E : LinearCode F (Fin (n - i)),
      Module.finrank F E = k' - i ∧
      (C : Set (Fin n → F)).hammingMinDist ≤ (E : Set (Fin (n - i) → F)).hammingMinDist := by
  obtain ⟨D, _, hDdim, hDd⟩ := exists_subcode_parameters C (by omega) hk'
  obtain ⟨E, hEdim, hEd⟩ := exists_shorten_parameters D (i := i) (by omega)
  exact ⟨E, hEdim.trans (by rw [hDdim]), hDd.trans hEd⟩

private lemma exists_lengthen_subcode_parameters {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (m : ℕ) {k' : ℕ} (hk'0 : 0 < k') (hk' : k' ≤ Module.finrank F C) :
    ∃ E : LinearCode F (Fin (n + m)),
      Module.finrank F E = k' ∧
      (C : Set (Fin n → F)).hammingMinDist ≤ (E : Set (Fin (n + m) → F)).hammingMinDist := by
  obtain ⟨D, hDdim, hDd⟩ := exists_lengthen_parameters C m
  obtain ⟨E, _, hEdim, hEd⟩ := exists_subcode_parameters D hk'0 (by rw [hDdim]; exact hk')
  exact ⟨E, hEdim, hDd.le.trans hEd⟩

end Helpers

/-! ### Example 5.1 (Table 1, L921): `[145, 116, d]_3` over `ZMod 3` -/

section Example41

/-- Equivalence-graph reduction for Example 5.1: cyclic and `2`-constacyclic codes of length `145`
over `ZMod 3` are monomially equivalent. -/
theorem example_4_1_equiv :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 3) 145 1 zmod3Two :=
  equivGraph_F3_edge (by decide) (by decide) (by decide)

/-- Cyclotomic cosets `Z(0)` and `Z(1)` modulo `145` over `F_3` (`q = 3`) and cardinality `29` of
their union `Z(0) ∪ Z(1)`. -/
theorem example_4_1_cosets :
    cyclotomicCosetMod 3 145 0 = [0].toFinset ∧
    cyclotomicCosetMod 3 145 1 =
      [1, 3, 9, 27, 81, 98, 4, 12, 36, 108, 34, 102, 16, 48, 144, 142, 136,
        118, 64, 47, 141, 133, 109, 37, 111, 43, 129, 97].toFinset ∧
    (cyclotomicCosetMod 3 145 0).card = 1 ∧
    (cyclotomicCosetMod 3 145 1).card = 28 ∧
    (cyclotomicCosetMod 3 145 0 ∪ cyclotomicCosetMod 3 145 1).card = 29 := by
  have h0 : cyclotomicCosetMod 3 145 0 = [0].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h1 : cyclotomicCosetMod 3 145 1 =
      [1, 3, 9, 27, 81, 98, 4, 12, 36, 108, 34, 102, 16, 48, 144, 142, 136,
        118, 64, 47, 141, 133, 109, 37, 111, 43, 129, 97].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have hc0 : (cyclotomicCosetMod 3 145 0).card = 1 := by
    rw [h0, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc1 : (cyclotomicCosetMod 3 145 1).card = 28 := by
    rw [h1, List.toFinset_card_of_nodup (by decide)]; rfl
  refine ⟨h0, h1, hc0, hc1, ?_⟩
  rw [h0, h1, ← List.toFinset_append, List.toFinset_card_of_nodup (by decide)]
  decide

/-- Algebraic structure of the Example 5.1 cyclic code `C` of length `145` over `ZMod 3` with
defining set `Z(0) ∪ Z(1)`: `C` is cyclic and has exact dimension `116`. -/
theorem example_4_1_code_structure {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {α : K} (hα : IsPrimitiveRoot α 145) :
    let A := cyclotomicCosetMod 3 145 0 ∪ cyclotomicCosetMod 3 145 1
    let C := constacyclicCodeOfDefiningSet (F := ZMod 3) 145 α A
    IsConstacyclicCode (1 : (ZMod 3)ˣ) C ∧ Module.finrank (ZMod 3) C = 116 := by
  obtain ⟨h0, h1, _, _, hc⟩ := example_4_1_cosets
  have hA : cyclotomicCosetMod 3 145 0 ∪ cyclotomicCosetMod 3 145 1 =
      ([0] ++ [1, 3, 9, 27, 81, 98, 4, 12, 36, 108, 34, 102, 16, 48, 144, 142, 136,
        118, 64, 47, 141, 133, 109, 37, 111, 43, 129, 97]).toFinset := by
    rw [h0, h1, List.toFinset_append]
  exact cyclic_code_structure_of_list hα hA hc (ZMod.card 3) (by decide) (by decide)

/-- Splitting-field non-vacuity witness for Example 5.1: `X ^ 145 - 1` splits over `ZMod 3` with a
primitive `145`-th root of unity. -/
theorem example_4_1_root_exists :
    ∃ α : (X ^ 145 - 1 : (ZMod 3)[X]).SplittingField,
      IsPrimitiveRoot α 145 ∧ α ^ 145 = 1 := by
  obtain ⟨α, hα, hαn⟩ := cast_splitting_root
    (by rw [orderOf_one, one_mul] : orderOf (1 : (ZMod 3)ˣ) * 145 = 145)
    (exists_isPrimitiveRoot_pow_eq_unit (ZMod 3) (n := 145) (by rw [ZMod.card]; decide) 1)
  exact ⟨α, hα, by simpa using hαn⟩

/-- Table 1 (Example 5.1): assuming `10 ≤ d(C)`, shortening produces `[145 - i, 116 - i, ≥ 10]_3`
linear codes for all `0 ≤ i ≤ 4`. -/
theorem example_4_1_table_T1_shorten {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {α : K} (hα : IsPrimitiveRoot α 145)
    (hd : 10 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 3) 145 α
      (cyclotomicCosetMod 3 145 0 ∪ cyclotomicCosetMod 3 145 1) :
        Set (Fin 145 → ZMod 3)).hammingMinDist) :
    ∀ i ≤ 4, ∃ E : LinearCode (ZMod 3) (Fin (145 - i)),
      Module.finrank (ZMod 3) E = 116 - i ∧
      10 ≤ (E : Set (Fin (145 - i) → ZMod 3)).hammingMinDist := by
  intro i hi
  set C := constacyclicCodeOfDefiningSet (F := ZMod 3) 145 α
    (cyclotomicCosetMod 3 145 0 ∪ cyclotomicCosetMod 3 145 1)
  have hdim : Module.finrank (ZMod 3) C = 116 := (example_4_1_code_structure hα).2
  obtain ⟨E, hEdim, hEd⟩ := exists_shorten_parameters C (i := i) (by omega)
  exact ⟨E, hEdim.trans (by rw [hdim]), hd.trans hEd⟩

end Example41

/-! ### Example 5.2 (Table 1, L923): `ω`-constacyclic length `39` over `F_4` -/

section Example42

/-- Cyclotomic cosets `Z(10)`, `Z(13)`, and `Z(19)` modulo `117` over `F_4` (`q = 4`) and
cardinalities `12` and `15` of the defining sets `A₁ = Z(10) ∪ Z(19)` and
`A₂ = Z(10) ∪ Z(13) ∪ Z(19)`. -/
theorem example_4_2_cosets :
    cyclotomicCosetMod 4 117 10 = [10, 40, 43, 55, 103, 61].toFinset ∧
    cyclotomicCosetMod 4 117 13 = [13, 52, 91].toFinset ∧
    cyclotomicCosetMod 4 117 19 = [19, 76, 70, 46, 67, 34].toFinset ∧
    (cyclotomicCosetMod 4 117 10).card = 6 ∧
    (cyclotomicCosetMod 4 117 13).card = 3 ∧
    (cyclotomicCosetMod 4 117 19).card = 6 ∧
    (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19).card = 12 ∧
    (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
      cyclotomicCosetMod 4 117 19).card = 15 := by
  have h10 : cyclotomicCosetMod 4 117 10 = [10, 40, 43, 55, 103, 61].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h13 : cyclotomicCosetMod 4 117 13 = [13, 52, 91].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h19 : cyclotomicCosetMod 4 117 19 = [19, 76, 70, 46, 67, 34].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have hc10 : (cyclotomicCosetMod 4 117 10).card = 6 := by
    rw [h10, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc13 : (cyclotomicCosetMod 4 117 13).card = 3 := by
    rw [h13, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc19 : (cyclotomicCosetMod 4 117 19).card = 6 := by
    rw [h19, List.toFinset_card_of_nodup (by decide)]; rfl
  refine ⟨h10, h13, h19, hc10, hc13, hc19, ?_, ?_⟩
  · rw [h10, h19, ← List.toFinset_append, List.toFinset_card_of_nodup (by decide)]; decide
  · rw [h10, h13, h19, ← List.toFinset_append, ← List.toFinset_append,
      List.toFinset_card_of_nodup (by decide)]
    decide

/-- Algebraic structure of the Example 5.2 `ω`-constacyclic codes `C₁, C₂` of length `39` over
`GaloisField 2 2`: both are `ω`-constacyclic with `dim C₁ = 27`, `dim C₂ = 24`, `C₂ < C₁`, and
`C₁ / C₂ ≃ₗ (⊤ : LinearCode (GaloisField 2 2) (Fin 3))`. -/
theorem example_4_2_codes_structure {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : (GaloisField 2 2)ˣ} (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {α : K} (hα : IsPrimitiveRoot α 117)
    (hαn : α ^ 39 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) :
    let A₁ := cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19
    let A₂ := cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
      cyclotomicCosetMod 4 117 19
    let C₁ := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₂
    IsConstacyclicCode ω C₁ ∧ IsConstacyclicCode ω C₂ ∧
      Module.finrank (GaloisField 2 2) C₁ = 27 ∧
      Module.finrank (GaloisField 2 2) C₂ = 24 ∧ C₂ < C₁ ∧
      Nonempty ((C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[GaloisField 2 2]
        (⊤ : LinearCode (GaloisField 2 2) (Fin 3))) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hord : orderOf ω = 3 := orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω
  obtain ⟨h10, h13, h19, _, _, _, hc1, hc2⟩ := example_4_2_cosets
  set A₁ := cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19
  set A₂ := cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
    cyclotomicCosetMod 4 117 19
  have hA₁ : A₁ = ([10, 40, 43, 55, 103, 61] ++ [19, 76, 70, 46, 67, 34]).toFinset := by
    dsimp only [A₁]; rw [h10, h19, List.toFinset_append]
  have hA₂ : A₂ =
      ([10, 40, 43, 55, 103, 61] ++ [13, 52, 91] ++ [19, 76, 70, 46, 67, 34]).toFinset := by
    dsimp only [A₂]; rw [h10, h13, h19, List.toFinset_append, List.toFinset_append]
  have hlt1 : ∀ s ∈ A₁, s < 117 := hA₁ ▸ forall_mem_toFinset_lt (by decide)
  have hlt2 : ∀ s ∈ A₂, s < 117 := hA₂ ▸ forall_mem_toFinset_lt (by decide)
  have hcl1 : ∀ s ∈ A₁, (s * Fintype.card (GaloisField 2 2)) % 117 ∈ A₁ :=
    hcard4 ▸ hA₁ ▸ forall_mem_toFinset_closed (by decide)
  have hcl2 : ∀ s ∈ A₂, (s * Fintype.card (GaloisField 2 2)) % 117 ∈ A₂ :=
    hcard4 ▸ hA₂ ▸ forall_mem_toFinset_closed (by decide)
  have hmod1 : ∀ s ∈ A₁, s % 3 = 1 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp (by decide : ([10, 40, 43, 55, 103, 61] ++
      [19, 76, 70, 46, 67, 34]).all (fun x ↦ decide (x % 3 = 1)) = true) s
      (List.mem_toFinset.mp (hA₁ ▸ hs)))
  have hmod2 : ∀ s ∈ A₂, s % 3 = 1 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp (by decide : ([10, 40, 43, 55, 103, 61] ++
      [13, 52, 91] ++ [19, 76, 70, 46, 67, 34]).all (fun x ↦ decide (x % 3 = 1)) = true) s
      (List.mem_toFinset.mp (hA₂ ▸ hs)))
  have hrt1 : ∀ s ∈ A₁, (α ^ s) ^ 39 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) :=
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn (by rw [hord, hmod1 s hs])
  have hrt2 : ∀ s ∈ A₂, (α ^ s) ^ 39 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) :=
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn (by rw [hord, hmod2 s hs])
  have hd1 : Module.finrank (GaloisField 2 2)
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₁) = 27 := by
    rw [finrank_constacyclicCodeOfDefiningSet hα hlt1 hcl1 hrt1, hc1]
  have hd2 : Module.finrank (GaloisField 2 2)
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₂) = 24 := by
    rw [finrank_constacyclicCodeOfDefiningSet hα hlt2 hcl2 hrt2, hc2]
  have hstrict : constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₂ <
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α A₁ :=
    constacyclicCodeOfDefiningSet_strictAnti hα
      (hA₁ ▸ hA₂ ▸ toFinset_ssubset_of_all (by decide) (w := 13) (by decide) (by decide))
      (by omega) hlt1 hlt2 hcl1 hcl2 hrt1 hrt2
  refine ⟨isConstacyclicCode_constacyclicCodeOfDefiningSet hrt1,
    isConstacyclicCode_constacyclicCodeOfDefiningSet hrt2, hd1, hd2, hstrict, ?_⟩
  refine exists_linearEquiv_quotient_of_finrank_eq hstrict.le ?_
  rw [hd1, hd2, finrank_top, Module.finrank_fin_fun]

/-- Splitting-field non-vacuity witness for Example 5.2: for any `ω` with `ω ^ 2 + ω + 1 = 0`,
the splitting field of `X ^ 117 - 1` over `GaloisField 2 2` contains a primitive `117`-th root
`α` with `α ^ 39 = algebraMap _ _ ω`. -/
theorem example_4_2_root_exists {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) :
    ∃ α : (X ^ 117 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 117 ∧ α ^ 39 = algebraMap (GaloisField 2 2) _ (ω : GaloisField 2 2) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hord : orderOf ω * 39 = 117 := by
    rw [orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω]
  exact cast_splitting_root hord
    (exists_isPrimitiveRoot_pow_eq_unit (GaloisField 2 2) (n := 39)
      (by rw [hcard4]; decide) ω)

/-- Construction X in Example 5.2: combining `(C₁, C₂)` with `(⊤ : LinearCode _ (Fin 3))` yields
a `[42, 27, ≥ 8]_4` linear code over `GaloisField 2 2` whenever `7 ≤ d(C₁)` and `9 ≤ d(C₂)`. -/
theorem example_4_2_constructionX {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : (GaloisField 2 2)ˣ} (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {α : K} (hα : IsPrimitiveRoot α 117)
    (hαn : α ^ 39 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    (ψ : (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19) ⧸
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
          cyclotomicCosetMod 4 117 19)).comap _) ≃ₗ[GaloisField 2 2]
      (⊤ : LinearCode (GaloisField 2 2) (Fin 3))) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let C₁ := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
      (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19)
    let C₂ := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
      (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
        cyclotomicCosetMod 4 117 19)
    7 ≤ (C₁ : Set (Fin 39 → GaloisField 2 2)).hammingMinDist →
    9 ≤ (C₂ : Set (Fin 39 → GaloisField 2 2)).hammingMinDist →
    let D := constructionXCode C₁ C₂ (⊤ : LinearCode (GaloisField 2 2) (Fin 3)) ψ
    Module.finrank (GaloisField 2 2) D = 27 ∧
      8 ≤ (D : Set (Fin 42 → GaloisField 2 2)).hammingMinDist) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hd₁ hd₂
  have hst := example_4_2_codes_structure hω hα hαn
  have hdim₁ : Module.finrank (GaloisField 2 2) _ = 27 := hst.2.2.1
  have hC₁ : constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
      (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim₁; omega
  have hX := le_hammingMinDist_constructionXCode ψ hC₁
  rw [TauCeti.hammingMinDist_top] at hX
  exact ⟨(finrank_constructionXCode _ _ _ ψ).trans hdim₁, (by omega : 8 ≤ min _ (_ + 1)).trans hX⟩

/-- Table 1 (Example 5.2): assuming `9 ≤ d(D)` for the Construction X code `D`, shortening
produces `[42 - i, 27 - i, ≥ 9]_4` codes for all `0 ≤ i ≤ 2`. -/
theorem example_4_2_table_T1_shorten {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : (GaloisField 2 2)ˣ} (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {α : K} (hα : IsPrimitiveRoot α 117)
    (hαn : α ^ 39 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    (ψ : (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19) ⧸
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
          cyclotomicCosetMod 4 117 19)).comap _) ≃ₗ[GaloisField 2 2]
      (⊤ : LinearCode (GaloisField 2 2) (Fin 3))) : (
    let _ := Classical.decEq (GaloisField 2 2)
    9 ≤ (constructionXCode
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 19))
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 39 α
        (cyclotomicCosetMod 4 117 10 ∪ cyclotomicCosetMod 4 117 13 ∪
          cyclotomicCosetMod 4 117 19))
      (⊤ : LinearCode (GaloisField 2 2) (Fin 3)) ψ :
        Set (Fin 42 → GaloisField 2 2)).hammingMinDist →
    ∀ i ≤ 2, ∃ E : LinearCode (GaloisField 2 2) (Fin (42 - i)),
      Module.finrank (GaloisField 2 2) E = 27 - i ∧
      9 ≤ (E : Set (Fin (42 - i) → GaloisField 2 2)).hammingMinDist) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hdD i hi
  set D : LinearCode (GaloisField 2 2) (Fin 42) := constructionXCode _ _ _ ψ
  have hdimD : Module.finrank (GaloisField 2 2) D = 27 :=
    (finrank_constructionXCode _ _ _ ψ).trans (example_4_2_codes_structure hω hα hαn).2.2.1
  obtain ⟨E, hEdim, hEd⟩ := exists_shorten_parameters D (i := i) (by omega)
  exact ⟨E, hEdim.trans (by rw [hdimD]), hdD.trans hEd⟩

end Example42

/-! ### Example 5.3 (Tables 1 & 2): `[109, 73, d]_4` and `[[109, 37, d]]_2` -/

section Example43

/-- Equivalence-graph reduction for Example 5.3: cyclic, `ω`-constacyclic, and `ω ^ 2`-constacyclic
codes of length `109` over `GaloisField 2 2` are monomially equivalent. -/
theorem example_4_3_equiv {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) :
    AreConstacyclicFamiliesMonomiallyEquivalent 109 1 ω ∧
      AreConstacyclicFamiliesMonomiallyEquivalent 109 1 (ω ^ 2) :=
  ⟨equivGraph_F4_one_omega hω (by decide) (by decide) (by decide),
    equivGraph_F4_one_omega_sq hω (by decide) (by decide) (by decide)⟩

/-- Cyclotomic cosets `Z(1)` and `Z(3)` modulo `109` over `F_4` (`q = 4`) and cardinality `36` of
their union `Z(1) ∪ Z(3)`. -/
theorem example_4_3_cosets :
    cyclotomicCosetMod 4 109 1 =
      [1, 4, 16, 64, 38, 43, 63, 34, 27, 108, 105, 93, 45, 71, 66, 46, 75, 82].toFinset ∧
    cyclotomicCosetMod 4 109 3 =
      [3, 12, 48, 83, 5, 20, 80, 102, 81, 106, 97, 61, 26, 104, 89, 29, 7, 28].toFinset ∧
    (cyclotomicCosetMod 4 109 1).card = 18 ∧
    (cyclotomicCosetMod 4 109 3).card = 18 ∧
    (cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3).card = 36 := by
  have h1 : cyclotomicCosetMod 4 109 1 =
      [1, 4, 16, 64, 38, 43, 63, 34, 27, 108, 105, 93, 45, 71, 66, 46, 75, 82].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h3 : cyclotomicCosetMod 4 109 3 =
      [3, 12, 48, 83, 5, 20, 80, 102, 81, 106, 97, 61, 26, 104, 89, 29, 7, 28].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have hc1 : (cyclotomicCosetMod 4 109 1).card = 18 := by
    rw [h1, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc3 : (cyclotomicCosetMod 4 109 3).card = 18 := by
    rw [h3, List.toFinset_card_of_nodup (by decide)]; rfl
  refine ⟨h1, h3, hc1, hc3, ?_⟩
  rw [h1, h3, ← List.toFinset_append, List.toFinset_card_of_nodup (by decide)]; decide

/-- Algebraic structure of the Example 5.3 cyclic code `C` of length `109` over `GaloisField 2 2`
with defining set `Z(1) ∪ Z(3)`: `C` is cyclic, has exact dimension `73`, and strictly contains
its Hermitian dual (`hermitianDual 2 hq4 C < C`). -/
theorem example_4_3_code_structure {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2)
    {α : K} (hα : IsPrimitiveRoot α 109) :
    let A := cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 109 α A
    IsConstacyclicCode (1 : (GaloisField 2 2)ˣ) C ∧
      Module.finrank (GaloisField 2 2) C = 73 ∧ hermitianDual 2 hq4 C < C := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hq4]; norm_num
  obtain ⟨h1, h3, _, _, hc⟩ := example_4_3_cosets
  set A := cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3
  have hA : A = ([1, 4, 16, 64, 38, 43, 63, 34, 27, 108, 105, 93, 45, 71, 66, 46, 75, 82] ++
      [3, 12, 48, 83, 5, 20, 80, 102, 81, 106, 97, 61, 26, 104, 89, 29, 7, 28]).toFinset := by
    dsimp only [A]; rw [h1, h3, List.toFinset_append]
  obtain ⟨hcyc, hdim⟩ := cyclic_code_structure_of_list hα hA hc hcard4 (by decide) (by decide)
  have hαn :
      α ^ 109 = algebraMap (GaloisField 2 2) K ((1 : (GaloisField 2 2)ˣ) : GaloisField 2 2) := by
    rw [hα.pow_eq_one, Units.val_one, map_one]
  have hα' : IsPrimitiveRoot α (orderOf (1 : (GaloisField 2 2)ˣ) * 109) := by
    rwa [orderOf_one, one_mul]
  have hA_sub : A ⊆ constacyclicRootSetMod (orderOf (1 : (GaloisField 2 2)ˣ)) 109 := by
    rw [orderOf_one, hA]
    exact toFinset_subset_constacyclicRootSetMod (by decide) (by decide) (by decide)
  have hA_closed : ∀ s ∈ A, (s * 4) % (orderOf (1 : (GaloisField 2 2)ˣ) * 109) ∈ A := by
    rw [orderOf_one, one_mul, hA]; exact forall_mem_toFinset_closed (by decide)
  have hdisj : ∀ s ∈ A, ∀ a₀ ∈ A,
      (s + 2 * a₀) % (orderOf (1 : (GaloisField 2 2)ˣ) * 109) ≠ 0 := by
    rw [orderOf_one, one_mul, hA]; exact forall_mem_toFinset_add_two_mul_ne_zero (by decide)
  exact ⟨hcyc, hdim, hermitianDual_lt_constacyclicCodeOfDefiningSet hq4 (by decide) 1 hα' hαn
    hA_sub hA_closed hdisj (by omega)⟩

/-- Splitting-field non-vacuity witness for Example 5.3: `X ^ 109 - 1` splits over
`GaloisField 2 2` with a primitive `109`-th root of unity. -/
theorem example_4_3_root_exists :
    ∃ α : (X ^ 109 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 109 ∧ α ^ 109 = 1 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨α, hα, hαn⟩ := cast_splitting_root
    (by rw [orderOf_one, one_mul] : orderOf (1 : (GaloisField 2 2)ˣ) * 109 = 109)
    (exists_isPrimitiveRoot_pow_eq_unit (GaloisField 2 2) (n := 109)
      (by rw [hcard4]; decide) 1)
  exact ⟨α, hα, by simpa using hαn⟩

/-- Table 2 (Example 5.3): assuming `16 ≤ d(C)`, the Calderbank–Rains–Shor–Sloane construction
yields a binary quantum stabilizer code `[[109, 37, ≥ 16]]_2`. -/
theorem example_4_3_quantum_T2 {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {α : K} (hα : IsPrimitiveRoot α 109) : (
    let _ := Classical.decEq (GaloisField 2 2)
    16 ≤ (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 109 α
      (cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3) :
        Set (Fin 109 → GaloisField 2 2)).hammingMinDist →
    ∃ S : Subgroup (unitaryGroup (Fin 109 → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Module.finrank ℂ (stabilizerCodespace S) = 2 ^ 37 ∧
      16 ≤ stabilizerMinDist S) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hd
  have hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  obtain ⟨_, hdim, hlt⟩ := example_4_3_code_structure hq4 hα
  obtain ⟨S, hS_stab, hS_fin, hS_d⟩ := calderbank_quantum_code_of_hermitianDual_le hq4 _ hlt
  rw [hdim] at hS_fin
  exact ⟨S, hS_stab, hS_fin, hd.trans hS_d⟩

/-- Table 1 (Example 5.3): assuming `16 ≤ d(C)`, shortening, subcode passing, and zero-pad
lengthening yield all 7 rows of Table 1 derived from Example 5.3. -/
theorem example_4_3_table_T1 {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {α : K} (hα : IsPrimitiveRoot α 109) : (
    let _ := Classical.decEq (GaloisField 2 2)
    16 ≤ (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 109 α
      (cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3) :
        Set (Fin 109 → GaloisField 2 2)).hammingMinDist →
    (∀ i ≤ 3, ∃ E : LinearCode (GaloisField 2 2) (Fin (109 - i)),
      Module.finrank (GaloisField 2 2) E = 70 - i ∧
      16 ≤ (E : Set (Fin (109 - i) → GaloisField 2 2)).hammingMinDist) ∧
    (∀ i ≤ 12, ∃ E : LinearCode (GaloisField 2 2) (Fin (109 - i)),
      Module.finrank (GaloisField 2 2) E = 71 - i ∧
      16 ≤ (E : Set (Fin (109 - i) → GaloisField 2 2)).hammingMinDist) ∧
    (∀ i ≤ 12, ∃ E : LinearCode (GaloisField 2 2) (Fin (109 - i)),
      Module.finrank (GaloisField 2 2) E = 72 - i ∧
      16 ≤ (E : Set (Fin (109 - i) → GaloisField 2 2)).hammingMinDist) ∧
    (∀ i ≤ 11, ∃ E : LinearCode (GaloisField 2 2) (Fin (109 - i)),
      Module.finrank (GaloisField 2 2) E = 73 - i ∧
      16 ≤ (E : Set (Fin (109 - i) → GaloisField 2 2)).hammingMinDist) ∧
    (∀ i, 1 ≤ i → i ≤ 3 → ∃ E : LinearCode (GaloisField 2 2) (Fin (109 + i)),
      Module.finrank (GaloisField 2 2) E = 73 ∧
      16 ≤ (E : Set (Fin (109 + i) → GaloisField 2 2)).hammingMinDist) ∧
    (∀ i ≤ 1, ∃ E : LinearCode (GaloisField 2 2) (Fin 110),
      Module.finrank (GaloisField 2 2) E = 71 + i ∧
      16 ≤ (E : Set (Fin 110 → GaloisField 2 2)).hammingMinDist) ∧
    (∃ E : LinearCode (GaloisField 2 2) (Fin 111),
      Module.finrank (GaloisField 2 2) E = 72 ∧
      16 ≤ (E : Set (Fin 111 → GaloisField 2 2)).hammingMinDist)) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hd
  have hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  set C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 109 α
    (cyclotomicCosetMod 4 109 1 ∪ cyclotomicCosetMod 4 109 3)
  have hdim : Module.finrank (GaloisField 2 2) C = 73 :=
    (example_4_3_code_structure hq4 hα).2.1
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ _ ↦ ?_,
    fun i hi ↦ ?_, ?_⟩
  · obtain ⟨E, h1, h2⟩ := exists_subcode_shorten_parameters C (k' := 70) (i := i)
      (by omega) (by omega)
    exact ⟨E, h1, hd.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_subcode_shorten_parameters C (k' := 71) (i := i)
      (by omega) (by omega)
    exact ⟨E, h1, hd.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_subcode_shorten_parameters C (k' := 72) (i := i)
      (by omega) (by omega)
    exact ⟨E, h1, hd.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_shorten_parameters C (i := i) (by omega)
    exact ⟨E, h1.trans (by rw [hdim]), hd.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_lengthen_parameters C i
    exact ⟨E, h1.trans hdim, hd.trans h2.le⟩
  · obtain ⟨E, h1, h2⟩ :=
      exists_lengthen_subcode_parameters C 1 (k' := 71 + i) (by omega) (by omega)
    exact ⟨E, h1, hd.trans h2⟩
  · obtain ⟨E, h1, h2⟩ :=
      exists_lengthen_subcode_parameters C 2 (k' := 72) (by omega) (by omega)
    exact ⟨E, h1, hd.trans h2⟩

end Example43

/-! ### Example 5.4 (Table 1, L934–939): length `87` and `101` over `ZMod 5` -/

section Example44

/-- Equivalence-graph reduction for Example 5.4(1): cyclic codes of length `87` over `ZMod 5`
are monomially equivalent to `2`-, `3`-, and `4`-constacyclic codes. -/
theorem example_4_4_1_equiv :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 87 1 zmod5Two ∧
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 87 1 zmod5Three ∧
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 87 1 zmod5Four :=
  have h12 := equivGraph_F5_one_two (n := 87) (by decide) (by decide) (by decide)
  ⟨h12, h12.trans (equivGraph_F5_two_three (n := 87) (by decide) (by decide)),
    equivGraph_F5_one_four (n := 87) (by decide) (by decide) (by decide)⟩

/-- Cyclotomic cosets modulo `87` over `F_5` (`q = 5`) and cardinalities `43, 44, 45` of `A₁`,
`A₂`, and `A₃`. -/
theorem example_4_4_1_cosets :
    cyclotomicCosetMod 5 87 0 = [0].toFinset ∧
    cyclotomicCosetMod 5 87 2 =
      [2, 10, 50, 76, 32, 73, 17, 85, 77, 37, 11, 55, 14, 70].toFinset ∧
    cyclotomicCosetMod 5 87 3 =
      [3, 15, 75, 27, 48, 66, 69, 84, 72, 12, 60, 39, 21, 18].toFinset ∧
    cyclotomicCosetMod 5 87 4 =
      [4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 28, 53].toFinset ∧
    cyclotomicCosetMod 5 87 29 = [29, 58].toFinset ∧
    (cyclotomicCosetMod 5 87 0).card = 1 ∧
    (cyclotomicCosetMod 5 87 2).card = 14 ∧
    (cyclotomicCosetMod 5 87 3).card = 14 ∧
    (cyclotomicCosetMod 5 87 4).card = 14 ∧
    (cyclotomicCosetMod 5 87 29).card = 2 ∧
    (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4).card = 43 ∧
    (cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
      cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29).card = 44 ∧
    (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
      cyclotomicCosetMod 5 87 29).card = 45 := by
  have h0 : cyclotomicCosetMod 5 87 0 = [0].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h2 : cyclotomicCosetMod 5 87 2 =
      [2, 10, 50, 76, 32, 73, 17, 85, 77, 37, 11, 55, 14, 70].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h3 : cyclotomicCosetMod 5 87 3 =
      [3, 15, 75, 27, 48, 66, 69, 84, 72, 12, 60, 39, 21, 18].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h4 : cyclotomicCosetMod 5 87 4 =
      [4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 28, 53].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h29 : cyclotomicCosetMod 5 87 29 = [29, 58].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have hc0 : (cyclotomicCosetMod 5 87 0).card = 1 := by
    rw [h0, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc2 : (cyclotomicCosetMod 5 87 2).card = 14 := by
    rw [h2, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc3 : (cyclotomicCosetMod 5 87 3).card = 14 := by
    rw [h3, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc4 : (cyclotomicCosetMod 5 87 4).card = 14 := by
    rw [h4, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc29 : (cyclotomicCosetMod 5 87 29).card = 2 := by
    rw [h29, List.toFinset_card_of_nodup (by decide)]; rfl
  refine ⟨h0, h2, h3, h4, h29, hc0, hc2, hc3, hc4, hc29, ?_, ?_, ?_⟩
  · rw [h0, h2, h3, h4, ← List.toFinset_append, ← List.toFinset_append, ← List.toFinset_append,
      List.toFinset_card_of_nodup (by decide)]
    decide
  · rw [h2, h3, h4, h29, ← List.toFinset_append, ← List.toFinset_append, ← List.toFinset_append,
      List.toFinset_card_of_nodup (by decide)]
    decide
  · rw [h0, h2, h3, h4, h29, ← List.toFinset_append, ← List.toFinset_append,
      ← List.toFinset_append, ← List.toFinset_append, List.toFinset_card_of_nodup (by decide)]
    decide

/-- Algebraic structure of the Example 5.4(1) cyclic codes `C₁, C₂, C₃` of length `87` over
`ZMod 5`: all three are cyclic with exact dimensions `44`, `43`, `42`, `C₃ < C₂`, `C₃ < C₁`, and
`C₃ = C₁ ⊓ C₂`. -/
theorem example_4_4_1_codes_structure {K : Type*} [Field K] [Algebra (ZMod 5) K]
    {α : K} (hα : IsPrimitiveRoot α 87) :
    let A₁ := cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4
    let A₂ := cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
      cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29
    let A₃ := cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
      cyclotomicCosetMod 5 87 29
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₂
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₃
    IsConstacyclicCode (1 : (ZMod 5)ˣ) C₁ ∧
      IsConstacyclicCode (1 : (ZMod 5)ˣ) C₂ ∧
      IsConstacyclicCode (1 : (ZMod 5)ˣ) C₃ ∧
      Module.finrank (ZMod 5) C₁ = 44 ∧
      Module.finrank (ZMod 5) C₂ = 43 ∧
      Module.finrank (ZMod 5) C₃ = 42 ∧
      C₃ < C₂ ∧ C₃ < C₁ ∧ C₃ = C₁ ⊓ C₂ := by
  obtain ⟨h0, h2, h3, h4, h29, _, _, _, _, _, hc1, hc2, hc3⟩ := example_4_4_1_cosets
  set A₁ := cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
    cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4
  set A₂ := cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
    cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29
  set A₃ := cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
    cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
    cyclotomicCosetMod 5 87 29
  have hA₁ : A₁ = ([0] ++ [2, 10, 50, 76, 32, 73, 17, 85, 77, 37, 11, 55, 14, 70] ++
      [3, 15, 75, 27, 48, 66, 69, 84, 72, 12, 60, 39, 21, 18] ++
      [4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 28, 53]).toFinset := by
    dsimp only [A₁]
    rw [h0, h2, h3, h4, List.toFinset_append, List.toFinset_append, List.toFinset_append]
  have hA₂ : A₂ = ([2, 10, 50, 76, 32, 73, 17, 85, 77, 37, 11, 55, 14, 70] ++
      [3, 15, 75, 27, 48, 66, 69, 84, 72, 12, 60, 39, 21, 18] ++
      [4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 28, 53] ++ [29, 58]).toFinset := by
    dsimp only [A₂]
    rw [h2, h3, h4, h29, List.toFinset_append, List.toFinset_append, List.toFinset_append]
  have hA₃ : A₃ = ([0] ++ [2, 10, 50, 76, 32, 73, 17, 85, 77, 37, 11, 55, 14, 70] ++
      [3, 15, 75, 27, 48, 66, 69, 84, 72, 12, 60, 39, 21, 18] ++
      [4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 28, 53] ++ [29, 58]).toFinset := by
    dsimp only [A₃]
    rw [h0, h2, h3, h4, h29, List.toFinset_append, List.toFinset_append,
      List.toFinset_append, List.toFinset_append]
  obtain ⟨hs1, hd1⟩ := cyclic_code_structure_of_list hα hA₁ hc1 (ZMod.card 5)
    (by decide) (by decide)
  obtain ⟨hs2, hd2⟩ := cyclic_code_structure_of_list hα hA₂ hc2 (ZMod.card 5)
    (by decide) (by decide)
  obtain ⟨hs3, hd3⟩ := cyclic_code_structure_of_list hα hA₃ hc3 (ZMod.card 5)
    (by decide) (by decide)
  have h32 := cyclic_strictAnti_of_list hα hA₂ hA₃ (ZMod.card 5) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (w := 0) (by decide) (by decide)
  have h31 := cyclic_strictAnti_of_list hα hA₁ hA₃ (ZMod.card 5) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (w := 29) (by decide) (by decide)
  have hinf : constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₃ =
      constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₁ ⊓
        constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α A₂ := by
    rw [constacyclicCodeOfDefiningSet_inf, show A₁ ∪ A₂ = A₃ by
      ext x; simp only [A₁, A₂, A₃, Finset.mem_union]; tauto]
  exact ⟨hs1, hs2, hs3, hd1, hd2, hd3, h32, h31, hinf⟩

/-- Splitting-field non-vacuity witness for Example 5.4(1): `X ^ 87 - 1` splits over `ZMod 5` with
a primitive `87`-th root of unity. -/
theorem example_4_4_1_root_exists :
    ∃ α : (X ^ 87 - 1 : (ZMod 5)[X]).SplittingField,
      IsPrimitiveRoot α 87 ∧ α ^ 87 = 1 := by
  obtain ⟨α, hα, hαn⟩ := cast_splitting_root
    (by rw [orderOf_one, one_mul] : orderOf (1 : (ZMod 5)ˣ) * 87 = 87)
    (exists_isPrimitiveRoot_pow_eq_unit (ZMod 5) (n := 87) (by rw [ZMod.card]; decide) 1)
  exact ⟨α, hα, by simpa using hαn⟩

/-- Table 1 (Example 5.4(1)): assuming `22 ≤ d(C₁)`, `23 ≤ d(C₂)`, and `24 ≤ d(C₃)`, shortening
produces `[87 - i₁, 44 - i₁, ≥ 22]_5` (`i₁ ≤ 2`), `[87 - i₂, 43 - i₂, ≥ 23]_5` (`i₂ ≤ 7`), and
`[87 - i₃, 42 - i₃, ≥ 24]_5` (`i₃ ≤ 6`). -/
theorem example_4_4_1_table_T1_shorten {K : Type*} [Field K] [Algebra (ZMod 5) K]
    {α : K} (hα : IsPrimitiveRoot α 87)
    (hd₁ : 22 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
        cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4) :
        Set (Fin 87 → ZMod 5)).hammingMinDist)
    (hd₂ : 23 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
        cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29) :
        Set (Fin 87 → ZMod 5)).hammingMinDist)
    (hd₃ : 24 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
        cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
        cyclotomicCosetMod 5 87 29) :
        Set (Fin 87 → ZMod 5)).hammingMinDist) :
    (∀ i₁ ≤ 2, ∃ E : LinearCode (ZMod 5) (Fin (87 - i₁)),
      Module.finrank (ZMod 5) E = 44 - i₁ ∧
      22 ≤ (E : Set (Fin (87 - i₁) → ZMod 5)).hammingMinDist) ∧
    (∀ i₂ ≤ 7, ∃ E : LinearCode (ZMod 5) (Fin (87 - i₂)),
      Module.finrank (ZMod 5) E = 43 - i₂ ∧
      23 ≤ (E : Set (Fin (87 - i₂) → ZMod 5)).hammingMinDist) ∧
    (∀ i₃ ≤ 6, ∃ E : LinearCode (ZMod 5) (Fin (87 - i₃)),
      Module.finrank (ZMod 5) E = 42 - i₃ ∧
      24 ≤ (E : Set (Fin (87 - i₃) → ZMod 5)).hammingMinDist) := by
  set C₁ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
    (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4)
  set C₂ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
    (cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
      cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29)
  set C₃ := constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
    (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
      cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
      cyclotomicCosetMod 5 87 29)
  have hst := example_4_4_1_codes_structure hα
  have hk₁ : Module.finrank (ZMod 5) C₁ = 44 := hst.2.2.2.1
  have hk₂ : Module.finrank (ZMod 5) C₂ = 43 := hst.2.2.2.2.1
  have hk₃ : Module.finrank (ZMod 5) C₃ = 42 := hst.2.2.2.2.2.1
  refine ⟨fun i₁ hi₁ ↦ ?_, fun i₂ hi₂ ↦ ?_, fun i₃ hi₃ ↦ ?_⟩
  · obtain ⟨E, h1, h2⟩ := exists_shorten_parameters C₁ (i := i₁) (by omega)
    exact ⟨E, h1.trans (by rw [hk₁]), hd₁.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_shorten_parameters C₂ (i := i₂) (by omega)
    exact ⟨E, h1.trans (by rw [hk₂]), hd₂.trans h2⟩
  · obtain ⟨E, h1, h2⟩ := exists_shorten_parameters C₃ (i := i₃) (by omega)
    exact ⟨E, h1.trans (by rw [hk₃]), hd₃.trans h2⟩

/-- Table 1 (Example 5.4(1) Construction X): assuming `22 ≤ d(C₁)`, `23 ≤ d(C₂)`, and
`24 ≤ d(C₃)`, Construction X on `(C₂, C₃, ⊤ : Fin 1)` gives `[88, 43, ≥ 24]_5`, and Construction X
on `(C₁, C₃, singleParityCheckCode (ZMod 5) (Fin 3))` gives `[90, 44, ≥ 24]_5`. -/
theorem example_4_4_1_constructionX {K : Type*} [Field K] [Algebra (ZMod 5) K]
    {α : K} (hα : IsPrimitiveRoot α 87)
    (hd₁ : 22 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
        cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4) :
        Set (Fin 87 → ZMod 5)).hammingMinDist)
    (hd₂ : 23 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
        cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29) :
        Set (Fin 87 → ZMod 5)).hammingMinDist)
    (hd₃ : 24 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
        cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4 ∪
        cyclotomicCosetMod 5 87 29) :
        Set (Fin 87 → ZMod 5)).hammingMinDist) :
    (∃ E : LinearCode (ZMod 5) (Fin 88), Module.finrank (ZMod 5) E = 43 ∧
      24 ≤ (E : Set (Fin 88 → ZMod 5)).hammingMinDist) ∧
    (∃ E : LinearCode (ZMod 5) (Fin 90), Module.finrank (ZMod 5) E = 44 ∧
      24 ≤ (E : Set (Fin 90 → ZMod 5)).hammingMinDist) := by
  have hst := example_4_4_1_codes_structure hα
  have hk₁ : Module.finrank (ZMod 5) _ = 44 := hst.2.2.2.1
  have hk₂ : Module.finrank (ZMod 5) _ = 43 := hst.2.2.2.2.1
  have hk₃ : Module.finrank (ZMod 5) _ = 42 := hst.2.2.2.2.2.1
  have h32 : _ < _ := hst.2.2.2.2.2.2.1
  have h31 : _ < _ := hst.2.2.2.2.2.2.2.1
  have hC₁ : constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 0 ∪ cyclotomicCosetMod 5 87 2 ∪
        cyclotomicCosetMod 5 87 3 ∪ cyclotomicCosetMod 5 87 4) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hk₁; omega
  have hC₂ : constacyclicCodeOfDefiningSet (F := ZMod 5) 87 α
      (cyclotomicCosetMod 5 87 2 ∪ cyclotomicCosetMod 5 87 3 ∪
        cyclotomicCosetMod 5 87 4 ∪ cyclotomicCosetMod 5 87 29) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hk₂; omega
  constructor
  · obtain ⟨E, hEdim, hEd⟩ := exists_constructionX_code
      (C₃ := (⊤ : LinearCode (ZMod 5) (Fin 1))) h32.le hC₂
      (by rw [hk₂, hk₃, finrank_top, Module.finrank_fin_fun])
    rw [TauCeti.hammingMinDist_top] at hEd
    exact ⟨E, hEdim.trans hk₂, (by omega : 24 ≤ min _ (_ + 1)).trans hEd⟩
  · obtain ⟨E, hEdim, hEd⟩ := exists_constructionX_code
      (C₃ := singleParityCheckCode (ZMod 5) (Fin 3)) h31.le hC₁
      (by rw [hk₁, hk₃, TauCeti.finrank_singleParityCheckCode, Fintype.card_fin])
    rw [TauCeti.hammingMinDist_singleParityCheckCode (by simp)] at hEd
    exact ⟨E, hEdim.trans hk₁, (by omega : 24 ≤ min _ (_ + 2)).trans hEd⟩

/-- Equivalence-graph reduction for Example 5.4(2): cyclic codes of length `101` over `ZMod 5`
are monomially equivalent to `2`-, `3`-, and `4`-constacyclic codes. -/
theorem example_4_4_2_equiv :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 101 1 zmod5Two ∧
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 101 1 zmod5Three ∧
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 101 1 zmod5Four :=
  have h12 := equivGraph_F5_one_two (n := 101) (by decide) (by decide) (by decide)
  ⟨h12, h12.trans (equivGraph_F5_two_three (n := 101) (by decide) (by decide)),
    equivGraph_F5_one_four (n := 101) (by decide) (by decide) (by decide)⟩

/-- Cyclotomic cosets `Z(0)` and `Z(1)` modulo `101` over `F_5` (`q = 5`) and cardinality `26` of
their union `Z(0) ∪ Z(1)`. -/
theorem example_4_4_2_cosets :
    cyclotomicCosetMod 5 101 0 = [0].toFinset ∧
    cyclotomicCosetMod 5 101 1 =
      [1, 5, 25, 24, 19, 95, 71, 52, 58, 88, 36, 79, 92, 56, 78, 87, 31, 54,
        68, 37, 84, 16, 80, 97, 81].toFinset ∧
    (cyclotomicCosetMod 5 101 0).card = 1 ∧
    (cyclotomicCosetMod 5 101 1).card = 25 ∧
    (cyclotomicCosetMod 5 101 0 ∪ cyclotomicCosetMod 5 101 1).card = 26 := by
  have h0 : cyclotomicCosetMod 5 101 0 = [0].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have h1 : cyclotomicCosetMod 5 101 1 =
      [1, 5, 25, 24, 19, 95, 71, 52, 58, 88, 36, 79, 92, 56, 78, 87, 31, 54,
        68, 37, 84, 16, 80, 97, 81].toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) (by decide) (by decide)
  have hc0 : (cyclotomicCosetMod 5 101 0).card = 1 := by
    rw [h0, List.toFinset_card_of_nodup (by decide)]; rfl
  have hc1 : (cyclotomicCosetMod 5 101 1).card = 25 := by
    rw [h1, List.toFinset_card_of_nodup (by decide)]; rfl
  refine ⟨h0, h1, hc0, hc1, ?_⟩
  rw [h0, h1, ← List.toFinset_append, List.toFinset_card_of_nodup (by decide)]; decide

/-- Algebraic structure of the Example 5.4(2) cyclic code `C` of length `101` over `ZMod 5` with
defining set `Z(0) ∪ Z(1)`: `C` is cyclic and has exact dimension `75`. -/
theorem example_4_4_2_code_structure {K : Type*} [Field K] [Algebra (ZMod 5) K]
    {α : K} (hα : IsPrimitiveRoot α 101) :
    let A := cyclotomicCosetMod 5 101 0 ∪ cyclotomicCosetMod 5 101 1
    let C := constacyclicCodeOfDefiningSet (F := ZMod 5) 101 α A
    IsConstacyclicCode (1 : (ZMod 5)ˣ) C ∧ Module.finrank (ZMod 5) C = 75 := by
  obtain ⟨h0, h1, _, _, hc⟩ := example_4_4_2_cosets
  have hA : cyclotomicCosetMod 5 101 0 ∪ cyclotomicCosetMod 5 101 1 =
      ([0] ++ [1, 5, 25, 24, 19, 95, 71, 52, 58, 88, 36, 79, 92, 56, 78, 87, 31, 54,
        68, 37, 84, 16, 80, 97, 81]).toFinset := by
    rw [h0, h1, List.toFinset_append]
  exact cyclic_code_structure_of_list hα hA hc (ZMod.card 5) (by decide) (by decide)

/-- Splitting-field non-vacuity witness for Example 5.4(2): `X ^ 101 - 1` splits over `ZMod 5`
with a primitive `101`-st root of unity. -/
theorem example_4_4_2_root_exists :
    ∃ α : (X ^ 101 - 1 : (ZMod 5)[X]).SplittingField,
      IsPrimitiveRoot α 101 ∧ α ^ 101 = 1 := by
  obtain ⟨α, hα, hαn⟩ := cast_splitting_root
    (by rw [orderOf_one, one_mul] : orderOf (1 : (ZMod 5)ˣ) * 101 = 101)
    (exists_isPrimitiveRoot_pow_eq_unit (ZMod 5) (n := 101) (by rw [ZMod.card]; decide) 1)
  exact ⟨α, hα, by simpa using hαn⟩

/-- Table 1 (Example 5.4(2)): assuming `13 ≤ d(C)`, shortening produces
`[101 - i, 75 - i, ≥ 13]_5` linear codes for all `0 ≤ i ≤ 22`. -/
theorem example_4_4_2_table_T1_shorten {K : Type*} [Field K] [Algebra (ZMod 5) K]
    {α : K} (hα : IsPrimitiveRoot α 101)
    (hd : 13 ≤ (constacyclicCodeOfDefiningSet (F := ZMod 5) 101 α
      (cyclotomicCosetMod 5 101 0 ∪ cyclotomicCosetMod 5 101 1) :
        Set (Fin 101 → ZMod 5)).hammingMinDist) :
    ∀ i ≤ 22, ∃ E : LinearCode (ZMod 5) (Fin (101 - i)),
      Module.finrank (ZMod 5) E = 75 - i ∧
      13 ≤ (E : Set (Fin (101 - i) → ZMod 5)).hammingMinDist := by
  intro i hi
  set C := constacyclicCodeOfDefiningSet (F := ZMod 5) 101 α
    (cyclotomicCosetMod 5 101 0 ∪ cyclotomicCosetMod 5 101 1)
  have hdim : Module.finrank (ZMod 5) C = 75 := (example_4_4_2_code_structure hα).2
  obtain ⟨E, hEdim, hEd⟩ := exists_shorten_parameters C (i := i) (by omega)
  exact ⟨E, hEdim.trans (by rw [hdim]), hd.trans hEd⟩

end Example44

end Papers.arxiv_2403_04600
