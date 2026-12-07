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

public import Papers.arxiv_2403_04600.DefiningSets
public import Papers.arxiv_2403_04600.SmallFields
public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

import Papers.arxiv_2403_04600.Constructions
import Papers.arxiv_2403_04600.F4PolyWitness
import Papers.arxiv_2403_04600.QuantumBridge
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Tactic.FinCases

/-!
# Section 5 Concrete Code Constructions: Examples 5.5–5.6 and Tables 1–2

Formalization of Examples 5.5 and 5.6 and their corresponding rows in Tables 1 and 2
from Section 5 of Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi
(`arXiv:2403.04600v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) (the Lean declaration prefixes `example_4_5_*` and `example_4_6_*` are retained):

1. **Example 5.5 and Table 1 (lines 941–947)** over $\mathbb{F}_7$ (`ZMod 7`):
   - Part `(1)` (`n = 57`): cyclic codes `[57, 45, 7]_7` and `[57, 44, 8]_7` and Construction X
     code `[58, 45, ≥ 8]_7`.
   - Part `(2)` (`n = 58`): cyclic codes `[58, 44, 8]_7`, `[58, 43, 9]_7`, `[58, 43, 9]_7`, and
     `[58, 42, 10]_7`, Construction X code `[59, 44, ≥ 9]_7`, and repaired Construction XX code
     `[60, 44, ≥ 10]_7`.
   - Part `(3)` (`n = 74`): cyclic codes `[74, 38, 20]_7`, `[74, 37, 21]_7`, `[74, 37, 21]_7`,
     and `[74, 36, 22]_7`, and repaired Construction XX code `[76, 38, ≥ 22]_7`.
2. **Example 5.6, Table 1 (lines 930, 932), and Table 2 (lines 1006–1008)**
   over $\mathbb{F}_4$ (`GaloisField 2 2`):
   - Part `(1)` (`n = 111`, $\omega$-constacyclic): Hermitian dual-containing `[111, 57, 25]_4`
     code `C`, exact Hermitian dual `[111, 54, d]_4` with `Even d ∧ 26 ≤ d ∧ d ≤ 28`, shortened
     `[110, 56, ≥ 25]_4` code, Calderbank–Rains–Shor–Sloane binary quantum code
     `[[111, 3, ≥ 25]]_2`, and Dastbasteh–Lisoněk Hermitian self-dual `[114, 57, ≥ 26]_4` code
     with binary quantum code `[[114, 0, ≥ 26]]_2`.
   - Part `(2)` (`n = 183`, $\omega$-constacyclic): Hermitian dual-containing `[183, 153, ≥ 11]_4`
     code and binary quantum code `[[183, 123, ≥ 11]]_2`.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 5: Example 5.5 (lines 871–909), Table 1 (lines 930, 932,
  941–947), Example 5.6 (lines 958–994), and Table 2 (lines 1006–1008).

## Formalization Notes

* Construction XX distance formula (lines 852–863, `arXiv:2403.04600v1`): Examples 5.5(2) and
  5.5(3) use symmetric subcode distances and $D_1 = D_2 = [1,1,1]_7$, so both the `[60, 44, ≥ 10]_7`
  and `[76, 38, ≥ 22]_7` bounds follow unconditionally from the sharp repaired theorem
  `exists_constructionXX_code_repaired`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Polynomial TauCeti CodingTheory QuantumCode _root_.Matrix
open scoped Papers.arxiv_2403_04600

/-! ### Private list-certificate, algebraic-structure, and construction helpers -/

section ExamplesBHelpers

private local instance instFactPrimeTwoExamplesB : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma card_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 :=
  GaloisField.card 2 2 (by decide)

private lemma subset_rootSetMod_of_list {L : List ℕ} {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hlt : L.all (fun x ↦ decide (x < t * n)) = true)
    (hmod : L.all (fun x ↦ decide (x % t = 1 % t)) = true) :
    L.toFinset ⊆ constacyclicRootSetMod t n := fun s hs ↦
  (mem_constacyclicRootSetMod ht hn).mpr
    ⟨of_decide_eq_true (List.all_eq_true.mp hlt s (List.mem_toFinset.mp hs)),
     of_decide_eq_true (List.all_eq_true.mp hmod s (List.mem_toFinset.mp hs))⟩

private lemma all_add_two_mul_mod_ne_zero {L₁ L₂ : List ℕ} {N : ℕ}
    (h : (L₁.all fun s ↦ L₂.all fun a₀ ↦ decide ((s + 2 * a₀) % N ≠ 0)) = true) :
    ∀ s ∈ L₁.toFinset, ∀ a₀ ∈ L₂.toFinset, (s + 2 * a₀) % N ≠ 0 := fun s hs a₀ ha₀ ↦
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h s (List.mem_toFinset.mp hs)) a₀ (List.mem_toFinset.mp ha₀))

private lemma closed_union {q N : ℕ} {A B : Finset ℕ}
    (hA : ∀ s ∈ A, (s * q) % N ∈ A) (hB : ∀ s ∈ B, (s * q) % N ∈ B) :
    ∀ s ∈ A ∪ B, (s * q) % N ∈ A ∪ B := fun s hs ↦
  (Finset.mem_union.mp hs).elim
    (fun h ↦ Finset.mem_union_left B (hA s h)) (fun h ↦ Finset.mem_union_right A (hB s h))

private lemma union4_lt {q N a b c d : ℕ} [NeZero N] :
    ∀ s ∈ cyclotomicCosetMod q N a ∪ cyclotomicCosetMod q N b ∪
      cyclotomicCosetMod q N c ∪ cyclotomicCosetMod q N d, s < N := fun _ hs ↦ by
  simp only [Finset.mem_union] at hs
  rcases hs with ((h | h) | h) | h <;> exact mem_cyclotomicCosetMod_lt h

private lemma union4_closed {q N a b c d : ℕ} [NeZero N] :
    ∀ s ∈ cyclotomicCosetMod q N a ∪ cyclotomicCosetMod q N b ∪
      cyclotomicCosetMod q N c ∪ cyclotomicCosetMod q N d,
      (s * q) % N ∈ cyclotomicCosetMod q N a ∪ cyclotomicCosetMod q N b ∪
        cyclotomicCosetMod q N c ∪ cyclotomicCosetMod q N d :=
  closed_union (closed_union (closed_union (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod)
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod))
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod))
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod)

private lemma ssubset_of_subset_of_card_lt {α : Type*} {A B : Finset α}
    (hsub : A ⊆ B) (hcard : A.card < B.card) : A ⊂ B :=
  Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hcard; exact hcard.false⟩

private lemma union_coset_lt {q N : ℕ} [NeZero N] {A : Finset ℕ}
    (hA : ∀ s ∈ A, s < N) (s₀ : ℕ) : ∀ s ∈ A ∪ cyclotomicCosetMod q N s₀, s < N :=
  fun s h ↦ (Finset.mem_union.mp h).elim (hA s) mem_cyclotomicCosetMod_lt

private lemma coset_union_lt {q N : ℕ} [NeZero N] (s₀ : ℕ) {B : Finset ℕ}
    (hB : ∀ s ∈ B, s < N) : ∀ s ∈ cyclotomicCosetMod q N s₀ ∪ B, s < N :=
  fun s h ↦ (Finset.mem_union.mp h).elim mem_cyclotomicCosetMod_lt (hB s)

private lemma cyclic_roots_one {K : Type*} [Field K] [Algebra (ZMod 7) K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) (A : Finset ℕ) :
    ∀ s ∈ A, (α ^ s) ^ n = algebraMap (ZMod 7) K ((1 : (ZMod 7)ˣ) : ZMod 7) := fun s _ ↦ by
  rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, Units.val_one, map_one]

private lemma exists_splitting_root_of_eq {F : Type*} [Field F] [Fintype F] {n t N : ℕ}
    [NeZero n] (hcop : Nat.Coprime n (Fintype.card F)) (a : Fˣ) (ht : orderOf a = t)
    (hN : t * n = N) :
    ∃ α : (X ^ N - 1 : F[X]).SplittingField,
      IsPrimitiveRoot α N ∧ α ^ n = algebraMap F _ (a : F) := by
  subst hN; subst ht; exact exists_isPrimitiveRoot_pow_eq_unit F hcop a

private lemma exists_gf4_splitting_root {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n N : ℕ} [NeZero n]
    (hcop : Nat.Coprime n 4) (hN : 3 * n = N) :
    ∃ α : (X ^ N - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α N ∧ α ^ n = algebraMap (GaloisField 2 2) _ (ω : GaloisField 2 2) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_galoisField_two_two]
  exact exists_splitting_root_of_eq (hcard ▸ hcop) ω
    (orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω) hN

private lemma exists_zmod7_splitting_root {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 7) :
    ∃ α : (X ^ n - 1 : (ZMod 7)[X]).SplittingField, IsPrimitiveRoot α n :=
  (exists_splitting_root_of_eq (by rw [ZMod.card]; exact hcop)
    (1 : (ZMod 7)ˣ) orderOf_one (one_mul n)).imp fun _ h ↦ h.1

private lemma cyclic_zmod7_basic {K : Type*} [Field K] [Algebra (ZMod 7) K] {n k : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {A : Finset ℕ} (hk : A.card = k)
    (hlt : ∀ s ∈ A, s < n) (hcl : ∀ s ∈ A, (s * 7) % n ∈ A) :
    IsCyclicCode (constacyclicCodeOfDefiningSet (F := ZMod 7) n α A) ∧
      Module.finrank (ZMod 7) (constacyclicCodeOfDefiningSet (F := ZMod 7) n α A) = n - k := by
  have hr := cyclic_roots_one hα A
  have hcl' : ∀ s ∈ A, (s * Fintype.card (ZMod 7)) % n ∈ A := by rwa [ZMod.card]
  exact ⟨isConstacyclicCode_one_iff_isCyclicCode.mp
      (isConstacyclicCode_constacyclicCodeOfDefiningSet hr),
    (finrank_constacyclicCodeOfDefiningSet hα hlt hcl' hr).trans (by rw [hk])⟩

private lemma cyclic_zmod7_strictAnti {K : Type*} [Field K] [Algebra (ZMod 7) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {A B : Finset ℕ} (hsub : A ⊂ B)
    (hBn : B.card ≤ n) (hltA : ∀ s ∈ A, s < n) (hltB : ∀ s ∈ B, s < n)
    (hclA : ∀ s ∈ A, (s * 7) % n ∈ A) (hclB : ∀ s ∈ B, (s * 7) % n ∈ B) :
    constacyclicCodeOfDefiningSet (F := ZMod 7) n α B <
      constacyclicCodeOfDefiningSet (F := ZMod 7) n α A := by
  rw [← ZMod.card 7] at hclA hclB
  exact constacyclicCodeOfDefiningSet_strictAnti hα hsub hBn hltA hltB hclA hclB
    (cyclic_roots_one hα A) (cyclic_roots_one hα B)

private lemma cyclic_zmod7_diamond {K : Type*} [Field K] [Algebra (ZMod 7) K]
    {n k₁ k₂ k₃ k₄ : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {A₁ A₂ A₃ A₄ : Finset ℕ} (hc1 : A₁.card = k₁) (hc2 : A₂.card = k₂)
    (hc3 : A₃.card = k₃) (hc4 : A₄.card = k₄) (h2n : A₂.card ≤ n) (h3n : A₃.card ≤ n)
    (h4n : A₄.card ≤ n) (h12 : A₁ ⊂ A₂) (h13 : A₁ ⊂ A₃) (h24 : A₂ ⊂ A₄)
    (h34 : A₃ ⊂ A₄) (hun : A₂ ∪ A₃ = A₄) (hlt1 : ∀ s ∈ A₁, s < n)
    (hlt2 : ∀ s ∈ A₂, s < n) (hlt3 : ∀ s ∈ A₃, s < n) (hlt4 : ∀ s ∈ A₄, s < n)
    (hcl1 : ∀ s ∈ A₁, (s * 7) % n ∈ A₁) (hcl2 : ∀ s ∈ A₂, (s * 7) % n ∈ A₂)
    (hcl3 : ∀ s ∈ A₃, (s * 7) % n ∈ A₃) (hcl4 : ∀ s ∈ A₄, (s * 7) % n ∈ A₄) :
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) n α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) n α A₂
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 7) n α A₃
    let C₄ := constacyclicCodeOfDefiningSet (F := ZMod 7) n α A₄
    IsCyclicCode C₁ ∧ IsCyclicCode C₂ ∧ IsCyclicCode C₃ ∧ IsCyclicCode C₄ ∧
      Module.finrank (ZMod 7) C₁ = n - k₁ ∧ Module.finrank (ZMod 7) C₂ = n - k₂ ∧
      Module.finrank (ZMod 7) C₃ = n - k₃ ∧ Module.finrank (ZMod 7) C₄ = n - k₄ ∧
      C₄ < C₂ ∧ C₂ < C₁ ∧ C₄ < C₃ ∧ C₃ < C₁ ∧ C₄ = C₂ ⊓ C₃ := by
  have b1 := cyclic_zmod7_basic hα hc1 hlt1 hcl1
  have b2 := cyclic_zmod7_basic hα hc2 hlt2 hcl2
  have b3 := cyclic_zmod7_basic hα hc3 hlt3 hcl3
  have b4 := cyclic_zmod7_basic hα hc4 hlt4 hcl4
  exact ⟨b1.1, b2.1, b3.1, b4.1, b1.2, b2.2, b3.2, b4.2,
    cyclic_zmod7_strictAnti hα h24 h4n hlt2 hlt4 hcl2 hcl4,
    cyclic_zmod7_strictAnti hα h12 h2n hlt1 hlt2 hcl1 hcl2,
    cyclic_zmod7_strictAnti hα h34 h4n hlt3 hlt4 hcl3 hcl4,
    cyclic_zmod7_strictAnti hα h13 h3n hlt1 hlt3 hcl1 hcl3,
    ((constacyclicCodeOfDefiningSet_inf n α A₂ A₃).trans (by rw [hun])).symm⟩

private lemma gf4_omega_roots {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n N : ℕ} (hn : 0 < n) (hN : 3 * n = N)
    {α : K} (hαn : α ^ n = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    {A : Finset ℕ} (hsub : A ⊆ constacyclicRootSetMod 3 n) (hcl : ∀ s ∈ A, (s * 4) % N ∈ A) :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    (∀ s ∈ A, s < N) ∧ (∀ s ∈ A, (s * Fintype.card (GaloisField 2 2)) % N ∈ A) ∧
      (∀ s ∈ A, (α ^ s) ^ n = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hq4]; norm_num
  have hord := orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω
  exact ⟨fun s hs ↦ hN ▸ ((mem_constacyclicRootSetMod (by decide : 0 < 3) hn).mp (hsub hs)).1,
    by simpa [hcard] using hcl,
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn
      (hord ▸ ((mem_constacyclicRootSetMod (by decide : 0 < 3) hn).mp (hsub hs)).2)⟩

private lemma gf4_omega_code_basic {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n N k : ℕ} [NeZero n] [NeZero N]
    (hn : 0 < n) (hN : 3 * n = N) {α : K} (hα : IsPrimitiveRoot α N)
    (hαn : α ^ n = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    {A : Finset ℕ} (hk : A.card = k) (hsub : A ⊆ constacyclicRootSetMod 3 n)
    (hcl : ∀ s ∈ A, (s * 4) % N ∈ A) :
    IsConstacyclicCode ω (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) ∧
      Module.finrank (GaloisField 2 2)
        (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) = n - k := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨hlt, hcl', hr⟩ := gf4_omega_roots hq4 hω hn hN hαn hsub hcl
  exact ⟨isConstacyclicCode_constacyclicCodeOfDefiningSet hr,
    (finrank_constacyclicCodeOfDefiningSet hα hlt hcl' hr).trans (by rw [hk])⟩

private lemma gf4_omega_strictAnti {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n N : ℕ} [NeZero n] [NeZero N]
    (hn : 0 < n) (hN : 3 * n = N) {α : K} (hα : IsPrimitiveRoot α N)
    (hαn : α ^ n = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    {A B : Finset ℕ} (hsub : A ⊂ B) (hBn : B.card ≤ n)
    (hsubA : A ⊆ constacyclicRootSetMod 3 n) (hsubB : B ⊆ constacyclicRootSetMod 3 n)
    (hclA : ∀ s ∈ A, (s * 4) % N ∈ A) (hclB : ∀ s ∈ B, (s * 4) % N ∈ B) :
    constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α B <
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨hltA, hclA', hrA⟩ := gf4_omega_roots hq4 hω hn hN hαn hsubA hclA
  obtain ⟨hltB, hclB', hrB⟩ := gf4_omega_roots hq4 hω hn hN hαn hsubB hclB
  exact constacyclicCodeOfDefiningSet_strictAnti hα hsub hBn hltA hltB hclA' hclB' hrA hrB

private lemma exists_constructionX_top_one {F : Type*} [Field F] [DecidableEq F] {n k₁ d : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hsub : C₂ ≤ C₁) (hk₁ : Module.finrank F C₁ = k₁)
    (hk₂ : Module.finrank F C₂ = k₁ - 1) (hk₁_pos : 0 < k₁)
    (hd : d ≤ min (C₂ : Set (Fin n → F)).hammingMinDist
      ((C₁ : Set (Fin n → F)).hammingMinDist + 1)) :
    ∃ E : LinearCode F (Fin (n + 1)),
      Module.finrank F E = k₁ ∧ d ≤ (E : Set (Fin (n + 1) → F)).hammingMinDist := by
  have hC1_ne : C₁ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hk₁; omega
  obtain ⟨E, hEd, hEm⟩ := exists_constructionX_code
    (C₃ := (⊤ : LinearCode F (Fin 1))) hsub hC1_ne
    (by rw [finrank_top, Module.finrank_fin_fun]; omega)
  rw [TauCeti.hammingMinDist_top] at hEm
  exact ⟨E, hEd.trans hk₁, hd.trans hEm⟩

private lemma exists_constructionXX_top_one {F : Type*} [Field F] [DecidableEq F] {n k₁ d : ℕ}
    {C₁ C₂ C₃ C₄ : LinearCode F (Fin n)} (h21 : C₂ ≤ C₁) (h31 : C₃ ≤ C₁) (hinf : C₄ = C₂ ⊓ C₃)
    (hk₁ : Module.finrank F C₁ = k₁) (hk₂ : Module.finrank F C₂ = k₁ - 1)
    (hk₃ : Module.finrank F C₃ = k₁ - 1) (hk₁_pos : 0 < k₁)
    (hd : d ≤ min (C₄ : Set (Fin n → F)).hammingMinDist
      (min ((C₂ : Set (Fin n → F)).hammingMinDist + 1)
        (min ((C₃ : Set (Fin n → F)).hammingMinDist + 1)
          ((C₁ : Set (Fin n → F)).hammingMinDist + 1 + 1)))) :
    ∃ E : LinearCode F (Fin (n + 2)),
      Module.finrank F E = k₁ ∧ d ≤ (E : Set (Fin (n + 2) → F)).hammingMinDist := by
  have hC1_ne : C₁ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hk₁; omega
  obtain ⟨E, hEd, hEm⟩ := exists_constructionXX_code_repaired
    (D₁ := (⊤ : LinearCode F (Fin 1))) (D₂ := (⊤ : LinearCode F (Fin 1)))
    h21 h31 hC1_ne (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    (by rw [finrank_top, Module.finrank_fin_fun]; omega)
  rw [← hinf, TauCeti.hammingMinDist_top] at hEm
  exact ⟨E, hEd.trans hk₁, hd.trans hEm⟩

private lemma even_hammingMinDist_of_isHermitianSelfOrthogonal
    {n : ℕ} (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2)
    {D : LinearCode (GaloisField 2 2) (Fin n)} (hD : D ≠ ⊥)
    (hso : Submodule.IsHermitianSelfOrthogonal 2 hq4 D) :
    let _ := Classical.decEq (GaloisField 2 2)
    Even (D : Set (Fin n → GaloisField 2 2)).hammingMinDist := by
  intro _
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨w, hwD, _, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    fun h ↦ hD (Submodule.toAddSubgroup_injective h)
  have hself0 := (Submodule.isHermitianSelfOrthogonal_iff hq4).mp hso w hwD w hwD
  have hsum : hermitianInner 2 w w = (hammingNorm w : GaloisField 2 2) := by
    rw [hermitianInner_def, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · have h3 := FiniteField.pow_card_sub_one_eq_one (w i) hwi
      rw [show Fintype.card (GaloisField 2 2) = 4 by
        rw [← Nat.card_eq_fintype_card, hq4]; decide] at h3
      simpa [hwi, pow_succ] using h3
  exact hw_wt ▸ even_iff_two_dvd.mpr
    ((CharP.cast_eq_zero_iff (GaloisField 2 2) 2 (hammingNorm w)).mp (hsum ▸ hself0))

end ExamplesBHelpers

/-! ### 1. Example 5.5 and Table 1 (lines 941–947) over `F_7` -/

section Example45

/-! #### Part (1): `n = 57`, Construction X `[58, 45, 8]_7` -/

private def l451A1 : List ℕ := [1, 7, 49] ++ [5, 35, 17] ++ [12, 27, 18] ++ [22, 40, 52]
private def l451A2 : List ℕ := [0] ++ l451A1

/-- Example 5.5(1) coset cardinalities and defining-set inclusion (`q = 7, N = 57`). -/
theorem example_4_5_1_cosets :
    (cyclotomicCosetMod 7 57 0).card = 1 ∧
    (cyclotomicCosetMod 7 57 1).card = 3 ∧
    (cyclotomicCosetMod 7 57 5).card = 3 ∧
    (cyclotomicCosetMod 7 57 12).card = 3 ∧
    (cyclotomicCosetMod 7 57 22).card = 3 ∧
    let A₁ := cyclotomicCosetMod 7 57 1 ∪ cyclotomicCosetMod 7 57 5 ∪
      cyclotomicCosetMod 7 57 12 ∪ cyclotomicCosetMod 7 57 22
    let A₂ := cyclotomicCosetMod 7 57 0 ∪ A₁
    A₁.card = 12 ∧ A₂.card = 13 ∧ A₁ ⊂ A₂ := by
  have h0 : cyclotomicCosetMod 7 57 0 = ([0] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h1 : cyclotomicCosetMod 7 57 1 = ([1, 7, 49] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h5 : cyclotomicCosetMod 7 57 5 = ([5, 35, 17] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h12 : cyclotomicCosetMod 7 57 12 = ([12, 27, 18] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h22 : cyclotomicCosetMod 7 57 22 = ([22, 40, 52] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  dsimp only
  have hA1_eq :
      cyclotomicCosetMod 7 57 1 ∪ cyclotomicCosetMod 7 57 5 ∪
          cyclotomicCosetMod 7 57 12 ∪ cyclotomicCosetMod 7 57 22 = l451A1.toFinset := by
    rw [h1, h5, h12, h22]; simp only [l451A1, List.toFinset_append, Finset.union_assoc]
  have hA2_eq :
      cyclotomicCosetMod 7 57 0 ∪ (cyclotomicCosetMod 7 57 1 ∪ cyclotomicCosetMod 7 57 5 ∪
          cyclotomicCosetMod 7 57 12 ∪ cyclotomicCosetMod 7 57 22) = l451A2.toFinset := by
    rw [h0, hA1_eq]; simp only [l451A2, List.toFinset_append]
  have hc1 : l451A1.toFinset.card = 12 := List.toFinset_card_of_nodup (by decide : l451A1.Nodup)
  have hc2 : l451A2.toFinset.card = 13 := List.toFinset_card_of_nodup (by decide : l451A2.Nodup)
  refine ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h5]; decide, by rw [h12]; decide,
    by rw [h22]; decide, hA1_eq ▸ hc1, hA2_eq ▸ hc2,
    ssubset_of_subset_of_card_lt Finset.subset_union_right
      (by rw [hA2_eq, hA1_eq, hc1, hc2]; decide)⟩

/-- Example 5.5(1) code structure: `C₁` (`[57, 45]_7`) and `C₂` (`[57, 44]_7`) are cyclic codes
with `C₂ < C₁`. -/
theorem example_4_5_1_codes_structure {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 57) :
    let A₁ := cyclotomicCosetMod 7 57 1 ∪ cyclotomicCosetMod 7 57 5 ∪
      cyclotomicCosetMod 7 57 12 ∪ cyclotomicCosetMod 7 57 22
    let A₂ := cyclotomicCosetMod 7 57 0 ∪ A₁
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 57 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 57 α A₂
    IsCyclicCode C₁ ∧ IsCyclicCode C₂ ∧
      Module.finrank (ZMod 7) C₁ = 45 ∧ Module.finrank (ZMod 7) C₂ = 44 ∧ C₂ < C₁ := by
  dsimp only
  obtain ⟨_, _, _, _, _, hA1c, hA2c, hsub⟩ := example_4_5_1_cosets
  have hlt1 := union4_lt (q := 7) (N := 57) (a := 1) (b := 5) (c := 12) (d := 22)
  have hlt2 : ∀ s ∈ cyclotomicCosetMod 7 57 0 ∪ _, s < 57 := fun s hs ↦
    (Finset.mem_union.mp hs).elim mem_cyclotomicCosetMod_lt (hlt1 s)
  have hcl1 := union4_closed (q := 7) (N := 57) (a := 1) (b := 5) (c := 12) (d := 22)
  have hcl2 := closed_union
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod (q := 7) (N := 57) (s := 0)) hcl1
  have b1 := cyclic_zmod7_basic hα hA1c hlt1 hcl1
  have b2 := cyclic_zmod7_basic hα hA2c hlt2 hcl2
  exact ⟨b1.1, b2.1, b1.2, b2.2,
    cyclic_zmod7_strictAnti hα hsub (by rw [hA2c]; decide) hlt1 hlt2 hcl1 hcl2⟩

/-- Existence of a primitive `57`-th root of unity over `ZMod 7` (Example 5.5(1)). -/
theorem example_4_5_1_root_exists :
    ∃ α : (X ^ 57 - 1 : (ZMod 7)[X]).SplittingField, IsPrimitiveRoot α 57 :=
  exists_zmod7_splitting_root (by decide)

/-- Example 5.5(1) and Table 1 (line 941): applying Construction X to `(C₁, C₂, [1, 1, 1]_7)`
with `7 ≤ d(C₁)` and `8 ≤ d(C₂)` yields a `[58, 45, ≥ 8]_7` linear code. -/
theorem example_4_5_1_constructionX {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 57) :
    let A₁ := cyclotomicCosetMod 7 57 1 ∪ cyclotomicCosetMod 7 57 5 ∪
      cyclotomicCosetMod 7 57 12 ∪ cyclotomicCosetMod 7 57 22
    let A₂ := cyclotomicCosetMod 7 57 0 ∪ A₁
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 57 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 57 α A₂
    7 ≤ (C₁ : Set (Fin 57 → ZMod 7)).hammingMinDist →
    8 ≤ (C₂ : Set (Fin 57 → ZMod 7)).hammingMinDist →
    ∃ E : LinearCode (ZMod 7) (Fin 58),
      Module.finrank (ZMod 7) E = 45 ∧
      8 ≤ (E : Set (Fin 58 → ZMod 7)).hammingMinDist := by
  dsimp only; intro hd₁ hd₂
  obtain ⟨_, _, hk₁, hk₂, hlt⟩ := example_4_5_1_codes_structure hα
  exact exists_constructionX_top_one hlt.le hk₁ hk₂ (by decide) (le_min hd₂ (by omega))

/-! #### Part (2): `n = 58`, Construction X `[59, 44, 9]_7` and Construction XX `[60, 44, 10]_7` -/

private def l452A1 : List ℕ := [1, 7, 49, 53, 23, 45, 25] ++ [2, 14, 40, 48, 46, 32, 50]
private def l452A2 : List ℕ := [0] ++ l452A1
private def l452A3 : List ℕ := l452A1 ++ [29]
private def l452A4 : List ℕ := [0] ++ l452A1 ++ [29]

/-- Example 5.5(2) coset cardinalities and defining-set inclusions (`q = 7, N = 58`). -/
theorem example_4_5_2_cosets :
    (cyclotomicCosetMod 7 58 0).card = 1 ∧
    (cyclotomicCosetMod 7 58 1).card = 7 ∧
    (cyclotomicCosetMod 7 58 2).card = 7 ∧
    (cyclotomicCosetMod 7 58 29).card = 1 ∧
    let A₁ := cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2
    let A₂ := cyclotomicCosetMod 7 58 0 ∪ A₁
    let A₃ := A₁ ∪ cyclotomicCosetMod 7 58 29
    let A₄ := cyclotomicCosetMod 7 58 0 ∪ A₁ ∪ cyclotomicCosetMod 7 58 29
    A₁.card = 14 ∧ A₂.card = 15 ∧ A₃.card = 15 ∧ A₄.card = 16 ∧
      A₁ ⊂ A₂ ∧ A₁ ⊂ A₃ ∧ A₂ ⊂ A₄ ∧ A₃ ⊂ A₄ ∧ A₂ ∪ A₃ = A₄ := by
  have h0 : cyclotomicCosetMod 7 58 0 = ([0] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h1 : cyclotomicCosetMod 7 58 1 = ([1, 7, 49, 53, 23, 45, 25] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h2 : cyclotomicCosetMod 7 58 2 = ([2, 14, 40, 48, 46, 32, 50] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h29 : cyclotomicCosetMod 7 58 29 = ([29] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  dsimp only
  have hA1 : cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2 = l452A1.toFinset := by
    rw [h1, h2]; simp only [l452A1, List.toFinset_append]
  have hA2 : cyclotomicCosetMod 7 58 0 ∪ (cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2) =
      l452A2.toFinset := by
    rw [h0, hA1]; simp only [l452A2, List.toFinset_append]
  have hA3 : (cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2) ∪ cyclotomicCosetMod 7 58 29 =
      l452A3.toFinset := by
    rw [hA1, h29]; simp only [l452A3, List.toFinset_append]
  have hA4 : cyclotomicCosetMod 7 58 0 ∪ (cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2) ∪
      cyclotomicCosetMod 7 58 29 = l452A4.toFinset := by
    rw [h0, hA1, h29]; simp only [l452A4, List.toFinset_append, Finset.union_assoc]
  have hc1 : l452A1.toFinset.card = 14 := List.toFinset_card_of_nodup (by decide : l452A1.Nodup)
  have hc2 : l452A2.toFinset.card = 15 := List.toFinset_card_of_nodup (by decide : l452A2.Nodup)
  have hc3 : l452A3.toFinset.card = 15 := List.toFinset_card_of_nodup (by decide : l452A3.Nodup)
  have hc4 : l452A4.toFinset.card = 16 := List.toFinset_card_of_nodup (by decide : l452A4.Nodup)
  refine ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide, by rw [h29]; decide,
    hA1 ▸ hc1, hA2 ▸ hc2, hA3 ▸ hc3, hA4 ▸ hc4,
    ssubset_of_subset_of_card_lt Finset.subset_union_right (by rw [hA2, hA1, hc1, hc2]; decide),
    ssubset_of_subset_of_card_lt Finset.subset_union_left (by rw [hA3, hA1, hc1, hc3]; decide),
    ssubset_of_subset_of_card_lt Finset.subset_union_left (by rw [hA4, hA2, hc2, hc4]; decide),
    ssubset_of_subset_of_card_lt (Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
      (by rw [hA4, hA3, hc3, hc4]; decide),
    by ext x; simp only [Finset.mem_union]; tauto⟩

/-- Example 5.5(2) code structure: cyclic codes `C₁, C₂, C₃, C₄` of length `58` over `ZMod 7`
have dimensions `44, 43, 43, 42` and satisfy `C₄ < C₂ < C₁`, `C₄ < C₃ < C₁`, and `C₄ = C₂ ⊓ C₃`.
-/
theorem example_4_5_2_codes_structure {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 58) :
    let A₁ := cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2
    let A₂ := cyclotomicCosetMod 7 58 0 ∪ A₁
    let A₃ := A₁ ∪ cyclotomicCosetMod 7 58 29
    let A₄ := cyclotomicCosetMod 7 58 0 ∪ A₁ ∪ cyclotomicCosetMod 7 58 29
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₂
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₃
    let C₄ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₄
    IsCyclicCode C₁ ∧ IsCyclicCode C₂ ∧ IsCyclicCode C₃ ∧ IsCyclicCode C₄ ∧
      Module.finrank (ZMod 7) C₁ = 44 ∧ Module.finrank (ZMod 7) C₂ = 43 ∧
      Module.finrank (ZMod 7) C₃ = 43 ∧ Module.finrank (ZMod 7) C₄ = 42 ∧
      C₄ < C₂ ∧ C₂ < C₁ ∧ C₄ < C₃ ∧ C₃ < C₁ ∧ C₄ = C₂ ⊓ C₃ := by
  dsimp only
  obtain ⟨_, _, _, _, h1c, h2c, h3c, h4c, h12, h13, h24, h34, hun⟩ := example_4_5_2_cosets
  have hlt1 := union_coset_lt (q := 7)
    (fun _ h ↦ mem_cyclotomicCosetMod_lt (q := 7) (N := 58) (s := 1) h) 2
  have hlt2 := coset_union_lt (q := 7) (N := 58) 0 hlt1
  have hlt3 := union_coset_lt (q := 7) hlt1 29
  have hlt4 := union_coset_lt (q := 7) hlt2 29
  have hcl0 : ∀ {s₀ : ℕ}, ∀ s ∈ cyclotomicCosetMod 7 58 s₀,
      (s * 7) % 58 ∈ cyclotomicCosetMod 7 58 s₀ := fun _ ↦ natCast_mul_mem_cyclotomicCosetMod
  have hcl1 := closed_union (hcl0 (s₀ := 1)) (hcl0 (s₀ := 2))
  have hcl2 := closed_union (hcl0 (s₀ := 0)) hcl1
  exact cyclic_zmod7_diamond hα h1c h2c h3c h4c (by omega) (by omega) (by omega)
    h12 h13 h24 h34 hun hlt1 hlt2 hlt3 hlt4 hcl1 hcl2
    (closed_union hcl1 (hcl0 (s₀ := 29))) (closed_union hcl2 (hcl0 (s₀ := 29)))

/-- Existence of a primitive `58`-th root of unity over `ZMod 7` (Example 5.5(2)). -/
theorem example_4_5_2_root_exists :
    ∃ α : (X ^ 58 - 1 : (ZMod 7)[X]).SplittingField, IsPrimitiveRoot α 58 :=
  exists_zmod7_splitting_root (by decide)

/-- Example 5.5(2) and Table 1 (lines 942–943): Construction X gives `[59, 44, ≥ 9]_7` and
repaired Construction XX gives `[60, 44, ≥ 10]_7`. -/
theorem example_4_5_2_constructions {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 58) :
    let A₁ := cyclotomicCosetMod 7 58 1 ∪ cyclotomicCosetMod 7 58 2
    let A₂ := cyclotomicCosetMod 7 58 0 ∪ A₁
    let A₃ := A₁ ∪ cyclotomicCosetMod 7 58 29
    let A₄ := cyclotomicCosetMod 7 58 0 ∪ A₁ ∪ cyclotomicCosetMod 7 58 29
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₁
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₂
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₃
    let C₄ := constacyclicCodeOfDefiningSet (F := ZMod 7) 58 α A₄
    8 ≤ (C₁ : Set (Fin 58 → ZMod 7)).hammingMinDist →
    9 ≤ (C₂ : Set (Fin 58 → ZMod 7)).hammingMinDist →
    9 ≤ (C₃ : Set (Fin 58 → ZMod 7)).hammingMinDist →
    10 ≤ (C₄ : Set (Fin 58 → ZMod 7)).hammingMinDist →
    (∃ E : LinearCode (ZMod 7) (Fin 59),
      Module.finrank (ZMod 7) E = 44 ∧ 9 ≤ (E : Set (Fin 59 → ZMod 7)).hammingMinDist) ∧
    (∃ E : LinearCode (ZMod 7) (Fin 60),
      Module.finrank (ZMod 7) E = 44 ∧ 10 ≤ (E : Set (Fin 60 → ZMod 7)).hammingMinDist) := by
  dsimp only; intro hd₁ hd₂ hd₃ hd₄
  obtain ⟨_, _, _, _, hk₁, hk₂, hk₃, _, _, h21, _, h31, hinf⟩ :=
    example_4_5_2_codes_structure hα
  exact ⟨exists_constructionX_top_one h21.le hk₁ hk₂ (by decide) (le_min hd₂ (by omega)),
    exists_constructionXX_top_one h21.le h31.le hinf hk₁ hk₂ hk₃ (by decide)
      (le_min hd₄ (le_min (by omega) (le_min (by omega) (by omega))))⟩

/-! #### Part (3): `n = 74`, cyclic codes `[74, 38..36]` and Construction XX `[76, 38, 22]_7` -/

private def l453Z0s : List ℕ :=
  [4, 28, 48, 40, 58, 36, 30, 62, 64] ++ [5, 35, 23, 13, 17, 45, 19, 59, 43] ++
  [10, 70, 46, 26, 34, 16, 38, 44, 12] ++ [15, 31, 69, 39, 51, 61, 57, 29, 55]
private def l453A2 : List ℕ := l453Z0s ++ [37]
private def l453A3 : List ℕ := l453Z0s ++ [0]
private def l453A4 : List ℕ := l453Z0s ++ [0] ++ [37]

/-- Example 5.5(3) coset cardinalities and defining-set inclusions (`q = 7, N = 74`). -/
theorem example_4_5_3_cosets :
    (cyclotomicCosetMod 7 74 0).card = 1 ∧
    (cyclotomicCosetMod 7 74 4).card = 9 ∧
    (cyclotomicCosetMod 7 74 5).card = 9 ∧
    (cyclotomicCosetMod 7 74 10).card = 9 ∧
    (cyclotomicCosetMod 7 74 15).card = 9 ∧
    (cyclotomicCosetMod 7 74 37).card = 1 ∧
    let Z₀ := cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
      cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15
    let A₂ := Z₀ ∪ cyclotomicCosetMod 7 74 37
    let A₃ := Z₀ ∪ cyclotomicCosetMod 7 74 0
    let A₄ := A₃ ∪ cyclotomicCosetMod 7 74 37
    Z₀.card = 36 ∧ A₂.card = 37 ∧ A₃.card = 37 ∧ A₄.card = 38 ∧
      Z₀ ⊂ A₂ ∧ Z₀ ⊂ A₃ ∧ A₂ ⊂ A₄ ∧ A₃ ⊂ A₄ ∧ A₂ ∪ A₃ = A₄ := by
  have h0 : cyclotomicCosetMod 7 74 0 = ([0] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h4 : cyclotomicCosetMod 7 74 4 =
      ([4, 28, 48, 40, 58, 36, 30, 62, 64] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h5 : cyclotomicCosetMod 7 74 5 =
      ([5, 35, 23, 13, 17, 45, 19, 59, 43] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h10 : cyclotomicCosetMod 7 74 10 =
      ([10, 70, 46, 26, 34, 16, 38, 44, 12] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h15 : cyclotomicCosetMod 7 74 15 =
      ([15, 31, 69, 39, 51, 61, 57, 29, 55] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h37 : cyclotomicCosetMod 7 74 37 = ([37] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  dsimp only
  have hZ0 :
      cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
          cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15 = l453Z0s.toFinset := by
    rw [h4, h5, h10, h15]; simp only [l453Z0s, List.toFinset_append, Finset.union_assoc]
  have hA2 :
      (cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
          cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15) ∪
          cyclotomicCosetMod 7 74 37 = l453A2.toFinset := by
    rw [hZ0, h37]; simp only [l453A2, List.toFinset_append]
  have hA3 :
      (cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
          cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15) ∪
          cyclotomicCosetMod 7 74 0 = l453A3.toFinset := by
    rw [hZ0, h0]; simp only [l453A3, List.toFinset_append]
  have hA4 :
      (cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
          cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15) ∪
          cyclotomicCosetMod 7 74 0 ∪ cyclotomicCosetMod 7 74 37 = l453A4.toFinset := by
    rw [hZ0, h0, h37]; simp only [l453A4, List.toFinset_append, Finset.union_assoc]
  have hc0 : l453Z0s.toFinset.card = 36 := List.toFinset_card_of_nodup (by decide : l453Z0s.Nodup)
  have hc2 : l453A2.toFinset.card = 37 := List.toFinset_card_of_nodup (by decide : l453A2.Nodup)
  have hc3 : l453A3.toFinset.card = 37 := List.toFinset_card_of_nodup (by decide : l453A3.Nodup)
  have hc4 : l453A4.toFinset.card = 38 := List.toFinset_card_of_nodup (by decide : l453A4.Nodup)
  refine ⟨by rw [h0]; decide, by rw [h4]; decide, by rw [h5]; decide, by rw [h10]; decide,
    by rw [h15]; decide, by rw [h37]; decide,
    hZ0 ▸ hc0, hA2 ▸ hc2, hA3 ▸ hc3, hA4 ▸ hc4,
    ssubset_of_subset_of_card_lt Finset.subset_union_left (by rw [hA2, hZ0, hc0, hc2]; decide),
    ssubset_of_subset_of_card_lt Finset.subset_union_left (by rw [hA3, hZ0, hc0, hc3]; decide),
    ssubset_of_subset_of_card_lt (Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
      (by rw [hA4, hA2, hc2, hc4]; decide),
    ssubset_of_subset_of_card_lt Finset.subset_union_left (by rw [hA4, hA3, hc3, hc4]; decide),
    by ext x; simp only [Finset.mem_union]; tauto⟩

/-- Example 5.5(3) and Table 1 (lines 944–946): cyclic codes `C₁, C₂, C₃, C₄` of length `74`
over `ZMod 7` have dimensions `38, 37, 37, 36` and satisfy `C₄ < C₂ < C₁`, `C₄ < C₃ < C₁`, and
`C₄ = C₂ ⊓ C₃`. -/
theorem example_4_5_3_codes_structure {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 74) :
    let Z₀ := cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
      cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15
    let A₂ := Z₀ ∪ cyclotomicCosetMod 7 74 37
    let A₃ := Z₀ ∪ cyclotomicCosetMod 7 74 0
    let A₄ := Z₀ ∪ cyclotomicCosetMod 7 74 0 ∪ cyclotomicCosetMod 7 74 37
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α Z₀
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α A₂
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α A₃
    let C₄ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α A₄
    IsCyclicCode C₁ ∧ IsCyclicCode C₂ ∧ IsCyclicCode C₃ ∧ IsCyclicCode C₄ ∧
      Module.finrank (ZMod 7) C₁ = 38 ∧ Module.finrank (ZMod 7) C₂ = 37 ∧
      Module.finrank (ZMod 7) C₃ = 37 ∧ Module.finrank (ZMod 7) C₄ = 36 ∧
      C₄ < C₂ ∧ C₂ < C₁ ∧ C₄ < C₃ ∧ C₃ < C₁ ∧ C₄ = C₂ ⊓ C₃ := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h1c, h2c, h3c, h4c, h12, h13, h24, h34, hun⟩ := example_4_5_3_cosets
  have hlt1 := union4_lt (q := 7) (N := 74) (a := 4) (b := 5) (c := 10) (d := 15)
  have hlt2 := union_coset_lt (q := 7) hlt1 37
  have hlt3 := union_coset_lt (q := 7) hlt1 0
  have hlt4 := union_coset_lt (q := 7) hlt3 37
  have hcl0 : ∀ {s₀ : ℕ}, ∀ s ∈ cyclotomicCosetMod 7 74 s₀,
      (s * 7) % 74 ∈ cyclotomicCosetMod 7 74 s₀ := fun _ ↦ natCast_mul_mem_cyclotomicCosetMod
  have hcl1 := union4_closed (q := 7) (N := 74) (a := 4) (b := 5) (c := 10) (d := 15)
  have hcl3 := closed_union hcl1 (hcl0 (s₀ := 0))
  exact cyclic_zmod7_diamond hα h1c h2c h3c h4c (by omega) (by omega) (by omega)
    h12 h13 h24 h34 hun hlt1 hlt2 hlt3 hlt4 hcl1
    (closed_union hcl1 (hcl0 (s₀ := 37))) hcl3 (closed_union hcl3 (hcl0 (s₀ := 37)))

/-- Existence of a primitive `74`-th root of unity over `ZMod 7` (Example 5.5(3)). -/
theorem example_4_5_3_root_exists :
    ∃ α : (X ^ 74 - 1 : (ZMod 7)[X]).SplittingField, IsPrimitiveRoot α 74 :=
  exists_zmod7_splitting_root (by decide)

/-- Example 5.5(3) and Table 1 (line 947): applying repaired Construction XX to `(C₁, C₂, C₃)`
with `D₁ = D₂ = [1, 1, 1]_7` gives a `[76, 38, ≥ 22]_7` linear code. -/
theorem example_4_5_3_constructionXX {K : Type*} [Field K] [Algebra (ZMod 7) K] {α : K}
    (hα : IsPrimitiveRoot α 74) :
    let Z₀ := cyclotomicCosetMod 7 74 4 ∪ cyclotomicCosetMod 7 74 5 ∪
      cyclotomicCosetMod 7 74 10 ∪ cyclotomicCosetMod 7 74 15
    let C₁ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α Z₀
    let C₂ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α (Z₀ ∪ cyclotomicCosetMod 7 74 37)
    let C₃ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α (Z₀ ∪ cyclotomicCosetMod 7 74 0)
    let C₄ := constacyclicCodeOfDefiningSet (F := ZMod 7) 74 α
      (Z₀ ∪ cyclotomicCosetMod 7 74 0 ∪ cyclotomicCosetMod 7 74 37)
    20 ≤ (C₁ : Set (Fin 74 → ZMod 7)).hammingMinDist →
    21 ≤ (C₂ : Set (Fin 74 → ZMod 7)).hammingMinDist →
    21 ≤ (C₃ : Set (Fin 74 → ZMod 7)).hammingMinDist →
    22 ≤ (C₄ : Set (Fin 74 → ZMod 7)).hammingMinDist →
    ∃ E : LinearCode (ZMod 7) (Fin 76),
      Module.finrank (ZMod 7) E = 38 ∧ 22 ≤ (E : Set (Fin 76 → ZMod 7)).hammingMinDist := by
  dsimp only; intro hd₁ hd₂ hd₃ hd₄
  obtain ⟨_, _, _, _, hk₁, hk₂, hk₃, _, _, h21, _, h31, hinf⟩ :=
    example_4_5_3_codes_structure hα
  exact exists_constructionXX_top_one h21.le h31.le hinf hk₁ hk₂ hk₃ (by decide)
    (le_min hd₄ (le_min (by omega) (le_min (by omega) (by omega))))

end Example45

/-! ### 2. Example 5.6, Table 1 (L930/932), and Table 2 (L1006–1008) -/

section Example46

/-! #### Part (1): `n = 111`, `ω`-constacyclic codes and `[[111, 3, ≥ 25]]_2`, `[[114, 0, ≥ 26]]_2`
-/

private def l461A : List ℕ :=
  [1, 4, 16, 64, 256, 25, 100, 67, 268, 73, 292, 169, 10, 40, 160, 307, 229, 250] ++
  [7, 28, 112, 115, 127, 175, 34, 136, 211, 178, 46, 184, 70, 280, 121, 151, 271, 85] ++
  [19, 76, 304, 217, 202, 142, 235, 274, 97, 55, 220, 214, 190, 94, 43, 172, 22, 88]
private def l461Ad : List ℕ := l461A ++ [37, 148, 259]

private lemma e461_coset_sets :
    cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪ cyclotomicCosetMod 4 333 19 =
      l461A.toFinset ∧
    (cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪ cyclotomicCosetMod 4 333 19) ∪
      cyclotomicCosetMod 4 333 37 = l461Ad.toFinset := by
  have h1 : cyclotomicCosetMod 4 333 1 = (l461A.take 18).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h7 : cyclotomicCosetMod 4 333 7 = ((l461A.drop 18).take 18).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h19 : cyclotomicCosetMod 4 333 19 = (l461A.drop 36).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have h37 : cyclotomicCosetMod 4 333 37 = ([37, 148, 259] : List ℕ).toFinset :=
    cyclotomicCosetMod_eq_toFinset_of_cycle _ (by decide) rfl (by decide)
  have hA :
      cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪ cyclotomicCosetMod 4 333 19 =
        l461A.toFinset := by
    rw [h1, h7, h19, ← List.toFinset_append, ← List.toFinset_append]; rfl
  exact ⟨hA, by rw [hA, h37]; simp only [l461Ad, List.toFinset_append]⟩

/-- Example 5.6(1) coset cardinalities and defining-set containment (`q = 4, N = 333`). -/
theorem example_4_6_1_cosets :
    (cyclotomicCosetMod 4 333 1).card = 18 ∧
    (cyclotomicCosetMod 4 333 7).card = 18 ∧
    (cyclotomicCosetMod 4 333 19).card = 18 ∧
    (cyclotomicCosetMod 4 333 37).card = 3 ∧
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let A_dual := A ∪ cyclotomicCosetMod 4 333 37
    A.card = 54 ∧ A_dual.card = 57 ∧ A ⊂ A_dual := by
  dsimp only
  obtain ⟨hA_eq, hAd_eq⟩ := e461_coset_sets
  have hcA : l461A.toFinset.card = 54 := List.toFinset_card_of_nodup (by decide : l461A.Nodup)
  have hcAd : l461Ad.toFinset.card = 57 := List.toFinset_card_of_nodup (by decide : l461Ad.Nodup)
  refine ⟨card_cyclotomicCosetMod_eq_of_cycle (l461A.take 18) (by decide) (by decide) rfl
      (by decide),
    card_cyclotomicCosetMod_eq_of_cycle ((l461A.drop 18).take 18) (by decide) (by decide) rfl
      (by decide),
    card_cyclotomicCosetMod_eq_of_cycle (l461A.drop 36) (by decide) (by decide) rfl (by decide),
    card_cyclotomicCosetMod_eq_of_cycle [37, 148, 259] (by decide) (by decide) rfl (by decide),
    hA_eq ▸ hcA, hAd_eq ▸ hcAd,
    ssubset_of_subset_of_card_lt Finset.subset_union_left
      (by rw [hAd_eq, hA_eq, hcA, hcAd]; decide)⟩

/-- Example 5.6(1) code structure: `C` (`[111, 57]_4`) and `C_dual` (`[111, 54]_4`) are
`ω`-constacyclic codes over `GaloisField 2 2` satisfying `Submodule.hermitianDual 2 hq4 C = C_dual`
and `Submodule.hermitianDual 2 hq4 C < C`. -/
theorem example_4_6_1_codes_structure (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2)
    {ω : (GaloisField 2 2)ˣ} (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 333)
    (hαn : α ^ 111 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) :
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let A_dual := A ∪ cyclotomicCosetMod 4 333 37
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
    let C_dual := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A_dual
    IsConstacyclicCode ω C ∧ IsConstacyclicCode ω C_dual ∧
      Module.finrank (GaloisField 2 2) C = 57 ∧
      Module.finrank (GaloisField 2 2) C_dual = 54 ∧
      Submodule.hermitianDual 2 hq4 C < C ∧ Submodule.hermitianDual 2 hq4 C = C_dual := by
  dsimp only
  have hord := orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω
  obtain ⟨hA_eq, hAd_eq⟩ := e461_coset_sets
  obtain ⟨_, _, _, _, hcA, hcAd, hsub⟩ := example_4_6_1_cosets
  set A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪ cyclotomicCosetMod 4 333 19
  set A_dual := A ∪ cyclotomicCosetMod 4 333 37
  have hA_sub : A ⊆ constacyclicRootSetMod 3 111 :=
    hA_eq ▸ subset_rootSetMod_of_list (by decide) (by decide) (by decide) (by decide)
  have hAd_sub : A_dual ⊆ constacyclicRootSetMod 3 111 :=
    hAd_eq ▸ subset_rootSetMod_of_list (by decide) (by decide) (by decide) (by decide)
  have hA_cl : ∀ s ∈ A, (s * 4) % 333 ∈ A := closed_union (closed_union
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod (q := 4) (N := 333) (s := 1))
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod (q := 4) (N := 333) (s := 7)))
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod (q := 4) (N := 333) (s := 19))
  have hAd_cl : ∀ s ∈ A_dual, (s * 4) % 333 ∈ A_dual := closed_union hA_cl
    (fun _ ↦ natCast_mul_mem_cyclotomicCosetMod (q := 4) (N := 333) (s := 37))
  obtain ⟨hcC, hdimC⟩ := gf4_omega_code_basic hq4 hω (by decide) rfl hα hαn hcA hA_sub hA_cl
  obtain ⟨hcCd, hdimCd⟩ := gf4_omega_code_basic hq4 hω (by decide) rfl
    hα hαn hcAd hAd_sub hAd_cl
  have hdual_eq : Submodule.hermitianDual 2 hq4
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A) =
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A_dual := by
    have hdft := hermitianDual_constacyclicCodeOfDefiningSet hq4 (by decide : Odd 111) ω
      (by simpa [hord] using hα) hαn (hord ▸ hA_sub) (by simpa [hord] using hA_cl)
    have hdisj : ∀ s ∈ A_dual, ∀ a₀ ∈ A, (s + 2 * a₀) % 333 ≠ 0 := by
      rw [hAd_eq, hA_eq]; exact all_add_two_mul_mod_ne_zero (by decide)
    have hAd_in : A_dual ⊆ constacyclicHermitianDualSet (orderOf ω * 111)
        (constacyclicRootSetMod (orderOf ω) 111) A := by
      rw [constacyclicHermitianDualSet_def]
      exact fun s hs ↦ Finset.mem_filter.mpr
        ⟨hord ▸ hAd_sub hs, fun a₀ ha₀ ↦ by rw [hord]; exact hdisj s hs a₀ ha₀⟩
    have hle := constacyclicCodeOfDefiningSet_antitone (F := GaloisField 2 2) 111 α hAd_in
    have hsum := Submodule.finrank_add_finrank_hermitianDual hq4
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A)
    rw [Fintype.card_fin, hdimC] at hsum; rw [← hdft] at hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimCd]; omega)
  have hstrict := gf4_omega_strictAnti hq4 hω (by decide) rfl hα hαn hsub (by rw [hcAd]; decide)
    hA_sub hAd_sub hA_cl hAd_cl
  exact ⟨hcC, hcCd, hdimC, hdimCd, hdual_eq.symm ▸ hstrict, hdual_eq⟩

/-- Existence of a primitive `333`-rd root `α` with `α ^ 111 = ω` over `GaloisField 2 2`
(Example 5.6(1)). -/
theorem example_4_6_1_root_exists {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) :
    ∃ α : (X ^ 333 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 333 ∧
      α ^ 111 = algebraMap (GaloisField 2 2) _ (ω : GaloisField 2 2) :=
  exists_gf4_splitting_root hω (by decide) rfl

/-- Unconditional upper bound `d(C^{⊥_H}) ≤ 28` in Example 5.6(1) (lines 977–983), proved by
exhibiting an explicit weight-28 codeword in `C^{⊥_H}` for each of the 6 irreducible degree-18
factors of `X ^ 111 - ω` over `GaloisField 2 2`. -/
theorem example_4_6_1_dual_minDist_le_28
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 333)
    (hαn : α ^ 111 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
    (Submodule.hermitianDual 2 hq4 C :
      Set (Fin 111 → GaloisField 2 2)).hammingMinDist ≤ 28) :=
  e461_dual_minDist_le_28_of_dual_eq hq4 hω hα hαn
    (example_4_6_1_codes_structure hq4 hω hα hαn).2.2.2.2.2

/-- Example 5.6(1), Table 1 (lines 930, 932), and Table 2 (lines 1006–1007): given `25 ≤ d(C)`,
we obtain shortened `[111 - i, 57 - i, ≥ 25]_4` codes (`0 ≤ i ≤ 1`), a `[[111, 3, ≥ 25]]_2` binary
stabilizer code, a Hermitian self-dual `[114, 57, ≥ 26]_4` extension and `[[114, 0, ≥ 26]]_2`
binary stabilizer code, and `Even d(C^{⊥_H}) ∧ 26 ≤ d(C^{⊥_H}) ∧ d(C^{⊥_H}) ≤ 28`. -/
theorem example_4_6_1_derived
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 333)
    (hαn : α ^ 111 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
    25 ≤ (C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist →
    (∀ i ≤ 1, ∃ E : LinearCode (GaloisField 2 2) (Fin (111 - i)),
      Module.finrank (GaloisField 2 2) E = 57 - i ∧
      25 ≤ (E : Set (Fin (111 - i) → GaloisField 2 2)).hammingMinDist) ∧
    (∃ S : Subgroup (unitaryGroup (Fin 111 → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Module.finrank ℂ (stabilizerCodespace S) = 2 ^ 3 ∧
      25 ≤ stabilizerMinDist S) ∧
    (∃ E : LinearCode (GaloisField 2 2) (Fin 114),
      Submodule.IsHermitianSelfDual 2 hq4 E ∧
      Module.finrank (GaloisField 2 2) E = 57 ∧
      26 ≤ (E : Set (Fin 114 → GaloisField 2 2)).hammingMinDist ∧
      (∃ S : Subgroup (unitaryGroup (Fin 114 → ZMod 2) ℂ),
        IsStabilizerSubgroup S ∧
        Module.finrank ℂ (stabilizerCodespace S) = 1 ∧
        (∀ W : pauliGroup (Fin 114),
          W ∈ Subgroup.normalizer
            (S.subgroupOf (pauliGroup (Fin 114)) : Set (pauliGroup (Fin 114))) ↔
            W ∈ Subgroup.center (pauliGroup (Fin 114)) ⊔
              S.subgroupOf (pauliGroup (Fin 114))) ∧
        (∀ W : pauliGroup (Fin 114),
          W ∈ Subgroup.normalizer
            (S.subgroupOf (pauliGroup (Fin 114)) : Set (pauliGroup (Fin 114))) →
          W ∉ Subgroup.center (pauliGroup (Fin 114)) →
          26 ≤ pauliWeight W))) ∧
    (Even (Submodule.hermitianDual 2 hq4 C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist ∧
      26 ≤ (Submodule.hermitianDual 2 hq4 C :
        Set (Fin 111 → GaloisField 2 2)).hammingMinDist ∧
      (Submodule.hermitianDual 2 hq4 C :
        Set (Fin 111 → GaloisField 2 2)).hammingMinDist ≤ 28)) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hd
  obtain ⟨_, _, hdimC, hdimCd, hstrict, hdual_eq⟩ :=
    example_4_6_1_codes_structure hq4 hω hα hαn
  set C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α
    (cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪ cyclotomicCosetMod 4 333 19)
  have hshort : ∀ i ≤ 1, ∃ E : LinearCode (GaloisField 2 2) (Fin (111 - i)),
      Module.finrank (GaloisField 2 2) E = 57 - i ∧
      25 ≤ (E : Set (Fin (111 - i) → GaloisField 2 2)).hammingMinDist := by
    intro i hi
    obtain ⟨E, hEdim, hEdist⟩ := exists_shorten_parameters C (by omega : i < Module.finrank _ C)
    exact ⟨E, hEdim.trans (by rw [hdimC]), hd.trans hEdist⟩
  obtain ⟨S₁, hS₁_stab, hS₁_dim, hS₁_dist⟩ :=
    calderbank_quantum_code_of_hermitianDual_le hq4 C hstrict
  rw [hdimC] at hS₁_dim
  have hdim_dual : Module.finrank (GaloisField 2 2) (Submodule.hermitianDual 2 hq4 C) = 54 := by
    rw [hdual_eq, hdimCd]
  obtain ⟨E, hEsd, hEdim, hEd₁, hEd₂⟩ : ∃ E : LinearCode (GaloisField 2 2) (Fin 114),
      Submodule.IsHermitianSelfDual 2 hq4 E ∧
      Module.finrank (GaloisField 2 2) E = Module.finrank (GaloisField 2 2) C ∧
      (C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist ≤
        (E : Set (Fin 114 → GaloisField 2 2)).hammingMinDist ∧
      (Odd (C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist →
        (C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist + 1 ≤
          (E : Set (Fin 114 → GaloisField 2 2)).hammingMinDist) := by
    have h114 : 111 + (Module.finrank (GaloisField 2 2) C -
        Module.finrank (GaloisField 2 2) (Submodule.hermitianDual 2 hq4 C)) = 114 := by
      rw [hdimC, hdim_dual]
    rw [← h114]; exact dastbasteh_lisonek_selfDual_extension hq4 C hstrict.le
  have hE_26 : 26 ≤ (E : Set (Fin 114 → GaloisField 2 2)).hammingMinDist := by
    by_cases h25 : (C : Set (Fin 111 → GaloisField 2 2)).hammingMinDist = 25
    · have h26 := hEd₂ (h25 ▸ ⟨12, rfl⟩); omega
    · omega
  obtain ⟨S₂, hS₂_stab, hS₂_dim, hS₂_norm, hS₂_wt⟩ :=
    calderbank_quantum_code_of_isHermitianSelfDual hq4 E hEsd
  have hCd_ne : Submodule.hermitianDual 2 hq4 C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim_dual; omega
  have hCd_so : Submodule.IsHermitianSelfOrthogonal 2 hq4 (Submodule.hermitianDual 2 hq4 C) := by
    rw [Submodule.isHermitianSelfOrthogonal_def, Submodule.hermitianDual_hermitianDual]
    exact hstrict.le
  have hCd_even := even_hammingMinDist_of_isHermitianSelfOrthogonal hq4 hCd_ne hCd_so
  have hCd_ge_C := Set.hammingMinDist_le_of_subcode hCd_ne hstrict.le
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hCd_even
  have hCd_le_28 := example_4_6_1_dual_minDist_le_28 hq4 hω hα hαn
  refine ⟨hshort, ⟨S₁, hS₁_stab, hS₁_dim, hd.trans hS₁_dist⟩,
    ⟨E, hEsd, hEdim.trans hdimC, hE_26, S₂, hS₂_stab, hS₂_dim, hS₂_norm,
      fun W hWn hWnc ↦ hE_26.trans (hS₂_wt W hWn hWnc)⟩,
    hCd_even, by omega, hCd_le_28⟩

/-! #### Part (2): `n = 183`, `ω`-constacyclic code and `[[183, 123, ≥ 11]]_2` -/

private def l462Z25 : List ℕ :=
  [25, 100, 400, 502, 361, 346, 286, 46, 184, 187, 199, 247, 439, 109, 436, 97, 388, 454,
   169, 127, 508, 385, 442, 121, 484, 289, 58, 232, 379, 418]

private lemma e462_coset_set : cyclotomicCosetMod 4 549 25 = l462Z25.toFinset :=
  cyclotomicCosetMod_eq_toFinset_of_cycle l462Z25 (by decide) rfl (by decide)

/-- Example 5.6(2) coset cardinality (`q = 4, N = 549, |Z(25)| = 30`). -/
theorem example_4_6_2_cosets : (cyclotomicCosetMod 4 549 25).card = 30 :=
  card_cyclotomicCosetMod_eq_of_cycle l462Z25 (by decide) (by decide) rfl (by decide)

/-- Example 5.6(2) code structure: `C` (`[183, 153]_4`) is an `ω`-constacyclic Hermitian
dual-containing code over `GaloisField 2 2` (`Submodule.hermitianDual 2 hq4 C < C`). -/
theorem example_4_6_2_code_structure (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2)
    {ω : (GaloisField 2 2)ˣ} (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 549)
    (hαn : α ^ 183 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) :
    let A := cyclotomicCosetMod 4 549 25
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 183 α A
    IsConstacyclicCode ω C ∧
      Module.finrank (GaloisField 2 2) C = 153 ∧
      Submodule.hermitianDual 2 hq4 C < C := by
  dsimp only
  have hord := orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω
  have hA_sub : cyclotomicCosetMod 4 549 25 ⊆ constacyclicRootSetMod 3 183 :=
    e462_coset_set ▸ subset_rootSetMod_of_list (by decide) (by decide) (by decide) (by decide)
  have hA_cl : ∀ s ∈ cyclotomicCosetMod 4 549 25, (s * 4) % 549 ∈ cyclotomicCosetMod 4 549 25 :=
    fun _ ↦ natCast_mul_mem_cyclotomicCosetMod
  obtain ⟨hc, hdim⟩ := gf4_omega_code_basic hq4 hω (by decide) rfl hα hαn
    example_4_6_2_cosets hA_sub hA_cl
  have hdisj : ∀ s ∈ cyclotomicCosetMod 4 549 25,
      ∀ a₀ ∈ cyclotomicCosetMod 4 549 25, (s + 2 * a₀) % (orderOf ω * 183) ≠ 0 := by
    rw [hord, e462_coset_set]; exact all_add_two_mul_mod_ne_zero (by decide)
  exact ⟨hc, hdim, hermitianDual_lt_constacyclicCodeOfDefiningSet hq4 (by decide : Odd 183) ω
    (by simpa [hord] using hα) hαn (hord ▸ hA_sub) (by simpa [hord] using hA_cl) hdisj
    (by rw [example_4_6_2_cosets]; decide)⟩

/-- Existence of a primitive `549`-th root `α` with `α ^ 183 = ω` over `GaloisField 2 2`
(Example 5.6(2)). -/
theorem example_4_6_2_root_exists {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) :
    ∃ α : (X ^ 549 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 549 ∧
      α ^ 183 = algebraMap (GaloisField 2 2) _ (ω : GaloisField 2 2) :=
  exists_gf4_splitting_root hω (by decide) rfl

/-- Example 5.6(2) and Table 2 (line 1008): given `11 ≤ d(C)`, the Calderbank–Rains–Shor–Sloane
construction yields a `[[183, 123, ≥ 11]]_2` binary stabilizer quantum code. -/
theorem example_4_6_2_quantum_T2 {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 549)
    (hαn : α ^ 183 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let A := cyclotomicCosetMod 4 549 25
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 183 α A
    11 ≤ (C : Set (Fin 183 → GaloisField 2 2)).hammingMinDist →
    ∃ S : Subgroup (unitaryGroup (Fin 183 → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Module.finrank ℂ (stabilizerCodespace S) = 2 ^ 123 ∧
      11 ≤ stabilizerMinDist S) := by
  let _ := Classical.decEq (GaloisField 2 2)
  dsimp only; intro hd
  obtain ⟨_, hdim, hstrict⟩ :=
    example_4_6_2_code_structure card_galoisField_two_two hω hα hαn
  obtain ⟨S, hS_stab, hS_dim, hS_dist⟩ :=
    calderbank_quantum_code_of_hermitianDual_le card_galoisField_two_two _ hstrict
  rw [hdim] at hS_dim
  exact ⟨S, hS_stab, hS_dim, hd.trans hS_dist⟩

end Example46

end Papers.arxiv_2403_04600
