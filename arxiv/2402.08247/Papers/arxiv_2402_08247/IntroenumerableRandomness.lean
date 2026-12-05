module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import Papers.arxiv_2402_08247.ArithmeticalHierarchy
public import Papers.arxiv_2402_08247.AutoreducibilityMeasure
public import Papers.arxiv_2402_08247.RandomnessHierarchy

import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Randomness Bounds for Introenumerable Sets and Enumeration Degrees

Formalization of Theorems 3.5–3.8 and the unconditional Lemma 2.6
measure-zero corollaries for uniformly introenumerable and introenumerable enumeration degrees of
Ang Li, *Introenumerability, Autoreducibility, and Randomness* (`arXiv:2402.08247v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 3.5**: no weakly `3`-random (or `3`-random) set has a uniformly
  introenumerable enumeration degree, via $\Pi^0_3$ $\Psi$-autoreducibility and Theorem 2.2.
- **Theorem 3.6**: no weakly `3`-random (or `3`-random) set has an
  introenumerable enumeration degree, via a finite-extension diagonalization against all
  enumeration operators backed by a stage-wise $\Pi^0_3$ $\Psi$-autoreducibility argument.
- **Lemma 2.6**: unconditionally under standard Lean axioms, the classes of
  uniformly introenumerable and introenumerable enumeration degrees have fair-coin measure `0`,
  via Theorems 3.5 and 3.6 and typicality of weak `3`-randomness.
- **Shared prefix-free compression lemma and Theorems 3.7 & 3.8**: no
  `1`-random (Martin-Löf random) set is uniformly introenumerable or introenumerable, via an
  explicit prefix-free compression machine and the Schnorr–Levin theorem.

## Main declarations

- `wordSet`: subset of `ℕ` encoded by a finite binary word `List Bool`, with prefix monotonicity
  and `wordSpliceSet` bridge lemmas.
- Theorem 3.5 (`not_hasUniformlyIntroenumerableEDegree_of_isWeaklyNRandom_three`,
  `not_hasUniformlyIntroenumerableEDegree_setToSeq_of_isWeaklyNRandom_three`,
  `not_hasUniformlyIntroenumerableEDegree_of_isNRandom_three`).
- Theorem 3.6 (`not_hasIntroenumerableEDegree_of_isWeaklyNRandom_three`,
  `not_hasIntroenumerableEDegree_setToSeq_of_isWeaklyNRandom_three`,
  `not_hasIntroenumerableEDegree_of_isNRandom_three`).
- Lemma 2.6 (`fairCoinMeasure_uniformlyIntroenumerableEDegree_eq_zero`,
  `fairCoinMeasure_introenumerableEDegree_eq_zero`).
- `not_isPrefixComplexRandom_of_forall_ceEnumOp_wordSpliceSet`: shared prefix-free compression
  lemma for uniform splicing equations.
- Theorem 3.7 (`not_isUniformlyIntroenumerable_of_isMartinLofRandom`,
  `not_isUniformlyIntroenumerable_of_isNRandom_one`,
  `not_isUniformlyIntroenumerable_setToSeq_of_isNRandom_one`).
- Theorem 3.8 (`not_isIntroenumerable_of_isMartinLofRandom`,
  `not_isIntroenumerable_of_isNRandom_one`, `not_isIntroenumerable_setToSeq_of_isNRandom_one`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`):
- Section 2 (`\label{Cor_mea}`, lines 209–216):
  `fairCoinMeasure_uniformlyIntroenumerableEDegree_eq_zero`,
  `fairCoinMeasure_introenumerableEDegree_eq_zero` (unconditional measure-zero proofs)
- Section 3 (lines 279–338):
  - Theorem 3.5 (`\label{Thm_W3R}`, lines 279–291)
  - Theorem 3.6 (`\label{Thm_intro}`, lines 298–304)
  - Theorem 3.7 (`\label{Thm_No1}`, lines 308–318)
  - Theorem 3.8 (lines 322–338)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable TauCeti.Enumeration
open PaperLib PaperLib.Computability PaperLib.Enumeration

/-! ### Finite binary words as subsets of `ℕ` and splice helpers -/

section WordSet

/-- The finite subset of `ℕ` represented by a finite binary string `σ : List Bool`. -/
def wordSet (σ : List Bool) : Set ℕ := {x : ℕ | ∃ h : x < σ.length, σ[x] = true}

/-- Definitional unfolding of `wordSet`. -/
theorem wordSet_def (σ : List Bool) :
    wordSet σ = {x : ℕ | ∃ h : x < σ.length, σ[x] = true} := rfl

/-- Membership characterization for `wordSet`. -/
@[simp, grind =]
theorem mem_wordSet {σ : List Bool} {x : ℕ} :
    x ∈ wordSet σ ↔ ∃ h : x < σ.length, σ[x] = true := Iff.rfl

/-- `wordSet` of the empty word `[]` is `∅`. -/
@[simp, grind =]
theorem wordSet_nil : wordSet [] = ∅ := by ext x; simp

/-- Prefix extension `σ <+: τ` induces set inclusion `wordSet σ ⊆ wordSet τ`. -/
theorem wordSet_mono_prefix {σ τ : List Bool} (h : σ <+: τ) : wordSet σ ⊆ wordSet τ :=
  fun _ ⟨hxlen, hxtrue⟩ ↦
    ⟨lt_of_lt_of_le hxlen h.length_le, by rw [← h.getElem hxlen]; exact hxtrue⟩

/-- Every word `σ` satisfies `wordSet σ ⊆ wordSpliceSet σ A`. -/
theorem wordSet_subset_wordSpliceSet (σ : List Bool) (A : Set ℕ) :
    wordSet σ ⊆ wordSpliceSet σ A :=
  fun _ ⟨hxlen, hxtrue⟩ ↦ (mem_wordSpliceSet_of_lt hxlen).mpr hxtrue

/-- `wordSpliceSet σ A` decomposes as `wordSet σ ∪ {x | σ.length ≤ x ∧ x ∈ A}`. -/
theorem wordSpliceSet_eq_wordSet_union (σ : List Bool) (A : Set ℕ) :
    wordSpliceSet σ A = wordSet σ ∪ {x : ℕ | σ.length ≤ x ∧ x ∈ A} := by
  rw [wordSpliceSet_def, wordSet_def]

/-- Padding `b` with `false` bits shrinks `wordSpliceSet (b ++ List.replicate m false) A` inside
`wordSpliceSet b A`. -/
theorem wordSpliceSet_replicate_false_subset (b : List Bool) (m : ℕ) (A : Set ℕ) :
    wordSpliceSet (b ++ List.replicate m false) A ⊆ wordSpliceSet b A := by
  intro x hx
  by_cases hlt : x < b.length
  · have hlt' : x < (b ++ List.replicate m false).length := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [mem_wordSpliceSet_of_lt hlt', List.getElem_append_left hlt] at hx
    exact (mem_wordSpliceSet_of_lt hlt).mpr hx
  · have hle : b.length ≤ x := not_lt.mp hlt
    by_cases hlt' : x < (b ++ List.replicate m false).length
    · rw [mem_wordSpliceSet_of_lt hlt', List.getElem_append_right hle, List.getElem_replicate]
        at hx
      cases hx
    · rw [mem_wordSpliceSet_of_le (not_lt.mp hlt')] at hx
      exact (mem_wordSpliceSet_of_le hle).mpr hx

/-- `wordSpliceSet (List.replicate m false) A` equals `A \ (Finset.range m : Set ℕ)`. -/
theorem wordSpliceSet_replicate_false_nil (m : ℕ) (A : Set ℕ) :
    wordSpliceSet (List.replicate m false) A = A \ (Finset.range m : Set ℕ) := by
  ext x
  by_cases hx : x < m
  · rw [mem_wordSpliceSet_of_lt (by simpa using hx), List.getElem_replicate]
    simp [hx]
  · rw [mem_wordSpliceSet_of_le (by simp; omega)]
    simp [hx]

end WordSet

/-! ### C.e. operator transformations and $\Pi^0_3$ $\Psi$-autoreducibility -/

section ComplexityAndAutoreduction

private lemma ceEnumOp_mono {e : ℕ} {A B : Set ℕ} (h : A ⊆ B) :
    ceEnumOp e A ⊆ ceEnumOp e B := by
  simpa only [ceEnumOp_apply] using enumOp_mono Set.Subset.rfl h

private lemma mem_ceEnumOp_iff_exists_finset {e : ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ ceEnumOp e A ↔ ∃ F : Finset ℕ, (F : Set ℕ) ⊆ A ∧ x ∈ ceEnumOp e F := by
  simpa only [ceEnumOp_apply] using
    (mem_enumOp_iff_exists_finset (W := ceSet e) (A := A) (x := x))

private lemma lt_of_mem_bitIndices {v k : ℕ} (hk : k ∈ v.bitIndices) : k < v := by
  rw [Nat.mem_bitIndices] at hk
  exact k.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hk)

private def wordSpliceClauseSet (c : List Bool) (W : Set ℕ) : Set ℕ :=
  {z : ℕ | ∃ v : ℕ, Nat.pair z.unpair.1 v ∈ W ∧
    (∀ k ∈ v.bitIndices, k < c.length → c[k]? = some true) ∧
    z.unpair.2 = Nat.filterBitIndices v v (fun k ↦ decide (c.length ≤ k))}

private lemma rePred_wordSpliceClauseSet (c : List Bool) {W : Set ℕ} (hW : REPred (· ∈ W)) :
    REPred (· ∈ wordSpliceClauseSet c W) := by
  have h1 : REPred (fun p : ℕ × ℕ ↦ Nat.pair p.1.unpair.1 p.2 ∈ W) :=
    REPred.preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        Primrec.snd).to_comp hW
  have hbitRel : PrimrecRel (fun (k : ℕ) (_ : ℕ × ℕ) ↦ k < c.length → c[k]? = some true) := by
    have hlt : PrimrecPred (fun k : ℕ ↦ k < c.length) :=
      Primrec.nat_lt.comp Primrec.id (Primrec.const c.length)
    have hget : PrimrecPred (fun k : ℕ ↦ c[k]? = some true) :=
      Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.const c) Primrec.id)
        (Primrec.const (some true))
    exact ((hlt.not.or hget).of_eq fun _ ↦ imp_iff_not_or.symm).comp
      (Primrec.fst : Primrec (fun p : ℕ × (ℕ × ℕ) ↦ p.1))
  have h2 : REPred (fun p : ℕ × ℕ ↦ ∀ k ∈ p.2.bitIndices, k < c.length → c[k]? = some true) :=
    ((PrimrecRel.forall_mem_list hbitRel).comp
      (Primrec.nat_bitIndices.comp Primrec.snd) Primrec.id).computablePred.to_re
  have hfilt : Primrec (fun v : ℕ ↦ Nat.filterBitIndices v v (fun k ↦ decide (c.length ≤ k))) :=
    Primrec.nat_filterBitIndices Primrec.id Primrec.id
      ((Primrec.nat_le.comp (Primrec.const c.length) Primrec.snd).decide.to₂)
  have h3 : REPred (fun p : ℕ × ℕ ↦
      p.1.unpair.2 = Nat.filterBitIndices p.2 p.2 (fun k ↦ decide (c.length ≤ k))) :=
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (hfilt.comp Primrec.snd)).computablePred.to_re
  exact (REPred.exists_primcodable (h1.and (h2.and h3))).of_eq fun _ ↦ Iff.rfl

private lemma enumOp_wordSpliceClauseSet (c : List Bool) (W Y : Set ℕ) :
    enumOp (wordSpliceClauseSet c W) Y = enumOp W (wordSpliceSet c Y) := by
  ext x
  simp only [mem_enumOp, wordSpliceClauseSet, Set.mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · rintro ⟨u, ⟨v, hvW, hvc, rfl⟩, huY⟩
    refine ⟨v, hvW, fun k hk ↦ ?_⟩
    have hk' : k ∈ v.bitIndices := by simpa [Finset.equivBitIndices_apply] using hk
    by_cases hlt : k < c.length
    · have hget := hvc k hk' hlt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      exact (mem_wordSpliceSet_of_lt hlt).mpr hget
    · have hle : c.length ≤ k := not_lt.mp hlt
      have hkmem : k ∈ Finset.equivBitIndices
          (Nat.filterBitIndices v v (fun j ↦ decide (c.length ≤ j))) := by
        rw [Nat.equivBitIndices_filterBitIndices, Finset.mem_filter]
        exact ⟨hk, lt_of_mem_bitIndices hk', decide_eq_true hle⟩
      exact (mem_wordSpliceSet_of_le hle).mpr (huY hkmem)
  · rintro ⟨v, hvW, hvY⟩
    refine ⟨Nat.filterBitIndices v v (fun k ↦ decide (c.length ≤ k)), ⟨v, hvW, ?_, rfl⟩, ?_⟩
    · intro k hk hlt
      have hsp := hvY (by simpa [Finset.equivBitIndices_apply] using hk)
      rw [mem_wordSpliceSet_of_lt hlt] at hsp
      rw [List.getElem?_eq_getElem hlt, hsp]
    · intro k hk
      rw [Finset.mem_coe, Nat.equivBitIndices_filterBitIndices, Finset.mem_filter,
        decide_eq_true_eq] at hk
      have hsp := hvY hk.1
      rwa [mem_wordSpliceSet_of_le hk.2.2] at hsp

private def sdiffFinsetClauseSet (D : Finset ℕ) (W : Set ℕ) : Set ℕ :=
  {z : ℕ | z ∈ W ∧ ∀ k ∈ z.unpair.2.bitIndices, k ∉ D}

private lemma rePred_sdiffFinsetClauseSet (D : Finset ℕ) {W : Set ℕ} (hW : REPred (· ∈ W)) :
    REPred (· ∈ sdiffFinsetClauseSet D W) := by
  have hnot : REPred (fun p : ℕ × ℕ ↦ p.2 ∉ D) :=
    ((ComputablePred.finite D.finite_toSet).not.to_re).comp Computable.snd
  have hall : REPred (fun z : ℕ ↦ ∀ k ∈ z.unpair.2.bitIndices, k ∉ D) :=
    REPred.forall_mem_list
      (Primrec.nat_bitIndices.comp (Primrec.snd.comp Primrec.unpair)).to_comp hnot
  exact (hW.and hall).of_eq fun _ ↦ Iff.rfl

private lemma enumOp_sdiffFinsetClauseSet (D : Finset ℕ) (W Y : Set ℕ) :
    enumOp (sdiffFinsetClauseSet D W) Y = enumOp W (Y \ (D : Set ℕ)) := by
  ext x
  simp only [mem_enumOp, sdiffFinsetClauseSet, Set.mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · rintro ⟨u, ⟨huW, huD⟩, huY⟩
    refine ⟨u, huW, fun k hk ↦ ⟨huY hk, ?_⟩⟩
    exact huD k (by simpa [Finset.equivBitIndices_apply] using hk)
  · rintro ⟨u, huW, huYD⟩
    refine ⟨u, ⟨huW, fun k hk ↦ ?_⟩, fun k hk ↦ (huYD hk).1⟩
    exact (huYD (by simpa [Finset.equivBitIndices_apply] using hk)).2

private noncomputable def autoreduceEnumProc (W₁ W₂ : Set ℕ) (n : ℕ) (Z : ℕ → Bool) : Bool := by
  classical
  exact decide (n ∈ enumOp W₁ (seqToSet Z) ∨ (enumOp W₂ (seqToSet Z)).Finite)

private lemma autoreduceEnumProc_eq_true_iff (W₁ W₂ : Set ℕ) (n : ℕ) (Z : ℕ → Bool) :
    autoreduceEnumProc W₁ W₂ n Z = true ↔
      n ∈ enumOp W₁ (seqToSet Z) ∨ (enumOp W₂ (seqToSet Z)).Finite := by
  classical
  simp [autoreduceEnumProc]

private lemma autoreduceEnumProc_eq_false_iff (W₁ W₂ : Set ℕ) (n : ℕ) (Z : ℕ → Bool) :
    autoreduceEnumProc W₁ W₂ n Z = false ↔
      n ∉ enumOp W₁ (seqToSet Z) ∧ (enumOp W₂ (seqToSet Z)).Infinite := by
  rw [← Bool.not_eq_true, autoreduceEnumProc_eq_true_iff, not_or, Set.Infinite]

private lemma mem_enumOp_sdiff_singleton_iff {W : Set ℕ} {n t : ℕ} {Z : ℕ → Bool} :
    t ∈ enumOp W (seqToSet Z \ {n}) ↔ ∃ m u : ℕ, Nat.pair t u ∈ W ∧
      ∀ k ∈ u.bitIndices, k < (prefixWord Z m).length ∧ k ≠ n ∧
        (prefixWord Z m)[k]? = some true := by
  rw [mem_enumOp]
  constructor
  · rintro ⟨u, huW, huZ⟩
    refine ⟨u, u, huW, fun k hk ↦ ?_⟩
    have hklt : k < u := lt_of_mem_bitIndices hk
    have hmem := huZ (by simpa [Finset.equivBitIndices_apply] using hk)
    rw [Set.mem_sdiff, mem_seqToSet, Set.mem_singleton_iff] at hmem
    refine ⟨by simp [hklt], hmem.2, ?_⟩
    rw [List.getElem?_eq_getElem (by simp [hklt]), getElem_prefixWord, hmem.1]
  · rintro ⟨m, u, huW, hbits⟩
    refine ⟨u, huW, fun k hk ↦ ?_⟩
    obtain ⟨hklen, hkne, hkget⟩ := hbits k (by simpa [Finset.equivBitIndices_apply] using hk)
    rw [length_prefixWord] at hklen
    rw [List.getElem?_eq_getElem (by simp [hklen]), getElem_prefixWord, Option.some.injEq]
      at hkget
    exact ⟨hkget, hkne⟩

private lemma isLightfacePi0_three_autoreduceEnumProc {W₁ W₂ : Set ℕ}
    (hW₁ : REPred (· ∈ W₁)) (hW₂ : REPred (· ∈ W₂)) :
    IsLightfacePi0 3 {Z : ℕ → Bool | IsPsiAutoreducible (autoreduceEnumProc W₁ W₂) Z} := by
  let bitMatch (n : ℕ) (σ : List Bool) (k : ℕ) : Prop :=
    k < σ.length ∧ k ≠ n ∧ σ[k]? = some true
  have hbitMatch : PrimrecRel (fun (k : ℕ) (p : ℕ × List Bool) ↦ bitMatch p.1 p.2 k) :=
    ((Primrec.nat_lt.comp Primrec.fst
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).and
      ((Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).not.and
        (Primrec.eq.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
          (Primrec.const (some true))))).of_eq fun _ ↦ Iff.rfl
  let R₁ : ℕ × List Bool → Prop := fun p ↦
    ∃ u : ℕ, Nat.pair p.1 u ∈ W₁ ∧ ∀ k ∈ u.bitIndices, bitMatch p.1 p.2 k
  have hR₁ : REPred R₁ := by
    have ha : REPred (fun q : (ℕ × List Bool) × ℕ ↦ Nat.pair q.1.1 q.2 ∈ W₁) :=
      REPred.preimage
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp hW₁
    have hb : REPred (fun q : (ℕ × List Bool) × ℕ ↦
        ∀ k ∈ q.2.bitIndices, bitMatch q.1.1 q.1.2 k) :=
      ((PrimrecRel.forall_mem_list hbitMatch).comp
        (Primrec.nat_bitIndices.comp Primrec.snd) Primrec.fst).computablePred.to_re
    exact (REPred.exists_primcodable (ha.and hb)).of_eq fun _ ↦ Iff.rfl
  let F_P : ℕ → Set (ℕ → Bool) := fun n ↦ {Z : ℕ → Bool | n ∈ enumOp W₁ (seqToSet Z \ {n})}
  have hFP_eq : ∀ n : ℕ, F_P n = {Z : ℕ → Bool | ∃ m : ℕ, R₁ (n, prefixWord Z m)} := by
    intro n; ext Z
    simp only [F_P, Set.mem_ofPred_eq, mem_enumOp_sdiff_singleton_iff, R₁, bitMatch]
  have hFP_sig : IsUniformLightfaceSigma0 1 F_P :=
    (isLightfaceSigma0_one_of_rePred hR₁).of_eq fun n ↦ (hFP_eq n).symm
  have hFP_pi : IsUniformLightfacePi0 1 (fun n ↦ (F_P n)ᶜ) :=
    (isUniformLightfacePi0_one_of_rePred hR₁).of_eq fun n ↦ by
      rw [hFP_eq n]; ext Z; simp
  let R₂ : (ℕ × ℕ) × List Bool → Prop := fun p ↦
    ∃ tu : ℕ × ℕ, p.1.2 < tu.1 ∧ Nat.pair tu.1 tu.2 ∈ W₂ ∧
      ∀ k ∈ tu.2.bitIndices, bitMatch p.1.1 p.2 k
  have hR₂ : REPred R₂ := by
    have hlt : REPred (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦ q.1.1.2 < q.2.1) :=
      (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).computablePred.to_re
    have hw : REPred (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦
        Nat.pair q.2.1 q.2.2 ∈ W₂) :=
      REPred.preimage
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to_comp hW₂
    have hb : REPred (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦
        ∀ k ∈ q.2.2.bitIndices, bitMatch q.1.1.1 q.1.2 k) :=
      ((PrimrecRel.forall_mem_list hbitMatch).comp
        (Primrec.nat_bitIndices.comp (Primrec.snd.comp Primrec.snd))
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst))).computablePred.to_re
    exact (REPred.exists_primcodable (hlt.and (hw.and hb))).of_eq fun _ ↦ Iff.rfl
  let H_Q : ℕ × ℕ → Set (ℕ → Bool) := fun np ↦
    {Z : ℕ → Bool | ∀ t > np.2, t ∉ enumOp W₂ (seqToSet Z \ {np.1})}
  have hHQ_eq : ∀ np : ℕ × ℕ,
      H_Q np = {Z : ℕ → Bool | ∀ m : ℕ, ¬ R₂ (np, prefixWord Z m)} := by
    intro ⟨n, p⟩; ext Z
    simp only [H_Q, Set.mem_ofPred_eq, R₂, bitMatch]
    constructor
    · intro hall m ⟨⟨t, u⟩, htp, huW, hbits⟩
      exact hall t htp (mem_enumOp_sdiff_singleton_iff.mpr ⟨m, u, huW, hbits⟩)
    · intro hall t htp ht
      obtain ⟨m, u, huW, hbits⟩ := mem_enumOp_sdiff_singleton_iff.mp ht
      exact hall m ⟨(t, u), htp, huW, hbits⟩
  have hHQ_pi : IsUniformLightfacePi0 1 H_Q :=
    (isUniformLightfacePi0_one_of_rePred hR₂).of_eq fun np ↦ (hHQ_eq np).symm
  let F_Q : ℕ → Set (ℕ → Bool) := fun n ↦
    {Z : ℕ → Bool | (enumOp W₂ (seqToSet Z \ {n})).Finite}
  have hFQ_eq : ∀ n : ℕ, F_Q n = ⋃ p : ℕ, H_Q (n, p) := by
    intro n; ext Z
    simp only [F_Q, H_Q, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hfin
      refine ⟨hfin.toFinset.sup id, fun t ht hmem ↦ ?_⟩
      have hle : t ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
      omega
    · rintro ⟨p, hp⟩
      refine (Finset.finite_toSet (Finset.range (p + 1))).subset fun t ht ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      exact hp t (by omega) ht
  have hFQ_sig : IsUniformLightfaceSigma0 2 F_Q :=
    hHQ_pi.iUnion_nat.of_eq fun n ↦ (hFQ_eq n).symm
  have hFQ_pi : IsUniformLightfacePi0 2 (fun n ↦ (F_Q n)ᶜ) :=
    hFQ_sig.of_eq fun n ↦ (compl_compl (F_Q n)).symm
  have hbitF : IsUniformLightfaceSigma0 0 (fun n : ℕ ↦ {Z : ℕ → Bool | Z n = false}) :=
    isUniformLightfaceSigma0_zero_bit Computable.id (Computable.const false)
  have hbitT : IsUniformLightfacePi0 0 (fun n : ℕ ↦ {Z : ℕ → Bool | Z n = true}) :=
    isUniformLightfacePi0_zero_bit Computable.id (Computable.const true)
  let posBr : ℕ → Set (ℕ → Bool) := fun n ↦
    {Z : ℕ → Bool | Z n = false} ∪ (F_P n ∪ F_Q n)
  let negBr : ℕ → Set (ℕ → Bool) := fun n ↦
    {Z : ℕ → Bool | Z n = true} ∪ ((F_P n)ᶜ ∩ (F_Q n)ᶜ)
  have hposBr : IsUniformLightfacePi0 3 posBr :=
    ((hbitF.of_le (by omega)).union (hFP_sig.succ.union hFQ_sig)).pi_succ
  have hnegBr : IsUniformLightfacePi0 3 negBr :=
    ((hbitT.of_le (by omega)).union (hFP_pi.succ.inter hFQ_pi)).succ
  have hPi : IsUniformLightfacePi0 3 (fun _ : Unit ↦ ⋂ n : ℕ, posBr n ∩ negBr n) :=
    ((hposBr.inter hnegBr).preimage Computable.snd).iInter_nat_pos
  refine hPi.of_eq fun _ ↦ ?_
  ext Z
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
    Set.mem_ofPred_eq, posBr, negBr, F_P, F_Q, isPsiAutoreducible_iff]
  refine forall_congr' fun n ↦ ?_
  cases hZn : Z n
  · conv_rhs => rw [eq_comm, autoreduceEnumProc_eq_false_iff, seqToSet_clearBit]
    simp only [Bool.false_eq_true, false_or, true_or, true_and]
    rfl
  · conv_rhs => rw [eq_comm, autoreduceEnumProc_eq_true_iff, seqToSet_clearBit]
    simp

end ComplexityAndAutoreduction

/-! ### Theorem 3.5: Weakly 3-random sets do not have uniformly introenumerable e-degree -/

section Theorem35

/-- **Theorem 3.5**: No weakly `3`-random sequence `X : ℕ → Bool` defines a
set `seqToSet X` with uniformly introenumerable enumeration degree. -/
theorem not_hasUniformlyIntroenumerableEDegree_of_isWeaklyNRandom_three
    {X : ℕ → Bool} (hX : IsWeaklyNRandom 3 X) :
    ¬ HasUniformlyIntroenumerableEDegree (seqToSet X) := by
  intro hUI
  obtain ⟨B, hAB, hB⟩ := hasUniformlyIntroenumerableEDegree_iff.mp hUI
  obtain ⟨δ, hδ⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (enumerationEquiv_iff.mp hAB).1
  obtain ⟨φ, hφ⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (enumerationEquiv_iff.mp hAB).2
  obtain ⟨hBinf, γ, hγ⟩ := isUniformlyIntroenumerable_iff_exists_ceEnumOp.mp hB
  let compW : Set ℕ := enumOpComp (ceSet δ) (enumOpComp (ceSet γ) (ceSet φ))
  have hcompW : REPred (· ∈ compW) :=
    (rePred_mem_ceSet δ).enumOpComp ((rePred_mem_ceSet γ).enumOpComp (rePred_mem_ceSet φ))
  have hcompW_eq : ∀ Z : Set ℕ, enumOp compW Z = ceEnumOp δ (ceEnumOp γ (ceEnumOp φ Z)) :=
    fun Z ↦ by simp only [compW, enumOp_enumOpComp, ceEnumOp_apply]
  let Ψ := autoreduceEnumProc compW (ceSet φ)
  have hauto : IsPsiAutoreducible Ψ X := by
    intro n
    have hseq : seqToSet (clearBit X n) = seqToSet X \ {n} := seqToSet_clearBit X n
    by_cases hn : n ∈ seqToSet X
    · have hXt : X n = true := hn
      have hsub : ceEnumOp φ (seqToSet X \ {n}) ⊆ B := by
        rw [← hφ]; exact ceEnumOp_mono Set.sdiff_subset
      by_cases hfin : (ceEnumOp φ (seqToSet X \ {n})).Finite
      · have htrue : Ψ n (clearBit X n) = true := by
          rw [autoreduceEnumProc_eq_true_iff, hseq, ← ceEnumOp_apply]; exact Or.inr hfin
        exact hXt.trans htrue.symm
      · have hγeq : ceEnumOp γ (ceEnumOp φ (seqToSet X \ {n})) = B := hγ _ hsub hfin
        have htrue : Ψ n (clearBit X n) = true := by
          rw [autoreduceEnumProc_eq_true_iff, hseq, hcompW_eq, hγeq, hδ]; exact Or.inl hn
        exact hXt.trans htrue.symm
    · have hXf : X n = false := notMem_seqToSet.mp hn
      have hdiff : seqToSet X \ {n} = seqToSet X := Set.sdiff_singleton_eq_self hn
      have hγB : ceEnumOp γ B = B := hγ B Set.Subset.rfl hBinf
      have hfalse : Ψ n (clearBit X n) = false := by
        rw [autoreduceEnumProc_eq_false_iff, hseq, hdiff, hcompW_eq, hφ, hγB, hδ,
          ← ceEnumOp_apply, hφ]
        exact ⟨hn, hBinf⟩
      exact hXf.trans hfalse.symm
  let S : Set (ℕ → Bool) := {Z : ℕ → Bool | IsPsiAutoreducible Ψ Z}
  have hSpi : IsLightfacePi0 3 S :=
    isLightfacePi0_three_autoreduceEnumProc hcompW (rePred_mem_ceSet φ)
  have hS0 : fairCoinMeasure S = 0 :=
    fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible Ψ hSpi.measurableSet (fun _ h ↦ h)
  exact hX S hSpi hS0 hauto

/-- Set-theoretic form of Theorem 3.5. -/
theorem not_hasUniformlyIntroenumerableEDegree_setToSeq_of_isWeaklyNRandom_three
    {A : Set ℕ} (hA : IsWeaklyNRandom 3 (setToSeq A)) :
    ¬ HasUniformlyIntroenumerableEDegree A := by
  rw [← seqToSet_setToSeq A]
  exact not_hasUniformlyIntroenumerableEDegree_of_isWeaklyNRandom_three hA

/-- Corollary of Theorem 3.5 for `3`-random sequences. -/
theorem not_hasUniformlyIntroenumerableEDegree_of_isNRandom_three
    {X : ℕ → Bool} (hX : IsNRandom 3 X) :
    ¬ HasUniformlyIntroenumerableEDegree (seqToSet X) :=
  not_hasUniformlyIntroenumerableEDegree_of_isWeaklyNRandom_three hX.isWeaklyNRandom

end Theorem35

/-! ### Theorem 3.6: No weakly 3-random set has introenumerable e-degree -/

section Theorem36

private lemma ceEnumOp_subset_of_not_case1 {A B : Set ℕ} {φ i : ℕ} {c : List Bool} {D : Finset ℕ}
    (hnot1 : ¬ ∃ e : List Bool, c <+: e ∧
      (∀ x (hx : x < e.length), e[x] = true ↔
        x ∈ wordSpliceSet c (ceEnumOp φ (A \ (D : Set ℕ)))) ∧
      (ceEnumOp i (wordSet e) \ B).Nonempty)
    {S : Set ℕ} (hS : S ⊆ wordSpliceSet c (ceEnumOp φ (A \ (D : Set ℕ)))) :
    ceEnumOp i S ⊆ B := by
  classical
  intro y hy
  obtain ⟨F, hFS, hyF⟩ := mem_ceEnumOp_iff_exists_finset.mp hy
  let M : ℕ := max c.length (F.sup (· + 1))
  let target : Set ℕ := wordSpliceSet c (ceEnumOp φ (A \ (D : Set ℕ)))
  let e : List Bool := List.ofFn fun x : Fin M ↦ decide (x.1 ∈ target)
  have hce : c <+: e := by
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [e, M]) fun k hkc _ ↦ ?_
    simp [e, List.getElem_take, target, mem_wordSpliceSet_of_lt hkc]
  have he_spec : ∀ x (hx : x < e.length), e[x] = true ↔ x ∈ target := by
    intro x hx
    simp only [e, List.length_ofFn] at hx
    simp [e]
  have hFe : (F : Set ℕ) ⊆ wordSet e := by
    intro x hxF
    have hsup : x + 1 ≤ F.sup (· + 1) := Finset.le_sup (f := (· + 1)) hxF
    have hxM : x < e.length := by simp only [e, List.length_ofFn, M]; omega
    exact ⟨hxM, (he_spec x hxM).mpr (hS (hFS hxF))⟩
  have hye : y ∈ ceEnumOp i (wordSet e) := ceEnumOp_mono hFe hyF
  by_contra hyB
  exact hnot1 ⟨e, hce, he_spec, y, hye, hyB⟩

private lemma intro_stageFailure_contradiction {X : ℕ → Bool} (hX : IsWeaklyNRandom 3 X)
    {B : Set ℕ} {δ φ i : ℕ} (hδ : ceEnumOp δ B = seqToSet X)
    (c : List Bool) (D : Finset ℕ)
    (hInf : (ceEnumOp φ (seqToSet X \ (D : Set ℕ))).Infinite)
    (hnot1 : ¬ ∃ e : List Bool, c <+: e ∧
      (∀ x (hx : x < e.length), e[x] = true ↔
        x ∈ wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ)))) ∧
      (ceEnumOp i (wordSet e) \ B).Nonempty)
    (hnot2 : ¬ ∃ (e : List Bool) (n : ℕ), c <+: e ∧
      (∀ x (hx : x < e.length), e[x] = true ↔
        x ∈ wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ)))) ∧
      (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ))).Infinite ∧
      ceEnumOp i (wordSpliceSet e (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ)))) ⊂ B) :
    False := by
  let W_D : Set ℕ := sdiffFinsetClauseSet D (ceSet φ)
  let W₁ : Set ℕ := enumOpComp (ceSet δ) (enumOpComp (wordSpliceClauseSet c (ceSet i)) W_D)
  have hWD : REPred (· ∈ W_D) := rePred_sdiffFinsetClauseSet D (rePred_mem_ceSet φ)
  have hW₁ : REPred (· ∈ W₁) :=
    (rePred_mem_ceSet δ).enumOpComp
      ((rePred_wordSpliceClauseSet c (rePred_mem_ceSet i)).enumOpComp hWD)
  have hW₁_eq : ∀ Z : Set ℕ, enumOp W₁ Z =
      ceEnumOp δ (ceEnumOp i (wordSpliceSet c (ceEnumOp φ (Z \ (D : Set ℕ))))) := fun Z ↦ by
    simp only [W₁, W_D, enumOp_enumOpComp, enumOp_wordSpliceClauseSet,
      enumOp_sdiffFinsetClauseSet, ceEnumOp_apply]
  have hWD_eq : ∀ Z : Set ℕ, enumOp W_D Z = ceEnumOp φ (Z \ (D : Set ℕ)) := fun Z ↦ by
    simp only [W_D, enumOp_sdiffFinsetClauseSet, ceEnumOp_apply]
  let Ψ := autoreduceEnumProc W₁ W_D
  have hc_spec : ∀ x (hx : x < c.length),
      c[x] = true ↔ x ∈ wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ))) :=
    fun _ hx ↦ (mem_wordSpliceSet_of_lt hx).symm
  have hauto : IsPsiAutoreducible Ψ X := by
    intro n
    have hseq : seqToSet (clearBit X n) = seqToSet X \ {n} := seqToSet_clearBit X n
    have hdiff_ins : (seqToSet X \ {n}) \ (D : Set ℕ) =
        seqToSet X \ (insert n D : Finset ℕ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert]
      tauto
    by_cases hn : n ∈ seqToSet X
    · have hXt : X n = true := hn
      by_cases hfin : (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ))).Finite
      · have htrue : Ψ n (clearBit X n) = true := by
          rw [autoreduceEnumProc_eq_true_iff, hseq, hWD_eq, hdiff_ins]; exact Or.inr hfin
        exact hXt.trans htrue.symm
      · have hsub_sp :
            wordSpliceSet c (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ))) ⊆
              wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ))) :=
          wordSpliceSet_mono c <| ceEnumOp_mono fun x hx ↦ by
            simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, not_or] at hx ⊢
            exact ⟨hx.1, hx.2.2⟩
        have hsubB :
            ceEnumOp i (wordSpliceSet c (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ)))) ⊆
              B :=
          ceEnumOp_subset_of_not_case1 hnot1 hsub_sp
        have heqB :
            ceEnumOp i (wordSpliceSet c (ceEnumOp φ (seqToSet X \ (insert n D : Finset ℕ)))) =
              B := by
          by_contra hne
          exact hnot2
            ⟨c, n, List.prefix_refl c, hc_spec, hfin, ssubset_iff_subset_ne.mpr ⟨hsubB, hne⟩⟩
        have htrue : Ψ n (clearBit X n) = true := by
          rw [autoreduceEnumProc_eq_true_iff, hseq, hW₁_eq, hdiff_ins, heqB, hδ]; exact Or.inl hn
        exact hXt.trans htrue.symm
    · have hXf : X n = false := notMem_seqToSet.mp hn
      have hdiff_eq : seqToSet X \ (insert n D : Finset ℕ) = seqToSet X \ (D : Set ℕ) := by
        ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, not_or]
        exact ⟨fun ⟨hxX, _, hxD⟩ ↦ ⟨hxX, hxD⟩, fun ⟨hxX, hxD⟩ ↦ ⟨hxX, fun h ↦ hn (h ▸ hxX), hxD⟩⟩
      have hsubB : ceEnumOp i (wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ)))) ⊆ B :=
        ceEnumOp_subset_of_not_case1 hnot1 Set.Subset.rfl
      have heqB : ceEnumOp i (wordSpliceSet c (ceEnumOp φ (seqToSet X \ (D : Set ℕ)))) = B := by
        by_contra hne
        refine hnot2 ⟨c, n, List.prefix_refl c, hc_spec, hdiff_eq ▸ hInf, ?_⟩
        rw [hdiff_eq]
        exact ssubset_iff_subset_ne.mpr ⟨hsubB, hne⟩
      have hfalse : Ψ n (clearBit X n) = false := by
        rw [autoreduceEnumProc_eq_false_iff, hseq, hW₁_eq, hWD_eq, hdiff_ins, hdiff_eq, heqB, hδ]
        exact ⟨hn, hInf⟩
      exact hXf.trans hfalse.symm
  let S : Set (ℕ → Bool) := {Z : ℕ → Bool | IsPsiAutoreducible Ψ Z}
  have hSpi : IsLightfacePi0 3 S := isLightfacePi0_three_autoreduceEnumProc hW₁ hWD
  have hS0 : fairCoinMeasure S = 0 :=
    fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible Ψ hSpi.measurableSet (fun _ h ↦ h)
  exact hX S hSpi hS0 hauto

private noncomputable def extendAlong (b : List Bool) (A : Set ℕ) (N : ℕ) : List Bool := by
  classical
  exact b ++ (List.range N).map (fun j ↦ decide (b.length + j ∈ A))

private lemma length_extendAlong (b : List Bool) (A : Set ℕ) (N : ℕ) :
    (extendAlong b A N).length = b.length + N := by
  simp [extendAlong]

private lemma prefix_extendAlong (b : List Bool) (A : Set ℕ) (N : ℕ) :
    b <+: extendAlong b A N := List.prefix_append _ _

private lemma extendAlong_prefix_of_le (b : List Bool) (A : Set ℕ) {M N : ℕ} (hMN : M ≤ N) :
    extendAlong b A M <+: extendAlong b A N := by
  classical
  refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [length_extendAlong, hMN]) ?_)
  intro i hi1 _
  simp only [extendAlong, List.getElem_take]
  by_cases hlt : i < b.length
  · simp [List.getElem_append_left, hlt]
  · have hge : b.length ≤ i := not_lt.mp hlt
    rw [length_extendAlong] at hi1
    simp [List.getElem_append_right hge]

private lemma getElem_extendAlong_ge {b : List Bool} {A : Set ℕ} {N x : ℕ}
    (hle : b.length ≤ x) (hlt : x < (extendAlong b A N).length) :
    (extendAlong b A N)[x] = true ↔ x ∈ A := by
  classical
  have hxN : x - b.length < N := by rw [length_extendAlong] at hlt; omega
  have heq : (extendAlong b A N)[x] = decide (b.length + (x - b.length) ∈ A) := by
    simp [extendAlong, hle, List.getElem_append_right hle]
  rw [heq, show b.length + (x - b.length) = x by omega, decide_eq_true_iff]

private lemma wordSet_extendAlong_subset {b : List Bool} {A : Set ℕ} {N : ℕ}
    (hb : wordSet b ⊆ A) : wordSet (extendAlong b A N) ⊆ A := by
  intro x ⟨hxlen, hxtrue⟩
  by_cases hlt : x < b.length
  · have hget : (extendAlong b A N)[x] = b[x] := by
      simp [extendAlong, List.getElem_append_left hlt]
    exact hb ⟨hlt, hget ▸ hxtrue⟩
  · exact (getElem_extendAlong_ge (not_lt.mp hlt) hxlen).mp hxtrue

/-- **Theorem 3.6**: No weakly `3`-random sequence `X : ℕ → Bool` defines a
set `seqToSet X` with introenumerable enumeration degree. -/
theorem not_hasIntroenumerableEDegree_of_isWeaklyNRandom_three
    {X : ℕ → Bool} (hX : IsWeaklyNRandom 3 X) :
    ¬ HasIntroenumerableEDegree (seqToSet X) := by
  classical
  intro hIntro
  obtain ⟨B, hAB, hB⟩ := hasIntroenumerableEDegree_iff.mp hIntro
  obtain ⟨hBinf, hB⟩ := isIntroenumerable_iff.mp hB
  obtain ⟨δ, hδ⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (enumerationEquiv_iff.mp hAB).1
  obtain ⟨φ, hφ⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (enumerationEquiv_iff.mp hAB).2
  let A := seqToSet X
  let State := {p : List Bool × Finset ℕ //
    wordSet p.1 ⊆ B ∧ (ceEnumOp φ (A \ (p.2 : Set ℕ))).Infinite}
  let StepRel (i : ℕ) (s s' : State) : Prop :=
    s.1.1 <+: s'.1.1 ∧ s.1.2 ⊆ s'.1.2 ∧
    (∃ m : ℕ, m ∈ wordSet s'.1.1 ∧ s.1.1.length ≤ m) ∧
    (∀ x ≥ s.1.1.length, x ∈ wordSet s'.1.1 → x ∈ ceEnumOp φ (A \ (s.1.2 : Set ℕ))) ∧
    ((ceEnumOp i (wordSet s'.1.1) \ B).Nonempty ∨
      ceEnumOp i (wordSpliceSet s'.1.1 (ceEnumOp φ (A \ (s'.1.2 : Set ℕ)))) ⊂ B)
  have hstep_exists : ∀ (i : ℕ) (s : State), ∃ s' : State, StepRel i s s' := by
    intro i ⟨⟨c, D⟩, hcB, hInf⟩
    let Φ_D := ceEnumOp φ (A \ (D : Set ℕ))
    have hΦD_sub : Φ_D ⊆ B := by rw [← hφ]; exact ceEnumOp_mono Set.sdiff_subset
    by_cases hCase1 : ∃ e : List Bool, c <+: e ∧
        (∀ x (hx : x < e.length), e[x] = true ↔ x ∈ wordSpliceSet c Φ_D) ∧
        (ceEnumOp i (wordSet e) \ B).Nonempty
    · obtain ⟨e, hce, he_spec, y, hye, hyB⟩ := hCase1
      obtain ⟨m, hmΦ, hm_gt⟩ := hInf.exists_gt (max e.length c.length)
      let c' : List Bool := List.ofFn fun x : Fin (m + 1) ↦ decide (x.1 ∈ wordSpliceSet c Φ_D)
      have hc'len : c'.length = m + 1 := List.length_ofFn
      have hec' : e <+: c' := by
        rw [List.prefix_iff_eq_take]
        refine List.ext_getElem (by simp [hc'len]; omega) fun k hke _ ↦ ?_
        have hkm : k < m + 1 := by omega
        simp only [c', List.getElem_take, List.getElem_ofFn]
        exact Bool.eq_iff_iff.mpr (by simp [he_spec k hke])
      have hc'B : wordSet c' ⊆ B := by
        intro x ⟨_, hxtrue⟩
        simp only [c', List.getElem_ofFn, decide_eq_true_eq] at hxtrue
        by_cases hlt : x < c.length
        · exact hcB ⟨hlt, (mem_wordSpliceSet_of_lt hlt).mp hxtrue⟩
        · exact hΦD_sub ((mem_wordSpliceSet_of_le (not_lt.mp hlt)).mp hxtrue)
      have hm_mem : m ∈ wordSet c' := ⟨by simp [hc'len], by
        simp only [c', List.getElem_ofFn, decide_eq_true_eq]
        exact (mem_wordSpliceSet_of_le (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_gt))).mpr
          hmΦ⟩
      have htail : ∀ x ≥ c.length, x ∈ wordSet c' → x ∈ Φ_D := by
        intro x hxc ⟨_, hxtrue⟩
        simp only [c', List.getElem_ofFn, decide_eq_true_eq] at hxtrue
        exact (mem_wordSpliceSet_of_le hxc).mp hxtrue
      exact ⟨⟨(c', D), hc'B, hInf⟩, hce.trans hec', Finset.Subset.rfl,
        ⟨m, hm_mem, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_gt)⟩, htail,
        Or.inl ⟨y, ceEnumOp_mono (wordSet_mono_prefix hec') hye, hyB⟩⟩
    · by_cases hCase2 : ∃ (e : List Bool) (n : ℕ), c <+: e ∧
          (∀ x (hx : x < e.length), e[x] = true ↔ x ∈ wordSpliceSet c Φ_D) ∧
          (ceEnumOp φ (A \ (insert n D : Finset ℕ))).Infinite ∧
          ceEnumOp i (wordSpliceSet e (ceEnumOp φ (A \ (insert n D : Finset ℕ)))) ⊂ B
      · obtain ⟨e, n, hce, he_spec, hInf', hssub⟩ := hCase2
        let D' := insert n D
        let Φ_D' := ceEnumOp φ (A \ (D' : Set ℕ))
        have hΦD'_sub : Φ_D' ⊆ Φ_D := ceEnumOp_mono fun x hx ↦ by
          simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, D', not_or] at hx ⊢
          exact ⟨hx.1, hx.2.2⟩
        obtain ⟨m, hmΦ', hm_gt⟩ := hInf'.exists_gt (max e.length c.length)
        let c' : List Bool :=
          List.ofFn fun x : Fin (m + 1) ↦ decide (x.1 ∈ wordSpliceSet e Φ_D')
        have hc'len : c'.length = m + 1 := List.length_ofFn
        have hec' : e <+: c' := by
          rw [List.prefix_iff_eq_take]
          refine List.ext_getElem (by simp [hc'len]; omega) fun k hke _ ↦ ?_
          simp only [c', List.getElem_take, List.getElem_ofFn]
          exact Bool.eq_iff_iff.mpr (by simp [mem_wordSpliceSet_of_lt hke])
        have hc'B : wordSet c' ⊆ B := by
          intro x ⟨_, hxtrue⟩
          simp only [c', List.getElem_ofFn, decide_eq_true_eq] at hxtrue
          by_cases hlt : x < e.length
          · have hsp := (he_spec x hlt).mp ((mem_wordSpliceSet_of_lt hlt).mp hxtrue)
            by_cases hltc : x < c.length
            · exact hcB ⟨hltc, (mem_wordSpliceSet_of_lt hltc).mp hsp⟩
            · exact hΦD_sub ((mem_wordSpliceSet_of_le (not_lt.mp hltc)).mp hsp)
          · exact hΦD_sub (hΦD'_sub ((mem_wordSpliceSet_of_le (not_lt.mp hlt)).mp hxtrue))
        have hm_mem : m ∈ wordSet c' := ⟨by simp [hc'len], by
          simp only [c', List.getElem_ofFn, decide_eq_true_eq]
          exact (mem_wordSpliceSet_of_le (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm_gt))).mpr
            hmΦ'⟩
        have htail : ∀ x ≥ c.length, x ∈ wordSet c' → x ∈ Φ_D := by
          intro x hxc ⟨_, hxtrue⟩
          simp only [c', List.getElem_ofFn, decide_eq_true_eq] at hxtrue
          by_cases hlte : x < e.length
          · exact (mem_wordSpliceSet_of_le hxc).mp
              ((he_spec x hlte).mp ((mem_wordSpliceSet_of_lt hlte).mp hxtrue))
          · exact hΦD'_sub ((mem_wordSpliceSet_of_le (not_lt.mp hlte)).mp hxtrue)
        have hsp_eq : wordSpliceSet c' Φ_D' = wordSpliceSet e Φ_D' := by
          ext x
          by_cases hlte : x < e.length
          · have hltc' : x < c'.length := lt_of_lt_of_le hlte hec'.length_le
            rw [mem_wordSpliceSet_of_lt hltc', mem_wordSpliceSet_of_lt hlte, hec'.getElem hlte]
          · by_cases hltc' : x < c'.length
            · rw [mem_wordSpliceSet_of_lt hltc']
              simp only [c', List.getElem_ofFn, decide_eq_true_eq,
                mem_wordSpliceSet_of_le (not_lt.mp hlte)]
            · rw [mem_wordSpliceSet_of_le (not_lt.mp hltc'),
                mem_wordSpliceSet_of_le (le_trans hec'.length_le (not_lt.mp hltc'))]
        refine ⟨⟨(c', D'), hc'B, hInf'⟩, hce.trans hec', Finset.subset_insert n D,
          ⟨m, hm_mem, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_gt)⟩, htail, Or.inr ?_⟩
        rw [hsp_eq]; exact hssub
      · exact (intro_stageFailure_contradiction hX hδ c D hInf hCase1 hCase2).elim
  let init : State := ⟨([], ∅), by simp, by simpa [A, hφ] using hBinf⟩
  let seq : ℕ → State := Nat.rec init fun i prev ↦ Classical.choose (hstep_exists i prev)
  have hseq_step : ∀ i : ℕ, StepRel i (seq i) (seq (i + 1)) := fun i ↦
    Classical.choose_spec (hstep_exists i (seq i))
  have hseq_pref : ∀ {i j : ℕ}, i ≤ j → (seq i).1.1 <+: (seq j).1.1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => exact ih.trans (hseq_step k).1
  have hseq_D : ∀ {i j : ℕ}, i ≤ j → (seq i).1.2 ⊆ (seq j).1.2 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.rfl
    | succ k _ ih => exact ih.trans (hseq_step k).2.1
  let C : Set ℕ := ⋃ i : ℕ, wordSet (seq i).1.1
  have hCB : C ⊆ B := Set.iUnion_subset fun i ↦ (seq i).2.1
  let mSeq : ℕ → ℕ := fun i ↦ Classical.choose (hseq_step i).2.2.1
  have hmSeq_spec : ∀ i : ℕ, mSeq i ∈ wordSet (seq (i + 1)).1.1 ∧ (seq i).1.1.length ≤ mSeq i :=
    fun i ↦ Classical.choose_spec (hseq_step i).2.2.1
  have hmSeq_strict : StrictMono mSeq := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    exact lt_of_lt_of_le ((mem_wordSet.mp (hmSeq_spec i).1).1) (hmSeq_spec (i + 1)).2
  have hCinf : C.Infinite :=
    Set.infinite_of_injective_forall_mem hmSeq_strict.injective
      fun i ↦ Set.mem_iUnion.mpr ⟨i + 1, (hmSeq_spec i).1⟩
  obtain ⟨i, hWC⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (hB C hCB hCinf)
  have hC_sub_sp : C ⊆
      wordSpliceSet (seq (i + 1)).1.1 (ceEnumOp φ (A \ ((seq (i + 1)).1.2 : Set ℕ))) := by
    refine Set.iUnion_subset fun j ↦ ?_
    by_cases hij : j ≤ i + 1
    · exact (wordSet_mono_prefix (hseq_pref hij)).trans (wordSet_subset_wordSpliceSet _ _)
    · have hij' : i + 1 ≤ j := Nat.le_of_not_ge hij
      clear hij
      induction j, hij' using Nat.le_induction with
      | base => exact wordSet_subset_wordSpliceSet _ _
      | succ k hk ih =>
        intro x hx
        by_cases hxk : x < (seq k).1.1.length
        · exact ih ⟨hxk, by rw [(hseq_step k).1.getElem hxk]; exact (mem_wordSet.mp hx).2⟩
        · have hxk_ge : (seq k).1.1.length ≤ x := not_lt.mp hxk
          have hxΦ1 : x ∈ ceEnumOp φ (A \ ((seq (i + 1)).1.2 : Set ℕ)) :=
            ceEnumOp_mono (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr (hseq_D hk)))
              ((hseq_step k).2.2.2.1 x hxk_ge hx)
          exact (mem_wordSpliceSet_of_le (le_trans (hseq_pref hk).length_le hxk_ge)).mpr hxΦ1
  rcases (hseq_step i).2.2.2.2 with ⟨y, hyC, hyB⟩ | hssub
  · have hy' : y ∈ ceEnumOp i C :=
      ceEnumOp_mono (Set.subset_iUnion (fun j ↦ wordSet (seq j).1.1) (i + 1)) hyC
    rw [hWC] at hy'; exact hyB hy'
  · have hsub : ceEnumOp i C ⊆ ceEnumOp i
        (wordSpliceSet (seq (i + 1)).1.1 (ceEnumOp φ (A \ ((seq (i + 1)).1.2 : Set ℕ)))) :=
      ceEnumOp_mono hC_sub_sp
    rw [hWC] at hsub; exact hssub.not_subset hsub

/-- Set-theoretic form of Theorem 3.6. -/
theorem not_hasIntroenumerableEDegree_setToSeq_of_isWeaklyNRandom_three
    {A : Set ℕ} (hA : IsWeaklyNRandom 3 (setToSeq A)) :
    ¬ HasIntroenumerableEDegree A := by
  rw [← seqToSet_setToSeq A]
  exact not_hasIntroenumerableEDegree_of_isWeaklyNRandom_three hA

/-- Corollary of Theorem 3.6 for `3`-random sequences. -/
theorem not_hasIntroenumerableEDegree_of_isNRandom_three
    {X : ℕ → Bool} (hX : IsNRandom 3 X) :
    ¬ HasIntroenumerableEDegree (seqToSet X) :=
  not_hasIntroenumerableEDegree_of_isWeaklyNRandom_three hX.isWeaklyNRandom

end Theorem36

/-! ### Shared prefix-free compression machine and Theorems 3.7 & 3.8 -/

section CompressionAndOneRandom

private def splitSelfDelim (p : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex p with
  | none => none
  | some (len, rest) => if len ≤ rest.length then some (rest.take len, rest.drop len) else none

private lemma splitSelfDelim_selfDelim_append (s tail : List Bool) :
    splitSelfDelim (selfDelim s ++ tail) = some (s, tail) := by
  have heq : selfDelim s ++ tail = encodeWithIndex s.length (s ++ tail) := by
    simp [selfDelim_def, encodeWithIndex_def, List.append_assoc]
  rw [splitSelfDelim, heq, decodeWithIndex_encodeWithIndex]
  simp

private lemma splitSelfDelim_eq_some_iff {p s tail : List Bool} :
    splitSelfDelim p = some (s, tail) ↔ p = selfDelim s ++ tail := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ splitSelfDelim_selfDelim_append s tail⟩
  dsimp only [splitSelfDelim] at h
  rcases hd : decodeWithIndex p with _ | ⟨len, rest⟩
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hlen : (rest.take len).length = len := by simp [hle]
    have hp := decodeWithIndex_eq_some_iff.mp hd
    conv_rhs => rw [selfDelim_def, encodeWithIndex_def, hlen]
    rw [hp, encodeWithIndex_def, List.append_assoc, List.cons_append, List.take_append_drop]

private lemma primrec_splitSelfDelim : Primrec splitSelfDelim := by
  have h : Primrec (fun p : List Bool ↦
      (decodeWithIndex p).bind fun lr ↦
        if lr.1 ≤ lr.2.length then some (lr.2.take lr.1, lr.2.drop lr.1) else none) :=
    Primrec.option_bind primrec_decodeWithIndex <|
      (Primrec.ite
        (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.option_some.comp
          ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.snd.comp Primrec.snd))))
        (Primrec.const none)).to₂
  exact h.of_eq fun p ↦ by dsimp only [splitSelfDelim]; cases decodeWithIndex p <;> rfl

private lemma splitSelfDelim_isPrefix_inj {p₁ p₂ s₁ s₂ tail₁ tail₂ : List Bool}
    (hp : p₁ <+: p₂) (h1 : splitSelfDelim p₁ = some (s₁, tail₁))
    (h2 : splitSelfDelim p₂ = some (s₂, tail₂)) : s₁ = s₂ ∧ tail₁ <+: tail₂ := by
  rw [splitSelfDelim_eq_some_iff] at h1 h2
  subst h1; subst h2
  have hpref₁ : selfDelim s₁ <+: selfDelim s₂ ++ tail₂ :=
    (List.prefix_append (selfDelim s₁) tail₁).trans hp
  have hself : selfDelim s₁ = selfDelim s₂ := by
    rcases List.prefix_or_prefix_of_prefix hpref₁ (List.prefix_append (selfDelim s₂) tail₂) with
        h | h
    · exact isPrefixFree_range_selfDelim _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ h
    · exact (isPrefixFree_range_selfDelim _ ⟨s₂, rfl⟩ _ ⟨s₁, rfl⟩ h).symm
  have hs : s₁ = s₂ := by simpa using congr_arg decodeSelfDelim hself
  subst hs
  exact ⟨rfl, (List.prefix_append_right_inj (selfDelim s₁)).mp hp⟩

private def memBitProp (b : List Bool) (m : ℕ) (r : List Bool) (k : ℕ) : Prop :=
  (k < b.length ∧ b[k]? = some true) ∨
    (b.length + m ≤ k ∧ k < b.length + m + r.length ∧ r[k - (b.length + m)]? = some true)

private lemma primrecRel_memBitProp (b : List Bool) :
    PrimrecRel (fun (k : ℕ) (mr : ℕ × List Bool) ↦ memBitProp b mr.1 mr.2 k) := by
  have h1 : PrimrecRel (fun (k : ℕ) (_ : ℕ × List Bool) ↦ k < b.length ∧ b[k]? = some true) :=
    ((Primrec.nat_lt.comp Primrec.fst (Primrec.const b.length)).and
      (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.const b) Primrec.fst)
        (Primrec.const (some true))))
  have hbm : Primrec (fun p : ℕ × (ℕ × List Bool) ↦ b.length + p.2.1) :=
    Primrec.nat_add.comp (Primrec.const b.length) (Primrec.fst.comp Primrec.snd)
  have hbmr : Primrec (fun p : ℕ × (ℕ × List Bool) ↦ b.length + p.2.1 + p.2.2.length) :=
    Primrec.nat_add.comp hbm (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have h2 : PrimrecRel (fun (k : ℕ) (mr : ℕ × List Bool) ↦
      b.length + mr.1 ≤ k ∧ k < b.length + mr.1 + mr.2.length ∧
        mr.2[k - (b.length + mr.1)]? = some true) :=
    (Primrec.nat_le.comp hbm Primrec.fst).and
      ((Primrec.nat_lt.comp Primrec.fst hbmr).and
        (Primrec.eq.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.nat_sub.comp Primrec.fst hbm))
          (Primrec.const (some true))))
  exact (h1.or h2).of_eq fun _ ↦ Iff.rfl

private noncomputable def enumBitBool (b : List Bool) (e m t : ℕ) (r : List Bool) (j : ℕ) : Bool :=
  @decide (∃ u ∈ List.range t,
    Nat.pair (b.length + j) u ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage t ∧
      ∀ k ∈ u.bitIndices, memBitProp b m r k) (Classical.propDecidable _)

private lemma enumBitBool_eq_true_iff (b : List Bool) (e m t : ℕ) (r : List Bool) (j : ℕ) :
    enumBitBool b e m t r j = true ↔ ∃ u < t,
      Nat.pair (b.length + j) u ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage t ∧
        ∀ k ∈ u.bitIndices, memBitProp b m r k := by
  classical
  simp [enumBitBool, List.mem_range]

private lemma primrec_enumBitBool (b : List Bool) (e : ℕ) :
    Primrec (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦
      enumBitBool b e q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  classical
  let R (u : ℕ) (a : ((ℕ × ℕ) × List Bool) × ℕ) : Prop :=
    Nat.pair (b.length + a.2) u ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage a.1.1.2 ∧
      ∀ k ∈ u.bitIndices, memBitProp b a.1.1.1 a.1.2 k
  have hR1 : PrimrecRel (fun (u : ℕ) (a : ((ℕ × ℕ) × List Bool) × ℕ) ↦
      Nat.pair (b.length + a.2) u ∈
        (Denumerable.ofNat Nat.Partrec.Code e).domStage a.1.1.2) :=
    Nat.Partrec.Code.primrecRel_mem_domStage.comp
      ((Primrec.const (Denumerable.ofNat Nat.Partrec.Code e)).pair
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.const b.length) (Primrec.snd.comp Primrec.snd)) Primrec.fst)
  have hR2 : PrimrecRel (fun (u : ℕ) (a : ((ℕ × ℕ) × List Bool) × ℕ) ↦
      ∀ k ∈ u.bitIndices, memBitProp b a.1.1.1 a.1.2 k) :=
    (PrimrecRel.forall_mem_list (primrecRel_memBitProp b)).comp
      (Primrec.nat_bitIndices.comp Primrec.fst)
      ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hR : PrimrecRel R := hR1.and hR2
  have hpred : PrimrecPred (fun a : ((ℕ × ℕ) × List Bool) × ℕ ↦
      ∃ u ∈ List.range a.1.1.2, R u a) :=
    (PrimrecRel.exists_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.id
  exact hpred.decide.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simp [enumBitBool, R])

private noncomputable def enumRangeList (b : List Bool) (e m t : ℕ) (r : List Bool) : List Bool :=
  (List.range m).map (enumBitBool b e m t r)

private lemma length_enumRangeList (b : List Bool) (e m t : ℕ) (r : List Bool) :
    (enumRangeList b e m t r).length = m := by
  simp [enumRangeList]

private lemma getElem_enumRangeList {b : List Bool} {e m t : ℕ} {r : List Bool} {j : ℕ}
    (hj : j < (enumRangeList b e m t r).length) :
    (enumRangeList b e m t r)[j] = enumBitBool b e m t r j := by
  simp [enumRangeList]

private lemma primrec_enumRangeList (b : List Bool) (e : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ enumRangeList b e q.1.1 q.1.2 q.2) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (primrec_enumBitBool b e).to₂

private noncomputable def enumRangeCount (b : List Bool) (e m t : ℕ) (r : List Bool) : ℕ :=
  (enumRangeList b e m t r).count true

private lemma count_true_map_range (f : ℕ → Bool) (m : ℕ) :
    ((List.range m).map f).count true =
      ((Finset.range m).filter (fun j ↦ f j = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    cases hfm : f m
    · simp
    · simp [Finset.card_insert_of_notMem]

private lemma enumRangeCount_eq_card_filter (b : List Bool) (e m t : ℕ) (r : List Bool) :
    enumRangeCount b e m t r =
      ((Finset.range m).filter (fun j ↦ enumBitBool b e m t r j = true)).card :=
  count_true_map_range (enumBitBool b e m t r) m

private lemma primrec_enumRangeCount (b : List Bool) (e : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ enumRangeCount b e q.1.1 q.1.2 q.2) := by
  have hcount : ∀ l : List Bool,
      l.count true = l.foldr (fun x n ↦ bif x then n + 1 else n) 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih => cases x <;> simp [ih]
  have hfold : Primrec (fun l : List Bool ↦ l.foldr (fun x n ↦ bif x then n + 1 else n) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact (hfold.comp (primrec_enumRangeList b e)).of_eq fun q ↦ (hcount _).symm

private noncomputable def compOptAux (a₀ b : List Bool) (e : ℕ)
    (q : List Bool × List Bool × List Bool) : Option (List Bool) :=
  let m := ofBits q.1
  let c := ofBits q.2.1
  let r := q.2.2
  @ite (Option (List Bool)) (c ≤ enumRangeCount b e m r.length r ∧
      ∀ t ∈ List.range r.length, enumRangeCount b e m t (r.take t) < c)
    (Classical.propDecidable _)
    (some (a₀ ++ enumRangeList b e m r.length r ++ r)) none

private lemma primrec_compOptAux (a₀ b : List Bool) (e : ℕ) :
    Primrec (compOptAux a₀ b e) := by
  let mFn : List Bool × List Bool × List Bool → ℕ := fun q ↦ ofBits q.1
  let cFn : List Bool × List Bool × List Bool → ℕ := fun q ↦ ofBits q.2.1
  let rFn : List Bool × List Bool × List Bool → List Bool := fun q ↦ q.2.2
  have hm : Primrec mFn := primrec_ofBits.comp Primrec.fst
  have hc : Primrec cFn := primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)
  have hr : Primrec rFn := Primrec.snd.comp Primrec.snd
  have hc1 : PrimrecPred (fun q ↦ cFn q ≤ enumRangeCount b e (mFn q) (rFn q).length (rFn q)) :=
    Primrec.nat_le.comp hc
      ((primrec_enumRangeCount b e).comp ((hm.pair (Primrec.list_length.comp hr)).pair hr))
  have hstep : PrimrecRel (fun (t : ℕ) (q : List Bool × List Bool × List Bool) ↦
      enumRangeCount b e (mFn q) t ((rFn q).take t) < cFn q) :=
    Primrec.nat_lt.comp
      ((primrec_enumRangeCount b e).comp
        (((hm.comp Primrec.snd).pair Primrec.fst).pair
          (Primrec.list_take.comp Primrec.fst (hr.comp Primrec.snd))))
      (hc.comp Primrec.snd)
  have hc2 : PrimrecPred (fun q ↦
      ∀ t ∈ List.range (rFn q).length, enumRangeCount b e (mFn q) t ((rFn q).take t) < cFn q) :=
    (PrimrecRel.forall_mem_list hstep).comp (Primrec.list_range.comp (Primrec.list_length.comp hr))
      Primrec.id
  have hout : Primrec (fun q ↦
      some (a₀ ++ enumRangeList b e (mFn q) (rFn q).length (rFn q) ++ rFn q)) :=
    Primrec.option_some.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const a₀)
        ((primrec_enumRangeList b e).comp ((hm.pair (Primrec.list_length.comp hr)).pair hr)))
      hr)
  exact (Primrec.ite (hc1.and hc2) hout (Primrec.const none)).of_eq fun q ↦ by
    dsimp only [compOptAux, mFn, cFn, rFn]
    split_ifs <;> rfl

private noncomputable def compOpt (a₀ b : List Bool) (e : ℕ) (p : List Bool) :
    Option (List Bool) :=
  (splitSelfDelim p).bind fun q₁ ↦
    (splitSelfDelim q₁.2).bind fun q₂ ↦
      compOptAux a₀ b e (q₁.1, q₂.1, q₂.2)

private lemma primrec_compOpt (a₀ b : List Bool) (e : ℕ) : Primrec (compOpt a₀ b e) :=
  Primrec.option_bind primrec_splitSelfDelim
    (Primrec.option_bind (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
      ((primrec_compOptAux a₀ b e).comp
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))).to₂).to₂

private lemma compOpt_eq_some_iff {a₀ b : List Bool} {e : ℕ} {p out : List Bool} :
    compOpt a₀ b e p = some out ↔
      ∃ σ τ r : List Bool, p = selfDelim σ ++ selfDelim τ ++ r ∧
        let m := ofBits σ
        let c := ofBits τ
        c ≤ enumRangeCount b e m r.length r ∧
        (∀ t < r.length, enumRangeCount b e m t (r.take t) < c) ∧
        out = a₀ ++ enumRangeList b e m r.length r ++ r := by
  constructor
  · intro h
    simp only [compOpt, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨σ, p₁⟩, hp, ⟨τ, r⟩, hp₁, haux⟩
    dsimp only at hp₁
    rw [splitSelfDelim_eq_some_iff] at hp hp₁
    dsimp only [compOptAux] at haux
    split_ifs at haux with hcond
    simp only [Option.some.injEq] at haux
    exact ⟨σ, τ, r, by rw [hp, hp₁, List.append_assoc], hcond.1,
      fun t ht ↦ hcond.2 t (List.mem_range.mpr ht), haux.symm⟩
  · rintro ⟨σ, τ, r, rfl, hge, hlt, rfl⟩
    simp only [compOpt, List.append_assoc, splitSelfDelim_selfDelim_append, Option.bind_some,
      compOptAux]
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hge, fun t ht ↦ hlt t (List.mem_range.mp ht)⟩ hcond

private lemma length_bits_le_of_lt_two_pow : ∀ {j n : ℕ}, n < 2 ^ j → n.bits.length ≤ j
  | 0, 0, _ => by simp
  | 0, _ + 1, hn => by simp at hn
  | j + 1, n, hn => by
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b m hm _ =>
      rw [Nat.bits_append_bit m b hm, List.length_cons]
      have hbit : 2 * m ≤ Nat.bit b m := by cases b <;> simp [Nat.bit]
      have hm_lt : m < 2 ^ j := by rw [Nat.pow_succ'] at hn; omega
      exact Nat.succ_le_succ (length_bits_le_of_lt_two_pow hm_lt)

private lemma linear_lt_two_pow_add_five (n : ℕ) : 5 * n + 26 < 2 ^ (n + 5) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Nat.pow_succ']; omega

/-- Shared prefix-free compression lemma: if for some finite word `b : List Bool` and c.e.
operator index `e : ℕ` we have `ceEnumOp e (wordSpliceSet (b ++ List.replicate m false) A) = A`
for every `m : ℕ`, then `setToSeq A` is not prefix-complexity random. -/
theorem not_isPrefixComplexRandom_of_forall_ceEnumOp_wordSpliceSet
    {A : Set ℕ} {b : List Bool} {e : ℕ}
    (h : ∀ m : ℕ, ceEnumOp e (wordSpliceSet (b ++ List.replicate m false) A) = A) :
    ¬ IsPrefixComplexRandom (setToSeq A) := by
  classical
  let a₀ : List Bool := prefixWord (setToSeq A) b.length
  let M : List Bool → List Bool →. List Bool := fun p _ ↦ Part.ofOption (compOpt a₀ b e p)
  have hM_plain : IsPlainMachine M :=
    isPlainMachine_iff.mpr ((primrec_compOpt a₀ b e).comp Primrec.fst).to_comp.ofOption
  have hM_pf : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨hM_plain, fun _ p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    simp only [M, Set.mem_ofPred_eq, Part.ofOption_dom, Option.isSome_iff_exists] at hp₁ hp₂
    rcases hp₁ with ⟨_, hout₁⟩
    rcases hp₂ with ⟨_, hout₂⟩
    rw [compOpt_eq_some_iff] at hout₁ hout₂
    rcases hout₁ with ⟨σ₁, τ₁, r₁, rfl, _, _, _⟩
    rcases hout₂ with ⟨σ₂, τ₂, r₂, rfl, _, hlt₂, _⟩
    have hsplit1 : splitSelfDelim (selfDelim σ₁ ++ selfDelim τ₁ ++ r₁) =
        some (σ₁, selfDelim τ₁ ++ r₁) := by
      rw [List.append_assoc]; exact splitSelfDelim_selfDelim_append _ _
    have hsplit2 : splitSelfDelim (selfDelim σ₂ ++ selfDelim τ₂ ++ r₂) =
        some (σ₂, selfDelim τ₂ ++ r₂) := by
      rw [List.append_assoc]; exact splitSelfDelim_selfDelim_append _ _
    obtain ⟨rfl, htail1⟩ := splitSelfDelim_isPrefix_inj hpref hsplit1 hsplit2
    obtain ⟨rfl, hr_pref⟩ := splitSelfDelim_isPrefix_inj htail1
      (splitSelfDelim_selfDelim_append τ₁ r₁) (splitSelfDelim_selfDelim_append τ₂ r₂)
    rcases lt_or_eq_of_le hr_pref.length_le with hrlt | hreq
    · have hbad := hlt₂ r₁.length hrlt
      rw [← List.prefix_iff_eq_take.mp hr_pref] at hbad; omega
    · obtain ⟨tail, htail⟩ := hr_pref
      have hlen_tail : tail = [] := List.eq_nil_of_length_eq_zero <| by
        have := congr_arg List.length htail; rw [List.length_append] at this; omega
      subst hlen_tail
      rw [List.append_nil] at htail
      subst htail; rfl
  obtain ⟨d, hd⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM_pf
  intro hrand
  obtain ⟨c, hc⟩ := isPrefixComplexRandom_iff.mp hrand
  let k : ℕ := d + c + 5
  let m : ℕ := 2 ^ k
  let J : Finset ℕ := (Finset.range m).filter (fun j ↦ b.length + j ∈ A)
  let c_m : ℕ := J.card
  let sliceA (t : ℕ) : List Bool := (List.range t).map fun i ↦ setToSeq A (b.length + m + i)
  have hslice_len : ∀ t : ℕ, (sliceA t).length = t := fun t ↦ by simp [sliceA]
  have hslice_get : ∀ t i : ℕ, i < t → (sliceA t)[i]? = some (setToSeq A (b.length + m + i)) :=
    fun t i hi ↦ by simp [sliceA, hi]
  have hslice_take : ∀ t s : ℕ, s ≤ t → (sliceA t).take s = sliceA s := fun t s hst ↦ by
    simp only [sliceA, ← List.map_take, List.take_range, min_eq_left hst]
  have heq_set : ceEnumOp e (wordSpliceSet (b ++ List.replicate m false) A) = A := h m
  have hex_t0 : ∃ t : ℕ, c_m ≤ enumRangeCount b e m t (sliceA t) := by
    have hwit : ∀ j ∈ J, ∃ us : ℕ × ℕ,
        Nat.pair (b.length + j) us.1 ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage us.2 ∧
        (Finset.equivBitIndices us.1 : Set ℕ) ⊆
          wordSpliceSet (b ++ List.replicate m false) A := by
      intro j hj
      have hjA : b.length + j ∈ A := (Finset.mem_filter.mp hj).2
      rw [← heq_set, mem_ceEnumOp] at hjA
      rcases hjA with ⟨u, huW, huSub⟩
      rw [mem_ceSet, ← Nat.Partrec.Code.exists_mem_domStage_iff] at huW
      rcases huW with ⟨s, hs⟩
      exact ⟨(u, s), hs, huSub⟩
    choose us hus_stage hus_sub using fun (j : J) ↦ hwit j.1 j.2
    let t₀ : ℕ := J.attach.sup fun j ↦ max ((us j).1 + 1) (us j).2
    refine ⟨t₀, ?_⟩
    have hsubJ : J ⊆
        (Finset.range m).filter (fun j ↦ enumBitBool b e m t₀ (sliceA t₀) j = true) := by
      intro j hj
      rw [Finset.mem_filter]
      have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      refine ⟨Finset.mem_range.mpr hjm, ?_⟩
      rw [enumBitBool_eq_true_iff]
      let jsub : J := ⟨j, hj⟩
      have hle_sup : max ((us jsub).1 + 1) (us jsub).2 ≤ t₀ :=
        Finset.le_sup (f := fun x : J ↦ max ((us x).1 + 1) (us x).2) (Finset.mem_attach J jsub)
      have hle1 : (us jsub).1 < t₀ :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hle_sup)
      have hle2 : (us jsub).2 ≤ t₀ := le_trans (le_max_right _ _) hle_sup
      refine ⟨(us jsub).1, hle1,
        Nat.Partrec.Code.monotone_domStage _ hle2 (hus_stage jsub), fun q hq ↦ ?_⟩
      have hqsp := hus_sub jsub (by simpa [Finset.equivBitIndices_apply] using hq)
      by_cases hqlt : q < b.length
      · have hlt' : q < (b ++ List.replicate m false).length := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [mem_wordSpliceSet_of_lt hlt', List.getElem_append_left hqlt] at hqsp
        exact Or.inl ⟨hqlt, by rw [List.getElem?_eq_getElem hqlt, hqsp]⟩
      · have hqge : b.length ≤ q := not_lt.mp hqlt
        by_cases hqlt' : q < (b ++ List.replicate m false).length
        · rw [mem_wordSpliceSet_of_lt hqlt', List.getElem_append_right hqge,
            List.getElem_replicate] at hqsp
          cases hqsp
        · have hqge' : b.length + m ≤ q := by
            simp only [List.length_append, List.length_replicate, not_lt] at hqlt'; omega
          rw [mem_wordSpliceSet_of_le
            (by simpa [List.length_append, List.length_replicate] using hqge')] at hqsp
          have hqu : q < (us jsub).1 := lt_of_mem_bitIndices hq
          have hqlt_r : q < b.length + m + (sliceA t₀).length := by rw [hslice_len]; omega
          refine Or.inr ⟨hqge', hqlt_r, ?_⟩
          rw [hslice_get t₀ (q - (b.length + m)) (by omega),
            show b.length + m + (q - (b.length + m)) = q by omega,
            Option.some.injEq, setToSeq_apply]
          exact hqsp
    rw [enumRangeCount_eq_card_filter]
    exact Finset.card_le_card hsubJ
  let t : ℕ := Nat.find hex_t0
  let r : List Bool := sliceA t
  have hr_len : r.length = t := hslice_len t
  have ht_ge : c_m ≤ enumRangeCount b e m r.length r := by rw [hr_len]; exact Nat.find_spec hex_t0
  have ht_min : ∀ s < r.length, enumRangeCount b e m s (r.take s) < c_m := by
    intro s hs
    rw [hr_len] at hs
    rw [hslice_take t s hs.le]
    exact lt_of_not_ge (Nat.find_min hex_t0 hs)
  let S₁ : Finset ℕ := (Finset.range m).filter (fun j ↦ enumBitBool b e m r.length r j = true)
  have hS₁_sub_J : S₁ ⊆ J := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjm : j < m := Finset.mem_range.mp hj.1
    have hbit := hj.2
    rw [enumBitBool_eq_true_iff] at hbit
    rcases hbit with ⟨u, _, hu_stage, hu_ok⟩
    have hj_mem : b.length + j ∈ ceEnumOp e (wordSpliceSet (b ++ List.replicate m false) A) := by
      rw [mem_ceEnumOp]
      refine ⟨u, ?_, fun q hq ↦ ?_⟩
      · rw [mem_ceSet, ← Nat.Partrec.Code.exists_mem_domStage_iff]
        exact ⟨r.length, hu_stage⟩
      · rcases hu_ok q (by simpa [Finset.equivBitIndices_apply] using hq) with
          ⟨hqlt, hqget⟩ | ⟨hqge, hqlt, hqget⟩
        · have hlt' : q < (b ++ List.replicate m false).length := by
            simp only [List.length_append, List.length_replicate]; omega
          rw [List.getElem?_eq_getElem hqlt, Option.some.injEq] at hqget
          rw [mem_wordSpliceSet_of_lt hlt', List.getElem_append_left hqlt]
          exact hqget
        · have hle' : (b ++ List.replicate m false).length ≤ q := by
            simp only [List.length_append, List.length_replicate]; omega
          rw [mem_wordSpliceSet_of_le hle']
          have hqsub : q - (b.length + m) < t := by rw [hr_len] at hqlt; omega
          rw [show r = sliceA t from rfl, hslice_get t (q - (b.length + m)) hqsub,
            show b.length + m + (q - (b.length + m)) = q by omega,
            Option.some.injEq, setToSeq_apply] at hqget
          exact hqget
    rw [heq_set] at hj_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj_mem⟩
  have hS₁_eq_J : S₁ = J := by
    refine Finset.eq_of_subset_of_card_le hS₁_sub_J ?_
    rw [← enumRangeCount_eq_card_filter]; exact ht_ge
  have hmid_eq : ∀ j (hj : j < m),
      (enumRangeList b e m r.length r)[j]'(by rw [length_enumRangeList]; exact hj) =
        setToSeq A (b.length + j) := by
    intro j hj
    rw [getElem_enumRangeList]
    have hiff : enumBitBool b e m r.length r j = true ↔ b.length + j ∈ A := by
      have hj1 : j ∈ S₁ ↔ j ∈ J := by rw [hS₁_eq_J]
      simpa [S₁, J, Finset.mem_filter, Finset.mem_range, hj] using hj1
    exact Bool.eq_iff_iff.mpr (hiff.trans (setToSeq_apply A (b.length + j)).symm)
  let n_m : ℕ := b.length + m + t
  have hout_eq : a₀ ++ enumRangeList b e m r.length r ++ r = prefixWord (setToSeq A) n_m := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · simp only [a₀, List.length_append, length_prefixWord, length_enumRangeList, hr_len, n_m]
    · have hi : i < b.length + m + t := by simpa [length_prefixWord, n_m] using hi2
      rw [getElem_prefixWord]
      by_cases hi1' : i < b.length
      · have hlt1 : i < (a₀ ++ enumRangeList b e m r.length r).length := by
          simp only [a₀, List.length_append, length_prefixWord, length_enumRangeList]
          exact Nat.lt_of_lt_of_le hi1' (Nat.le_add_right _ _)
        rw [List.getElem_append_left hlt1,
          List.getElem_append_left (by simpa only [a₀, length_prefixWord] using hi1')]
        simp [a₀, getElem_prefixWord]
      · have hge1 : b.length ≤ i := not_lt.mp hi1'
        by_cases hi2' : i < b.length + m
        · have hlt1 : i < (a₀ ++ enumRangeList b e m r.length r).length := by
            simpa only [a₀, List.length_append, length_prefixWord, length_enumRangeList] using hi2'
          rw [List.getElem_append_left hlt1,
            List.getElem_append_right (by simpa only [a₀, length_prefixWord] using hge1)]
          simp only [a₀, length_prefixWord]
          rw [hmid_eq (i - b.length) (by omega), show b.length + (i - b.length) = i by omega]
        · have hge2 : (a₀ ++ enumRangeList b e m r.length r).length ≤ i := by
            simp only [a₀, List.length_append, length_prefixWord, length_enumRangeList]; omega
          rw [List.getElem_append_right hge2]
          simp only [a₀, List.length_append, length_prefixWord, length_enumRangeList]
          have hq : i - (b.length + m) < t := by omega
          have hget := hslice_get t (i - (b.length + m)) hq
          rw [List.getElem?_eq_getElem (by rw [hr_len]; exact hq), Option.some.injEq] at hget
          have hget' : r[i - (b.length + m)] =
              setToSeq A (b.length + m + (i - (b.length + m))) := hget
          rw [hget', show b.length + m + (i - (b.length + m)) = i by omega]
  let p : List Bool := selfDelim m.bits ++ selfDelim c_m.bits ++ r
  have hp_mem : prefixWord (setToSeq A) n_m ∈ M p [] := by
    simp only [M, Part.mem_ofOption, Option.mem_def]
    rw [compOpt_eq_some_iff]
    refine ⟨m.bits, c_m.bits, r, rfl, ?_⟩
    simp only [ofBits_bits]
    exact ⟨ht_ge, ht_min, hout_eq.symm⟩
  have hK_le : prefixComplexity (prefixWord (setToSeq A) n_m) ≤ p.length + d :=
    hd p (prefixWord (setToSeq A) n_m) hp_mem
  have hm_bits : m.bits.length ≤ k + 1 :=
    length_bits_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
  have hcm_le : c_m ≤ m := by
    simpa [c_m, J] using (Finset.card_filter_le (Finset.range m) (fun j ↦ b.length + j ∈ A))
  have hcm_bits : c_m.bits.length ≤ k + 1 :=
    length_bits_le_of_lt_two_pow
      (lt_of_le_of_lt hcm_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
  have hp_len : p.length ≤ 4 * k + 6 + t := by
    simp only [p, List.length_append, length_selfDelim, hr_len]; omega
  have hrand_nm := hc n_m
  have hn_le : n_m ≤ p.length + d + c := hrand_nm.trans (Nat.add_le_add_right hK_le c)
  have hcontra : b.length + 2 ^ (d + c + 5) + t ≤ 4 * (d + c + 5) + 6 + t + d + c := by
    have hm_eq : b.length + 2 ^ (d + c + 5) + t = n_m := rfl
    rw [hm_eq]
    exact hn_le.trans (by dsimp [k] at hp_len; omega)
  have hlt_exp := linear_lt_two_pow_add_five (d + c)
  generalize 2 ^ (d + c + 5) = P at hcontra hlt_exp
  omega

/-- **Theorem 3.7**: No Martin-Löf random sequence `X : ℕ → Bool` defines a
uniformly introenumerable set `seqToSet X`. -/
theorem not_isUniformlyIntroenumerable_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ¬ IsUniformlyIntroenumerable (seqToSet X) := by
  intro hUI
  obtain ⟨hInf, e, he⟩ := isUniformlyIntroenumerable_iff_exists_ceEnumOp.mp hUI
  let A := seqToSet X
  have hall : ∀ m : ℕ, ceEnumOp e (wordSpliceSet ([] ++ List.replicate m false) A) = A := by
    intro m
    rw [List.nil_append, wordSpliceSet_replicate_false_nil]
    exact he _ Set.sdiff_subset (hInf.sdiff (Finset.range m).finite_toSet)
  have hnot := not_isPrefixComplexRandom_of_forall_ceEnumOp_wordSpliceSet hall
  rw [show setToSeq A = X from setToSeq_seqToSet X] at hnot
  exact hnot hX.isPrefixComplexRandom

/-- Corollary of Theorem 3.7 for `1`-random sequences. -/
theorem not_isUniformlyIntroenumerable_of_isNRandom_one
    {X : ℕ → Bool} (hX : IsNRandom 1 X) :
    ¬ IsUniformlyIntroenumerable (seqToSet X) :=
  not_isUniformlyIntroenumerable_of_isMartinLofRandom
    (isNRandom_one_iff_isMartinLofRandom.mp hX)

/-- Set-theoretic form of Theorem 3.7. -/
theorem not_isUniformlyIntroenumerable_setToSeq_of_isNRandom_one
    {A : Set ℕ} (hA : IsNRandom 1 (setToSeq A)) :
    ¬ IsUniformlyIntroenumerable A := by
  rw [← seqToSet_setToSeq A]
  exact not_isUniformlyIntroenumerable_of_isNRandom_one hA

/-- **Theorem 3.8**: No Martin-Löf random sequence `X : ℕ → Bool` defines an introenumerable set
`seqToSet X`. -/
theorem not_isIntroenumerable_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ¬ IsIntroenumerable (seqToSet X) := by
  classical
  intro hI
  obtain ⟨hAinf, hIntro⟩ := isIntroenumerable_iff.mp hI
  let A := seqToSet X
  have hnotPC : ∀ (b : List Bool) (i : ℕ),
      ¬ (∀ m : ℕ, ceEnumOp i (wordSpliceSet (b ++ List.replicate m false) A) = A) := by
    intro b i hall
    have hnot := not_isPrefixComplexRandom_of_forall_ceEnumOp_wordSpliceSet hall
    rw [show setToSeq A = X from setToSeq_seqToSet X] at hnot
    exact hnot hX.isPrefixComplexRandom
  let State := {b : List Bool // wordSet b ⊆ A}
  let StepRel (i : ℕ) (s s' : State) : Prop :=
    s.1 <+: s'.1 ∧
    (∃ k : ℕ, k ∈ wordSet s'.1 ∧ s.1.length ≤ k) ∧
    ((ceEnumOp i (wordSet s'.1) \ A).Nonempty ∨ ceEnumOp i (wordSpliceSet s'.1 A) ⊂ A)
  have hstep_exists : ∀ (i : ℕ) (s : State), ∃ s' : State, StepRel i s s' := by
    intro i ⟨b, hbA⟩
    by_cases hCase1 : ∃ N : ℕ, (ceEnumOp i (wordSet (extendAlong b A N)) \ A).Nonempty
    · obtain ⟨N, y, hyi, hyA⟩ := hCase1
      obtain ⟨k, hkA, hkgt⟩ := hAinf.exists_gt (b.length + N)
      let M : ℕ := k + 1 - b.length
      let b' : List Bool := extendAlong b A M
      have hk_len : k < b'.length := by dsimp [b']; rw [length_extendAlong]; omega
      have hge_b : b.length ≤ k := by omega
      have hk_mem : k ∈ wordSet b' := ⟨hk_len, (getElem_extendAlong_ge hge_b hk_len).mpr hkA⟩
      have hyb' : y ∈ ceEnumOp i (wordSet b') :=
        ceEnumOp_mono (wordSet_mono_prefix (extendAlong_prefix_of_le b A (by omega))) hyi
      exact ⟨⟨b', wordSet_extendAlong_subset hbA⟩, prefix_extendAlong b A M,
        ⟨k, hk_mem, hge_b⟩, Or.inl ⟨y, hyb', hyA⟩⟩
    · by_cases hCase2 : ∃ m : ℕ, ceEnumOp i (wordSpliceSet (b ++ List.replicate m false) A) ⊂ A
      · obtain ⟨m, hssub⟩ := hCase2
        let b₀ : List Bool := b ++ List.replicate m false
        have hb₀A : wordSet b₀ ⊆ A := by
          intro x ⟨_, hxtrue⟩
          by_cases hlt : x < b.length
          · rw [List.getElem_append_left hlt] at hxtrue; exact hbA ⟨hlt, hxtrue⟩
          · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_replicate] at hxtrue
            cases hxtrue
        obtain ⟨k, hkA, hkgt⟩ := hAinf.exists_gt b₀.length
        let b' : List Bool := extendAlong b₀ A (k + 1 - b₀.length)
        have hb₀b' : b₀ <+: b' := prefix_extendAlong b₀ A _
        have hk_len : k < b'.length := by dsimp [b']; rw [length_extendAlong]; omega
        have hge_b0 : b₀.length ≤ k := hkgt.le
        have hk_mem : k ∈ wordSet b' := ⟨hk_len, (getElem_extendAlong_ge hge_b0 hk_len).mpr hkA⟩
        have hsp_eq : wordSpliceSet b' A = wordSpliceSet b₀ A := by
          ext x
          by_cases hlt0 : x < b₀.length
          · have hlt' : x < b'.length := lt_of_lt_of_le hlt0 hb₀b'.length_le
            rw [mem_wordSpliceSet_of_lt hlt', mem_wordSpliceSet_of_lt hlt0, hb₀b'.getElem hlt0]
          · by_cases hlt' : x < b'.length
            · rw [mem_wordSpliceSet_of_lt hlt', mem_wordSpliceSet_of_le (not_lt.mp hlt0)]
              exact getElem_extendAlong_ge (not_lt.mp hlt0) hlt'
            · rw [mem_wordSpliceSet_of_le (not_lt.mp hlt'),
                mem_wordSpliceSet_of_le (le_trans hb₀b'.length_le (not_lt.mp hlt'))]
        have hge_b : b.length ≤ k := by
          simp only [b₀, List.length_append, List.length_replicate] at hkgt; omega
        refine ⟨⟨b', wordSet_extendAlong_subset hb₀A⟩,
          (List.prefix_append b (List.replicate m false)).trans hb₀b',
          ⟨k, hk_mem, hge_b⟩, Or.inr ?_⟩
        rw [hsp_eq]; exact hssub
      · exfalso
        refine hnotPC b i fun m ↦ ?_
        have hsubA : ceEnumOp i (wordSpliceSet (b ++ List.replicate m false) A) ⊆ A := by
          intro x hx
          obtain ⟨F, hF_sub, hxF⟩ := mem_ceEnumOp_iff_exists_finset.mp hx
          let N : ℕ := F.sup (· + 1)
          have hF_ext : (F : Set ℕ) ⊆ wordSet (extendAlong b A N) := by
            intro q hqF
            have hqsp := wordSpliceSet_replicate_false_subset b m A (hF_sub hqF)
            have hqN : q < N := Finset.le_sup (f := (· + 1)) hqF
            have hqlen : q < (extendAlong b A N).length := by rw [length_extendAlong]; omega
            by_cases hqlt : q < b.length
            · rw [mem_wordSpliceSet_of_lt hqlt] at hqsp
              exact ⟨hqlen, by simp [extendAlong, List.getElem_append_left hqlt, hqsp]⟩
            · have hqge : b.length ≤ q := not_lt.mp hqlt
              rw [mem_wordSpliceSet_of_le hqge] at hqsp
              exact ⟨hqlen, (getElem_extendAlong_ge hqge hqlen).mpr hqsp⟩
          by_contra hxA
          exact hCase1 ⟨N, x, ceEnumOp_mono hF_ext hxF, hxA⟩
        by_contra hne
        exact hCase2 ⟨m, ssubset_iff_subset_ne.mpr ⟨hsubA, hne⟩⟩
  let init : State := ⟨[], by simp⟩
  let seq : ℕ → State := Nat.rec init fun i prev ↦ Classical.choose (hstep_exists i prev)
  have hseq_step : ∀ i : ℕ, StepRel i (seq i) (seq (i + 1)) := fun i ↦
    Classical.choose_spec (hstep_exists i (seq i))
  have hseq_pref : ∀ {i j : ℕ}, i ≤ j → (seq i).1 <+: (seq j).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => exact ih.trans (hseq_step k).1
  let B : Set ℕ := ⋃ i : ℕ, wordSet (seq i).1
  have hBA : B ⊆ A := Set.iUnion_subset fun i ↦ (seq i).2
  let kSeq : ℕ → ℕ := fun i ↦ Classical.choose (hseq_step i).2.1
  have hkSeq_spec : ∀ i : ℕ, kSeq i ∈ wordSet (seq (i + 1)).1 ∧ (seq i).1.length ≤ kSeq i :=
    fun i ↦ Classical.choose_spec (hseq_step i).2.1
  have hkSeq_strict : StrictMono kSeq := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    exact lt_of_lt_of_le ((mem_wordSet.mp (hkSeq_spec i).1).1) (hkSeq_spec (i + 1)).2
  have hBinf : B.Infinite :=
    Set.infinite_of_injective_forall_mem hkSeq_strict.injective
      fun i ↦ Set.mem_iUnion.mpr ⟨i + 1, (hkSeq_spec i).1⟩
  obtain ⟨i, hWB⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (hIntro B hBA hBinf)
  have hB_sub_sp : B ⊆ wordSpliceSet (seq (i + 1)).1 A := by
    refine Set.iUnion_subset fun j ↦ ?_
    by_cases hij : j ≤ i + 1
    · exact (wordSet_mono_prefix (hseq_pref hij)).trans (wordSet_subset_wordSpliceSet _ _)
    · have hpref := hseq_pref (Nat.le_of_not_ge hij)
      intro x hx
      by_cases hxlt : x < (seq (i + 1)).1.length
      · exact wordSet_subset_wordSpliceSet _ _
          ⟨hxlt, by rw [hpref.getElem hxlt]; exact (mem_wordSet.mp hx).2⟩
      · exact (mem_wordSpliceSet_of_le (not_lt.mp hxlt)).mpr ((seq j).2 hx)
  rcases (hseq_step i).2.2 with ⟨y, hyB, hyA⟩ | hssub
  · have hy' : y ∈ ceEnumOp i B :=
      ceEnumOp_mono (Set.subset_iUnion (fun j ↦ wordSet (seq j).1) (i + 1)) hyB
    rw [hWB] at hy'; exact hyA hy'
  · have hsub : ceEnumOp i B ⊆ ceEnumOp i (wordSpliceSet (seq (i + 1)).1 A) :=
      ceEnumOp_mono hB_sub_sp
    rw [hWB] at hsub; exact hssub.not_subset hsub

/-- Corollary of Theorem 3.8 for `1`-random sequences. -/
theorem not_isIntroenumerable_of_isNRandom_one
    {X : ℕ → Bool} (hX : IsNRandom 1 X) :
    ¬ IsIntroenumerable (seqToSet X) :=
  not_isIntroenumerable_of_isMartinLofRandom
    (isNRandom_one_iff_isMartinLofRandom.mp hX)

/-- Set-theoretic form of Theorem 3.8. -/
theorem not_isIntroenumerable_setToSeq_of_isNRandom_one
    {A : Set ℕ} (hA : IsNRandom 1 (setToSeq A)) :
    ¬ IsIntroenumerable A := by
  rw [← seqToSet_setToSeq A]
  exact not_isIntroenumerable_of_isNRandom_one hA

end CompressionAndOneRandom

/-! ### Unconditional Lemma 2.6 measure-zero corollaries -/

/-- **Lemma 2.6 (`\label{Cor_mea}`, uniformly introenumerable e-degrees)**: Unconditionally under
standard Lean axioms, the class of sets of uniformly introenumerable enumeration degree has
fair-coin measure `0`. -/
theorem fairCoinMeasure_uniformlyIntroenumerableEDegree_eq_zero :
    fairCoinMeasure {X : ℕ → Bool | HasUniformlyIntroenumerableEDegree (seqToSet X)} = 0 :=
  MeasureTheory.measure_mono_null (t := {X : ℕ → Bool | ¬ IsWeaklyNRandom 3 X})
    (fun _ hX hrand ↦ not_hasUniformlyIntroenumerableEDegree_of_isWeaklyNRandom_three hrand hX)
    (fairCoinMeasure_not_isWeaklyNRandom 3)

/-- **Lemma 2.6 (`\label{Cor_mea}`, introenumerable e-degrees)**: Unconditionally under standard
Lean axioms, the class of sets of introenumerable enumeration degree has fair-coin measure `0`. -/
theorem fairCoinMeasure_introenumerableEDegree_eq_zero :
    fairCoinMeasure {X : ℕ → Bool | HasIntroenumerableEDegree (seqToSet X)} = 0 :=
  MeasureTheory.measure_mono_null (t := {X : ℕ → Bool | ¬ IsWeaklyNRandom 3 X})
    (fun _ hX hrand ↦ not_hasIntroenumerableEDegree_of_isWeaklyNRandom_three hrand hX)
    (fairCoinMeasure_not_isWeaklyNRandom 3)

end Papers.arxiv_2402_08247
