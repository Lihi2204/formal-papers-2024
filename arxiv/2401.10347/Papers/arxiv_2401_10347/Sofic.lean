module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Papers.arxiv_2401_10347.Operations

/-!
# Sofic Subshift Presentations and Rice's Theorem for Sofic Subshifts

Formalizes Section 5 of `arXiv:2401.10347` (`main.tex:339-382`): local function presentations
`LocalFunctionPresentation`, sofic subshift presentations `SoficPresentation` with their
constructive `Primcodable` / `Primrec` encodings, equivalence with `MulSubshift.IsSofic`, and
Rice's theorem for nontrivial dynamical properties of sofic `G`-subshifts
(`thm:Rice-theorem-sofic-subshifts`).

## Main declarations

* `Papers.arxiv_2401_10347.LocalFunctionPresentation`: local function presentations
  `μ : A^W → B`, with `evalLocal`, `Primcodable`, and `Primrec` constructors.
* `Papers.arxiv_2401_10347.SoficPresentation`: tuples `(A, ℱ, μ, B)` presenting sofic
  `G`-subshifts `toSubshift gen`, with `toSubshift_isSofic` and `exists_soficPresentation_equiv`.
* `Papers.arxiv_2401_10347.DecidableOnSoficPresentations`,
  `Papers.arxiv_2401_10347.not_decidableOnSoficPresentations_of_nontrivial`: Rice's theorem for
  dynamical properties of sofic subshifts (`thm:Rice-theorem-sofic-subshifts`).

## Source correspondence

* `main.tex` (`arXiv:2401.10347`, lines 339–382): Section 5 on local
  function presentations, sofic presentations `Y_{(A, \mathcal{F}, \mu, B)}`, and
  `thm:Rice-theorem-sofic-subshifts` (note: line 379 writes `\pi_2 \circ p` for the first-factor
  projection out of `A_+ \times A`, formalized faithfully as `(Nat.unpair _).1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Papers.arxiv_2401_10347

/-! ### 1. Local function presentations -/

/-- A **local function presentation** `μ : A^W → B` with finite alphabets `A, B ⊂ ℕ` and finite
generator-word window `W ⊂ FreeMonoid ι`, normalized to `0` on inputs outside `A^W`. -/
@[ext]
structure LocalFunctionPresentation (ι : Type) [DecidableEq ι] where
  /-- Source finite alphabet `A ⊂ ℕ`. -/
  sourceAlphabet : Finset ℕ
  /-- Target finite alphabet `B ⊂ ℕ`. -/
  targetAlphabet : Finset ℕ
  /-- Finite word window `W ⊂ FreeMonoid ι`. -/
  window : Finset (FreeMonoid ι)
  /-- Local function `PatternPresentation ι → ℕ`, normalized outside `A^W`. -/
  rule : PatternPresentation ι → ℕ
  /-- Normalization outside patterns supported on `window` with values in `sourceAlphabet`. -/
  default_outside : ∀ p : PatternPresentation ι,
    ¬ (p.support = window ∧ ∀ w ∈ window, p.config w ∈ sourceAlphabet) → rule p = 0
  /-- Every valid domain pattern maps into `targetAlphabet`. -/
  mem_target : ∀ p : PatternPresentation ι,
    p.support = window → (∀ w ∈ window, p.config w ∈ sourceAlphabet) → rule p ∈ targetAlphabet

namespace LocalFunctionPresentation

section Core

variable {ι : Type} [DecidableEq ι]

/-- List of source-alphabet symbols in canonical bit-index order. -/
def sourceAlphabetList (L : LocalFunctionPresentation ι) : List ℕ :=
  (Finset.equivBitIndices.symm L.sourceAlphabet).bitIndices

theorem mem_sourceAlphabetList_iff {L : LocalFunctionPresentation ι} {a : ℕ} :
    a ∈ L.sourceAlphabetList ↔ a ∈ L.sourceAlphabet := by
  rw [sourceAlphabetList, ← List.mem_toFinset, ← Finset.equivBitIndices_apply,
    Finset.equivBitIndices.apply_symm_apply]

/-- List of target-alphabet symbols in canonical bit-index order. -/
def targetAlphabetList (L : LocalFunctionPresentation ι) : List ℕ :=
  (Finset.equivBitIndices.symm L.targetAlphabet).bitIndices

theorem mem_targetAlphabetList_iff {L : LocalFunctionPresentation ι} {b : ℕ} :
    b ∈ L.targetAlphabetList ↔ b ∈ L.targetAlphabet := by
  rw [targetAlphabetList, ← List.mem_toFinset, ← Finset.equivBitIndices_apply,
    Finset.equivBitIndices.apply_symm_apply]

/-- Evaluate the local function `μ₀ : A^D → B` (`D = evalWord gen '' W`) presented by `L`. -/
def evalLocal {G : Type*} [Group G] [DecidableEq G] (L : LocalFunctionPresentation ι)
    (gen : ι → G) (q : (L.window.image (evalWord gen)) → Alphabet L.sourceAlphabet) :
    Alphabet L.targetAlphabet :=
  let pat : PatternPresentation ι :=
    { support := L.window
      config := fun w ↦ if hw : w ∈ L.window then
        (q ⟨evalWord gen w, Finset.mem_image_of_mem _ hw⟩).val else 0
      default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) }
  ⟨L.rule pat, L.mem_target pat rfl fun w hw ↦ by
    dsimp only [pat]
    rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact (q ⟨evalWord gen w, Finset.mem_image_of_mem _ hw⟩).mem⟩

theorem evalLocal_apply_val {G : Type*} [Group G] [DecidableEq G]
    (L : LocalFunctionPresentation ι) (gen : ι → G) (x : G → Alphabet L.sourceAlphabet) (g : G) :
    (L.evalLocal gen (fun u ↦ x (g * u.1))).val =
      L.rule
        { support := L.window
          config := fun w ↦ if _ : w ∈ L.window then (x (g * evalWord gen w)).val else 0
          default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) } := by
  dsimp only [evalLocal]

end Core

section PrimcodableLocal

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

private def listOfCode {α : Type} [Primcodable α] (n : ℕ) : List α :=
  n.bitIndices.filterMap (Encodable.decode₂ α)

private def finsetToCode {α : Type} [Primcodable α] (s : Finset α) : ℕ :=
  Finset.equivBitIndices.symm (s.image Encodable.encode)

private lemma mem_listOfCode_iff {α : Type} [Primcodable α] {n : ℕ} {a : α} :
    a ∈ listOfCode n ↔ Encodable.encode a ∈ Finset.equivBitIndices n := by
  simp only [listOfCode, List.mem_filterMap, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices, Encodable.decode₂_eq_some]
  exact ⟨fun ⟨_, hk, rfl⟩ ↦ hk, fun h ↦ ⟨Encodable.encode a, h, rfl⟩⟩

private lemma nodup_listOfCode {α : Type} [Primcodable α] (n : ℕ) :
    (listOfCode (α := α) n).Nodup := by
  refine Nat.bitIndices_nodup.filterMap fun _ _ _ h₁ h₂ ↦ ?_
  exact (Encodable.mem_decode₂.mp h₁).symm.trans (Encodable.mem_decode₂.mp h₂)

private lemma listOfCode_finsetToCode_toFinset {α : Type} [Primcodable α] [DecidableEq α]
    (s : Finset α) : (listOfCode (finsetToCode s)).toFinset = s := by
  ext a
  simp only [List.mem_toFinset, mem_listOfCode_iff, finsetToCode,
    Finset.equivBitIndices.apply_symm_apply, Finset.mem_image]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ Encodable.encode_injective hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma finsetToCode_listOfCode {α : Type} [Primcodable α] [DecidableEq α] {n : ℕ}
    (hn : ∀ k ∈ n.bitIndices, k ∈ Set.range (Encodable.encode : α → ℕ)) :
    finsetToCode (listOfCode (α := α) n).toFinset = n := by
  apply Finset.equivBitIndices.injective
  simp only [finsetToCode, Finset.equivBitIndices.apply_symm_apply]
  ext k
  simp only [Finset.mem_image, List.mem_toFinset, mem_listOfCode_iff, Finset.equivBitIndices_apply,
    Nat.mem_bitIndices]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hk
    obtain ⟨a, rfl⟩ := hn k (Nat.mem_bitIndices.mpr hk)
    exact ⟨a, hk, rfl⟩

private lemma mem_listOfCode_finsetToCode {α : Type} [Primcodable α] {s : Finset α} {a : α} :
    a ∈ listOfCode (finsetToCode s) ↔ a ∈ s := by
  classical
  rw [← List.mem_toFinset, listOfCode_finsetToCode_toFinset]

private lemma primrec_listOfCode {α : Type} [Primcodable α] :
    Primrec (listOfCode (α := α)) :=
  Primrec.listFilterMap Primrec.nat_bitIndices (Primrec.decode₂.comp Primrec.snd).to₂

private lemma primrecPred_validFinsetCode {α : Type} [Primcodable α] :
    PrimrecPred (fun n : ℕ ↦ ∀ k ∈ n.bitIndices, k ∈ Set.range (Encodable.encode : α → ℕ)) :=
  (PrimrecPred.forall_mem_list Primcodable.mem_range_encode).comp Primrec.nat_bitIndices

private lemma listLookup_eq_some_of_keyConsistent {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {k : α} {v : β} (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases hk : k = hd.1
      · have heq : v = hd.2 := hcons (k, v) (List.mem_cons_of_mem _ htl) hd
          List.mem_cons_self hk
        simp [List.lookup, hk, heq]
      · have hbeq : (k == hd.1) = false := beq_false_of_ne hk
        rw [List.lookup, hbeq]
        exact ih (fun x hx y hy hxy ↦
          hcons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy) htl

private lemma listLookup_eq_none_iff_notMem {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} :
    l.lookup k = none ↔ ∀ v : β, (k, v) ∉ l := by
  rw [List.lookup_eq_none_iff]
  exact ⟨fun h v hv ↦ by have hb := h (k, v) hv; simp at hb,
    fun h xy hxy ↦ by rw [bne_iff_ne]; intro heq; subst heq; exact h xy.2 hxy⟩

/-- Code predicate on `((ℕ × ℕ) × (ℕ × ℕ))` representing `(A, B, W, graph)` of a valid local
function presentation. -/
def ValidCode (c : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  (∀ k ∈ c.2.1.bitIndices, k ∈ Set.range (Encodable.encode : FreeMonoid ι → ℕ)) ∧
    (∀ k ∈ c.2.2.bitIndices,
      k ∈ Set.range (Encodable.encode : (PatternPresentation ι × ℕ) → ℕ)) ∧
    (∀ p ∈ PatternPresentation.allPatterns
        (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices,
      ∃ b ∈ Finset.equivBitIndices c.1.2,
        (p, b) ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ))) ∧
    (∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
      x.1 ∈ PatternPresentation.allPatterns
          (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices ∧
        x.2 ∈ Finset.equivBitIndices c.1.2) ∧
    (∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
      ∀ y ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
        x.1 = y.1 → x.2 = y.2)

instance instDecidablePredValidCode : DecidablePred (ValidCode (ι := ι)) := fun c ↦
  let _ := Encodable.decidableRangeEncode (FreeMonoid ι)
  let _ := Encodable.decidableRangeEncode (PatternPresentation ι × ℕ)
  inferInstanceAs (Decidable
    ((∀ k ∈ c.2.1.bitIndices, k ∈ Set.range (Encodable.encode : FreeMonoid ι → ℕ)) ∧
      (∀ k ∈ c.2.2.bitIndices,
        k ∈ Set.range (Encodable.encode : (PatternPresentation ι × ℕ) → ℕ)) ∧
      (∀ p ∈ PatternPresentation.allPatterns
          (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices,
        ∃ b ∈ Finset.equivBitIndices c.1.2,
          (p, b) ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ))) ∧
      (∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
        x.1 ∈ PatternPresentation.allPatterns
            (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices ∧
          x.2 ∈ Finset.equivBitIndices c.1.2) ∧
      (∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
        ∀ y ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
          x.1 = y.1 → x.2 = y.2)))

omit [DecidableEq ι] in
private lemma primrecPred_validCode_1 :
    PrimrecPred fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ∀ k ∈ c.2.1.bitIndices, k ∈ Set.range (Encodable.encode : FreeMonoid ι → ℕ) :=
  (primrecPred_validFinsetCode (α := FreeMonoid ι)).comp (Primrec.fst.comp Primrec.snd)

private lemma primrecPred_validCode_2 :
    PrimrecPred fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ∀ k ∈ c.2.2.bitIndices,
        k ∈ Set.range (Encodable.encode : (PatternPresentation ι × ℕ) → ℕ) :=
  (primrecPred_validFinsetCode (α := PatternPresentation ι × ℕ)).comp
    (Primrec.snd.comp Primrec.snd)

private lemma validCode_pairMem :
    PrimrecRel (fun (b : ℕ) (p_tbl : PatternPresentation ι × List (PatternPresentation ι × ℕ)) ↦
      (p_tbl.1, b) ∈ p_tbl.2) :=
  ((PrimrecRel.exists_mem_list Primrec.eq).comp
    (Primrec.snd.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst)).of_eq fun _ ↦ by simp

private lemma validCode_h3p :
    PrimrecRel (fun (p : PatternPresentation ι) (c : (ℕ × ℕ) × (ℕ × ℕ)) ↦
      ∃ b ∈ c.1.2.bitIndices, (p, b) ∈ listOfCode (α := PatternPresentation ι × ℕ) c.2.2) :=
  (PrimrecRel.exists_mem_list (validCode_pairMem (ι := ι))).comp
    (Primrec.nat_bitIndices.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.pair Primrec.fst
      ((primrec_listOfCode (α := PatternPresentation ι × ℕ)).comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrecPred_validCode_3 :
    PrimrecPred fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ∀ p ∈ PatternPresentation.allPatterns
          (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices,
        ∃ b ∈ Finset.equivBitIndices c.1.2,
          (p, b) ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)) := by
  have hdom : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      PatternPresentation.allPatterns (listOfCode c.2.1) c.1.1.bitIndices :=
    PatternPresentation.primrec_allPatterns.comp
      ((primrec_listOfCode (α := FreeMonoid ι)).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_bitIndices.comp (Primrec.fst.comp Primrec.fst))
  refine ((PrimrecRel.forall_mem_list (validCode_h3p (ι := ι))).comp hdom Primrec.id).of_eq
    fun c ↦ ?_
  dsimp only [listOfCode]
  exact forall₂_congr fun p _ ↦ exists_congr fun b ↦
    and_congr (by rw [Finset.equivBitIndices_apply, List.mem_toFinset]; rfl) Iff.rfl

private lemma primrecPred_validCode_4 :
    PrimrecPred fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
        x.1 ∈ PatternPresentation.allPatterns
            (c.2.1.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι))) c.1.1.bitIndices ∧
          x.2 ∈ Finset.equivBitIndices c.1.2 := by
  have hcW : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦ c.2.1 := Primrec.fst.comp Primrec.snd
  have hcT : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦ c.2.2 := Primrec.snd.comp Primrec.snd
  have hcA : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦ c.1.1 := Primrec.fst.comp Primrec.fst
  have hcB : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦ c.1.2 := Primrec.snd.comp Primrec.fst
  have hdom : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      PatternPresentation.allPatterns (listOfCode c.2.1) c.1.1.bitIndices :=
    PatternPresentation.primrec_allPatterns.comp
      ((primrec_listOfCode (α := FreeMonoid ι)).comp hcW)
      (Primrec.nat_bitIndices.comp hcA)
  have htbl : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      listOfCode (α := PatternPresentation ι × ℕ) c.2.2 :=
    (primrec_listOfCode (α := PatternPresentation ι × ℕ)).comp hcT
  have h4x : PrimrecRel (fun (x : PatternPresentation ι × ℕ) (c : (ℕ × ℕ) × (ℕ × ℕ)) ↦
      x.1 ∈ PatternPresentation.allPatterns (listOfCode c.2.1) c.1.1.bitIndices ∧
        x.2 ∈ Finset.equivBitIndices c.1.2) :=
    (((PrimrecRel.exists_mem_list Primrec.eq).comp (hdom.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).of_eq fun _ ↦ by simp).and
      (Primrec.mem_equivBitIndices.comp (hcB.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact ((PrimrecRel.forall_mem_list h4x).comp htbl Primrec.id).of_eq fun _ ↦ by
    dsimp only [listOfCode]
    exact Iff.rfl

private lemma primrecPred_validCode_5 :
    PrimrecPred fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ∀ x ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
        ∀ y ∈ c.2.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι × ℕ)),
          x.1 = y.1 → x.2 = y.2 := by
  have htbl : Primrec fun c : (ℕ × ℕ) × (ℕ × ℕ) ↦
      listOfCode (α := PatternPresentation ι × ℕ) c.2.2 :=
    (primrec_listOfCode (α := PatternPresentation ι × ℕ)).comp (Primrec.snd.comp Primrec.snd)
  have h5xy : PrimrecRel (fun (y : PatternPresentation ι × ℕ)
      (xc : ((ℕ × ℕ) × (ℕ × ℕ)) × (PatternPresentation ι × ℕ)) ↦
      xc.2.1 = y.1 → xc.2.2 = y.2) := by
    have he1 : PrimrecPred fun q : (PatternPresentation ι × ℕ) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (PatternPresentation ι × ℕ)) ↦ q.2.2.1 = q.1.1 :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    have he2 : PrimrecPred fun q : (PatternPresentation ι × ℕ) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (PatternPresentation ι × ℕ)) ↦ q.2.2.2 = q.1.2 :=
      Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    exact (he1.not.or he2).of_eq fun _ ↦ imp_iff_not_or.symm
  have h5x : PrimrecRel (fun (x : PatternPresentation ι × ℕ) (c : (ℕ × ℕ) × (ℕ × ℕ)) ↦
      ∀ y ∈ listOfCode (α := PatternPresentation ι × ℕ) c.2.2, x.1 = y.1 → x.2 = y.2) :=
    (PrimrecRel.forall_mem_list h5xy).comp (htbl.comp Primrec.snd)
      (Primrec.pair Primrec.snd Primrec.fst)
  exact ((PrimrecRel.forall_mem_list h5x).comp htbl Primrec.id).of_eq fun _ ↦ by
    dsimp only [listOfCode]
    exact Iff.rfl

theorem primrecPred_validCode : PrimrecPred (ValidCode (ι := ι)) :=
  (primrecPred_validCode_1.and (primrecPred_validCode_2.and
    (primrecPred_validCode_3.and (primrecPred_validCode_4.and primrecPred_validCode_5)))).of_eq
    fun _ ↦ Iff.rfl

private def entriesFinset (L : LocalFunctionPresentation ι) :
    Finset (PatternPresentation ι × ℕ) :=
  (PatternPresentation.allPatterns (listOfCode (finsetToCode L.window))
    L.sourceAlphabetList).toFinset.image fun p ↦ (p, L.rule p)

private lemma mem_allPatterns_listOfCode_iff (L : LocalFunctionPresentation ι)
    {p : PatternPresentation ι} :
    p ∈ PatternPresentation.allPatterns (listOfCode (finsetToCode L.window))
        L.sourceAlphabetList ↔
      p.support = L.window ∧ ∀ w ∈ L.window, p.config w ∈ L.sourceAlphabet := by
  rw [PatternPresentation.mem_allPatterns_iff_of_nodup (nodup_listOfCode _)]
  simp only [listOfCode_finsetToCode_toFinset, mem_listOfCode_finsetToCode,
    mem_sourceAlphabetList_iff]

/-- Canonical equivalence between `LocalFunctionPresentation ι` and `{c // ValidCode c}`. -/
def equivValidCode :
    LocalFunctionPresentation ι ≃ {c : (ℕ × ℕ) × (ℕ × ℕ) // ValidCode (ι := ι) c} where
  toFun L :=
    ⟨((Finset.equivBitIndices.symm L.sourceAlphabet,
        Finset.equivBitIndices.symm L.targetAlphabet),
      (finsetToCode L.window, finsetToCode (entriesFinset L))),
      by
        have hW : ∀ k ∈ (finsetToCode L.window).bitIndices,
            k ∈ Set.range (Encodable.encode : FreeMonoid ι → ℕ) := fun k hk ↦ by
          have hk' : k ∈ L.window.image Encodable.encode := by
            have hk1 : k ∈ Finset.equivBitIndices (finsetToCode L.window) := by
              rw [Finset.equivBitIndices_apply, List.mem_toFinset]; exact hk
            rwa [finsetToCode, Finset.equivBitIndices.apply_symm_apply] at hk1
          rcases Finset.mem_image.mp hk' with ⟨w, _, rfl⟩
          exact Set.mem_range_self w
        have hT : ∀ k ∈ (finsetToCode (entriesFinset L)).bitIndices,
            k ∈ Set.range (Encodable.encode : (PatternPresentation ι × ℕ) → ℕ) := fun k hk ↦ by
          have hk' : k ∈ (entriesFinset L).image Encodable.encode := by
            have hk1 : k ∈ Finset.equivBitIndices (finsetToCode (entriesFinset L)) := by
              rw [Finset.equivBitIndices_apply, List.mem_toFinset]; exact hk
            rwa [finsetToCode, Finset.equivBitIndices.apply_symm_apply] at hk1
          rcases Finset.mem_image.mp hk' with ⟨x, _, rfl⟩
          exact Set.mem_range_self x
        refine ⟨hW, hT, fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
        · change p ∈ PatternPresentation.allPatterns (listOfCode (finsetToCode L.window))
            L.sourceAlphabetList at hp
          rw [mem_allPatterns_listOfCode_iff] at hp
          refine ⟨L.rule p, ?_, ?_⟩
          · dsimp only
            rw [Finset.equivBitIndices.apply_symm_apply]
            exact L.mem_target p hp.1 hp.2
          · change (p, L.rule p) ∈ listOfCode (finsetToCode (entriesFinset L))
            rw [mem_listOfCode_finsetToCode]
            refine Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr
              ((mem_allPatterns_listOfCode_iff L).mpr hp), rfl⟩
        · change x ∈ listOfCode (finsetToCode (entriesFinset L)) at hx
          rw [mem_listOfCode_finsetToCode] at hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rw [List.mem_toFinset] at hp
          have hp' := (mem_allPatterns_listOfCode_iff L).mp hp
          refine ⟨?_, ?_⟩
          · change p ∈ PatternPresentation.allPatterns (listOfCode (finsetToCode L.window))
              L.sourceAlphabetList
            exact (mem_allPatterns_listOfCode_iff L).mpr hp'
          · dsimp only
            rw [Finset.equivBitIndices.apply_symm_apply]
            exact L.mem_target p hp'.1 hp'.2
        · change x ∈ listOfCode (finsetToCode (entriesFinset L)) at hx
          change y ∈ listOfCode (finsetToCode (entriesFinset L)) at hy
          rw [mem_listOfCode_finsetToCode] at hx hy
          rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
          dsimp only at hxy; rw [hxy]⟩
  invFun c :=
    { sourceAlphabet := Finset.equivBitIndices c.1.1.1
      targetAlphabet := Finset.equivBitIndices c.1.1.2
      window := (listOfCode c.1.2.1).toFinset
      rule := fun p ↦ ((listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2).lookup p).getD 0
      default_outside := fun p hnot ↦ by
        obtain ⟨_, _, _, h4, _⟩ := c.2
        rw [listLookup_eq_none_iff_notMem.mpr fun b hb ↦ ?_, Option.getD_none]
        have hx := (h4 (p, b) hb).1
        change p ∈ PatternPresentation.allPatterns (listOfCode c.1.2.1) c.1.1.1.bitIndices at hx
        rw [PatternPresentation.mem_allPatterns_iff_of_nodup (nodup_listOfCode _)] at hx
        refine hnot ⟨hx.1, fun w hw ↦ ?_⟩
        rw [List.mem_toFinset] at hw
        have hbw := hx.2 w hw
        exact Finset.equivBitIndices_apply c.1.1.1 ▸ List.mem_toFinset.mpr hbw
      mem_target := fun p hsupp hvals ↦ by
        obtain ⟨_, _, h3, _, h5⟩ := c.2
        change ∀ x ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2,
          ∀ y ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2, x.1 = y.1 → x.2 = y.2 at h5
        have hp : p ∈ PatternPresentation.allPatterns
            (listOfCode c.1.2.1) c.1.1.1.bitIndices := by
          rw [PatternPresentation.mem_allPatterns_iff_of_nodup (nodup_listOfCode _)]
          refine ⟨hsupp, fun w hw ↦ ?_⟩
          have hw' : w ∈ (listOfCode (α := FreeMonoid ι) c.1.2.1).toFinset :=
            List.mem_toFinset.mpr hw
          have hmem := hvals w hw'
          rwa [Finset.equivBitIndices_apply, List.mem_toFinset] at hmem
        obtain ⟨b, hbB, hpb⟩ := h3 p hp
        change (p, b) ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2 at hpb
        rw [listLookup_eq_some_of_keyConsistent h5 hpb, Option.getD_some]
        exact hbB }
  left_inv L := by
    ext p
    · simp
    · simp
    · simp [listOfCode_finsetToCode_toFinset]
    · by_cases hp : p.support = L.window ∧ ∀ w ∈ L.window, p.config w ∈ L.sourceAlphabet
      · have hp' : p ∈ PatternPresentation.allPatterns (listOfCode (finsetToCode L.window))
            L.sourceAlphabetList := (mem_allPatterns_listOfCode_iff L).mpr hp
        have hmem : (p, L.rule p) ∈ listOfCode (finsetToCode (entriesFinset L)) := by
          rw [mem_listOfCode_finsetToCode]
          exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp', rfl⟩
        have hcons : ∀ x ∈ listOfCode (α := PatternPresentation ι × ℕ)
            (finsetToCode (entriesFinset L)),
            ∀ y ∈ listOfCode (α := PatternPresentation ι × ℕ) (finsetToCode (entriesFinset L)),
            x.1 = y.1 → x.2 = y.2 := by
          intro x hx y hy hxy
          rw [mem_listOfCode_finsetToCode] at hx hy
          rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
          dsimp only at hxy; rw [hxy]
        dsimp only
        rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]
      · have hnone : (listOfCode (α := PatternPresentation ι × ℕ)
            (finsetToCode (entriesFinset L))).lookup p = none := by
          rw [listLookup_eq_none_iff_notMem]
          intro b hb
          rw [mem_listOfCode_finsetToCode] at hb
          rcases Finset.mem_image.mp hb with ⟨q, hq, hqp⟩
          rw [List.mem_toFinset, mem_allPatterns_listOfCode_iff] at hq
          have heq : q = p := congrArg Prod.fst hqp
          exact hp (heq ▸ hq)
        dsimp only
        rw [hnone, Option.getD_none, L.default_outside p hp]
  right_inv c := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := c.2
    change ∀ x ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2,
      ∀ y ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2, x.1 = y.1 → x.2 = y.2 at h5
    apply Subtype.ext
    refine Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext ?_ ?_)
    · exact finsetToCode_listOfCode h1
    · change finsetToCode _ = c.1.2.2
      have halph : (Finset.equivBitIndices.symm (Finset.equivBitIndices c.1.1.1)).bitIndices =
          c.1.1.1.bitIndices := by simp
      have heq : Finset.image (fun p ↦ (p, ((listOfCode (α := PatternPresentation ι × ℕ)
          c.1.2.2).lookup p).getD 0))
          (PatternPresentation.allPatterns
            (listOfCode (finsetToCode (listOfCode (α := FreeMonoid ι) c.1.2.1).toFinset))
            c.1.1.1.bitIndices).toFinset =
          (listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2).toFinset := by
        rw [finsetToCode_listOfCode h1]
        ext x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨b, _, hpb⟩ := h3 p hp
          change (p, b) ∈ listOfCode (α := PatternPresentation ι × ℕ) c.1.2.2 at hpb
          rw [listLookup_eq_some_of_keyConsistent h5 hpb, Option.getD_some]
          exact hpb
        · intro hx
          have hdom : x.1 ∈ PatternPresentation.allPatterns (listOfCode c.1.2.1)
              c.1.1.1.bitIndices := (h4 x hx).1
          refine ⟨x.1, hdom, ?_⟩
          rw [listLookup_eq_some_of_keyConsistent h5 hx, Option.getD_some]
      dsimp only [entriesFinset, sourceAlphabetList]
      rw [halph, heq]
      exact finsetToCode_listOfCode h2

instance instPrimcodableValidCode :
    Primcodable {c : (ℕ × ℕ) × (ℕ × ℕ) // ValidCode (ι := ι) c} :=
  Primcodable.subtype primrecPred_validCode

instance instPrimcodableLocalFunctionPresentation :
    Primcodable (LocalFunctionPresentation ι) :=
  Primcodable.ofEquiv {c : (ℕ × ℕ) × (ℕ × ℕ) // ValidCode (ι := ι) c} equivValidCode

private lemma rule_eq_lookup_entries (L : LocalFunctionPresentation ι)
    (p : PatternPresentation ι) :
    L.rule p = ((listOfCode (α := PatternPresentation ι × ℕ)
      (equivValidCode L).1.2.2).lookup p).getD 0 :=
  congrFun (congrArg LocalFunctionPresentation.rule (equivValidCode.left_inv L).symm) p

end PrimcodableLocal

end LocalFunctionPresentation

/-! ### 2. Sofic presentations `SoficPresentation` and equivalence with `IsSofic` -/

/-- A **sofic presentation** `(A, ℱ, μ, B)` consisting of an SFT presentation `sft = (A, ℱ)`
and a compatible local function presentation `localFn` with `localFn.sourceAlphabet = A`. -/
@[ext]
structure SoficPresentation (ι : Type) [DecidableEq ι] where
  /-- Underlying SFT presentation `(A, ℱ)`. -/
  sft : SFTPresentation ι
  /-- Local function presentation `μ : A^W → B`. -/
  localFn : LocalFunctionPresentation ι
  /-- Alphabet consistency `localFn.sourceAlphabet = sft.alphabet`. -/
  source_eq : localFn.sourceAlphabet = sft.alphabet

namespace SoficPresentation

section Core

variable {ι : Type} [DecidableEq ι]

private def castAlphabet {A B : Finset ℕ} (h : A = B) (a : Alphabet A) : Alphabet B :=
  ⟨a.val, h ▸ a.mem⟩

private lemma continuous_castAlphabet {A B : Finset ℕ} (h : A = B) :
    Continuous (castAlphabet h) :=
  continuous_of_discreteTopology

/-- Continuous shift-equivariant map
`S.sft.toSubshift gen → (G → Alphabet S.localFn.targetAlphabet)` induced by `S.localFn`. -/
noncomputable def blockMap {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι)
    (x : S.sft.toSubshift gen) : G → Alphabet S.localFn.targetAlphabet :=
  let _ : DecidableEq G := Classical.decEq G
  mulSlidingBlockCode (S.localFn.window.image (evalWord gen)) (S.localFn.evalLocal gen)
    (fun g ↦ castAlphabet S.source_eq.symm (x.1 g))

theorem blockMap_apply_val {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι)
    (x : S.sft.toSubshift gen) (g : G) :
    (S.blockMap gen x g).val =
      S.localFn.rule
        { support := S.localFn.window
          config := fun w ↦ if _ : w ∈ S.localFn.window then
            (x.1 (g * evalWord gen w)).val else 0
          default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) } := by
  let _ : DecidableEq G := Classical.decEq G
  dsimp only [blockMap]
  rw [mulSlidingBlockCode_apply,
    S.localFn.evalLocal_apply_val gen (fun h ↦ castAlphabet S.source_eq.symm (x.1 h)) g]
  rfl

theorem continuous_blockMap {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι) :
    Continuous (S.blockMap gen) := by
  let _ : DecidableEq G := Classical.decEq G
  have hcast : Continuous (fun (x : S.sft.toSubshift gen) (g : G) ↦
      castAlphabet S.source_eq.symm (x.1 g)) :=
    continuous_pi fun g ↦ (continuous_castAlphabet S.source_eq.symm).comp
      ((continuous_apply g).comp continuous_subtype_val)
  exact (continuous_mulSlidingBlockCode_of_discrete
    (S.localFn.window.image (evalWord gen)) (S.localFn.evalLocal gen)).comp hcast

theorem isMulShiftEquivariant_blockMap {G : Type*} [Group G] (gen : ι → G)
    (S : SoficPresentation ι) :
    IsMulShiftEquivariant (S.sft.toSubshift gen) (S.blockMap gen) := fun g x ↦ by
  let _ : DecidableEq G := Classical.decEq G
  have hsub : (fun h ↦ castAlphabet S.source_eq.symm
        (((S.sft.toSubshift gen).restrictShift g x).1 h)) =
      mulShift g (fun h ↦ castAlphabet S.source_eq.symm (x.1 h)) := rfl
  dsimp only [blockMap]
  rw [hsub, mulSlidingBlockCode_mulShift]

/-- The sofic `G`-subshift `Y_{(A, ℱ, μ, B)}` presented by `S`. -/
noncomputable def toSubshift {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι) :
    MulSubshift (Alphabet S.localFn.targetAlphabet) G :=
  (S.sft.toSubshift gen).imageOfMorphism (S.blockMap gen)
    (S.continuous_blockMap gen) (S.isMulShiftEquivariant_blockMap gen)

theorem toSubshift_def {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι) :
    S.toSubshift gen = (S.sft.toSubshift gen).imageOfMorphism (S.blockMap gen)
      (S.continuous_blockMap gen) (S.isMulShiftEquivariant_blockMap gen) := by rfl

@[simp]
theorem mem_toSubshift_iff {G : Type*} [Group G] {gen : ι → G} {S : SoficPresentation ι}
    {y : G → Alphabet S.localFn.targetAlphabet} :
    y ∈ S.toSubshift gen ↔ ∃ x : S.sft.toSubshift gen, S.blockMap gen x = y :=
  MulSubshift.mem_imageOfMorphism_iff

theorem toSubshift_isSofic {G : Type*} [Group G] (gen : ι → G) (S : SoficPresentation ι) :
    (S.toSubshift gen).IsSofic := by
  by_cases hA : S.sft.alphabet.Nonempty
  · obtain ⟨a, ha⟩ := hA
    let _ : Inhabited (Alphabet S.sft.alphabet) := ⟨⟨a, ha⟩⟩
    obtain ⟨F, hF⟩ := S.sft.toSubshift_eq_ofForbidden gen
    have hft : (S.sft.toSubshift gen).IsOfFiniteType := ⟨F, hF⟩
    exact hft.isSofic.of_isFactorMap
      ((S.sft.toSubshift gen).isFactorMap_rangeFactorization (S.blockMap gen)
        (S.continuous_blockMap gen) (S.isMulShiftEquivariant_blockMap gen))
  · have hAe : S.sft.alphabet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hbot : (S.toSubshift gen : Set (G → Alphabet S.localFn.targetAlphabet)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      rcases mem_toSubshift_iff.mp hy with ⟨x, _⟩
      have hex : ∃ n : ℕ, n ∈ S.sft.alphabet := ⟨(x.1 1).val, (x.1 1).mem⟩
      rw [hAe] at hex
      rcases hex with ⟨_, h⟩
      exact Finset.notMem_empty _ h
    rw [MulSubshift.coe_eq_empty.mp hbot]
    exact MulSubshift.isSofic_bot

end Core

section PrimcodableSofic

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

/-- Pair predicate checking `localFn.sourceAlphabet = sft.alphabet`. -/
def ValidPair (p : SFTPresentation ι × LocalFunctionPresentation ι) : Prop :=
  p.2.sourceAlphabet = p.1.alphabet

instance instDecidablePredValidPair : DecidablePred (ValidPair (ι := ι)) :=
  fun p ↦ inferInstanceAs (Decidable (p.2.sourceAlphabet = p.1.alphabet))

theorem primrecPred_validPair : PrimrecPred (ValidPair (ι := ι)) := by
  have hs : Primrec (fun L : LocalFunctionPresentation ι ↦
      Finset.equivBitIndices.symm L.sourceAlphabet) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.subtype_val.comp
      (Primrec.of_equiv (e := LocalFunctionPresentation.equivValidCode (ι := ι)))))).of_eq
      fun _ ↦ rfl
  have ha : Primrec (fun P : SFTPresentation ι ↦ Finset.equivBitIndices.symm P.alphabet) :=
    (Primrec.equivBitIndices_symm_toFinset.comp SFTPresentation.primrec_alphabetList).of_eq
      fun P ↦ congrArg Finset.equivBitIndices.symm (by
        ext a; simp [SFTPresentation.mem_alphabetList_iff])
  refine (Primrec.eq.comp (hs.comp Primrec.snd) (ha.comp Primrec.fst)).of_eq fun p ↦ ?_
  exact Finset.equivBitIndices.symm.injective.eq_iff

/-- Canonical equivalence between `SoficPresentation ι` and valid pairs. -/
def equivValidPair :
    SoficPresentation ι ≃
      {p : SFTPresentation ι × LocalFunctionPresentation ι // ValidPair p} where
  toFun S := ⟨(S.sft, S.localFn), S.source_eq⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableValidPair :
    Primcodable {p : SFTPresentation ι × LocalFunctionPresentation ι // ValidPair (ι := ι) p} :=
  Primcodable.subtype primrecPred_validPair

instance instPrimcodableSoficPresentation : Primcodable (SoficPresentation ι) :=
  Primcodable.ofEquiv {p : SFTPresentation ι × LocalFunctionPresentation ι //
    ValidPair (ι := ι) p} equivValidPair

omit [Primcodable ι] in
/-- Every sofic `G`-subshift over a finite discrete alphabet is topologically conjugate to
`S.toSubshift gen` for some `SoficPresentation ι` along a symmetric generating map `gen`. -/
theorem exists_soficPresentation_equiv {G B : Type*} [Group G] [TopologicalSpace B]
    [DiscreteTopology B] [Finite B] {gen : ι → G}
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen)) {Y : MulSubshift B G}
    (hY : Y.IsSofic) :
    ∃ S : SoficPresentation ι, Nonempty (MulSubshiftEquiv Y (S.toSubshift gen)) := by
  classical
  let _ : DecidableEq G := Classical.decEq G
  rcases (Y : Set (G → B)).eq_empty_or_nonempty with hYe | ⟨y₀, hy₀⟩
  · let P : SFTPresentation ι :=
      { alphabet := ∅
        forbidden := ∅
        pattern_mem_alphabet := fun _ hp ↦ False.elim (Finset.notMem_empty _ hp) }
    let L : LocalFunctionPresentation ι :=
      { sourceAlphabet := ∅
        targetAlphabet := ∅
        window := {1}
        rule := fun _ ↦ 0
        default_outside := fun _ _ ↦ rfl
        mem_target := fun _ _ hvals ↦ False.elim (Finset.notMem_empty _ (hvals 1 (by simp))) }
    let S : SoficPresentation ι := ⟨P, L, rfl⟩
    have hSe : (S.toSubshift gen : Set (G → Alphabet L.targetAlphabet)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ by
        rcases mem_toSubshift_iff.mp hy with ⟨x, _⟩
        exact Finset.notMem_empty _ (x.1 1).mem
    refine ⟨S, ⟨MulSubshiftEquiv.ofEquiv
      { toFun := fun y ↦ False.elim (hYe.subset y.2)
        invFun := fun y ↦ False.elim (hSe.subset y.2)
        left_inv := fun y ↦ False.elim (hYe.subset y.2)
        right_inv := fun y ↦ False.elim (hSe.subset y.2) }
      (continuous_iff_continuousAt.mpr fun y ↦ False.elim (hYe.subset y.2))
      (continuous_iff_continuousAt.mpr fun y ↦ False.elim (hSe.subset y.2))
      fun _ y ↦ False.elim (hYe.subset y.2)⟩⟩
  · rcases MulSubshift.isSofic_iff.mp hY with ⟨A, tA, dA, fA, iA, X, Φ, hXft, hΦ⟩
    have hXne : (X : Set (G → A)).Nonempty := by
      obtain ⟨x, _⟩ := hΦ.2 ⟨y₀, hy₀⟩
      exact ⟨x.1, x.2⟩
    obtain ⟨P, ⟨eX⟩⟩ := exists_sftPresentation_equiv hgen (X := X)
      (isSFT_iff_isOfFiniteType.mpr hXft)
    obtain ⟨m, ⟨eB⟩⟩ := Finite.exists_equiv_fin B
    let β : Finset ℕ := (Finset.univ : Finset (Fin m)).image Fin.val
    let toB (b : B) : Alphabet β := ⟨(eB b).val, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let ofB (c : Alphabet β) : B := eB.symm ⟨c.val, by
      rcases Finset.mem_image.mp c.mem with ⟨k, _, hk⟩
      exact hk ▸ k.isLt⟩
    have hB_left : ∀ b, ofB (toB b) = b := fun b ↦ by simp [ofB, toB]
    have hB_right : ∀ c, toB (ofB c) = c := fun c ↦ Alphabet.ext (by simp [ofB, toB])
    let eBeta : B ≃ Alphabet β := ⟨toB, ofB, hB_left, hB_right⟩
    have hPne : (P.toSubshift gen : Set (G → Alphabet P.alphabet)).Nonempty :=
      ⟨(eX ⟨hXne.some, hXne.some_mem⟩).1, (eX ⟨hXne.some, hXne.some_mem⟩).2⟩
    let b₀ : Alphabet β := toB (y₀ 1)
    let _ : Inhabited (Alphabet β) := ⟨b₀⟩
    let Φ' : P.toSubshift gen → (G → Alphabet β) :=
      fun x g ↦ eBeta ((Φ (eX.symm x)).1 g)
    have hcont' : Continuous Φ' := by
      refine continuous_pi fun g ↦ continuous_of_discreteTopology.comp ?_
      exact (continuous_apply g).comp
        (continuous_subtype_val.comp (hΦ.1.1.comp eX.symm.continuous))
    have hequiv' : IsMulShiftEquivariant (P.toSubshift gen) Φ' := fun g x ↦ funext fun h ↦ by
      dsimp only [Φ']
      have hs := congrFun (congrArg Subtype.val (hΦ.1.2 g (eX.symm x))) h
      have he := congrArg (Φ) (eX.symm.map_restrictShift g x)
      have hs2 := congrFun (congrArg Subtype.val he) h
      rw [hs2, hs]
      rfl
    obtain ⟨U, f, hf⟩ :=
      (continuous_and_isMulShiftEquivariant_iff_of_nonempty hPne Φ').mp ⟨hcont', hequiv'⟩
    choose wordOf hwordOf using evalWord_surjective hgen
    let W : Finset (FreeMonoid ι) := U.image wordOf
    let ruleFn (p : PatternPresentation ι) : ℕ :=
      if h : p.support = W ∧ ∀ w ∈ W, p.config w ∈ P.alphabet then
        (f fun u ↦ ⟨p.config (wordOf u.1), h.2 (wordOf u.1)
          (Finset.mem_image_of_mem _ u.2)⟩).val
      else 0
    let L : LocalFunctionPresentation ι :=
      { sourceAlphabet := P.alphabet
        targetAlphabet := β
        window := W
        rule := ruleFn
        default_outside := fun p hnot ↦ by simp [ruleFn, hnot]
        mem_target := fun p hsupp hvals ↦ by
          dsimp only [ruleFn]
          rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
          exact (f _).mem }
    let S : SoficPresentation ι := ⟨P, L, rfl⟩
    have hS_block : ∀ x : P.toSubshift gen, S.blockMap gen x = Φ' x := fun x ↦ funext fun g ↦ by
      apply Alphabet.ext
      rw [S.blockMap_apply_val]
      let pat : PatternPresentation ι :=
        { support := W
          config := fun w ↦ if hw : w ∈ W then (x.1 (g * evalWord gen w)).val else 0
          default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) }
      have hsupp : pat.support = W := rfl
      have hvals : ∀ w ∈ W, pat.config w ∈ P.alphabet := fun w hw ↦ by
        dsimp only [pat]
        rw [dite_eq_left_of_eq_true (eq_true hw)]
        exact (x.1 (g * evalWord gen w)).mem
      change ruleFn pat = (Φ' x g).val
      dsimp only [ruleFn]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
      have hfx := congrArg Alphabet.val (congrFun (hf x) g)
      rw [mulSlidingBlockCode_apply] at hfx
      rw [hfx]
      congr 2
      funext u
      apply Alphabet.ext
      have huW : wordOf u.1 ∈ W := Finset.mem_image_of_mem _ u.2
      dsimp only [pat]
      rw [dite_eq_left_of_eq_true (eq_true huW), hwordOf u.1]
    have hmem_to : ∀ y : G → B, y ∈ Y ↔ (eBeta ∘ y) ∈ S.toSubshift gen := fun y ↦ by
      constructor
      · intro hy
        obtain ⟨x₀, hx₀⟩ := hΦ.2 ⟨y, hy⟩
        refine ⟨eX x₀, ?_⟩
        rw [hS_block]
        funext g
        dsimp only [Φ', Function.comp_apply]
        rw [eX.symm_apply_apply x₀]
        exact congrArg eBeta (congrFun (congrArg Subtype.val hx₀) g)
      · intro hy
        rcases mem_toSubshift_iff.mp hy with ⟨x, hx⟩
        rw [hS_block] at hx
        have heq : y = (Φ (eX.symm x)).1 := funext fun g ↦
          eBeta.injective (congrFun hx g).symm
        rw [heq]
        exact (Φ (eX.symm x)).2
    let eqv : Y ≃ S.toSubshift gen :=
      { toFun := fun y ↦ ⟨eBeta ∘ y.1, (hmem_to y.1).mp y.2⟩
        invFun := fun z ↦ ⟨eBeta.symm ∘ z.1, (hmem_to (eBeta.symm ∘ z.1)).mpr (by
          have hfn : eBeta ∘ (eBeta.symm ∘ z.1) = z.1 :=
            funext fun g ↦ eBeta.apply_symm_apply (z.1 g)
          rw [hfn]; exact z.2)⟩
        left_inv := fun y ↦ Subtype.ext (funext fun g ↦ eBeta.symm_apply_apply (y.1 g))
        right_inv := fun z ↦ Subtype.ext (funext fun g ↦ eBeta.apply_symm_apply (z.1 g)) }
    have hc1 : Continuous eqv :=
      ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
        continuous_subtype_val).subtype_mk _
    have hc2 : Continuous eqv.symm :=
      ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
        continuous_subtype_val).subtype_mk _
    exact ⟨S, ⟨MulSubshiftEquiv.ofEquiv eqv hc1 hc2 fun _ _ ↦ rfl⟩⟩

end PrimcodableSofic

end SoficPresentation

/-! ### 3. Rice's theorem for sofic subshifts (`thm:Rice-theorem-sofic-subshifts`) -/

section RiceForSofic

/-- Decidability of a subshift property `P` from sofic presentations along `gen : ι → G`. -/
def DecidableOnSoficPresentations {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ComputablePred fun S : SoficPresentation ι ↦ P (S.toSubshift gen)

theorem decidableOnSoficPresentations_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    DecidableOnSoficPresentations gen P =
      ComputablePred fun S : SoficPresentation ι ↦ P (S.toSubshift gen) := by rfl

theorem decidableOnSoficPresentations_not {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    DecidableOnSoficPresentations gen (fun {_} _ X ↦ ¬ P X) ↔
      DecidableOnSoficPresentations gen P :=
  ⟨fun h ↦ h.not.of_eq fun _ ↦ not_not, fun h ↦ h.not⟩

/-- A subshift property `P` is **nontrivial on sofic subshifts** if both it and its negation hold
for some sofic `G`-subshifts over finite discrete alphabets. -/
def IsNontrivialOnSofics (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  (∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
    (X : MulSubshift A G), X.IsSofic ∧ P X) ∧
  (∃ (B : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
    (Y : MulSubshift B G), Y.IsSofic ∧ ¬ P Y)

theorem isNontrivialOnSofics_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    IsNontrivialOnSofics G P =
      ((∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
        (X : MulSubshift A G), X.IsSofic ∧ P X) ∧
      (∃ (B : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
        (Y : MulSubshift B G), Y.IsSofic ∧ ¬ P Y)) := by rfl

private noncomputable def prodLocalFn {ι : Type} [DecidableEq ι] [Primcodable ι]
    (S_pos : SoficPresentation ι) (P : SFTPresentation ι) :
    LocalFunctionPresentation ι :=
  let A' := (S_pos.sft.prodPresentation P).alphabet
  { sourceAlphabet := A'
    targetAlphabet := S_pos.localFn.targetAlphabet
    window := S_pos.localFn.window
    rule := fun p ↦
      if _ : p.support = S_pos.localFn.window ∧
          ∀ w ∈ S_pos.localFn.window, p.config w ∈ A' then
        let q : PatternPresentation ι :=
          { support := S_pos.localFn.window
            config := fun w ↦ if w ∈ S_pos.localFn.window then (Nat.unpair (p.config w)).1 else 0
            default_outside := fun _ hw ↦ by simp [hw] }
        S_pos.localFn.rule q
      else 0
    default_outside := fun p hnot ↦ by simp [hnot]
    mem_target := fun p hsupp hvals ↦ by
      rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
      refine S_pos.localFn.mem_target _ rfl fun w hw ↦ ?_
      dsimp only
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hw hn, S_pos.source_eq]
      exact (SFTPresentation.mem_prodPresentation_alphabet_iff.mp (hvals w hw)).1 }

private noncomputable def prodSofic {ι : Type} [DecidableEq ι] [Primcodable ι]
    (S_pos : SoficPresentation ι) (P : SFTPresentation ι) :
    SoficPresentation ι where
  sft := S_pos.sft.prodPresentation P
  localFn := prodLocalFn S_pos P
  source_eq := rfl

private lemma proj1Pat_eq_of_support {ι : Type} [DecidableEq ι] [Primcodable ι]
    {W : Finset (FreeMonoid ι)} {p : PatternPresentation ι} (hp : p.support = W) :
    PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, (Nat.unpair wa.2).1)) =
      { support := W
        config := fun w ↦ if w ∈ W then (Nat.unpair (p.config w)).1 else 0
        default_outside := fun _ hw ↦ by simp [hw] } := by
  have hnodup : ((p.toList.map fun wa ↦ (wa.1, (Nat.unpair wa.2).1)).map Prod.fst).Nodup := by
    rw [List.map_map]
    have hfst : (Prod.fst ∘ fun wa : FreeMonoid ι × ℕ ↦ (wa.1, (Nat.unpair wa.2).1)) =
        Prod.fst := rfl
    rw [hfst]
    exact (List.nodup_map_iff_inj_on p.nodup_toList).mpr fun x hx y hy hxy ↦ by
      rw [PatternPresentation.mem_toList_iff] at hx hy
      exact Prod.ext hxy (hx.2.trans (hxy ▸ hy.2.symm))
  ext w
  · rw [PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
    simp only [List.mem_map, PatternPresentation.mem_toList_iff]
    constructor
    · rintro ⟨_, ⟨wa, ⟨hw, _⟩, rfl⟩, rfl⟩; exact hp ▸ hw
    · intro hw
      exact ⟨(w, (Nat.unpair (p.config w)).1), ⟨(w, p.config w), ⟨hp ▸ hw, rfl⟩, rfl⟩, rfl⟩
  · by_cases hw : w ∈ W
    · have hmem : (w, (Nat.unpair (p.config w)).1) ∈
          p.toList.map fun wa ↦ (wa.1, (Nat.unpair wa.2).1) :=
        List.mem_map.mpr ⟨(w, p.config w), PatternPresentation.mem_toList_iff.mpr ⟨hp ▸ hw, rfl⟩,
          rfl⟩
      rw [PatternPresentation.ofList_config_of_nodupKeys hnodup hmem]
      simp [hw]
    · have hnone : (p.toList.map fun wa ↦ (wa.1, (Nat.unpair wa.2).1)).lookup w = none := by
        rw [List.lookup_eq_none_iff]
        intro xy hxy
        rw [bne_iff_ne]
        intro heq
        rcases List.mem_map.mp hxy with ⟨wa, hwa, hwa_eq⟩
        rw [PatternPresentation.mem_toList_iff] at hwa
        have hw1 : w = wa.1 := heq.trans (congrArg Prod.fst hwa_eq).symm
        exact hw (hp ▸ (hw1 ▸ hwa.1))
      simp [hw, hnone]

private lemma mem_allPatterns_prodLocalFn_iff {ι : Type} [DecidableEq ι] [Primcodable ι]
    (S_pos : SoficPresentation ι) (P : SFTPresentation ι) {p : PatternPresentation ι} :
    p ∈ PatternPresentation.allPatterns
        (LocalFunctionPresentation.listOfCode
          (LocalFunctionPresentation.finsetToCode (prodLocalFn S_pos P).window))
        (prodLocalFn S_pos P).sourceAlphabetList ↔
      p ∈ PatternPresentation.allPatterns
        (LocalFunctionPresentation.listOfCode
          (LocalFunctionPresentation.finsetToCode S_pos.localFn.window))
        (S_pos.sft.prodPresentation P).alphabetList := by
  rw [PatternPresentation.mem_allPatterns_iff_of_nodup
      (LocalFunctionPresentation.nodup_listOfCode _),
    PatternPresentation.mem_allPatterns_iff_of_nodup
      (LocalFunctionPresentation.nodup_listOfCode _)]
  have hwin : (prodLocalFn S_pos P).window = S_pos.localFn.window := rfl
  have hsalph : ∀ a : ℕ, a ∈ (prodLocalFn S_pos P).sourceAlphabetList ↔
      a ∈ (S_pos.sft.prodPresentation P).alphabetList := fun a ↦ by
    rw [LocalFunctionPresentation.mem_sourceAlphabetList_iff, SFTPresentation.mem_alphabetList_iff]
    rfl
  simp only [hwin, hsalph]

private lemma primrec_prodLocalFn {ι : Type} [DecidableEq ι] [Primcodable ι]
    (S_pos : SoficPresentation ι) :
    Primrec (prodLocalFn S_pos) := by
  let L := S_pos.localFn
  let WList : List (FreeMonoid ι) :=
    LocalFunctionPresentation.listOfCode (LocalFunctionPresentation.finsetToCode L.window)
  let T_pos : List (PatternPresentation ι × ℕ) :=
    LocalFunctionPresentation.listOfCode (LocalFunctionPresentation.equivValidCode L).1.2.2
  let proj1Pat (p : PatternPresentation ι) : PatternPresentation ι :=
    PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, (Nat.unpair wa.2).1))
  have hproj1 : Primrec proj1Pat :=
    PatternPresentation.primrec_ofList.comp
      (Primrec.list_map PatternPresentation.primrec_toList
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))).to₂)
  have hevalL : Primrec fun q : PatternPresentation ι ↦ (T_pos.lookup q).getD 0 :=
    Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const T_pos))
      (Primrec.const 0)
  have halph' : Primrec fun P : SFTPresentation ι ↦ (S_pos.sft.prodPresentation P).alphabetList :=
    SFTPresentation.primrec_alphabetList.comp
      (SFTPresentation.primrec₂_prodPresentation.comp (Primrec.const S_pos.sft) Primrec.id)
  have hdom : Primrec fun P : SFTPresentation ι ↦ PatternPresentation.allPatterns WList
      (S_pos.sft.prodPresentation P).alphabetList :=
    PatternPresentation.primrec_allPatterns.comp (Primrec.const WList) halph'
  have hent_list : Primrec fun P : SFTPresentation ι ↦
      (PatternPresentation.allPatterns WList (S_pos.sft.prodPresentation P).alphabetList).map
        fun p ↦ Encodable.encode (p, (T_pos.lookup (proj1Pat p)).getD 0) :=
    Primrec.list_map hdom
      (Primrec.encode.comp (Primrec.pair Primrec.snd
        (hevalL.comp (hproj1.comp Primrec.snd)))).to₂
  have hcode : Primrec fun P : SFTPresentation ι ↦
      ((Finset.equivBitIndices.symm (S_pos.sft.prodPresentation P).alphabet,
        Finset.equivBitIndices.symm L.targetAlphabet),
       (LocalFunctionPresentation.finsetToCode L.window,
        Finset.equivBitIndices.symm ((PatternPresentation.allPatterns WList
          (S_pos.sft.prodPresentation P).alphabetList).map
            fun p ↦ Encodable.encode (p, (T_pos.lookup (proj1Pat p)).getD 0)).toFinset)) := by
    refine Primrec.pair ?_ ?_
    · refine Primrec.pair ?_ (Primrec.const _)
      exact (Primrec.equivBitIndices_symm_toFinset.comp halph').of_eq fun P ↦
        congrArg Finset.equivBitIndices.symm (by
          ext a; simp [SFTPresentation.mem_alphabetList_iff])
    · exact Primrec.pair (Primrec.const _) (Primrec.equivBitIndices_symm_toFinset.comp hent_list)
  have hsub : Primrec fun P : SFTPresentation ι ↦
      (LocalFunctionPresentation.equivValidCode (prodLocalFn S_pos P)).1 := by
    refine hcode.of_eq fun P ↦ ?_
    dsimp only [LocalFunctionPresentation.equivValidCode]
    refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
    change Finset.equivBitIndices.symm _ = LocalFunctionPresentation.finsetToCode _
    rw [LocalFunctionPresentation.finsetToCode]
    congr 1
    dsimp only [LocalFunctionPresentation.entriesFinset]
    ext k
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    have heval_rule : ∀ p : PatternPresentation ι,
        p ∈ PatternPresentation.allPatterns WList (S_pos.sft.prodPresentation P).alphabetList →
        (T_pos.lookup (proj1Pat p)).getD 0 = (prodLocalFn S_pos P).rule p := by
      intro p hp
      rw [PatternPresentation.mem_allPatterns_iff_of_nodup
        (LocalFunctionPresentation.nodup_listOfCode _)] at hp
      have hsupp : p.support = L.window := by
        rw [hp.1]
        exact LocalFunctionPresentation.listOfCode_finsetToCode_toFinset L.window
      have hvals : ∀ w ∈ L.window, p.config w ∈ (S_pos.sft.prodPresentation P).alphabet := by
        intro w hw
        have hwL : w ∈ WList := LocalFunctionPresentation.mem_listOfCode_finsetToCode.mpr hw
        exact SFTPresentation.mem_alphabetList_iff.mp (hp.2 w hwL)
      dsimp only [prodLocalFn]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
      rw [← LocalFunctionPresentation.rule_eq_lookup_entries L (proj1Pat p)]
      congr 1
      exact proj1Pat_eq_of_support hsupp
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p, (prodLocalFn S_pos P).rule p),
        ⟨p, (mem_allPatterns_prodLocalFn_iff S_pos P).mpr hp, rfl⟩,
        congrArg Encodable.encode (Prod.ext rfl (heval_rule p hp).symm)⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [mem_allPatterns_prodLocalFn_iff S_pos P] at hp
      exact ⟨p, hp, congrArg Encodable.encode (Prod.ext rfl (heval_rule p hp))⟩
  exact (Primrec.of_equiv_symm.comp (Primrec.subtype_mk hsub)).of_eq fun P ↦
    LocalFunctionPresentation.equivValidCode.left_inv (prodLocalFn S_pos P)

private lemma primrec_prodSofic {ι : Type} [DecidableEq ι] [Primcodable ι]
    (S_pos : SoficPresentation ι) :
    Primrec (prodSofic S_pos) := by
  have hsft : Primrec fun P : SFTPresentation ι ↦ S_pos.sft.prodPresentation P :=
    SFTPresentation.primrec₂_prodPresentation.comp (Primrec.const S_pos.sft) Primrec.id
  have hsub : Primrec fun P : SFTPresentation ι ↦
      ({ val := (S_pos.sft.prodPresentation P, prodLocalFn S_pos P)
         property := rfl } :
        {p : SFTPresentation ι × LocalFunctionPresentation ι //
          SoficPresentation.ValidPair p}) :=
    Primrec.subtype_mk (Primrec.pair hsft (primrec_prodLocalFn S_pos))
  exact Primrec.of_equiv_symm.comp hsub

private lemma prodSofic_toSubshift_eq_bot {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) (S_pos : SoficPresentation ι) {P : SFTPresentation ι}
    (hbot : dominoProblem gen P) :
    (prodSofic S_pos P).toSubshift gen = ⊥ := by
  rw [dominoProblem_iff_toNatSet_empty] at hbot
  refine MulSubshift.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_)
  rcases SoficPresentation.mem_toSubshift_iff.mp hy with ⟨z, _⟩
  have hnat : (fun g ↦ (z.1 g).val) ∈ (S_pos.sft.prodPresentation P).toNatSet gen :=
    SFTPresentation.mem_toNatSet_iff.mpr ⟨fun g ↦ (z.1 g).mem,
      SFTPresentation.mem_toSubshift_iff.mp z.2⟩
  rw [SFTPresentation.mem_prodPresentation_toNatSet_iff] at hnat
  have hmem : (fun g ↦ (Nat.unpair (z.1 g).val).2) ∈ (∅ : Set (G → ℕ)) := hbot ▸ hnat.2
  exact hmem

private lemma prodSofic_toSubshift_eq_self {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) (S_pos : SoficPresentation ι) {P : SFTPresentation ι}
    (hne : ¬ dominoProblem gen P) :
    (prodSofic S_pos P).toSubshift gen = S_pos.toSubshift gen := by
  rw [dominoProblem_iff_toNatSet_empty, ← Set.not_nonempty_iff_eq_empty, not_not] at hne
  obtain ⟨y₀, hy₀⟩ := hne
  apply MulSubshift.ext
  intro y
  change y ∈ (prodSofic S_pos P).toSubshift gen ↔ y ∈ S_pos.toSubshift gen
  simp only [SoficPresentation.mem_toSubshift_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hnat : (fun g ↦ (z.1 g).val) ∈ (S_pos.sft.prodPresentation P).toNatSet gen :=
      SFTPresentation.mem_toNatSet_iff.mpr ⟨fun g ↦ (z.1 g).mem,
        SFTPresentation.mem_toSubshift_iff.mp z.2⟩
    rw [SFTPresentation.mem_prodPresentation_toNatSet_iff, SFTPresentation.mem_toNatSet_iff]
      at hnat
    let x : G → Alphabet S_pos.sft.alphabet := fun g ↦
      ⟨(Nat.unpair (z.1 g).val).1, hnat.1.1 g⟩
    have hx_sub : x ∈ S_pos.sft.toSubshift gen := SFTPresentation.mem_toSubshift_iff.mpr hnat.1.2
    refine ⟨⟨x, hx_sub⟩, funext fun g ↦ ?_⟩
    rw [← hz]
    apply Alphabet.ext
    rw [SoficPresentation.blockMap_apply_val, SoficPresentation.blockMap_apply_val]
    let pat : PatternPresentation ι :=
      { support := S_pos.localFn.window
        config := fun w ↦ if hw : w ∈ S_pos.localFn.window then
          (z.1 (g * evalWord gen w)).val else 0
        default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) }
    have hsupp : pat.support = S_pos.localFn.window := rfl
    have hvals : ∀ w ∈ S_pos.localFn.window,
        pat.config w ∈ (S_pos.sft.prodPresentation P).alphabet := fun w hw ↦ by
      dsimp only [pat]
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      exact (z.1 (g * evalWord gen w)).mem
    dsimp only [prodSofic]
    change S_pos.localFn.rule _ = (prodLocalFn S_pos P).rule pat
    dsimp only [prodLocalFn]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
    congr 1
    ext w
    · rfl
    · by_cases hw : w ∈ S_pos.localFn.window
      · dsimp only [pat]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hw hn,
          dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
      · dsimp only [pat]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw,
          dite_eq_right_of_eq_false (eq_false hw)]
  · rintro ⟨x, hx⟩
    have hxnat : (fun g ↦ (x.1 g).val) ∈ S_pos.sft.toNatSet gen :=
      SFTPresentation.mem_toNatSet_iff.mpr ⟨fun g ↦ (x.1 g).mem,
        SFTPresentation.mem_toSubshift_iff.mp x.2⟩
    have hznat : (fun g ↦ Nat.pair (x.1 g).val (y₀ g)) ∈
        (S_pos.sft.prodPresentation P).toNatSet gen := by
      rw [SFTPresentation.mem_prodPresentation_toNatSet_iff]
      refine ⟨?_, ?_⟩
      · simpa [Nat.unpair_pair] using hxnat
      · simpa [Nat.unpair_pair] using hy₀
    rw [SFTPresentation.mem_toNatSet_iff] at hznat
    let z : G → Alphabet (S_pos.sft.prodPresentation P).alphabet :=
      fun g ↦ ⟨Nat.pair (x.1 g).val (y₀ g), hznat.1 g⟩
    have hz_sub : z ∈ (S_pos.sft.prodPresentation P).toSubshift gen :=
      SFTPresentation.mem_toSubshift_iff.mpr hznat.2
    refine ⟨⟨z, hz_sub⟩, funext fun g ↦ ?_⟩
    rw [← hx]
    apply Alphabet.ext
    rw [SoficPresentation.blockMap_apply_val, SoficPresentation.blockMap_apply_val]
    let pat : PatternPresentation ι :=
      { support := S_pos.localFn.window
        config := fun w ↦ if hw : w ∈ S_pos.localFn.window then
          (z (g * evalWord gen w)).val else 0
        default_outside := fun _ hw ↦ dite_eq_right_of_eq_false (eq_false hw) }
    have hsupp : pat.support = S_pos.localFn.window := rfl
    have hvals : ∀ w ∈ S_pos.localFn.window,
        pat.config w ∈ (S_pos.sft.prodPresentation P).alphabet := fun w hw ↦ by
      dsimp only [pat]
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      exact (z (g * evalWord gen w)).mem
    dsimp only [prodSofic]
    change (prodLocalFn S_pos P).rule pat = S_pos.localFn.rule _
    dsimp only [prodLocalFn]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hsupp, hvals⟩)]
    congr 1
    ext w
    · rfl
    · by_cases hw : w ∈ S_pos.localFn.window
      · dsimp only [pat]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hw hn,
          dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
        simp [z, Nat.unpair_pair]
      · dsimp only [pat]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw,
          dite_eq_right_of_eq_false (eq_false hw)]

/-- Effective many-one reduction from `dominoProblem gen` to any nontrivial dynamical property `P`
of sofic subshifts that is false on `⊥` (`main.tex:382`). -/
theorem dominoProblem_manyOneReducible_sofic {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSofics G P)
    (hnbot : ¬ P (⊥ : MulSubshift PUnit G)) :
    dominoProblem gen ≤₀ fun S : SoficPresentation ι ↦ ¬ P (S.toSubshift gen) := by
  rw [isNontrivialOnSofics_def] at hnt
  rcases hnt.1 with ⟨A, _, _, _, X_pos, hXsofic, hPX⟩
  obtain ⟨S_pos, ⟨e_pos⟩⟩ := SoficPresentation.exists_soficPresentation_equiv hgen hXsofic
  have hPS : P (S_pos.toSubshift gen) := (hdyn.iff_of_equiv e_pos).mp hPX
  refine ⟨prodSofic S_pos, (primrec_prodSofic S_pos).to_comp, fun Q ↦ ?_⟩
  by_cases hdp : dominoProblem gen Q
  · have hbot := prodSofic_toSubshift_eq_bot gen S_pos hdp
    have hbot_set : ((prodSofic S_pos Q).toSubshift gen :
        Set (G → Alphabet (prodSofic S_pos Q).localFn.targetAlphabet)) = ∅ :=
      MulSubshift.coe_eq_empty.mpr hbot
    have he_bot : MulSubshiftEquiv ((prodSofic S_pos Q).toSubshift gen)
        (⊥ : MulSubshift PUnit G) := by
      refine MulSubshiftEquiv.ofEquiv
        { toFun := fun z ↦ False.elim (hbot_set.subset z.2)
          invFun := fun z ↦ False.elim z.2
          left_inv := fun z ↦ False.elim (hbot_set.subset z.2)
          right_inv := fun z ↦ False.elim z.2 }
        (continuous_iff_continuousAt.mpr fun z ↦ False.elim (hbot_set.subset z.2))
        (continuous_iff_continuousAt.mpr fun z ↦ False.elim z.2)
        fun _ z ↦ False.elim (hbot_set.subset z.2)
    refine ⟨fun _ hP ↦ hnbot ((hdyn.iff_of_equiv he_bot).mp hP), fun _ ↦ hdp⟩
  · have hself := prodSofic_toSubshift_eq_self gen S_pos hdp
    have hP_prod : P ((prodSofic S_pos Q).toSubshift gen) := by
      rwa [hself]
    exact ⟨fun hQ ↦ absurd hQ hdp, fun hn ↦ absurd hP_prod hn⟩

/-- Theorem (`thm:Rice-theorem-sofic-subshifts`): if `G` has undecidable domino problem, then every
nontrivial dynamical property of sofic `G`-subshifts is undecidable from sofic presentations. -/
theorem not_decidableOnSoficPresentations_of_nontrivial {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSofics G P) :
    ¬ DecidableOnSoficPresentations gen P := by
  have _ := hG.fg
  have hdp := hasUndecidableDominoProblem_iff.mp hG gen hgen
  by_cases hbot : P (⊥ : MulSubshift PUnit G)
  · have hnt' : IsNontrivialOnSofics G (fun {_} _ X ↦ ¬ P X) := by
      rw [isNontrivialOnSofics_def] at hnt ⊢
      rcases hnt with ⟨⟨A, tA, dA, fA, X, hXs, hPX⟩, ⟨B, tB, dB, fB, Y, hYs, hnPY⟩⟩
      exact ⟨⟨B, tB, dB, fB, Y, hYs, hnPY⟩, ⟨A, tA, dA, fA, X, hXs, not_not.mpr hPX⟩⟩
    have hred := dominoProblem_manyOneReducible_sofic gen hgen hdyn.not hnt' (not_not.mpr hbot)
    intro hdec
    rw [decidableOnSoficPresentations_def] at hdec
    exact hdp (hdec.not.not.computable_of_manyOneReducible hred)
  · have hred := dominoProblem_manyOneReducible_sofic gen hgen hdyn hnt hbot
    intro hdec
    rw [decidableOnSoficPresentations_def] at hdec
    exact hdp (hdec.not.computable_of_manyOneReducible hred)

/-- Existential form of `thm:Rice-theorem-sofic-subshifts`. -/
theorem exists_not_decidableOnSoficPresentations_of_nontrivial {G : Type*} [Group G]
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSofics G P) :
    ∃ (k : ℕ) (gen : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range gen) ∧ ¬ DecidableOnSoficPresentations gen P := by
  have _ := hG.fg
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  exact ⟨k, gen, hgen, not_decidableOnSoficPresentations_of_nontrivial gen hgen hG hdyn hnt⟩

end RiceForSofic

end Papers.arxiv_2401_10347


