module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice

/-!
# Bit-Mask Poset Bridge for Finite Intersection Lattices

Internal helper module providing bitmask representations (`BitPoset`, `maskToSet`) and
order-isomorphism bridges (`orderIsoBitPoset`) used to verify Möbius values, tightness, and
witnessing-tree validity for concrete finite intersection lattices in `arXiv:2401.16210`.

## Main declarations

- `Papers.arxiv_2401_16210.BitPoset`: finite poset on `Fin m` ordered by bitwise inclusion of
  injective bitmask tables.
- `Papers.arxiv_2401_16210.maskToSet`: subset of `Fin k` decoded from an integer bitmask.
- `Papers.arxiv_2401_16210.orderIsoBitPoset`: order isomorphism between `IntersectionLattice F`
  and `BitPoset masks hinj`.

## Source correspondence

Supporting computational infrastructure for examples in `introduction.tex`, `preliminaries.tex`,
`conj.tex`, `tight.tex`, and `final.tex` (`arXiv:2401.16210`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

/-- Poset on `Fin m` ordered by bitwise inclusion `(masks i &&& masks j) = masks i`. -/
structure BitPoset {m : ℕ} (masks : Fin m → ℕ) (hinj : Function.Injective masks) where
  /-- Index into the bitmask table. -/
  idx : Fin m

/-- Decidable equality on `BitPoset`. -/
instance instDecidableEqBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) : DecidableEq (BitPoset masks hinj) :=
  fun a b ↦ decidable_of_iff (a.idx = b.idx)
    ⟨fun h ↦ by cases a; cases b; cases h; rfl, fun h ↦ by cases h; rfl⟩

/-- Fintype instance on `BitPoset`. -/
instance instFintypeBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) : Fintype (BitPoset masks hinj) :=
  Fintype.ofEquiv (Fin m) ⟨BitPoset.mk, BitPoset.idx, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Partial order on `BitPoset` induced by bitwise inclusion. -/
instance instPartialOrderBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) : PartialOrder (BitPoset masks hinj) where
  le a b := (masks a.idx &&& masks b.idx) = masks a.idx
  lt a b := (masks a.idx &&& masks b.idx) = masks a.idx ∧ a.idx ≠ b.idx
  le_refl a := Nat.and_self (masks a.idx)
  le_trans a b c hab hbc := by
    calc masks a.idx &&& masks c.idx
        = (masks a.idx &&& masks b.idx) &&& masks c.idx := by rw [hab]
      _ = masks a.idx &&& (masks b.idx &&& masks c.idx) := Nat.and_assoc _ _ _
      _ = masks a.idx &&& masks b.idx := by rw [hbc]
      _ = masks a.idx := hab
  le_antisymm a b hab hba := by
    have h1 : masks a.idx = masks b.idx := by
      calc masks a.idx = masks a.idx &&& masks b.idx := hab.symm
        _ = masks b.idx &&& masks a.idx := Nat.and_comm _ _
        _ = masks b.idx := hba
    cases a; cases b; congr 1; exact hinj h1
  lt_iff_le_not_ge a b := by
    refine ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne ?_⟩,
      fun ⟨hab, hnba⟩ ↦ ⟨hab, fun heq ↦ hnba ?_⟩⟩
    · exact hinj (hab.symm.trans ((Nat.and_comm _ _).trans hba))
    · rw [heq]; exact Nat.and_self _

/-- Decidable `≤` relation on `BitPoset`. -/
instance instDecidableLEBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) :
    DecidableRel (· ≤ · : BitPoset masks hinj → BitPoset masks hinj → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable ((masks a.idx &&& masks b.idx) = masks a.idx))

/-- Decidable `<` relation on `BitPoset`. -/
instance instDecidableLTBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) :
    DecidableRel (· < · : BitPoset masks hinj → BitPoset masks hinj → Prop) :=
  fun a b ↦ inferInstanceAs
    (Decidable ((masks a.idx &&& masks b.idx) = masks a.idx ∧ a.idx ≠ b.idx))

/-- Characterization of the partial order on `BitPoset` by bitwise AND. -/
theorem bitPoset_le_iff {m : ℕ} {masks : Fin m → ℕ} {hinj : Function.Injective masks}
    (a b : BitPoset masks hinj) : a ≤ b ↔ (masks a.idx &&& masks b.idx) = masks a.idx :=
  Iff.rfl

/-- Locally finite order instance on `BitPoset`. -/
instance instLocallyFiniteOrderBitPoset {m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) : LocallyFiniteOrder (BitPoset masks hinj) :=
  Fintype.toLocallyFiniteOrder

/-- Evaluates `posetMu x topP = -1` when the half-open interval `(x, topP]` is `{topP}`. -/
theorem bitPoset_posetMu_eq_neg_one {m : ℕ} {masks : Fin m → ℕ}
    {hinj : Function.Injective masks} {x topP : BitPoset masks hinj}
    (hne : x ≠ topP) (hIoc : Finset.Ioc x topP = {topP}) :
    posetMu x topP = -1 := by
  rw [posetMu_eq_neg_sum_Ioc_of_ne hne, hIoc, Finset.sum_singleton, posetMu_self]

/-- Evaluates `posetMu x topP` when `(x, topP]` decomposes as `insert topP s` with `topP ∉ s`. -/
theorem bitPoset_posetMu_eq_neg_sum {m : ℕ} {masks : Fin m → ℕ}
    {hinj : Function.Injective masks} {x topP : BitPoset masks hinj}
    {s : Finset (BitPoset masks hinj)}
    (hne : x ≠ topP) (hIoc : Finset.Ioc x topP = insert topP s)
    (htop : topP ∉ s) :
    posetMu x topP = -(1 + ∑ y ∈ s, posetMu y topP) := by
  rw [posetMu_eq_neg_sum_Ioc_of_ne hne, hIoc, Finset.sum_insert htop, posetMu_self]

/-- Subset of `Fin k` encoded by bitmask `n : ℕ`. -/
def maskToSet (k n : ℕ) : Set (Fin k) := {i : Fin k | n.testBit i.1 = true}

/-- Membership characterization for `maskToSet`. -/
theorem mem_maskToSet {k n : ℕ} {i : Fin k} :
    i ∈ maskToSet k n ↔ n.testBit i.1 = true :=
  Iff.rfl

/-- Bitwise AND corresponds to set intersection on `maskToSet`. -/
theorem maskToSet_and {k a b : ℕ} :
    maskToSet k (a &&& b) = maskToSet k a ∩ maskToSet k b := by
  ext i
  simp [mem_maskToSet, Nat.testBit_and]

/-- Bitwise OR corresponds to set union on `maskToSet`. -/
theorem maskToSet_or {k a b : ℕ} :
    maskToSet k (a ||| b) = maskToSet k a ∪ maskToSet k b := by
  ext i
  simp [mem_maskToSet, Nat.testBit_or]

/-- Bitwise difference `a ^^^ (a &&& b)` corresponds to set difference `a \ b` on `maskToSet`. -/
theorem maskToSet_sdiff_bit {k a b : ℕ} :
    maskToSet k (a ^^^ (a &&& b)) = maskToSet k a \ maskToSet k b := by
  ext i
  simp only [mem_maskToSet, Set.mem_sdiff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> simp

/-- Subset relation on `maskToSet` from bitwise AND equality. -/
theorem maskToSet_subset_of_and {k a b : ℕ} (h : (a &&& b) = a) :
    maskToSet k a ⊆ maskToSet k b := by
  intro x hx
  have htest := congrArg (fun n ↦ Nat.testBit n x.1) h
  simp only [Nat.testBit_and] at htest
  have hx' : a.testBit x.1 = true := hx
  rw [hx'] at htest
  simpa [mem_maskToSet] using htest

/-- Disjointness on `maskToSet` from zero bitwise AND. -/
theorem maskToSet_disjoint_of_and {k a b : ℕ} (h : (a &&& b) = 0) :
    Disjoint (maskToSet k a) (maskToSet k b) := by
  rw [Set.disjoint_left]
  intro i hai hbi
  have htest := congrArg (fun n ↦ Nat.testBit n i.1) h
  simp only [Nat.zero_testBit, Nat.testBit_and] at htest
  have h1 : a.testBit i.1 = true := hai
  have h2 : b.testBit i.1 = true := hbi
  rw [h1, h2] at htest
  cases htest

/-- Characterization of inclusion between bitmasks below `2 ^ k`. -/
theorem maskToSet_subset_iff {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    maskToSet k a ⊆ maskToSet k b ↔ (a &&& b) = a := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · have h1 : a.testBit j = true → b.testBit j = true := fun hja ↦ h (a := ⟨j, hj⟩) hja
      simp only [Nat.testBit_and]
      by_cases hja : a.testBit j = true
      · simp [hja, h1 hja]
      · simp [Bool.eq_false_iff.mpr hja]
    · have ha0 : a.testBit j = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
      have hb0 : b.testBit j = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
      simp [Nat.testBit_and, ha0, hb0]
  · exact maskToSet_subset_of_and

/-- Builds an order isomorphism from `IntersectionLattice F` to a bitmask poset `BitPoset`. -/
noncomputable def orderIsoBitPoset {k m : ℕ} (masks : Fin m → ℕ)
    (hinj : Function.Injective masks) (hbnd : ∀ i, masks i < 2 ^ k)
    (F : Finset (Set (Fin k))) (topIdx : Fin m)
    (hUnion : ⋃₀ (F : Set (Set (Fin k))) = maskToSet k (masks topIdx))
    (hFsub : ∀ X ∈ F, ∃ i : Fin m, maskToSet k (masks i) = X)
    (hclosed : ∀ i j : Fin m, ∃ r : Fin m, masks r = masks i &&& masks j)
    (hreach : ∀ i : Fin m, maskToSet k (masks i) ∈ intersectionLatticeCarrier F) :
    IntersectionLattice F ≃o BitPoset masks hinj := by
  classical
  have hmem : ∀ U ∈ intersectionLatticeCarrier F, ∃ i : Fin m, maskToSet k (masks i) = U := by
    intro U hU
    obtain ⟨T, hTF, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
    have haux : ∀ T : Finset (Set (Fin k)),
        T ⊆ F → ∃ i : Fin m, maskToSet k (masks i) = familyInter F T := by
      intro T
      induction T using Finset.induction with
      | empty =>
          intro _
          rw [familyInter_empty, hUnion]
          exact ⟨topIdx, rfl⟩
      | @insert X T _ ih =>
          intro hTF
          by_cases hTe : T = ∅
          · subst hTe
            have hs : insert X (∅ : Finset (Set (Fin k))) = {X} := Finset.insert_eq X ∅
            rw [hs, familyInter_singleton]
            exact hFsub X (hTF (Finset.mem_singleton_self X))
          · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
            have hTF' : T ⊆ F := fun Y hY ↦ hTF (Finset.mem_insert_of_mem hY)
            obtain ⟨i, hi⟩ := hFsub X (hTF (Finset.mem_insert_self X T))
            obtain ⟨j, hj⟩ := ih hTF'
            obtain ⟨r, hr⟩ := hclosed i j
            refine ⟨r, ?_⟩
            rw [hr, maskToSet_and, hi, hj,
              familyInter_of_nonempty F (Finset.insert_nonempty X T),
              familyInter_of_nonempty F hTne, Finset.coe_insert, Set.sInter_insert]
    exact haux T hTF
  let toFun : IntersectionLattice F → BitPoset masks hinj :=
    fun U ↦ ⟨Classical.choose (hmem U.1 U.2)⟩
  let invFun : BitPoset masks hinj → IntersectionLattice F :=
    fun a ↦ ⟨maskToSet k (masks a.idx), hreach a.idx⟩
  have hto : ∀ U : IntersectionLattice F, maskToSet k (masks (toFun U).idx) = U.1 :=
    fun U ↦ Classical.choose_spec (hmem U.1 U.2)
  have hinj_mask : ∀ i j : Fin m, maskToSet k (masks i) = maskToSet k (masks j) → i = j := by
    intro i j heq
    apply hinj
    have h1 : (masks i &&& masks j) = masks i :=
      (maskToSet_subset_iff (hbnd i) (hbnd j)).1 heq.subset
    have h2 : (masks j &&& masks i) = masks j :=
      (maskToSet_subset_iff (hbnd j) (hbnd i)).1 heq.symm.subset
    calc masks i = masks i &&& masks j := h1.symm
      _ = masks j &&& masks i := Nat.and_comm _ _
      _ = masks j := h2
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun U ↦ Subtype.ext (hto U)
      right_inv := fun a ↦ by
        have h : maskToSet k (masks (toFun (invFun a)).idx) = maskToSet k (masks a.idx) :=
          hto (invFun a)
        have heq := hinj_mask (toFun (invFun a)).idx a.idx h
        cases a
        exact congrArg (BitPoset.mk (hinj := hinj)) heq
      map_rel_iff' := fun {U₁ U₂} ↦ by
        change (masks (toFun U₁).idx &&& masks (toFun U₂).idx) = masks (toFun U₁).idx ↔
          U₁.1 ⊆ U₂.1
        rw [← maskToSet_subset_iff (hbnd _) (hbnd _), hto U₁, hto U₂] }

/-- Top-element image under `orderIsoBitPoset`. -/
theorem orderIsoBitPoset_top {k m : ℕ} {masks : Fin m → ℕ}
    {hinj : Function.Injective masks} {hbnd : ∀ i, masks i < 2 ^ k}
    {F : Finset (Set (Fin k))} {topIdx : Fin m}
    (hUnion : ⋃₀ (F : Set (Set (Fin k))) = maskToSet k (masks topIdx))
    (hFsub : ∀ X ∈ F, ∃ i : Fin m, maskToSet k (masks i) = X)
    (hclosed : ∀ i j : Fin m, ∃ r : Fin m, masks r = masks i &&& masks j)
    (hreach : ∀ i : Fin m, maskToSet k (masks i) ∈ intersectionLatticeCarrier F)
    (htop : ∀ i : Fin m, (masks i &&& masks topIdx) = masks i) :
    orderIsoBitPoset masks hinj hbnd F topIdx hUnion hFsub hclosed hreach ⊤ = ⟨topIdx⟩ := by
  let e := orderIsoBitPoset masks hinj hbnd F topIdx hUnion hFsub hclosed hreach
  apply le_antisymm
  · exact htop (e ⊤).idx
  · have hle := e.monotone (le_top : e.symm ⟨topIdx⟩ ≤ ⊤)
    simpa [e] using hle

/-- Image of a tabulated bitmask element under `orderIsoBitPoset`. -/
theorem orderIsoBitPoset_apply_idx {k m : ℕ} {masks : Fin m → ℕ}
    {hinj : Function.Injective masks} {hbnd : ∀ i, masks i < 2 ^ k}
    {F : Finset (Set (Fin k))} {topIdx : Fin m}
    (hUnion : ⋃₀ (F : Set (Set (Fin k))) = maskToSet k (masks topIdx))
    (hFsub : ∀ X ∈ F, ∃ i : Fin m, maskToSet k (masks i) = X)
    (hclosed : ∀ i j : Fin m, ∃ r : Fin m, masks r = masks i &&& masks j)
    (hreach : ∀ i : Fin m, maskToSet k (masks i) ∈ intersectionLatticeCarrier F)
    (i : Fin m) (hi : maskToSet k (masks i) ∈ intersectionLatticeCarrier F) :
    orderIsoBitPoset masks hinj hbnd F topIdx hUnion hFsub hclosed hreach
      ⟨maskToSet k (masks i), hi⟩ = ⟨i⟩ := by
  let e := orderIsoBitPoset masks hinj hbnd F topIdx hUnion hFsub hclosed hreach
  have hinv : e.symm ⟨i⟩ = ⟨maskToSet k (masks i), hi⟩ := Subtype.ext rfl
  rw [← hinv, e.apply_symm_apply]

/-- Underlying set of the preimage of a `BitPoset` element under `orderIsoBitPoset`. -/
theorem orderIsoBitPoset_symm_val {k m : ℕ} {masks : Fin m → ℕ}
    {hinj : Function.Injective masks} {hbnd : ∀ i, masks i < 2 ^ k}
    {F : Finset (Set (Fin k))} {topIdx : Fin m}
    (hUnion : ⋃₀ (F : Set (Set (Fin k))) = maskToSet k (masks topIdx))
    (hFsub : ∀ X ∈ F, ∃ i : Fin m, maskToSet k (masks i) = X)
    (hclosed : ∀ i j : Fin m, ∃ r : Fin m, masks r = masks i &&& masks j)
    (hreach : ∀ i : Fin m, maskToSet k (masks i) ∈ intersectionLatticeCarrier F)
    (a : BitPoset masks hinj) :
    ((orderIsoBitPoset masks hinj hbnd F topIdx hUnion hFsub hclosed hreach).symm a).1 =
      maskToSet k (masks a.idx) := by
  rfl

/-- Validity of a binary `DotTree.disjUnion [l, r]` node. -/
theorem isValid_pair {α : Type*} {F : Set (Set α)} {l r : DotTree α}
    (hl : l.IsValid F) (hr : r.IsValid F) (hdisj : Disjoint l.eval r.eval) :
    (DotTree.disjUnion [l, r]).IsValid F := by
  rw [DotTree.isValid_disjUnion]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption
  · simp [hdisj]

/-- Evaluation of a binary `DotTree.disjUnion [l, r]` node. -/
theorem eval_pair {α : Type*} (l r : DotTree α) :
    (DotTree.disjUnion [l, r]).eval = l.eval ∪ r.eval := by
  simp [DotTree.eval_disjUnion]

/-- Bitmask validity and evaluation step for appending `.leaf (maskToSet k nr)` by disjoint
union. -/
theorem isValid_pair_mask {k : ℕ} {F : Set (Set (Fin k))}
    {l : DotTree (Fin k)} {nl nr : ℕ}
    (hl : l.IsValid F) (hleval : l.eval = maskToSet k nl)
    (hr : maskToSet k nr ∈ F) (hand : (nl &&& nr) = 0) :
    (DotTree.disjUnion [l, .leaf (maskToSet k nr)]).IsValid F ∧
      (DotTree.disjUnion [l, .leaf (maskToSet k nr)]).eval = maskToSet k (nl ||| nr) := by
  refine ⟨isValid_pair hl ((DotTree.isValid_leaf F _).2 hr) ?_, ?_⟩
  · rw [hleval, DotTree.eval_leaf]
    exact maskToSet_disjoint_of_and hand
  · rw [eval_pair, hleval, DotTree.eval_leaf, ← maskToSet_or]

/-- Bitmask validity and evaluation step for subtracting `.leaf (maskToSet k nr)`. -/
theorem isValid_sdiff_mask {k : ℕ} {F : Set (Set (Fin k))}
    {l : DotTree (Fin k)} {nl nr : ℕ}
    (hl : l.IsValid F) (hleval : l.eval = maskToSet k nl)
    (hr : maskToSet k nr ∈ F) (hand : (nr &&& nl) = nr) :
    (DotTree.sdiff l (.leaf (maskToSet k nr))).IsValid F ∧
      (DotTree.sdiff l (.leaf (maskToSet k nr))).eval = maskToSet k (nl ^^^ (nl &&& nr)) := by
  refine ⟨(DotTree.isValid_sdiff F _ _).2 ⟨hl, (DotTree.isValid_leaf F _).2 hr, ?_⟩, ?_⟩
  · rw [hleval, DotTree.eval_leaf]
    exact maskToSet_subset_of_and hand
  · rw [DotTree.eval_sdiff, hleval, DotTree.eval_leaf, ← maskToSet_sdiff_bit]

/-- Bitmask validity and evaluation step for appending `.leaf (maskToSet k nr)` by disjoint
union, rewriting the resulting bitmask to explicit `nres`. -/
theorem isValid_pair_mask_num {k : ℕ} {F : Set (Set (Fin k))}
    {l : DotTree (Fin k)} {nl nr : ℕ} (nres : ℕ)
    (hl : l.IsValid F) (hleval : l.eval = maskToSet k nl)
    (hr : maskToSet k nr ∈ F) (hand : (nl &&& nr) = 0)
    (hres : (nl ||| nr) = nres) :
    (DotTree.disjUnion [l, .leaf (maskToSet k nr)]).IsValid F ∧
      (DotTree.disjUnion [l, .leaf (maskToSet k nr)]).eval = maskToSet k nres := by
  have h := isValid_pair_mask hl hleval hr hand
  exact ⟨h.1, h.2.trans (congrArg (maskToSet k) hres)⟩

/-- Bitmask validity and evaluation step for subtracting `.leaf (maskToSet k nr)`, rewriting the
resulting bitmask to explicit `nres`. -/
theorem isValid_sdiff_mask_num {k : ℕ} {F : Set (Set (Fin k))}
    {l : DotTree (Fin k)} {nl nr : ℕ} (nres : ℕ)
    (hl : l.IsValid F) (hleval : l.eval = maskToSet k nl)
    (hr : maskToSet k nr ∈ F) (hand : (nr &&& nl) = nr)
    (hres : (nl ^^^ (nl &&& nr)) = nres) :
    (DotTree.sdiff l (.leaf (maskToSet k nr))).IsValid F ∧
      (DotTree.sdiff l (.leaf (maskToSet k nr))).eval = maskToSet k nres := by
  have h := isValid_sdiff_mask hl hleval hr hand
  exact ⟨h.1, h.2.trans (congrArg (maskToSet k) hres)⟩

end

end Papers.arxiv_2401_16210
