module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceFamily.Mirroring
public import Papers.arxiv_2401_08274.Defs

/-!
# Skew-Centroid Difference Invariants for Difference Families

This module defines a compact multiplier-invariant skew-centroid difference multiset
`blockSkewCentroidDiffs`, its pairwise correlation count `skewCentroidInnerCount`, and the
multiset family signature `familySkewCentroidSig`, proves their exact invariance under block
translations, group automorphisms, and `Finset.AreMultiplierEquiv`, and constructs a fast
computable `List ℕ` counterpart `listFamilySkewCentroidSig` in `ZMod v` together with the
non-equivalence certificate `not_areMultiplierEquiv_of_listFamilySkewCentroidSig_ne`.

For each off-diagonal ordered pair `(x, y) ∈ A.offDiag` of a block `A ⊆ G` of size `k = A.card`,
the linear combination `(A.card - 1) • x + y - ∑ z ∈ A, z` has coefficient sum
`(A.card - 1) + 1 - A.card = 0` (for `A.card ≥ 1`), so it is invariant under right translations
`A.image (· + c)`, equivariant under additive group automorphisms, and odd under block negation
`x ↦ -x` (breaking mirror symmetry). With `k * (k - 1) = 30` elements for `k = 6` (`42` for
`k = 7`) and direct `listEqPairCount` inner products without inner list sorting,
`listFamilySkewCentroidSig v [2]` separates all `48` mirrored `(121, 6, 1)` families, all `64`
mirrored `(126, 6, 6, 1)` families, and all `4` `(169, 7, 1)` families in
`main.tex` (`arXiv:2401.08274`, source dated 2025-04-09).

## Main declarations

- `blockSkewCentroidDiffs`, `blockSkewCentroidDiffs_def`,
  `blockSkewCentroidDiffs_image_add_right`, `blockSkewCentroidDiffs_map_addEquiv`.
- `skewCentroidInnerCount`, `skewCentroidInnerCount_def`,
  `skewCentroidInnerCount_image_add_right`, `skewCentroidInnerCount_map_addEquiv`.
- `familySkewCentroidSig`, `familySkewCentroidSig_def`,
  `areMultiplierEquiv_familySkewCentroidSig_eq`.
- `listOffDiagPairs`, `listSkewCentroidCodes`, `listFamilySkewCentroidSig`,
  `listFamilySkewCentroidSig_def`, `ofList_listFamilySkewCentroidSig_eq`,
  `not_areMultiplierEquiv_of_listFamilySkewCentroidSig_ne`.

## Source correspondence

Supporting invariant infrastructure for Section 3 (`main.tex`
lines 39–67, `arXiv:2401.08274`, source dated 2025-04-09), certifying pairwise
multiplier-nonisomorphism of the `48` `(121, 6, 1)`, `64` `(126, 6, 1)`, and `4` `(169, 7, 1)`
difference families.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod

section AlgebraicSkewCentroid

/-- Multiset of scaled skew-centroid differences
`r • ((A.card - 1) • x + y - ∑ z ∈ A, z)` over all ordered off-diagonal pairs `(x, y) ∈ A.offDiag`.
-/
@[expose]
def blockSkewCentroidDiffs {G : Type*} [AddCommGroup G]
    (r : ℤ) (A : Finset G) : Multiset G :=
  A.offDiag.val.map fun p ↦ r • ((A.card - 1) • p.1 + p.2 - ∑ z ∈ A, z)

lemma blockSkewCentroidDiffs_def {G : Type*} [AddCommGroup G]
    (r : ℤ) (A : Finset G) :
    blockSkewCentroidDiffs r A =
      A.offDiag.val.map fun p ↦ r • ((A.card - 1) • p.1 + p.2 - ∑ z ∈ A, z) := rfl

private lemma offDiag_image_add_right_val {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (c : G) :
    (A.image (· + c)).offDiag.val = A.offDiag.val.map (Prod.map (· + c) (· + c)) := by
  have heq : (A.image (· + c)).offDiag =
      A.offDiag.map ⟨Prod.map (· + c) (· + c),
        (add_left_injective c).prodMap (add_left_injective c)⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.map, Prod.ext_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, huv⟩
      exact ⟨(x, y), ⟨hx, hy, fun hxy ↦ huv (congrArg (· + c) hxy)⟩, rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hxy (add_right_cancel h)⟩
  rw [heq, Finset.map_val]
  rfl

private lemma offDiag_map_addEquiv_val {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (A : Finset G) :
    (A.map e.toEmbedding).offDiag.val = A.offDiag.val.map (Prod.map e e) := by
  have hcoe : ∀ x : G, e.toEmbedding x = e x := fun _ ↦ rfl
  have heq : (A.map e.toEmbedding).offDiag =
      A.offDiag.map ⟨Prod.map e e, e.injective.prodMap e.injective⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_map, hcoe,
      Function.Embedding.coeFn_mk, Prod.map, Prod.ext_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, huv⟩
      exact ⟨(x, y), ⟨hx, hy, fun hxy ↦ huv (congrArg e hxy)⟩, rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hxy (e.injective h)⟩
  rw [heq, Finset.map_val]
  rfl

/-- Right translation of a block preserves `blockSkewCentroidDiffs`. -/
theorem blockSkewCentroidDiffs_image_add_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℤ) (A : Finset G) (c : G) :
    blockSkewCentroidDiffs r (A.image (· + c)) = blockSkewCentroidDiffs r A := by
  have hcard : (A.image (· + c)).card = A.card :=
    Finset.card_image_of_injective A (add_left_injective c)
  have hsum : ∑ z ∈ A.image (· + c), z = (∑ z ∈ A, z) + A.card • c := by
    rw [Finset.sum_image (fun x _ y _ h ↦ add_right_cancel h), Finset.sum_add_distrib,
      Finset.sum_const]
  rw [blockSkewCentroidDiffs_def, blockSkewCentroidDiffs_def, offDiag_image_add_right_val,
    Multiset.map_map, hcard, hsum]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_val, Finset.mem_offDiag] at hp
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p.1, hp.1⟩
  have hsub : (A.card - 1) + 1 = A.card := Nat.sub_add_cancel hpos
  dsimp [Function.comp_def, Prod.map]
  congr 1
  rw [nsmul_add, ← hsub, add_nsmul, one_nsmul]
  abel_nf
  simp [add_left_comm, add_comm]

/-- Transporting a block across `e : G ≃+ H` maps `blockSkewCentroidDiffs` functorially along `e`.
-/
theorem blockSkewCentroidDiffs_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (r : ℤ) (A : Finset G) :
    blockSkewCentroidDiffs r (A.map e.toEmbedding) = (blockSkewCentroidDiffs r A).map e := by
  have hcard : (A.map e.toEmbedding).card = A.card := Finset.card_map e.toEmbedding
  have hsum : ∑ z ∈ A.map e.toEmbedding, z = e (∑ z ∈ A, z) := by
    rw [Finset.sum_map, map_sum]
    rfl
  rw [blockSkewCentroidDiffs_def, blockSkewCentroidDiffs_def, offDiag_map_addEquiv_val,
    Multiset.map_map, Multiset.map_map, hcard, hsum]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  rw [← map_nsmul e, ← map_add e, ← map_sub e, ← map_zsmul e]

/-- Number of matching skew-centroid difference pairs `(u, v)` with `u = v` between
`blockSkewCentroidDiffs 1 A` and `blockSkewCentroidDiffs r B`. -/
@[expose]
def skewCentroidInnerCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℤ) (A B : Finset G) : ℕ :=
  ((blockSkewCentroidDiffs 1 A ×ˢ blockSkewCentroidDiffs r B).filter fun p ↦ p.1 = p.2).card

lemma skewCentroidInnerCount_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℤ) (A B : Finset G) :
    skewCentroidInnerCount r A B =
      ((blockSkewCentroidDiffs 1 A ×ˢ blockSkewCentroidDiffs r B).filter fun p ↦ p.1 = p.2).card :=
  rfl

/-- Right translations preserve `skewCentroidInnerCount`. -/
theorem skewCentroidInnerCount_image_add_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℤ) (A B : Finset G) (c₁ c₂ : G) :
    skewCentroidInnerCount r (A.image (· + c₁)) (B.image (· + c₂)) =
      skewCentroidInnerCount r A B := by
  rw [skewCentroidInnerCount_def, blockSkewCentroidDiffs_image_add_right,
    blockSkewCentroidDiffs_image_add_right, ← skewCentroidInnerCount_def]

private lemma multiset_map_product' {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih]

private lemma card_filter_eq_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Multiset α) :
    (((s.map f) ×ˢ (t.map f)).filter fun p ↦ p.1 = p.2).card =
      ((s ×ˢ t).filter fun p ↦ p.1 = p.2).card := by
  rw [multiset_map_product', Multiset.filter_map, Multiset.card_map]
  congr 2
  funext p
  dsimp [Function.comp_def, Prod.map]
  exact propext hf.eq_iff

/-- Additive group isomorphisms preserve `skewCentroidInnerCount`. -/
theorem skewCentroidInnerCount_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) (r : ℤ) (A B : Finset G) :
    skewCentroidInnerCount r (A.map e.toEmbedding) (B.map e.toEmbedding) =
      skewCentroidInnerCount r A B := by
  rw [skewCentroidInnerCount_def, blockSkewCentroidDiffs_map_addEquiv,
    blockSkewCentroidDiffs_map_addEquiv, card_filter_eq_map_of_injective e.injective,
    ← skewCentroidInnerCount_def]

/-- Sorted-pair multiset signature of off-diagonal `skewCentroidInnerCount` tuples across a
family `F : ι → Finset G`. -/
@[expose]
def familySkewCentroidSig {G ι : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    (rs : List ℤ) (F : ι → Finset G) : Multiset (List ℕ) :=
  ((Finset.univ : Finset ι).offDiag.val).map fun p ↦
    rs.map fun r ↦ skewCentroidInnerCount r (F p.1) (F p.2)

lemma familySkewCentroidSig_def {G ι : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    (rs : List ℤ) (F : ι → Finset G) :
    familySkewCentroidSig rs F =
      ((Finset.univ : Finset ι).offDiag.val).map fun p ↦
        rs.map fun r ↦ skewCentroidInnerCount r (F p.1) (F p.2) := rfl

/-- Multiplier-equivalent block families have identical `familySkewCentroidSig`. -/
theorem areMultiplierEquiv_familySkewCentroidSig_eq {G ι₁ ι₂ : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset G} {F₂ : ι₂ → Finset G}
    (rs : List ℤ) (h : Finset.AreMultiplierEquiv F₁ F₂) :
    familySkewCentroidSig rs F₁ = familySkewCentroidSig rs F₂ := by
  rcases h with ⟨φ, σ, c, hc⟩
  have hoff :
      (Finset.univ : Finset ι₁).offDiag.map ⟨Prod.map σ σ, σ.injective.prodMap σ.injective⟩ =
        (Finset.univ : Finset ι₂).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Prod.ext_iff]
    constructor
    · rintro ⟨⟨x, y⟩, hne, rfl, rfl⟩
      exact fun hxy ↦ hne (σ.injective hxy)
    · intro hne
      refine ⟨(σ.symm a, σ.symm b), fun hxy ↦ hne (by simpa using congrArg σ hxy),
        σ.apply_symm_apply a, σ.apply_symm_apply b⟩
  have hval : (Finset.univ : Finset ι₂).offDiag.val =
      (Finset.univ : Finset ι₁).offDiag.val.map (Prod.map σ σ) := by
    rw [← hoff, Finset.map_val]
    rfl
  rw [familySkewCentroidSig_def, familySkewCentroidSig_def, hval, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  refine List.map_congr_left fun r _ ↦ ?_
  calc
    skewCentroidInnerCount r (F₁ p.1) (F₁ p.2)
      = skewCentroidInnerCount r ((F₁ p.1).map φ.toEmbedding)
          ((F₁ p.2).map φ.toEmbedding) := (skewCentroidInnerCount_map_addEquiv φ r _ _).symm
    _ = skewCentroidInnerCount r ((F₂ (σ p.1)).image (· + c p.1))
          ((F₂ (σ p.2)).image (· + c p.2)) := by rw [hc p.1, hc p.2]
    _ = skewCentroidInnerCount r (F₂ (σ p.1)) (F₂ (σ p.2)) :=
          skewCentroidInnerCount_image_add_right r _ _ _ _

end AlgebraicSkewCentroid

section ComputableZModSkewCentroid

/-- Enumerates all ordered off-diagonal pairs `(x, y)` from a list `xs : List ℕ`. -/
@[expose]
def listOffDiagPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (xs.map fun y ↦ (x, y)) ++ (xs.map fun y ↦ (y, x)) ++ listOffDiagPairs xs

lemma listOffDiagPairs_nil : listOffDiagPairs [] = [] := rfl

lemma listOffDiagPairs_cons (x : ℕ) (xs : List ℕ) :
    listOffDiagPairs (x :: xs) =
      (xs.map fun y ↦ (x, y)) ++ (xs.map fun y ↦ (y, x)) ++ listOffDiagPairs xs := rfl

/-- Computable list of `(r * (((k - 1) * x + y + (v - s % v)) % v)) % v` skew-centroid codes over
all ordered off-diagonal pairs `(x, y)` of `xs : List ℕ`, where `k = xs.length` and
`s = xs.sum`. -/
@[expose]
def listSkewCentroidCodes (v r : ℕ) (xs : List ℕ) : List ℕ :=
  let k := xs.length
  let s := xs.sum
  (listOffDiagPairs xs).map fun p ↦
    (r * (((k - 1) * p.1 + p.2 + (v - s % v)) % v)) % v

lemma listSkewCentroidCodes_def (v r : ℕ) (xs : List ℕ) :
    listSkewCentroidCodes v r xs =
      let k := xs.length
      let s := xs.sum
      (listOffDiagPairs xs).map fun p ↦
        (r * (((k - 1) * p.1 + p.2 + (v - s % v)) % v)) % v := rfl

/-- Counts matching pairs `(x, y) ∈ xs × ys` with `x = y`. -/
@[expose]
def listEqPairCount (xs ys : List ℕ) : ℕ :=
  xs.foldl (fun acc x ↦ ys.foldl (fun a y ↦ if Nat.beq x y then a + 1 else a) acc) 0

lemma listEqPairCount_def (xs ys : List ℕ) :
    listEqPairCount xs ys =
      xs.foldl (fun acc x ↦ ys.foldl (fun a y ↦ if Nat.beq x y then a + 1 else a) acc) 0 := rfl

/-- Computable sorted signature `List (List ℕ)` of pairwise `skewCentroidInnerCount` tuples for
`blocks : List (List ℕ)` in `ZMod v` at multipliers `rs : List ℕ`. -/
@[expose]
def listFamilySkewCentroidSig (v : ℕ) (rs : List ℕ) (blocks : List (List ℕ)) :
    List (List ℕ) :=
  let baseCodes := blocks.map (listSkewCentroidCodes v 1)
  let scaledCodes := rs.map fun r ↦ blocks.map (listSkewCentroidCodes v r)
  let idxs := List.range blocks.length
  let rows := idxs.flatMap fun i ↦
    let cA := baseCodes.getD i []
    idxs.filterMap fun j ↦
      if Nat.beq i j then none
      else some (scaledCodes.map fun cs ↦ listEqPairCount cA (cs.getD j []))
  listInsSort (fun a b ↦ listLexLe a b) rows

lemma listFamilySkewCentroidSig_def (v : ℕ) (rs : List ℕ) (blocks : List (List ℕ)) :
    listFamilySkewCentroidSig v rs blocks =
      let baseCodes := blocks.map (listSkewCentroidCodes v 1)
      let scaledCodes := rs.map fun r ↦ blocks.map (listSkewCentroidCodes v r)
      let idxs := List.range blocks.length
      let rows := idxs.flatMap fun i ↦
        let cA := baseCodes.getD i []
        idxs.filterMap fun j ↦
          if Nat.beq i j then none
          else some (scaledCodes.map fun cs ↦ listEqPairCount cA (cs.getD j []))
      listInsSort (fun a b ↦ listLexLe a b) rows := rfl

private lemma foldl_add_eq' {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α) (s : ℕ), xs.foldl (fun acc x ↦ acc + f x) s = s + (xs.map f).sum
  | [], s => by simp
  | x :: xs, s => by
    rw [List.foldl_cons, foldl_add_eq' f xs (s + f x), List.map_cons, List.sum_cons]
    omega

private lemma foldl_beq_count' (x : ℕ) :
    ∀ (ys : List ℕ) (acc : ℕ),
      ys.foldl (fun a y ↦ if Nat.beq x y then a + 1 else a) acc = acc + ys.count x
  | [], acc => by simp
  | y :: ys, acc => by
    rw [List.foldl_cons, foldl_beq_count' x ys]
    by_cases h : x = y
    · subst h
      simp [Nat.beq_refl, List.count_cons_self]
      omega
    · have hbeq : Nat.beq x y = false := by
        cases hb : Nat.beq x y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [hbeq, List.count_cons_of_ne (Ne.symm h)]

private lemma listEqPairCount_eq_multiset_card (l₂ : List ℕ) :
    ∀ l₁ : List ℕ,
      listEqPairCount l₁ l₂ =
        (((l₁ : Multiset ℕ) ×ˢ (l₂ : Multiset ℕ)).filter fun p ↦ p.1 = p.2).card
  | [] => by simp [listEqPairCount_def]
  | a :: as => by
    have hstep :
        listEqPairCount (a :: as) l₂ = l₂.count a + listEqPairCount as l₂ := by
      rw [listEqPairCount_def, List.foldl_cons, foldl_beq_count' a l₂ 0, zero_add]
      have hfun :
          (fun acc x ↦ l₂.foldl (fun a y ↦ if Nat.beq x y then a + 1 else a) acc) =
            fun acc x ↦ acc + l₂.count x := by
        funext acc x
        exact foldl_beq_count' x l₂ acc
      rw [hfun, foldl_add_eq', listEqPairCount_def, hfun, foldl_add_eq', zero_add]
    rw [hstep, listEqPairCount_eq_multiset_card l₂ as]
    have hcons :
        (((a :: as : List ℕ) : Multiset ℕ) ×ˢ (l₂ : Multiset ℕ)) =
          (l₂ : Multiset ℕ).map (a, ·) + ((as : Multiset ℕ) ×ˢ (l₂ : Multiset ℕ)) := by
      change (a ::ₘ (as : Multiset ℕ)) ×ˢ (l₂ : Multiset ℕ) = _
      rw [Multiset.cons_product]
    rw [hcons, Multiset.filter_add, Multiset.card_add]
    congr 1
    rw [Multiset.filter_map, Multiset.card_map]
    have hcnt :
        ((l₂ : Multiset ℕ).filter ((fun p : ℕ × ℕ ↦ p.1 = p.2) ∘ fun y ↦ (a, y))).card =
          Multiset.count a (l₂ : Multiset ℕ) := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
    rw [Multiset.coe_count a l₂] at hcnt
    exact hcnt.symm

private lemma mem_listOffDiagPairs_iff {xs : List ℕ} (hnd : xs.Nodup) (p : ℕ × ℕ) :
    p ∈ listOffDiagPairs xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≠ p.2 := by
  induction xs with
  | nil => simp [listOffDiagPairs_nil]
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnd
    rw [listOffDiagPairs_cons, List.mem_append, List.mem_append, List.mem_map, List.mem_map,
      ih hcons.2, List.mem_cons, List.mem_cons]
    constructor
    · rintro ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨h1, h2, hne⟩)
      · exact ⟨Or.inl rfl, Or.inr hy, fun h ↦ hcons.1 (by dsimp at h; subst h; exact hy)⟩
      · exact ⟨Or.inr hy, Or.inl rfl, fun h ↦ hcons.1 (by dsimp at h; subst h; exact hy)⟩
      · exact ⟨Or.inr h1, Or.inr h2, hne⟩
    · rintro ⟨h1, h2, hne⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl (Or.inl ⟨p.2, h2, Prod.ext h1.symm rfl⟩)
      · exact Or.inl (Or.inr ⟨p.1, h1, Prod.ext rfl h2.symm⟩)
      · exact Or.inr ⟨h1, h2, hne⟩

private lemma nodup_listOffDiagPairs : ∀ {xs : List ℕ}, xs.Nodup → (listOffDiagPairs xs).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hcons := List.nodup_cons.mp hnd
    rw [listOffDiagPairs_cons, List.nodup_append, List.nodup_append]
    refine ⟨⟨hcons.2.map (fun a b h ↦ by injection h),
        hcons.2.map (fun a b h ↦ by injection h), ?_⟩,
      nodup_listOffDiagPairs hcons.2, ?_⟩
    · intro p hp1 q hq2 hpq
      subst hpq
      rcases List.mem_map.mp hp1 with ⟨y₁, hy₁, rfl⟩
      rcases List.mem_map.mp hq2 with ⟨y₂, hy₂, h2⟩
      injection h2 with hx _
      exact hcons.1 (hx ▸ hy₂)
    · intro p hp1 q hq2 hpq
      subst hpq
      have hp2 := (mem_listOffDiagPairs_iff hcons.2 p).mp hq2
      rw [List.mem_append, List.mem_map, List.mem_map] at hp1
      rcases hp1 with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
      · exact hcons.1 hp2.1
      · exact hcons.1 hp2.2.1

private lemma listOffDiagPairs_coe_eq_offDiag_val {xs : List ℕ} (hnd : xs.Nodup) :
    ((listOffDiagPairs xs : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = xs.toFinset.offDiag.val := by
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_listOffDiagPairs hnd))
    xs.toFinset.offDiag.nodup).mpr fun p ↦ ?_
  rw [Multiset.mem_coe, mem_listOffDiagPairs_iff hnd, Finset.mem_val, Finset.mem_offDiag,
    List.mem_toFinset, List.mem_toFinset]

private lemma sum_listBlockToZMod {v : ℕ} (hv : 0 < v) :
    ∀ {xs : List ℕ}, xs.Nodup → (∀ x ∈ xs, x < v) →
      (∑ z ∈ listBlockToZMod v xs, z) = ((xs.sum : ℕ) : ZMod v)
  | [], _, _ => by simp [listBlockToZMod]
  | x :: xs, hnd, hlt => by
    have : NeZero v := ⟨hv.ne'⟩
    have hcons := List.nodup_cons.mp hnd
    have hx_lt : x < v := hlt x List.mem_cons_self
    have hxs_lt : ∀ w ∈ xs, w < v := fun w hw ↦ hlt w (List.mem_cons_of_mem x hw)
    have hnotMem : (x : ZMod v) ∉ listBlockToZMod v xs := by
      rw [mem_listBlockToZMod_iff]
      rintro ⟨y, hy, hyx⟩
      have hval := congrArg ZMod.val hyx
      rw [ZMod.val_natCast_of_lt (hxs_lt y hy), ZMod.val_natCast_of_lt hx_lt] at hval
      exact hcons.1 (hval ▸ hy)
    have hins : listBlockToZMod v (x :: xs) = insert (x : ZMod v) (listBlockToZMod v xs) := by
      ext z
      simp [mem_listBlockToZMod_iff, eq_comm]
    rw [hins, Finset.sum_insert hnotMem, sum_listBlockToZMod hv hcons.2 hxs_lt,
      List.sum_cons, Nat.cast_add]

private lemma listSkewCentroidCodes_coe_eq {v r : ℕ} (hv : 0 < v) {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < v) :
    ((listSkewCentroidCodes v r xs : List ℕ) : Multiset ℕ) =
      (blockSkewCentroidDiffs (r : ℤ) (listBlockToZMod v xs)).map ZMod.val := by
  have : NeZero v := ⟨hv.ne'⟩
  have hcard : (listBlockToZMod v xs).card = xs.length := card_listBlockToZMod_eq_length hnd hlt
  have hsum : ∑ z ∈ listBlockToZMod v xs, z = ((xs.sum : ℕ) : ZMod v) :=
    sum_listBlockToZMod hv hnd hlt
  have hoff : (listBlockToZMod v xs).offDiag.val =
      xs.toFinset.offDiag.val.map (Prod.map (Nat.cast : ℕ → ZMod v) (Nat.cast : ℕ → ZMod v)) := by
    have heq : (listBlockToZMod v xs).offDiag =
        xs.toFinset.offDiag.image (Prod.map (Nat.cast : ℕ → ZMod v) (Nat.cast : ℕ → ZMod v)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, mem_listBlockToZMod_iff, Finset.mem_image,
        List.mem_toFinset, Prod.map, Prod.ext_iff]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hab⟩
        exact ⟨(x, y), ⟨hx, hy, fun hxy ↦ hab (congrArg Nat.cast hxy)⟩, rfl, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hxy ?_⟩
        have hval := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (hlt x hx), ZMod.val_natCast_of_lt (hlt y hy)] at hval
    rw [heq, Finset.image_val, Multiset.dedup_eq_self.mpr]
    refine xs.toFinset.offDiag.nodup.map_on fun p hp q hq hpq ↦ ?_
    rw [Finset.mem_val, Finset.mem_offDiag, List.mem_toFinset, List.mem_toFinset] at hp hq
    have h1 := congrArg (ZMod.val ∘ Prod.fst) hpq
    have h2 := congrArg (ZMod.val ∘ Prod.snd) hpq
    dsimp [Function.comp_def, Prod.map] at h1 h2
    rw [ZMod.val_natCast_of_lt (hlt _ hp.1), ZMod.val_natCast_of_lt (hlt _ hq.1)] at h1
    rw [ZMod.val_natCast_of_lt (hlt _ hp.2.1), ZMod.val_natCast_of_lt (hlt _ hq.2.1)] at h2
    exact Prod.ext h1 h2
  rw [listSkewCentroidCodes_def, blockSkewCentroidDiffs_def, hcard, hsum, hoff,
    ← listOffDiagPairs_coe_eq_offDiag_val hnd, ← Multiset.map_coe, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  have hle : xs.sum % v ≤ v := Nat.le_of_lt (Nat.mod_lt xs.sum hv)
  have hcast :
      (((r * (((xs.length - 1) * p.1 + p.2 + (v - xs.sum % v)) % v)) % v : ℕ) : ZMod v) =
        (r : ℤ) • ((xs.length - 1) • (p.1 : ZMod v) + (p.2 : ZMod v) -
          ((xs.sum : ℕ) : ZMod v)) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub,
      natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, sub_eq_add_neg]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hv)] at hval

private lemma listEqPairCount_skewCentroid_eq {v r : ℕ} (hv : 0 < v) {xs ys : List ℕ}
    (hxs_nd : xs.Nodup) (hxs_lt : ∀ x ∈ xs, x < v)
    (hys_nd : ys.Nodup) (hys_lt : ∀ y ∈ ys, y < v) :
    listEqPairCount (listSkewCentroidCodes v 1 xs) (listSkewCentroidCodes v r ys) =
      skewCentroidInnerCount (r : ℤ) (listBlockToZMod v xs) (listBlockToZMod v ys) := by
  have : NeZero v := ⟨hv.ne'⟩
  rw [listEqPairCount_eq_multiset_card, listSkewCentroidCodes_coe_eq hv hxs_nd hxs_lt,
    listSkewCentroidCodes_coe_eq hv hys_nd hys_lt,
    card_filter_eq_map_of_injective (ZMod.val_injective v), skewCentroidInnerCount_def,
    Nat.cast_one]

private lemma offDiag_range_perm'' (t : ℕ) :
    ((List.range t).flatMap fun i ↦
        (List.range t).filterMap fun j ↦ if i = j then none else some (i, j) : Multiset (ℕ × ℕ)) =
      ((Finset.univ : Finset (Fin t)).offDiag.val.map fun p ↦ (p.1.1, p.2.1)) := by
  have hnodup_lhs : ((List.range t).flatMap fun i ↦
      (List.range t).filterMap fun j ↦ if i = j then none else some (i, j)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · refine List.Nodup.filterMap (fun a b x ha hb ↦ ?_) List.nodup_range
      split_ifs at ha hb
      · cases ha
      · cases ha
      · cases hb
      · injection ha with ha'; injection hb with hb'
        exact congrArg Prod.snd (ha'.trans hb'.symm)
    · refine List.Pairwise.imp (fun {a b} hab ↦ ?_)
        (List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ h ↦ h)
      dsimp [Function.onFun]
      rw [List.disjoint_left]
      intro p hp₁ hp₂
      rw [List.mem_filterMap] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, hj₁⟩; rcases hp₂ with ⟨j₂, _, hj₂⟩
      split_ifs at hj₁ hj₂
      simp only [Option.some.injEq] at hj₁ hj₂
      exact hab (congrArg Prod.fst (hj₁.trans hj₂.symm))
  have hnodup_rhs :
      ((Finset.univ : Finset (Fin t)).offDiag.val.map fun p ↦ (p.1.1, p.2.1)).Nodup :=
    (Finset.univ : Finset (Fin t)).offDiag.nodup.map fun p₁ p₂ heq ↦
      Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnodup_lhs) hnodup_rhs).mpr fun p ↦ ?_
  rw [Multiset.mem_coe, List.mem_flatMap, Multiset.mem_map]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [List.mem_range] at hi; rw [List.mem_filterMap] at hp
    rcases hp with ⟨j, hj, hsome⟩; rw [List.mem_range] at hj
    split_ifs at hsome with hij
    simp only [Option.some.injEq] at hsome; subst hsome
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩
    rw [Finset.mem_val, Finset.mem_offDiag]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq ↦ hij (congrArg Fin.val heq)⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_val, Finset.mem_offDiag] at hab
    refine ⟨a.1, List.mem_range.mpr a.2, List.mem_filterMap.mpr ⟨b.1, List.mem_range.mpr b.2, ?_⟩⟩
    have hne : a.1 ≠ b.1 := fun h ↦ hab.2.2 (Fin.ext h)
    simp [hne]

private lemma list_getD_eq_getElem'' {α : Type*} (d : α) :
    ∀ (l : List α) (n : ℕ) (h : n < l.length), l.getD n d = l[n]
  | _ :: _, 0, _ => rfl
  | _ :: tl, n + 1, h => list_getD_eq_getElem'' d tl n (Nat.lt_of_succ_lt_succ h)

private lemma flatMap_singleton_eq_map {α β : Type*} (f : α → β) :
    ∀ l : List α, l.flatMap (fun a ↦ [f a]) = l.map f
  | [] => rfl
  | a :: as => by simp [flatMap_singleton_eq_map f as]

/-- Bridge theorem: for a well-formed list `blocks : List (List ℕ)` of length `t` with entries in
`[0, v)` (`0 < v`), `listFamilySkewCentroidSig v rs blocks` agrees as a multiset with
`familySkewCentroidSig`. -/
theorem ofList_listFamilySkewCentroidSig_eq {v t : ℕ} (hv : 0 < v) (rs : List ℤ)
    {rsNat : List ℕ} (hrs : rs = rsNat.map fun r ↦ (r : ℤ))
    {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.Nodup ∧ ∀ x ∈ B, x < v) :
    (listFamilySkewCentroidSig v rsNat blocks : Multiset (List ℕ)) =
      familySkewCentroidSig rs (listFamilyToZMod v t blocks) := by
  subst hlen hrs
  let baseCodes := blocks.map (listSkewCentroidCodes v 1)
  let scaledCodes := rsNat.map fun r ↦ blocks.map (listSkewCentroidCodes v r)
  let idxs := List.range blocks.length
  let f : ℕ × ℕ → List ℕ := fun p ↦
    scaledCodes.map fun cs ↦ listEqPairCount (baseCodes.getD p.1 []) (cs.getD p.2 [])
  let rows := idxs.flatMap fun i ↦
    idxs.filterMap fun j ↦ if Nat.beq i j then none else some (f (i, j))
  have hperm : (listFamilySkewCentroidSig v rsNat blocks).Perm rows := by
    rw [listFamilySkewCentroidSig_def]
    exact listInsSort_perm _ _
  have hrows : rows = (idxs.flatMap fun i ↦
      idxs.filterMap fun j ↦ if i = j then none else some (i, j)).map f := by
    dsimp only [rows]
    rw [List.map_flatMap]
    refine congr_arg (fun g ↦ List.flatMap g idxs) (funext fun i ↦ ?_)
    have hfilter : ∀ js : List ℕ,
        js.filterMap (fun j ↦ if Nat.beq i j then none else some (f (i, j))) =
          (js.filterMap fun j ↦ if i = j then none else some (i, j)).map f := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        rw [List.filterMap_cons, List.filterMap_cons]
        by_cases hij : i = j
        · subst hij
          have h1 : (if Nat.beq i i = true then none else some (f (i, i))) =
              (none : Option (List ℕ)) := by simp [Nat.beq_refl]
          have h2 : (if i = i then none else some (i, i)) = (none : Option (ℕ × ℕ)) := by simp
          rw [h1, h2]
          exact ih
        · have hbeq : Nat.beq i j = false := by
            cases hb : Nat.beq i j
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hij
          have h1 : (if Nat.beq i j = true then none else some (f (i, j))) =
              some (f (i, j)) := by simp [hbeq]
          have h2 : (if i = j then none else some (i, j)) = some (i, j) := by simp [hij]
          rw [h1, h2, List.map_cons, ih]
    exact hfilter idxs
  rw [Multiset.coe_eq_coe.mpr hperm, hrows, ← Multiset.map_coe, offDiag_range_perm'' blocks.length,
    Multiset.map_map, familySkewCentroidSig_def]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_val, Finset.mem_offDiag] at hp
  dsimp [Function.comp_def, f, scaledCodes]
  rw [List.map_map, flatMap_singleton_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  dsimp [Function.comp_def]
  have hi_mem : blocks.getD p.1.1 [] ∈ blocks := by
    rw [list_getD_eq_getElem'' _ _ _ p.1.2]; exact List.getElem_mem _
  have hj_mem : blocks.getD p.2.1 [] ∈ blocks := by
    rw [list_getD_eq_getElem'' _ _ _ p.2.2]; exact List.getElem_mem _
  have hbase : baseCodes.getD p.1.1 [] = listSkewCentroidCodes v 1 (blocks.getD p.1.1 []) := by
    have hlt : p.1.1 < baseCodes.length := by simp [baseCodes, p.1.2]
    rw [list_getD_eq_getElem'' _ _ _ hlt, List.getElem_map,
      list_getD_eq_getElem'' _ _ _ p.1.2]
  have hsc : (blocks.map (listSkewCentroidCodes v r)).getD p.2.1 [] =
      listSkewCentroidCodes v r (blocks.getD p.2.1 []) := by
    have hlt : p.2.1 < (blocks.map (listSkewCentroidCodes v r)).length := by simp [p.2.2]
    rw [list_getD_eq_getElem'' _ _ _ hlt, List.getElem_map,
      list_getD_eq_getElem'' _ _ _ p.2.2]
  rw [hbase, hsc, listFamilyToZMod_def, listFamilyToZMod_def]
  exact listEqPairCount_skewCentroid_eq hv (hblocks _ hi_mem).1 (hblocks _ hi_mem).2
    (hblocks _ hj_mem).1 (hblocks _ hj_mem).2

private lemma pairwise_listFamilySkewCentroidSig (v : ℕ) (rs : List ℕ)
    (blocks : List (List ℕ)) :
    (listFamilySkewCentroidSig v rs blocks).Pairwise (fun a b ↦ listLexLe a b = true) := by
  rw [listFamilySkewCentroidSig_def]
  exact listInsSort_pairwise (fun a b ↦ listLexLe a b) listLexLe_trans listLexLe_total _

/-- Computable non-equivalence certificate: distinct `listFamilySkewCentroidSig` lists witness
that two well-formed `t`-block families in `ZMod v` (`0 < v`) are not multiplier equivalent. -/
theorem not_areMultiplierEquiv_of_listFamilySkewCentroidSig_ne {v t : ℕ} (hv : 0 < v)
    (rs : List ℕ) {b₁ b₂ : List (List ℕ)}
    (hlen₁ : b₁.length = t) (hlen₂ : b₂.length = t)
    (hb₁ : ∀ B ∈ b₁, B.Nodup ∧ ∀ x ∈ B, x < v)
    (hb₂ : ∀ B ∈ b₂, B.Nodup ∧ ∀ x ∈ B, x < v)
    (hne : listFamilySkewCentroidSig v rs b₁ ≠ listFamilySkewCentroidSig v rs b₂) :
    ¬ Finset.AreMultiplierEquiv (listFamilyToZMod v t b₁) (listFamilyToZMod v t b₂) := by
  intro hequiv
  have hsig := areMultiplierEquiv_familySkewCentroidSig_eq (rs.map fun r ↦ (r : ℤ)) hequiv
  rw [← ofList_listFamilySkewCentroidSig_eq hv _ rfl hlen₁ hb₁,
    ← ofList_listFamilySkewCentroidSig_eq hv _ rfl hlen₂ hb₂] at hsig
  have hperm :
      (listFamilySkewCentroidSig v rs b₁).Perm (listFamilySkewCentroidSig v rs b₂) :=
    Multiset.coe_eq_coe.mp hsig
  exact hne (List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ listLexLe_antisymm a b hab hba)
    (pairwise_listFamilySkewCentroidSig v rs b₁)
    (pairwise_listFamilySkewCentroidSig v rs b₂) hperm)

/-- Groups consecutive equal elements of `ys` into `(value, multiplicity)` pairs. -/
@[expose]
def listSortedRunsAux (cur cnt : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(cur, cnt)]
  | y :: ys =>
    if Nat.beq cur y then listSortedRunsAux cur (cnt + 1) ys
    else (cur, cnt) :: listSortedRunsAux y 1 ys

/-- Groups consecutive equal elements of a sorted list into `(value, multiplicity)` pairs. -/
@[expose]
def listSortedRuns : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => listSortedRunsAux x 1 xs

/-- Helper step for `listSortedRunMatch`, advancing along the right run list `ys` for head run
`(x, nx)` with continuation `cont : List (ℕ × ℕ) → ℕ` on the tail `xs`. -/
@[expose]
def listSortedRunStep (x nx : ℕ) (cont : List (ℕ × ℕ) → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (y, ny) :: ys =>
    if Nat.beq x y then nx * ny + cont ys
    else if Nat.ble x y then cont ((y, ny) :: ys)
    else listSortedRunStep x nx cont ys

/-- Counts matching pairs between two strictly-increasing `(value, multiplicity)` run lists
(defined by structural recursion for fast kernel reduction). -/
@[expose]
def listSortedRunMatch : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | (x, nx) :: xs, ys => listSortedRunStep x nx (listSortedRunMatch xs) ys

private lemma listSortedRunMatch_nil_left (ys : List (ℕ × ℕ)) :
    listSortedRunMatch [] ys = 0 := rfl

private lemma listSortedRunMatch_nil_right (xs : List (ℕ × ℕ)) :
    listSortedRunMatch xs [] = 0 := by
  cases xs <;> rfl

private lemma listSortedRunMatch_cons_cons (x nx : ℕ) (xs : List (ℕ × ℕ)) (y ny : ℕ)
    (ys : List (ℕ × ℕ)) :
    listSortedRunMatch ((x, nx) :: xs) ((y, ny) :: ys) =
      if Nat.beq x y then nx * ny + listSortedRunMatch xs ys
      else if Nat.ble x y then listSortedRunMatch xs ((y, ny) :: ys)
      else listSortedRunMatch ((x, nx) :: xs) ys := rfl

/-- Fast sorted-run pair-equality counter for lists of natural numbers. -/
@[expose]
def listSortedRunEqCount (xs ys : List ℕ) : ℕ :=
  listSortedRunMatch
    (listSortedRuns (listInsSort (fun a b : ℕ ↦ decide (a ≤ b)) xs))
    (listSortedRuns (listInsSort (fun a b : ℕ ↦ decide (a ≤ b)) ys))

/-- Fast sorted-run computable skew-centroid signature for `blocks : List (List ℕ)` in `ZMod v`. -/
@[expose]
def fastListFamilySkewCentroidSig (v : ℕ) (rs : List ℕ) (blocks : List (List ℕ)) :
    List (List ℕ) :=
  let baseCodes := blocks.map (listSkewCentroidCodes v 1)
  let scaledCodes := rs.map fun r ↦ blocks.map (listSkewCentroidCodes v r)
  let idxs := List.range blocks.length
  let rows := idxs.flatMap fun i ↦
    let cA := baseCodes.getD i []
    idxs.filterMap fun j ↦
      if Nat.beq i j then none
      else some (scaledCodes.map fun cs ↦ listSortedRunEqCount cA (cs.getD j []))
  listInsSort (fun a b ↦ listLexLe a b) rows

private def runsMultiset : List (ℕ × ℕ) → Multiset ℕ
  | [] => 0
  | (x, n) :: rs => Multiset.replicate n x + runsMultiset rs

private lemma runsMultiset_sortedRunsAux (cur cnt : ℕ) :
    ∀ ys : List ℕ,
      runsMultiset (listSortedRunsAux cur cnt ys) = Multiset.replicate cnt cur + (ys : Multiset ℕ)
  | [] => by simp [listSortedRunsAux, runsMultiset]
  | y :: ys => by
    by_cases h : cur = y
    · subst h
      simp only [listSortedRunsAux, Nat.beq_refl, ↓reduceIte, runsMultiset_sortedRunsAux]
      ext z
      by_cases hz : z = cur
      · simp [hz]; omega
      · simp [hz, Ne.symm hz]
    · have hb : Nat.beq cur y = false := by
        cases hq : Nat.beq cur y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) h
      simp only [listSortedRunsAux, hb, Bool.false_eq_true, ↓reduceIte, runsMultiset,
        runsMultiset_sortedRunsAux]
      ext z; simp

private lemma runsMultiset_sortedRuns :
    ∀ ys : List ℕ, runsMultiset (listSortedRuns ys) = (ys : Multiset ℕ)
  | [] => rfl
  | x :: xs => by
    simp only [listSortedRuns, runsMultiset_sortedRunsAux, Multiset.replicate_one,
      ← Multiset.cons_coe]
    rfl

private lemma listSortedRunsAux_mem_ge :
    ∀ (cur cnt : ℕ) (ys : List ℕ), (cur :: ys).Pairwise (· ≤ ·) →
      ∀ p ∈ listSortedRunsAux cur cnt ys, cur ≤ p.1
  | cur, cnt, [], _, p, hp => by
    simp only [listSortedRunsAux, List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | cur, cnt, y :: ys, hpw, p, hp => by
    have hcy : cur ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    by_cases h : cur = y
    · subst h
      simp only [listSortedRunsAux, Nat.beq_refl, ↓reduceIte] at hp
      exact listSortedRunsAux_mem_ge cur (cnt + 1) ys hpw.tail p hp
    · have hb : Nat.beq cur y = false := by
        cases hq : Nat.beq cur y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) h
      simp only [listSortedRunsAux, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact le_rfl
      · exact le_trans hcy (listSortedRunsAux_mem_ge y 1 ys hpw.tail p hmem)

private lemma listSortedRunsAux_pairwise :
    ∀ (cur cnt : ℕ) (ys : List ℕ), (cur :: ys).Pairwise (· ≤ ·) →
      (listSortedRunsAux cur cnt ys).Pairwise (fun a b ↦ a.1 < b.1)
  | cur, cnt, [], _ => List.pairwise_singleton _ _
  | cur, cnt, y :: ys, hpw => by
    have hcy : cur ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    by_cases h : cur = y
    · subst h
      simp only [listSortedRunsAux, Nat.beq_refl, ↓reduceIte]
      exact listSortedRunsAux_pairwise cur (cnt + 1) ys hpw.tail
    · have hb : Nat.beq cur y = false := by
        cases hq : Nat.beq cur y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) h
      have hlt : cur < y := Nat.lt_of_le_of_ne hcy h
      simp only [listSortedRunsAux, hb, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun p hp ↦ lt_of_lt_of_le hlt (listSortedRunsAux_mem_ge y 1 ys hpw.tail p hp),
        listSortedRunsAux_pairwise y 1 ys hpw.tail⟩

private lemma listSortedRuns_pairwise :
    ∀ ys : List ℕ, ys.Pairwise (· ≤ ·) → (listSortedRuns ys).Pairwise (fun a b ↦ a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | x :: xs, hpw => listSortedRunsAux_pairwise x 1 xs hpw

private lemma not_mem_runsMultiset_of_lt {x : ℕ} :
    ∀ {rs : List (ℕ × ℕ)}, (∀ p ∈ rs, x < p.1) → x ∉ runsMultiset rs
  | [], _, hmem => by simp [runsMultiset] at hmem
  | (y, ny) :: rs, hlt, hmem => by
    simp only [runsMultiset, Multiset.mem_add, Multiset.mem_replicate] at hmem
    rcases hmem with ⟨_, rfl⟩ | hmem'
    · exact Nat.lt_irrefl x (hlt (x, ny) List.mem_cons_self)
    · exact not_mem_runsMultiset_of_lt (fun p hp ↦ hlt p (List.mem_cons_of_mem _ hp)) hmem'

private lemma pairFilter_replicate_disjoint_left {x nx : ℕ} {B : Multiset ℕ} (hxB : x ∉ B) :
    (((Multiset.replicate nx x) ×ˢ B).filter fun p : ℕ × ℕ ↦ p.1 = p.2).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp heq
  rw [Multiset.mem_product, Multiset.mem_replicate] at hp
  exact hxB (hp.1.2 ▸ heq ▸ hp.2)

private lemma pairFilter_replicate_disjoint_right {x nx : ℕ} {A : Multiset ℕ} (hxA : x ∉ A) :
    ((A ×ˢ (Multiset.replicate nx x)).filter fun p : ℕ × ℕ ↦ p.1 = p.2).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp heq
  rw [Multiset.mem_product, Multiset.mem_replicate] at hp
  exact hxA (hp.2.2 ▸ heq.symm ▸ hp.1)

private lemma pairFilter_replicate_self (x nx ny : ℕ) :
    (((Multiset.replicate nx x) ×ˢ (Multiset.replicate ny x)).filter
      fun p : ℕ × ℕ ↦ p.1 = p.2).card = nx * ny := by
  have hfilt :
      ((Multiset.replicate nx x) ×ˢ (Multiset.replicate ny x)).filter
        (fun p : ℕ × ℕ ↦ p.1 = p.2) =
        (Multiset.replicate nx x) ×ˢ (Multiset.replicate ny x) := by
    rw [Multiset.filter_eq_self]
    intro p hp
    rw [Multiset.mem_product, Multiset.mem_replicate, Multiset.mem_replicate] at hp
    exact hp.1.2.trans hp.2.2.symm
  rw [hfilt, Multiset.card_product, Multiset.card_replicate, Multiset.card_replicate]

private lemma sortedRunMatch_eq_multiset_card :
    ∀ (rs₁ rs₂ : List (ℕ × ℕ)),
      rs₁.Pairwise (fun a b ↦ a.1 < b.1) → rs₂.Pairwise (fun a b ↦ a.1 < b.1) →
      listSortedRunMatch rs₁ rs₂ =
        (((runsMultiset rs₁) ×ˢ (runsMultiset rs₂)).filter fun p ↦ p.1 = p.2).card
  | [], _, _, _ => by simp [listSortedRunMatch_nil_left, runsMultiset]
  | _ :: _, [], _, _ => by simp [listSortedRunMatch_nil_right, runsMultiset]
  | (x, nx) :: xs, (y, ny) :: ys, hpw₁, hpw₂ => by
    have hx_xs : x ∉ runsMultiset xs :=
      not_mem_runsMultiset_of_lt (List.pairwise_cons.mp hpw₁).1
    have hy_ys : y ∉ runsMultiset ys :=
      not_mem_runsMultiset_of_lt (List.pairwise_cons.mp hpw₂).1
    by_cases hxy : x = y
    · subst hxy
      simp only [listSortedRunMatch_cons_cons, Nat.beq_refl, ↓reduceIte, runsMultiset]
      rw [Multiset.add_product, Multiset.product_add, Multiset.product_add,
        Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
        Multiset.card_add, Multiset.card_add, Multiset.card_add,
        pairFilter_replicate_self, pairFilter_replicate_disjoint_left hy_ys,
        pairFilter_replicate_disjoint_right hx_xs,
        sortedRunMatch_eq_multiset_card xs ys hpw₁.tail hpw₂.tail]
      omega
    · have hbeq : Nat.beq x y = false := by
        cases hq : Nat.beq x y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hxy
      by_cases hlt : x < y
      · have hble : Nat.ble x y = true := Nat.ble_eq.mpr (Nat.le_of_lt hlt)
        have hx_rhs : x ∉ runsMultiset ((y, ny) :: ys) := by
          simp only [runsMultiset, Multiset.mem_add, Multiset.mem_replicate]
          rintro (⟨_, rfl⟩ | hmem)
          · exact Nat.lt_irrefl x hlt
          · exact not_mem_runsMultiset_of_lt
              (fun p hp ↦ lt_trans hlt ((List.pairwise_cons.mp hpw₂).1 p hp)) hmem
        simp only [listSortedRunMatch_cons_cons, hbeq, hble, Bool.false_eq_true, ↓reduceIte]
        have hsplit : runsMultiset ((x, nx) :: xs) =
            Multiset.replicate nx x + runsMultiset xs := rfl
        rw [hsplit, Multiset.add_product, Multiset.filter_add, Multiset.card_add,
          pairFilter_replicate_disjoint_left hx_rhs, zero_add,
          sortedRunMatch_eq_multiset_card xs ((y, ny) :: ys) hpw₁.tail hpw₂]
      · have hyx : y < x := by omega
        have hble : Nat.ble x y = false := by
          cases hq : Nat.ble x y
          · rfl
          · have := Nat.ble_eq.mp hq; omega
        have hy_lhs : y ∉ runsMultiset ((x, nx) :: xs) := by
          simp only [runsMultiset, Multiset.mem_add, Multiset.mem_replicate]
          rintro (⟨_, rfl⟩ | hmem)
          · exact Nat.lt_irrefl y hyx
          · exact not_mem_runsMultiset_of_lt
              (fun p hp ↦ lt_trans hyx ((List.pairwise_cons.mp hpw₁).1 p hp)) hmem
        simp only [listSortedRunMatch_cons_cons, hbeq, hble, Bool.false_eq_true, ↓reduceIte]
        have hsplit : runsMultiset ((y, ny) :: ys) =
            Multiset.replicate ny y + runsMultiset ys := rfl
        rw [hsplit, Multiset.product_add, Multiset.filter_add, Multiset.card_add,
          pairFilter_replicate_disjoint_right hy_lhs, zero_add,
          sortedRunMatch_eq_multiset_card ((x, nx) :: xs) ys hpw₁ hpw₂.tail]

/-- `listSortedRunEqCount` agrees identically with `listEqPairCount`. -/
theorem listSortedRunEqCount_eq_listEqPairCount (xs ys : List ℕ) :
    listSortedRunEqCount xs ys = listEqPairCount xs ys := by
  let cmp : ℕ → ℕ → Bool := fun a b ↦ decide (a ≤ b)
  have htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c hab hbc
    simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
    omega
  have htot : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hpw₁ : (listInsSort cmp xs).Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun {a b} h ↦ decide_eq_true_eq.mp h)
      (listInsSort_pairwise cmp htrans htot xs)
  have hpw₂ : (listInsSort cmp ys).Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun {a b} h ↦ decide_eq_true_eq.mp h)
      (listInsSort_pairwise cmp htrans htot ys)
  rw [listEqPairCount_eq_multiset_card, listSortedRunEqCount,
    sortedRunMatch_eq_multiset_card _ _
      (listSortedRuns_pairwise _ hpw₁) (listSortedRuns_pairwise _ hpw₂),
    runsMultiset_sortedRuns, runsMultiset_sortedRuns,
    Multiset.coe_eq_coe.mpr (listInsSort_perm cmp xs),
    Multiset.coe_eq_coe.mpr (listInsSort_perm cmp ys)]

/-- `fastListFamilySkewCentroidSig` agrees identically with `listFamilySkewCentroidSig`. -/
theorem fastListFamilySkewCentroidSig_eq (v : ℕ) (rs : List ℕ) (blocks : List (List ℕ)) :
    fastListFamilySkewCentroidSig v rs blocks = listFamilySkewCentroidSig v rs blocks := by
  simp only [fastListFamilySkewCentroidSig, listFamilySkewCentroidSig,
    listSortedRunEqCount_eq_listEqPairCount]

end ComputableZModSkewCentroid

end Papers.arxiv_2401_08274
