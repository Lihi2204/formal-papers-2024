module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14851.SpecialSymbols

/-!
# Singles $Z_{\mathrm{I}}$, Symbol Degree, Swapping $\Lambda_M$, and Families $\Phi_Z$

Formalization of the second half of Section 3.2 of Yen-Chi Roger Lin and Shu-Yen Pan,
*A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):
the subsymbol of singles $Z_{\mathrm{I}} = \Lambda \setminus \binom{A \cap B}{A \cap B}$,
degree $\deg(\Lambda) = |(Z_{\mathrm{I}})^*|$, the swap operation
$\Lambda_M = (Z \setminus M) \cup M^{\mathrm{t}}$, the symbol family
$\Phi_Z = \{[\Lambda_M] \mid M \subseteq Z_{\mathrm{I}}\}$ of cardinality $2^{2 \deg(Z)}$, the
fiber intersection and union decompositions (`\label{0202}`), and pairwise disjointness of
families associated to distinct special classes.

## Main declarations

- `singles`, `singles_fst`, `singles_snd`, `singles_subset`, `disjoint_singles_fst_snd`,
  `singles_transpose`, `defect_singles`, `defect_singles_eq_zero`, `isReduced_singles`,
  `singles_shift`.
- `symbolDegree`, `symbolDegree_shift`, `Similar.symbolDegree`, `symbolDegree_reduce`,
  `symbolClassDegree`, `symbolClassDegree_mk`, `singles_fst_card_eq_snd_card`,
  `two_mul_symbolDegree`, `isDegenerate_iff_singles_eq_empty`,
  `isDegenerate_iff_symbolDegree_zero`, `isSpecialSymbol_isDegenerate_iff_symbolDegree_zero`,
  `isDegenerate_iff_symbolClassDegree_zero`.
- `swapSubsymbol`, `swapSubsymbol_fst`, `swapSubsymbol_snd`, `swapSubsymbol_empty`,
  `multiset_swapSubsymbol`, `defect_swapSubsymbol_eq`, `defect_swapSubsymbol`,
  `rank_swapSubsymbol`, `isReduced_swapSubsymbol_iff`, `isReduced_swapSubsymbol`,
  `swapSubsymbol_injOn`, `mk_swapSubsymbol_injOn`, `exists_swapSubsymbol_of_multiset_eq`,
  `exists_swapSubsymbol_iff_multiset_eq`.
- `symbolFamily`, `mem_symbolFamily_iff`, `self_mem_symbolFamily`,
  `mem_symbolFamily_iff_multiset`, `mem_symbolFamily_mk`, `symbolFamily_subset_phiEven`,
  `symbolFamilyEquiv`, `symbolFamilyEquiv_apply`, `instFintypeSubsymbol`,
  `card_subtype_subset_lusztigSymbol`, `instFintypeSymbolFamily`, `card_symbolFamily`,
  `symbolFamily_inter_phi_eq`, `phiEven_eq_biUnion_symbolFamily`,
  `pairwiseDisjoint_symbolFamily_isSpecialClass`, `pairwiseDisjoint_symbolFamily`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Section 3.2:

- Lines 248–252: `singles`, `defect_singles_eq_zero`, `symbolDegree`, `symbolClassDegree`,
  `isSpecialSymbol_isDegenerate_iff_symbolDegree_zero`, `isDegenerate_iff_symbolClassDegree_zero`.
- Lines 253–264: `swapSubsymbol`, `defect_swapSubsymbol`, `rank_swapSubsymbol`,
  `mk_swapSubsymbol_injOn`, `symbolFamily`, `symbolFamilyEquiv`, `card_symbolFamily`.
- Lines 265–271 (`\label{0202}`): `symbolFamily_inter_phi_eq`, `phiEven_eq_biUnion_symbolFamily`,
  `pairwiseDisjoint_symbolFamily_isSpecialClass`, `pairwiseDisjoint_symbolFamily`.
-/

public section

namespace Papers.arxiv_2406_14851

open scoped Finset

private lemma count_finset_eq_ite (A : Finset ℕ) (x : ℕ) :
    A.val.count x = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Multiset.count_eq_one_of_mem A.nodup hx]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Multiset.count_eq_zero_of_notMem hx]

/-! ### Section 3.2: Singles $Z_{\mathrm{I}}$, Degree, Swapping $\Lambda_M$, and Families -/

/-- The subsymbol of **singles** $Z_{\mathrm{I}} = \Lambda \setminus \binom{A \cap B}{A \cap B}$. -/
def singles (Λ : LusztigSymbol) : LusztigSymbol := Λ \ ⟨Λ.fst ∩ Λ.snd, Λ.fst ∩ Λ.snd⟩

/-- Definitional expansion of `singles`. -/
theorem singles_def (Λ : LusztigSymbol) :
    singles Λ = Λ \ ⟨Λ.fst ∩ Λ.snd, Λ.fst ∩ Λ.snd⟩ := by rfl

/-- First row of `singles Λ`: `Λ.fst \ Λ.snd`. -/
@[simp, grind =]
theorem singles_fst (Λ : LusztigSymbol) : (singles Λ).fst = Λ.fst \ Λ.snd := by
  ext x; simp [singles_def]

/-- Second row of `singles Λ`: `Λ.snd \ Λ.fst`. -/
@[simp, grind =]
theorem singles_snd (Λ : LusztigSymbol) : (singles Λ).snd = Λ.snd \ Λ.fst := by
  ext x; simp [singles_def]

/-- `singles Λ` is a subsymbol of `Λ`. -/
theorem singles_subset (Λ : LusztigSymbol) : singles Λ ⊆ Λ := by
  rw [LusztigSymbol.subset_iff, singles_fst, singles_snd]
  exact ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩

/-- The two rows of `singles Λ` are disjoint. -/
theorem disjoint_singles_fst_snd (Λ : LusztigSymbol) :
    Disjoint (singles Λ).fst (singles Λ).snd := by
  rw [singles_fst, singles_snd, Finset.disjoint_left]
  intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-- Transposing commutes with `singles`. -/
@[simp, grind =]
theorem singles_transpose (Λ : LusztigSymbol) : singles Λ.transpose = (singles Λ).transpose := by
  ext x <;> simp

/-- `singles Λ` has the same defect as `Λ`. -/
theorem defect_singles (Λ : LusztigSymbol) : (singles Λ).defect = Λ.defect := by
  rw [LusztigSymbol.defect_def, LusztigSymbol.defect_def, singles_fst, singles_snd]
  have h1 := Finset.card_sdiff_add_card_inter Λ.fst Λ.snd
  have h2 := Finset.card_sdiff_add_card_inter Λ.snd Λ.fst; rw [Finset.inter_comm] at h2; omega

/-- If $\mathrm{def}(\Lambda) = 0$, then $\mathrm{def}(\Lambda_{\mathrm{I}}) = 0$. -/
theorem defect_singles_eq_zero {Λ : LusztigSymbol} (h : Λ.defect = 0) :
    (singles Λ).defect = 0 := by rw [defect_singles, h]

/-- `singles Λ` is always reduced. -/
theorem isReduced_singles (Λ : LusztigSymbol) : (singles Λ).IsReduced := by
  rw [LusztigSymbol.isReduced_iff, singles_fst, singles_snd]
  intro ⟨h1, h2⟩; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

private lemma sdiff_insert_zero_image_succ (A B : Finset ℕ) :
    insert 0 (A.image (· + 1)) \ insert 0 (B.image (· + 1)) = (A \ B).image (· + 1) := by
  ext x; rcases x with _ | x <;> simp

/-- Shifting `Λ` shifts the entries of `singles Λ` by `+ 1`. -/
@[simp, grind =]
theorem singles_shift (Λ : LusztigSymbol) :
    singles Λ.shift = ⟨(singles Λ).fst.image (· + 1), (singles Λ).snd.image (· + 1)⟩ := by
  rw [LusztigSymbol.ext_iff]; simp only [singles_fst, singles_snd, LusztigSymbol.shift_fst,
    LusztigSymbol.shift_snd, sdiff_insert_zero_image_succ, and_self]

/-- The **degree** $\deg(\Lambda) = |(\Lambda_{\mathrm{I}})^*|$ of a Lusztig symbol. -/
def symbolDegree (Λ : LusztigSymbol) : ℕ := (singles Λ).fst.card

/-- Definitional expansion of `symbolDegree`. -/
theorem symbolDegree_def (Λ : LusztigSymbol) : symbolDegree Λ = (singles Λ).fst.card := by rfl

/-- Shifting preserves `symbolDegree`. -/
@[simp, grind =]
theorem symbolDegree_shift (Λ : LusztigSymbol) : symbolDegree Λ.shift = symbolDegree Λ := by
  rw [symbolDegree_def, singles_shift, Finset.card_image_of_injective _ Nat.succ_injective,
    ← symbolDegree_def]

/-- Similar Lusztig symbols have equal `symbolDegree`. -/
theorem Similar.symbolDegree {Λ₁ Λ₂ : LusztigSymbol} (h : LusztigSymbol.Similar Λ₁ Λ₂) :
    symbolDegree Λ₁ = symbolDegree Λ₂ := by
  induction h with
  | rel _ _ hab => rw [hab, symbolDegree_shift]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical reduction preserves `symbolDegree`. -/
@[simp, grind =]
theorem symbolDegree_reduce (Λ : LusztigSymbol) : symbolDegree Λ.reduce = symbolDegree Λ :=
  Similar.symbolDegree (LusztigSymbol.similar_reduce Λ)

/-- The **degree** of a similarity class `c`, defined as `symbolDegree c.rep`. -/
def symbolClassDegree (c : LusztigSymbolClass) : ℕ := symbolDegree c.rep

/-- Definitional expansion of `symbolClassDegree`. -/
theorem symbolClassDegree_def (c : LusztigSymbolClass) :
    symbolClassDegree c = symbolDegree c.rep := by rfl

/-- Degree of a quotient similarity class `⟦Λ⟧`. -/
@[simp, grind =]
theorem symbolClassDegree_mk (Λ : LusztigSymbol) :
    symbolClassDegree (⟦Λ⟧ : LusztigSymbolClass) = symbolDegree Λ := by
  rw [symbolClassDegree_def, LusztigSymbolClass.rep_mk, symbolDegree_reduce]

/-- When $\mathrm{def}(\Lambda) = 0$, the two rows of `singles Λ` have equal cardinality. -/
theorem singles_fst_card_eq_snd_card {Λ : LusztigSymbol} (h : Λ.defect = 0) :
    (singles Λ).fst.card = (singles Λ).snd.card := by
  have hd := defect_singles_eq_zero h; rw [LusztigSymbol.defect_def] at hd; omega

/-- When $\mathrm{def}(\Lambda) = 0$,
`|(singles Λ).fst| + |(singles Λ).snd| = 2 * symbolDegree Λ`. -/
theorem two_mul_symbolDegree {Λ : LusztigSymbol} (h : Λ.defect = 0) :
    (singles Λ).fst.card + (singles Λ).snd.card = 2 * symbolDegree Λ := by
  rw [← singles_fst_card_eq_snd_card h, symbolDegree_def]; omega

/-- For $\mathrm{def}(\Lambda) = 0$, $\Lambda$ is degenerate iff `singles Λ = ∅`. -/
theorem isDegenerate_iff_singles_eq_empty {Λ : LusztigSymbol} (h : Λ.defect = 0) :
    Λ.IsDegenerate ↔ singles Λ = ∅ := by
  rw [LusztigSymbol.isDegenerate_iff, LusztigSymbol.ext_iff, singles_fst, singles_snd,
    LusztigSymbol.empty_fst, LusztigSymbol.empty_snd]
  have hcard : Λ.fst.card = Λ.snd.card := by rw [LusztigSymbol.defect_def] at h; omega
  refine ⟨fun heq ↦ by simp [heq], fun ⟨h1, _⟩ ↦ ?_⟩
  rw [Finset.sdiff_eq_empty_iff_subset] at h1; exact Finset.eq_of_subset_of_card_le h1 hcard.ge

/-- For $\mathrm{def}(\Lambda) = 0$, $\Lambda$ is degenerate iff `symbolDegree Λ = 0`. -/
theorem isDegenerate_iff_symbolDegree_zero {Λ : LusztigSymbol} (h : Λ.defect = 0) :
    Λ.IsDegenerate ↔ symbolDegree Λ = 0 := by
  rw [isDegenerate_iff_singles_eq_empty h, symbolDegree_def, Finset.card_eq_zero,
    LusztigSymbol.ext_iff, LusztigSymbol.empty_fst, LusztigSymbol.empty_snd]
  refine ⟨And.left, fun h1 ↦ ⟨h1, Finset.card_eq_zero.mp ?_⟩⟩
  rw [← singles_fst_card_eq_snd_card h, Finset.card_eq_zero.mpr h1]

/-- For a special symbol $Z$, $Z$ is degenerate iff $\deg(Z) = 0$. -/
theorem isSpecialSymbol_isDegenerate_iff_symbolDegree_zero {Z : LusztigSymbol}
    (hZ : IsSpecialSymbol Z) : Z.IsDegenerate ↔ symbolDegree Z = 0 :=
  isDegenerate_iff_symbolDegree_zero hZ.defect_eq_zero

/-- For a defect-$0$ class $c$, $c$ is degenerate iff `symbolClassDegree c = 0`. -/
theorem isDegenerate_iff_symbolClassDegree_zero {c : LusztigSymbolClass} (hc : c.defect = 0) :
    c.IsDegenerate ↔ symbolClassDegree c = 0 := by
  rw [← LusztigSymbolClass.isDegenerate_rep_iff, symbolClassDegree_def]
  exact isDegenerate_iff_symbolDegree_zero (by rw [LusztigSymbolClass.defect_rep, hc])

/-- Swapping $M$ inside $Z$: $\Lambda_M = (Z \setminus M) \cup M^{\mathrm{t}}$. -/
def swapSubsymbol (Z M : LusztigSymbol) : LusztigSymbol := (Z \ M) ∪ M.transpose

/-- Definitional expansion of `swapSubsymbol`. -/
theorem swapSubsymbol_def (Z M : LusztigSymbol) :
    swapSubsymbol Z M = (Z \ M) ∪ M.transpose := by rfl

/-- First row of `swapSubsymbol Z M`. -/
@[simp, grind =]
theorem swapSubsymbol_fst (Z M : LusztigSymbol) :
    (swapSubsymbol Z M).fst = (Z.fst \ M.fst) ∪ M.snd := by rfl

/-- Second row of `swapSubsymbol Z M`. -/
@[simp, grind =]
theorem swapSubsymbol_snd (Z M : LusztigSymbol) :
    (swapSubsymbol Z M).snd = (Z.snd \ M.snd) ∪ M.fst := by rfl

/-- Swapping the empty subsymbol fixes `Z`. -/
@[simp, grind =]
theorem swapSubsymbol_empty (Z : LusztigSymbol) : swapSubsymbol Z ∅ = Z := by ext x <;> simp

/-- For $M \subseteq Z_{\mathrm{I}}$, $\Lambda_M$ has the same entry multiset as $Z$. -/
theorem multiset_swapSubsymbol {Z M : LusztigSymbol} (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).fst.val + (swapSubsymbol Z M).snd.val = Z.fst.val + Z.snd.val := by
  rw [LusztigSymbol.subset_iff, singles_fst, singles_snd] at hM
  refine Multiset.ext.mpr fun x ↦ ?_
  simp only [Multiset.count_add, swapSubsymbol_fst, swapSubsymbol_snd, count_finset_eq_ite,
    Finset.mem_union, Finset.mem_sdiff]
  have hx1 : x ∈ M.fst → x ∈ Z.fst ∧ x ∉ Z.snd := fun h ↦ Finset.mem_sdiff.mp (hM.1 h)
  have hx2 : x ∈ M.snd → x ∈ Z.snd ∧ x ∉ Z.fst := fun h ↦ Finset.mem_sdiff.mp (hM.2 h)
  by_cases h1 : x ∈ Z.fst <;> by_cases h2 : x ∈ Z.snd <;>
    by_cases h3 : x ∈ M.fst <;> by_cases h4 : x ∈ M.snd <;> simp_all

/-- General defect formula for $M \subseteq Z_{\mathrm{I}}$:
$\mathrm{def}(\Lambda_M) = \mathrm{def}(Z) - 2\,\mathrm{def}(M)$. -/
theorem defect_swapSubsymbol_eq {Z M : LusztigSymbol} (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).defect = Z.defect - 2 * M.defect := by
  rw [LusztigSymbol.subset_iff, singles_fst, singles_snd] at hM
  have hf := hM.1.trans Finset.sdiff_subset; have hs := hM.2.trans Finset.sdiff_subset
  have hd1 : Disjoint (Z.fst \ M.fst) M.snd := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp (hM.2 hx2)).2 (Finset.mem_sdiff.mp hx1).1
  have hd2 : Disjoint (Z.snd \ M.snd) M.fst := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp (hM.1 hx2)).2 (Finset.mem_sdiff.mp hx1).1
  rw [LusztigSymbol.defect_def, LusztigSymbol.defect_def, LusztigSymbol.defect_def,
    swapSubsymbol_fst, swapSubsymbol_snd, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, Finset.card_sdiff_of_subset hf,
    Finset.card_sdiff_of_subset hs]
  have := Finset.card_le_card hf; have := Finset.card_le_card hs; omega

/-- Defect formula for $M \subseteq Z_{\mathrm{I}}$ when $\mathrm{def}(Z) = 0$:
$\mathrm{def}(\Lambda_M) = -2\,\mathrm{def}(M)$. -/
theorem defect_swapSubsymbol {Z M : LusztigSymbol} (hZ : Z.defect = 0)
    (hM : M ⊆ singles Z) : (swapSubsymbol Z M).defect = -2 * M.defect := by
  rw [defect_swapSubsymbol_eq hM, hZ]; ring

/-- Rank invariance under swapping: $\mathrm{rk}(\Lambda_M) = \mathrm{rk}(Z)$. -/
theorem rank_swapSubsymbol {Z M : LusztigSymbol} (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).rank = Z.rank := rank_eq_of_multiset_eq (multiset_swapSubsymbol hM)

/-- Swapping $M \subseteq Z_{\mathrm{I}}$ preserves reducedness. -/
theorem isReduced_swapSubsymbol_iff {Z M : LusztigSymbol} (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).IsReduced ↔ Z.IsReduced :=
  isReduced_iff_of_multiset_eq (multiset_swapSubsymbol hM)

/-- If `Z` is reduced and `M ⊆ singles Z`, then `swapSubsymbol Z M` is reduced. -/
theorem isReduced_swapSubsymbol {Z M : LusztigSymbol} (hZ : Z.IsReduced) (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).IsReduced := (isReduced_swapSubsymbol_iff hM).mpr hZ

/-- On $\{M \mid M \subseteq Z_{\mathrm{I}}\}$, $M \mapsto \Lambda_M$ is injective. -/
theorem swapSubsymbol_injOn (Z : LusztigSymbol) :
    Set.InjOn (swapSubsymbol Z) {M | M ⊆ singles Z} := by
  intro M₁ hM₁ M₂ hM₂ heq
  have hrec : ∀ {M : LusztigSymbol}, M ⊆ singles Z →
      M = ⟨(swapSubsymbol Z M).snd \ Z.snd, (swapSubsymbol Z M).fst \ Z.fst⟩ := fun hM ↦ by
    rw [LusztigSymbol.subset_iff, singles_fst, singles_snd] at hM
    ext x <;> simp only [swapSubsymbol_snd, swapSubsymbol_fst, Finset.mem_sdiff, Finset.mem_union]
    · exact ⟨fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (hM.1 hx)).2⟩,
        fun ⟨h, hn⟩ ↦ h.elim (fun h1 ↦ absurd h1.1 hn) id⟩
    · exact ⟨fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (hM.2 hx)).2⟩,
        fun ⟨h, hn⟩ ↦ h.elim (fun h1 ↦ absurd h1.1 hn) id⟩
  rw [hrec hM₁, hrec hM₂, heq]

private lemma swapSubsymbol_shift_eq (Z M : LusztigSymbol) :
    swapSubsymbol Z.shift ⟨M.fst.image (· + 1), M.snd.image (· + 1)⟩ =
      (swapSubsymbol Z M).shift := by
  have helper (A C D : Finset ℕ) : (insert 0 (A.image (· + 1)) \ C.image (· + 1)) ∪
      D.image (· + 1) = insert 0 (((A \ C) ∪ D).image (· + 1)) := by
    ext x; rcases x with _ | x <;> simp
  exact LusztigSymbol.ext (helper Z.fst M.fst M.snd) (helper Z.snd M.snd M.fst)

private lemma shift_unShift_eq_self {S : LusztigSymbol} (h : 0 ∈ S.fst ∧ 0 ∈ S.snd) :
    (⟨(S.fst.erase 0).image (· - 1), (S.snd.erase 0).image (· - 1)⟩ : LusztigSymbol).shift = S := by
  have helper (B : Finset ℕ) (h0 : 0 ∈ B) :
      insert 0 (((B.erase 0).image (· - 1)).image (· + 1)) = B := by
    ext x; rcases x with _ | x
    · simp [h0]
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Nat.succ_ne_zero,
        false_or]
      exact ⟨fun ⟨_, ⟨z, ⟨hz0, hzB⟩, rfl⟩, hy⟩ ↦ by rwa [show x + 1 = z by omega],
        fun hxB ↦ ⟨x, ⟨x + 1, ⟨Nat.succ_ne_zero x, hxB⟩, rfl⟩, rfl⟩⟩
  exact LusztigSymbol.ext (helper S.fst h.1) (helper S.snd h.2)

private lemma pull_subset_singles {S₀ S M : LusztigSymbol} (hshift : S₀.shift = S)
    (hM : M ⊆ singles S) :
    (⟨M.fst.image (· - 1), M.snd.image (· - 1)⟩ : LusztigSymbol) ⊆ singles S₀ := by
  rw [← hshift, singles_shift, LusztigSymbol.subset_iff] at hM; rw [LusztigSymbol.subset_iff]
  have step {A B : Finset ℕ} (hAB : A ⊆ B.image (· + 1)) : A.image (· - 1) ⊆ B := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨_, hy, rfl⟩
    rcases Finset.mem_image.mp (hAB hy) with ⟨z, hz, rfl⟩; exact hz
  exact ⟨step hM.1, step hM.2⟩

private lemma push_pull_eq {S M : LusztigSymbol} (h : 0 ∈ S.fst ∧ 0 ∈ S.snd) (hM : M ⊆ singles S) :
    (⟨(M.fst.image (· - 1)).image (· + 1), (M.snd.image (· - 1)).image (· + 1)⟩ :
      LusztigSymbol) = M := by
  rw [LusztigSymbol.subset_iff, singles_fst, singles_snd] at hM
  have helper (A : Finset ℕ) (h0 : 0 ∉ A) : (A.image (· - 1)).image (· + 1) = A := by
    ext x; rcases x with _ | x
    · simp [h0]
    · simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by
        have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
        rwa [show x + 1 = z by omega],
        fun hx ↦ ⟨x, ⟨x + 1, hx, rfl⟩, rfl⟩⟩
  exact LusztigSymbol.ext (helper M.fst fun hm ↦ (Finset.mem_sdiff.mp (hM.1 hm)).2 h.2)
    (helper M.snd fun hm ↦ (Finset.mem_sdiff.mp (hM.2 hm)).2 h.1)

/-- On $\{M \mid M \subseteq Z_{\mathrm{I}}\}$, $M \mapsto [\Lambda_M]$ is injective. -/
theorem mk_swapSubsymbol_injOn (Z : LusztigSymbol) :
    Set.InjOn (fun M ↦ (⟦swapSubsymbol Z M⟧ : LusztigSymbolClass)) {M | M ⊆ singles Z} := by
  fun_induction LusztigSymbol.reduce Z with
  | case1 Z h ih =>
    intro M₁ hM₁ M₂ hM₂ heq
    set Z₀ : LusztigSymbol := ⟨(Z.fst.erase 0).image (· - 1), (Z.snd.erase 0).image (· - 1)⟩
    have hshift : Z₀.shift = Z := shift_unShift_eq_self h
    let pull : LusztigSymbol → LusztigSymbol :=
      fun M ↦ ⟨M.fst.image (· - 1), M.snd.image (· - 1)⟩
    have heq' : (⟦swapSubsymbol Z₀ (pull M₁)⟧ : LusztigSymbolClass) =
        ⟦swapSubsymbol Z₀ (pull M₂)⟧ := by
      have hs (A : LusztigSymbol) : (⟦A.shift⟧ : LusztigSymbolClass) = ⟦A⟧ :=
        Quotient.sound (Relation.EqvGen.symm _ _ (LusztigSymbol.similar_shift _))
      rw [← hs (swapSubsymbol Z₀ (pull M₁)), ← hs (swapSubsymbol Z₀ (pull M₂)),
        ← swapSubsymbol_shift_eq, ← swapSubsymbol_shift_eq, hshift,
        push_pull_eq h hM₁, push_pull_eq h hM₂]; exact heq
    rw [← push_pull_eq h hM₁, ← push_pull_eq h hM₂]
    exact congrArg (fun S : LusztigSymbol ↦
      (⟨S.fst.image (· + 1), S.snd.image (· + 1)⟩ : LusztigSymbol))
      (ih (pull_subset_singles hshift hM₁) (pull_subset_singles hshift hM₂) heq')
  | case2 Z h =>
    intro M₁ hM₁ M₂ hM₂ heq; have heq' := congrArg LusztigSymbolClass.rep heq
    rw [LusztigSymbolClass.rep_mk_of_isReduced (isReduced_swapSubsymbol h hM₁),
      LusztigSymbolClass.rep_mk_of_isReduced (isReduced_swapSubsymbol h hM₂)] at heq'
    exact swapSubsymbol_injOn Z hM₁ hM₂ heq'

/-- Any `Λ` sharing the entry multiset of `Z` arises as `swapSubsymbol Z M` for `M ⊆ singles Z`. -/
theorem exists_swapSubsymbol_of_multiset_eq {Z Λ : LusztigSymbol}
    (h : Λ.fst.val + Λ.snd.val = Z.fst.val + Z.snd.val) :
    ∃ M, M ⊆ singles Z ∧ Λ = swapSubsymbol Z M := by
  refine ⟨⟨Λ.snd \ Z.snd, Λ.fst \ Z.fst⟩, ?_, ?_⟩
  · rw [LusztigSymbol.subset_iff, singles_fst, singles_snd]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      · have hcx := congrArg (Multiset.count x) h
        simp only [Multiset.count_add, count_finset_eq_ite] at hcx
        rw [Finset.mem_sdiff] at hx ⊢; by_cases h1 : x ∈ Z.fst <;> by_cases h2 : x ∈ Z.snd <;>
          by_cases h3 : x ∈ Λ.fst <;> by_cases h4 : x ∈ Λ.snd <;> simp_all
  · ext x <;>
    · have hcx := congrArg (Multiset.count x) h
      simp only [Multiset.count_add, count_finset_eq_ite] at hcx
      simp only [swapSubsymbol_fst, swapSubsymbol_snd, Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : x ∈ Λ.fst <;> by_cases h2 : x ∈ Λ.snd <;>
        by_cases h3 : x ∈ Z.fst <;> by_cases h4 : x ∈ Z.snd <;> simp_all

/-- Equivalence between `swapSubsymbol` accessibility and having the same entry multiset. -/
theorem exists_swapSubsymbol_iff_multiset_eq (Z Λ : LusztigSymbol) :
    (∃ M, M ⊆ singles Z ∧ Λ = swapSubsymbol Z M) ↔
      Λ.fst.val + Λ.snd.val = Z.fst.val + Z.snd.val :=
  ⟨fun ⟨_, hM, heq⟩ ↦ heq ▸ multiset_swapSubsymbol hM, exists_swapSubsymbol_of_multiset_eq⟩

/-- The **family** $\Phi_Z = \{[\Lambda_M] \mid M \subseteq Z_{\mathrm{I}}\}$. -/
def symbolFamily (c : LusztigSymbolClass) : Set LusztigSymbolClass :=
  {y : LusztigSymbolClass | ∃ M : LusztigSymbol, M ⊆ singles c.rep ∧ y = ⟦swapSubsymbol c.rep M⟧}

/-- Definitional expansion of `symbolFamily`. -/
theorem symbolFamily_def (c : LusztigSymbolClass) :
    symbolFamily c = {y : LusztigSymbolClass |
      ∃ M : LusztigSymbol, M ⊆ singles c.rep ∧ y = ⟦swapSubsymbol c.rep M⟧} := by rfl

/-- Membership characterization for `symbolFamily`. -/
@[simp, grind =]
theorem mem_symbolFamily_iff {c y : LusztigSymbolClass} :
    y ∈ symbolFamily c ↔
      ∃ M : LusztigSymbol, M ⊆ singles c.rep ∧ y = ⟦swapSubsymbol c.rep M⟧ := by rfl

/-- Every class belongs to its own `symbolFamily`. -/
theorem self_mem_symbolFamily (c : LusztigSymbolClass) : c ∈ symbolFamily c :=
  ⟨∅, by simp [LusztigSymbol.subset_iff], by simp⟩

/-- Multiset characterization of `symbolFamily`. -/
theorem mem_symbolFamily_iff_multiset {c y : LusztigSymbolClass} :
    y ∈ symbolFamily c ↔ y.rep.fst.val + y.rep.snd.val = c.rep.fst.val + c.rep.snd.val := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [LusztigSymbolClass.rep_mk_of_isReduced
      (isReduced_swapSubsymbol (LusztigSymbolClass.isReduced_rep c) hM)]
    exact multiset_swapSubsymbol hM
  · intro hm; rcases exists_swapSubsymbol_of_multiset_eq hm with ⟨M, hM, heq⟩
    exact ⟨M, hM, by rw [← heq, LusztigSymbolClass.mk_rep]⟩

private lemma symbolFamily_set_shift (S : LusztigSymbol) :
    {y : LusztigSymbolClass | ∃ M, M ⊆ singles S.shift ∧ y = ⟦swapSubsymbol S.shift M⟧} =
      {y : LusztigSymbolClass | ∃ M, M ⊆ singles S ∧ y = ⟦swapSubsymbol S M⟧} := by
  ext w; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨M, hM, rfl⟩
    let M₀ : LusztigSymbol := ⟨M.fst.image (· - 1), M.snd.image (· - 1)⟩
    refine ⟨M₀, pull_subset_singles rfl hM, ?_⟩
    have hsw := swapSubsymbol_shift_eq S M₀
    rw [push_pull_eq (LusztigSymbol.zero_mem_shift S) hM] at hsw
    rw [hsw]; exact Quotient.sound (Relation.EqvGen.symm _ _ (LusztigSymbol.similar_shift _))
  · rintro ⟨M₀, hM₀, rfl⟩
    let M₁ : LusztigSymbol := ⟨M₀.fst.image (· + 1), M₀.snd.image (· + 1)⟩
    have hM₁ : M₁ ⊆ singles S.shift := by
      rw [singles_shift, LusztigSymbol.subset_iff] at *
      exact ⟨Finset.image_subset_image hM₀.1, Finset.image_subset_image hM₀.2⟩
    refine ⟨M₁, hM₁, ?_⟩
    rw [swapSubsymbol_shift_eq]; exact Quotient.sound (LusztigSymbol.similar_shift _)

/-- Representative-independent characterization of `symbolFamily` on `⟦Z⟧`. -/
theorem mem_symbolFamily_mk {Z : LusztigSymbol} {y : LusztigSymbolClass} :
    y ∈ symbolFamily (⟦Z⟧ : LusztigSymbolClass) ↔
      ∃ M : LusztigSymbol, M ⊆ singles Z ∧ y = ⟦swapSubsymbol Z M⟧ := by
  have hsim : ∀ {A B : LusztigSymbol}, LusztigSymbol.Similar A B →
      {w : LusztigSymbolClass | ∃ M, M ⊆ singles A ∧ w = ⟦swapSubsymbol A M⟧} =
        {w : LusztigSymbolClass | ∃ M, M ⊆ singles B ∧ w = ⟦swapSubsymbol B M⟧} := by
    intro A B h; induction h with
    | rel _ _ hab => rw [hab, symbolFamily_set_shift]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa [mem_symbolFamily_iff, LusztigSymbolClass.rep_mk] using
    Set.ext_iff.mp (hsim (LusztigSymbol.similar_reduce Z)) y

/-- When `c ∈ phi n 0`, every member of `symbolFamily c` lies in `phiEven n`. -/
theorem symbolFamily_subset_phiEven {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) : symbolFamily c ⊆ LusztigSymbolClass.phiEven n := by
  rintro y ⟨M, hM, rfl⟩
  rw [LusztigSymbolClass.mem_phiEven_iff, LusztigSymbolClass.rank_mk,
    LusztigSymbolClass.defect_mk, rank_swapSubsymbol hM,
    defect_swapSubsymbol (by rw [LusztigSymbolClass.defect_rep]; exact hc.2) hM,
    LusztigSymbolClass.rank_rep]
  exact ⟨hc.1, ⟨-M.defect, by ring⟩⟩

/-- Equivalence between subsymbols of `singles c.rep` and `symbolFamily c`. -/
noncomputable def symbolFamilyEquiv (c : LusztigSymbolClass) :
    {M : LusztigSymbol // M ⊆ singles c.rep} ≃ ↥(symbolFamily c) :=
  Equiv.ofBijective (fun M ↦ ⟨⟦swapSubsymbol c.rep M.1⟧, ⟨M.1, M.2, rfl⟩⟩)
    ⟨fun M₁ M₂ h ↦ Subtype.ext (mk_swapSubsymbol_injOn c.rep M₁.2 M₂.2 (congrArg Subtype.val h)),
     fun ⟨_, M, hM, rfl⟩ ↦ ⟨⟨M, hM⟩, rfl⟩⟩

/-- Forward evaluation of `symbolFamilyEquiv`. -/
@[simp, grind =]
theorem symbolFamilyEquiv_apply (c : LusztigSymbolClass)
    (M : {M : LusztigSymbol // M ⊆ singles c.rep}) :
    ((symbolFamilyEquiv c M : ↥(symbolFamily c)) : LusztigSymbolClass) =
      ⟦swapSubsymbol c.rep M.1⟧ := by rfl

/-- `Fintype` instance on subsymbols of `Z`. -/
scoped instance instFintypeSubsymbol (Z : LusztigSymbol) : Fintype {M : LusztigSymbol // M ⊆ Z} :=
  Fintype.ofEquiv (↥Z.fst.powerset × ↥Z.snd.powerset)
    { toFun := fun p ↦ ⟨⟨p.1.1, p.2.1⟩, Finset.mem_powerset.mp p.1.2, Finset.mem_powerset.mp p.2.2⟩
      invFun := fun M ↦ ⟨⟨M.1.fst, Finset.mem_powerset.mpr M.2.1⟩,
        ⟨M.1.snd, Finset.mem_powerset.mpr M.2.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Number of subsymbols of `Z` equals `2 ^ (Z.fst.card + Z.snd.card)`. -/
theorem card_subtype_subset_lusztigSymbol (Z : LusztigSymbol) :
    Fintype.card {M : LusztigSymbol // M ⊆ Z} = 2 ^ (Z.fst.card + Z.snd.card) := by
  let e : {M : LusztigSymbol // M ⊆ Z} ≃ ↥Z.fst.powerset × ↥Z.snd.powerset :=
    { toFun := fun M ↦ ⟨⟨M.1.fst, Finset.mem_powerset.mpr M.2.1⟩,
        ⟨M.1.snd, Finset.mem_powerset.mpr M.2.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1.1, p.2.1⟩, Finset.mem_powerset.mp p.1.2, Finset.mem_powerset.mp p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powerset, Finset.card_powerset, pow_add]

/-- `Fintype` instance on `↥(symbolFamily c)`. -/
noncomputable instance instFintypeSymbolFamily (c : LusztigSymbolClass) :
    Fintype ↥(symbolFamily c) := Fintype.ofEquiv _ (symbolFamilyEquiv c)

/-- Cardinality of `symbolFamily c` for defect-$0$ classes: $|\Phi_Z| = 2^{2\deg(Z)}$. -/
theorem card_symbolFamily {c : LusztigSymbolClass} (hc : c.defect = 0) :
    Fintype.card ↥(symbolFamily c) = 2 ^ (2 * symbolClassDegree c) := by
  rw [← Fintype.card_congr (symbolFamilyEquiv c), card_subtype_subset_lusztigSymbol,
    two_mul_symbolDegree (by rw [LusztigSymbolClass.defect_rep]; exact hc), symbolClassDegree_def]

/-- Fiber decomposition of $\Phi_Z$ by defect: for $c \in \Phi_{n, 0}$ and $d \in \mathbb{Z}$,
$\Phi_Z \cap \Phi_{n, -2d} = \{[\Lambda_M] \mid M \subseteq Z_{\mathrm{I}},
\mathrm{def}(M) = d\}$. -/
theorem symbolFamily_inter_phi_eq {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) (d : ℤ) :
    symbolFamily c ∩ LusztigSymbolClass.phi n (-2 * d) =
      {y : LusztigSymbolClass |
        ∃ M : LusztigSymbol, M ⊆ singles c.rep ∧ M.defect = d ∧ y = ⟦swapSubsymbol c.rep M⟧} := by
  ext y; simp only [Set.mem_inter_iff, mem_symbolFamily_iff, LusztigSymbolClass.mem_phi_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨M, hM, rfl⟩, _, hdef⟩
    rw [LusztigSymbolClass.defect_mk,
      defect_swapSubsymbol (by rw [LusztigSymbolClass.defect_rep]; exact hc.2) hM] at hdef
    exact ⟨M, hM, by omega, rfl⟩
  · rintro ⟨M, hM, hdef, rfl⟩; refine ⟨⟨M, hM, rfl⟩, ?_, ?_⟩
    · rw [LusztigSymbolClass.rank_mk, rank_swapSubsymbol hM, LusztigSymbolClass.rank_rep]
      exact hc.1
    · rw [LusztigSymbolClass.defect_mk,
        defect_swapSubsymbol (by rw [LusztigSymbolClass.defect_rep]; exact hc.2) hM, hdef]

/-- Union decomposition: $\Phi_n$ is the union of $\Phi_Z$ over special classes in
$\Phi_{n, 0}$. -/
theorem phiEven_eq_biUnion_symbolFamily (n : ℕ) :
    LusztigSymbolClass.phiEven n =
      ⋃ c ∈ {c ∈ LusztigSymbolClass.phi n 0 | IsSpecialClass c}, symbolFamily c := by
  ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; constructor
  · intro hy; have hy_ev : Even y.rep.defect := by rw [LusztigSymbolClass.defect_rep]; exact hy.2
    refine ⟨(⟦specialPartner y.rep⟧ : LusztigSymbolClass), ⟨?_, ?_⟩, ?_⟩
    · rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk,
        LusztigSymbolClass.defect_mk, rank_specialPartner hy_ev, defect_specialPartner,
        LusztigSymbolClass.rank_rep]; exact ⟨hy.1, rfl⟩
    · rw [isSpecialClass_mk]; exact isSpecialSymbol_specialPartner y.rep
    · rw [mem_symbolFamily_iff_multiset, LusztigSymbolClass.rep_mk_of_isReduced
        ((isReduced_specialPartner_iff hy_ev).mpr (LusztigSymbolClass.isReduced_rep y))]
      exact (multiset_specialPartner hy_ev).symm
  · rintro ⟨c, ⟨hc, _⟩, hy⟩; exact symbolFamily_subset_phiEven hc hy

/-- Families associated to distinct special classes are pairwise disjoint. -/
theorem pairwiseDisjoint_symbolFamily_isSpecialClass :
    Set.PairwiseDisjoint {c : LusztigSymbolClass | IsSpecialClass c} symbolFamily := by
  intro c₁ hc₁ c₂ hc₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
  rw [mem_symbolFamily_iff_multiset] at hy₁ hy₂
  exact hne (LusztigSymbolClass.rep_injective
    (eq_of_isSpecialSymbol_of_multiset_eq ((isSpecialClass_def c₁).mp hc₁)
      ((isSpecialClass_def c₂).mp hc₂) (hy₁.symm.trans hy₂)))

/-- Families associated to distinct special classes in $\Phi_{n, 0}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_symbolFamily (n : ℕ) :
    Set.PairwiseDisjoint {c ∈ LusztigSymbolClass.phi n 0 | IsSpecialClass c} symbolFamily :=
  pairwiseDisjoint_symbolFamily_isSpecialClass.subset (fun _ h ↦ h.2)

end Papers.arxiv_2406_14851
