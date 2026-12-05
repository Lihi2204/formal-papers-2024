module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart

/-!
# Set-Valued Linear Extensions and Compatible Poset Triples

This module develops the poset-theoretic carriers and basic API for set-valued linear extensions
(`arXiv:2410.04860`):
1. `Papers.arxiv_2410_04860.SetValuedLinearExtension P k`: partitions of
   $\mathrm{Fin}(|P| + k)$ into nonempty finsets indexed by $P$ that strictly respect $p < q$ in
   $P$, with cell lookup `cellOf`, fiber constructor `ofCellOf`, extremal entries `minEntry` and
   `maxEntry`, extra-entry finset `extraEntries`, $k = 0$ equivalence `equivLinearExtensionZero`,
   and order-isomorphism transport `orderIsoEquiv`.
2. `Papers.arxiv_2410_04860.SetValuedLinTriple P n k`: compatible triples $(T, \overline{t},
   \overline{p})$ consisting of a linear extension $T : \mathrm{Fin}\,n \simeq P$, weakly
   increasing thresholds $0 < t_1 \le \dots \le t_k \le n$, and maximal elements $p_i$ of the
   corresponding initial order ideals.

## Main declarations

- `Papers.arxiv_2410_04860.SetValuedLinearExtension`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.cellOf`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.ofCellOf`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.minEntry`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.maxEntry`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.extraEntries`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.equivLinearExtensionZero`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.orderIsoEquiv`.
- `Papers.arxiv_2410_04860.SetValuedLinTriple`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines 766–785).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order

private lemma max'_lt_min'_of_forall {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    s.max' hs < t.min' ht :=
  (Finset.max'_lt_iff s hs).mpr fun x hx ↦ (Finset.lt_min'_iff t ht).mpr (h x hx)

/-! ### Set-valued linear extensions -/

/-- A set-valued linear extension of a finite partially ordered set $P$ with $k$ extra entries:
a partition of $\mathrm{Fin}(|P| + k)$ into nonempty finsets indexed by $P$ such that whenever
$p < q$ in $P$, every entry assigned to $p$ is strictly less than every entry assigned to $q$. -/
structure SetValuedLinearExtension (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) where
  /-- The finset of entries in $\mathrm{Fin}(|P| + k)$ assigned to each element of $P$. -/
  toFun : P → Finset (Fin (Fintype.card P + k))
  /-- Every element of $P$ receives a nonempty finset of entries. -/
  nonempty_apply : ∀ p : P, (toFun p).Nonempty
  /-- Distinct elements of $P$ receive disjoint finsets of entries. -/
  pairwise_disjoint : ∀ ⦃p q : P⦄, p ≠ q → Disjoint (toFun p) (toFun q)
  /-- Every entry in $\mathrm{Fin}(|P| + k)$ belongs to the finset of some element of $P$. -/
  mem_exists : ∀ x : Fin (Fintype.card P + k), ∃ p : P, x ∈ toFun p
  /-- Strict order compatibility: if $p < q$, the maximum entry of $p$ is strictly below the
  minimum entry of $q$. -/
  max_lt_min : ∀ ⦃p q : P⦄, p < q →
    (toFun p).max' (nonempty_apply p) < (toFun q).min' (nonempty_apply q)

namespace SetValuedLinearExtension

section Basic

variable {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ}

/-- Coercion of a set-valued linear extension to its underlying map
$P \to \mathrm{Finset}(\mathrm{Fin}(|P| + k))$. -/
instance instFunLike :
    FunLike (SetValuedLinearExtension P k) P (Finset (Fin (Fintype.card P + k))) where
  coe S := S.toFun
  coe_injective S T h := by
    cases S
    cases T
    congr

@[simp]
theorem toFun_apply (S : SetValuedLinearExtension P k) (p : P) : S.toFun p = S p :=
  (rfl)

/-- Two set-valued linear extensions are equal when they assign the same finset to every element
of $P$. -/
@[ext]
theorem ext {S T : SetValuedLinearExtension P k} (h : ∀ p : P, S p = T p) : S = T :=
  DFunLike.ext S T h

/-- Set-valued linear extensions of a finite poset $P$ with $k$ extra entries form a `Fintype`. -/
noncomputable instance instFintype : Fintype (SetValuedLinearExtension P k) := by
  classical
  exact Fintype.ofInjective
    (DFunLike.coe : SetValuedLinearExtension P k → (P → Finset (Fin (Fintype.card P + k))))
    DFunLike.coe_injective

/-- If $P$ is empty and $0 < k$, there are no set-valued linear extensions of $P$ with $k$ extra
entries. -/
theorem isEmpty_of_isEmpty [IsEmpty P] (hk : 0 < k) :
    IsEmpty (SetValuedLinearExtension P k) :=
  ⟨fun S ↦ let ⟨p, _⟩ := S.mem_exists ⟨0, by omega⟩; isEmptyElim p⟩

/-- Disjoint union of all cell entry finsets covers $\mathrm{Fin}(|P| + k)$. -/
@[simp]
theorem biUnion_univ (S : SetValuedLinearExtension P k) :
    Finset.univ.biUnion (fun p : P ↦ S p) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ S.mem_exists x⟩

/-- The cardinalities of the cell entry finsets sum to $|P| + k$. -/
@[simp]
theorem sum_card (S : SetValuedLinearExtension P k) :
    (∑ p : P, (S p).card) = Fintype.card P + k := by
  rw [← Finset.card_biUnion (t := fun p ↦ S p) (fun p _ q _ hpq ↦ S.pairwise_disjoint hpq),
    S.biUnion_univ, Finset.card_univ, Fintype.card_fin]

/-- If $p < q$ in $P$, every entry in $S(p)$ is strictly less than every entry in $S(q)$. -/
theorem lt_of_mem_of_lt (S : SetValuedLinearExtension P k) {p q : P}
    {x y : Fin (Fintype.card P + k)} (hx : x ∈ S p) (hy : y ∈ S q) (hpq : p < q) :
    x < y :=
  lt_of_le_of_lt (Finset.le_max' (S p) x hx)
    (lt_of_lt_of_le (S.max_lt_min hpq) (Finset.min'_le (S q) y hy))

/-- The unique element of $P$ whose entry finset under $S$ contains $x$. -/
noncomputable def cellOf (S : SetValuedLinearExtension P k)
    (x : Fin (Fintype.card P + k)) : P :=
  Classical.choose (S.mem_exists x)

/-- Definitional characterization of `SetValuedLinearExtension.cellOf`. -/
theorem cellOf_def (S : SetValuedLinearExtension P k) (x : Fin (Fintype.card P + k)) :
    S.cellOf x = Classical.choose (S.mem_exists x) :=
  (rfl)

/-- Every entry $x$ belongs to the finset assigned to `S.cellOf x`. -/
theorem mem_cellOf (S : SetValuedLinearExtension P k) (x : Fin (Fintype.card P + k)) :
    x ∈ S (S.cellOf x) :=
  Classical.choose_spec (S.mem_exists x)

@[simp, grind =]
theorem mem_iff_cellOf_eq {S : SetValuedLinearExtension P k} {p : P}
    {x : Fin (Fintype.card P + k)} :
    x ∈ S p ↔ S.cellOf x = p := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ S.mem_cellOf x⟩
  by_contra hne
  exact Finset.disjoint_left.mp (S.pairwise_disjoint hne) (S.mem_cellOf x) hx

/-- The inverse entry-lookup map `S.cellOf` is surjective onto $P$. -/
theorem cellOf_surjective (S : SetValuedLinearExtension P k) :
    Function.Surjective S.cellOf := by
  intro p
  obtain ⟨x, hx⟩ := S.nonempty_apply p
  exact ⟨x, mem_iff_cellOf_eq.mp hx⟩

/-- Strict order reflection for `cellOf`: `S.cellOf x < S.cellOf y` implies `x < y`. -/
theorem lt_of_cellOf_lt {S : SetValuedLinearExtension P k}
    {x y : Fin (Fintype.card P + k)} (h : S.cellOf x < S.cellOf y) :
    x < y :=
  S.lt_of_mem_of_lt (S.mem_cellOf x) (S.mem_cellOf y) h

/-- Construct a set-valued linear extension from a surjective fiber map
$f : \mathrm{Fin}(|P| + k) \to P$ reflecting strict poset inequalities. -/
noncomputable def ofCellOf (f : Fin (Fintype.card P + k) → P)
    (hsurj : Function.Surjective f)
    (hlt : ∀ ⦃x y : Fin (Fintype.card P + k)⦄, f x < f y → x < y) :
    SetValuedLinearExtension P k := by
  classical
  refine
    { toFun := fun p ↦ Finset.univ.filter fun x ↦ f x = p
      nonempty_apply := fun p ↦ ?_
      pairwise_disjoint := fun p q hpq ↦ ?_
      mem_exists := fun x ↦ ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
      max_lt_min := fun p q hpq ↦ ?_ }
  · obtain ⟨x, rfl⟩ := hsurj p
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hpq ?_
    rw [← (Finset.mem_filter.mp hx₁).2, ← (Finset.mem_filter.mp hx₂).2]
  · refine max'_lt_min'_of_forall _ _ fun x hx y hy ↦ hlt ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    exact hpq

@[grind =]
theorem mem_ofCellOf (f : Fin (Fintype.card P + k) → P) (hsurj : Function.Surjective f)
    (hlt : ∀ ⦃x y : Fin (Fintype.card P + k)⦄, f x < f y → x < y)
    (p : P) (x : Fin (Fintype.card P + k)) :
    x ∈ ofCellOf f hsurj hlt p ↔ f x = p := by
  classical
  change x ∈ Finset.univ.filter (fun y ↦ f y = p) ↔ f x = p
  simp

@[simp, grind =]
theorem cellOf_ofCellOf (f : Fin (Fintype.card P + k) → P) (hsurj : Function.Surjective f)
    (hlt : ∀ ⦃x y : Fin (Fintype.card P + k)⦄, f x < f y → x < y)
    (x : Fin (Fintype.card P + k)) :
    (ofCellOf f hsurj hlt).cellOf x = f x :=
  (mem_iff_cellOf_eq (S := ofCellOf f hsurj hlt)).mp
    ((mem_ofCellOf f hsurj hlt (f x) x).mpr rfl)

@[simp]
theorem ofCellOf_cellOf (S : SetValuedLinearExtension P k) :
    ofCellOf S.cellOf S.cellOf_surjective (fun _ _ h ↦ S.lt_of_cellOf_lt h) = S := by
  refine ext fun p ↦ Finset.ext fun x ↦ ?_
  rw [mem_ofCellOf, mem_iff_cellOf_eq]

/-- The minimum entry assigned to $p \in P$ by a set-valued linear extension $S$. -/
def minEntry (S : SetValuedLinearExtension P k) (p : P) : Fin (Fintype.card P + k) :=
  (S p).min' (S.nonempty_apply p)

/-- Definitional characterization of `SetValuedLinearExtension.minEntry`. -/
theorem minEntry_def (S : SetValuedLinearExtension P k) (p : P) :
    S.minEntry p = (S p).min' (S.nonempty_apply p) :=
  (rfl)

/-- `S.minEntry p` belongs to $S(p)$. -/
theorem minEntry_mem (S : SetValuedLinearExtension P k) (p : P) :
    S.minEntry p ∈ S p :=
  Finset.min'_mem (S p) (S.nonempty_apply p)

@[simp, grind =]
theorem cellOf_minEntry (S : SetValuedLinearExtension P k) (p : P) :
    S.cellOf (S.minEntry p) = p :=
  mem_iff_cellOf_eq.mp (S.minEntry_mem p)

/-- Every entry of $S(p)$ is at least `S.minEntry p`. -/
theorem minEntry_le_of_mem {S : SetValuedLinearExtension P k} {p : P}
    {x : Fin (Fintype.card P + k)} (hx : x ∈ S p) :
    S.minEntry p ≤ x :=
  Finset.min'_le (S p) x hx

/-- The maximum entry assigned to $p \in P$ by a set-valued linear extension $S$. -/
def maxEntry (S : SetValuedLinearExtension P k) (p : P) : Fin (Fintype.card P + k) :=
  (S p).max' (S.nonempty_apply p)

/-- Definitional characterization of `SetValuedLinearExtension.maxEntry`. -/
theorem maxEntry_def (S : SetValuedLinearExtension P k) (p : P) :
    S.maxEntry p = (S p).max' (S.nonempty_apply p) :=
  (rfl)

/-- `S.maxEntry p` belongs to $S(p)$. -/
theorem maxEntry_mem (S : SetValuedLinearExtension P k) (p : P) :
    S.maxEntry p ∈ S p :=
  Finset.max'_mem (S p) (S.nonempty_apply p)

@[simp, grind =]
theorem cellOf_maxEntry (S : SetValuedLinearExtension P k) (p : P) :
    S.cellOf (S.maxEntry p) = p :=
  mem_iff_cellOf_eq.mp (S.maxEntry_mem p)

/-- Every entry of $S(p)$ is at most `S.maxEntry p`. -/
theorem le_maxEntry_of_mem {S : SetValuedLinearExtension P k} {p : P}
    {x : Fin (Fintype.card P + k)} (hx : x ∈ S p) :
    x ≤ S.maxEntry p :=
  Finset.le_max' (S p) x hx

/-- For every $p \in P$, `S.minEntry p ≤ S.maxEntry p`. -/
theorem minEntry_le_maxEntry (S : SetValuedLinearExtension P k) (p : P) :
    S.minEntry p ≤ S.maxEntry p :=
  S.minEntry_le_of_mem (S.maxEntry_mem p)

/-- Whenever $p < q$ in $P$, `S.maxEntry p < S.minEntry q`. -/
theorem maxEntry_lt_minEntry (S : SetValuedLinearExtension P k) {p q : P} (hpq : p < q) :
    S.maxEntry p < S.minEntry q :=
  S.max_lt_min hpq

/-- The map `S.minEntry` is injective on $P$. -/
theorem minEntry_injective (S : SetValuedLinearExtension P k) :
    Function.Injective S.minEntry := by
  intro p q h
  have hc := congrArg S.cellOf h
  simpa only [cellOf_minEntry] using hc

/-- The map `S.minEntry` is strictly monotone: $p < q$ implies `S.minEntry p < S.minEntry q`. -/
theorem minEntry_strictMono (S : SetValuedLinearExtension P k) :
    StrictMono S.minEntry :=
  fun p _ hpq ↦ (S.minEntry_le_maxEntry p).trans_lt (S.maxEntry_lt_minEntry hpq)

/-- The map `S.maxEntry` is injective on $P$. -/
theorem maxEntry_injective (S : SetValuedLinearExtension P k) :
    Function.Injective S.maxEntry := by
  intro p q h
  have hc := congrArg S.cellOf h
  simpa only [cellOf_maxEntry] using hc

/-- The map `S.maxEntry` is strictly monotone: $p < q$ implies `S.maxEntry p < S.maxEntry q`. -/
theorem maxEntry_strictMono (S : SetValuedLinearExtension P k) :
    StrictMono S.maxEntry :=
  fun _ q hpq ↦ (S.maxEntry_lt_minEntry hpq).trans_le (S.minEntry_le_maxEntry q)

/-- The finset of $k$ extra (non-minimum) entries of a set-valued linear extension $S$. -/
def extraEntries (S : SetValuedLinearExtension P k) : Finset (Fin (Fintype.card P + k)) :=
  Finset.univ \ Finset.univ.image S.minEntry

/-- Definitional characterization of `SetValuedLinearExtension.extraEntries`. -/
theorem extraEntries_def (S : SetValuedLinearExtension P k) :
    S.extraEntries = Finset.univ \ Finset.univ.image S.minEntry :=
  (rfl)

/-- An entry $x$ belongs to `S.extraEntries` if and only if $x$ is not the minimum entry of its
cell `S.cellOf x` (equivalently, of any element of $P$). -/
theorem mem_extraEntries_iff {S : SetValuedLinearExtension P k}
    {x : Fin (Fintype.card P + k)} :
    x ∈ S.extraEntries ↔ x ≠ S.minEntry (S.cellOf x) := by
  rw [extraEntries_def, Finset.mem_sdiff, Finset.mem_image]
  refine ⟨fun ⟨_, hnot⟩ hEq ↦ hnot ⟨S.cellOf x, Finset.mem_univ _, hEq.symm⟩,
    fun hne ↦ ⟨Finset.mem_univ x, ?_⟩⟩
  rintro ⟨p, -, rfl⟩
  exact hne (congrArg S.minEntry (S.cellOf_minEntry p)).symm

/-- An entry $x$ belongs to `S.extraEntries` if and only if `S.minEntry (S.cellOf x) < x`. -/
theorem mem_extraEntries_iff_minEntry_lt {S : SetValuedLinearExtension P k}
    {x : Fin (Fintype.card P + k)} :
    x ∈ S.extraEntries ↔ S.minEntry (S.cellOf x) < x := by
  rw [mem_extraEntries_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (S.minEntry_le_of_mem (S.mem_cellOf x)) hne.symm,
    fun hlt ↦ hlt.ne'⟩

@[simp]
theorem minEntry_notMem_extraEntries (S : SetValuedLinearExtension P k) (p : P) :
    S.minEntry p ∉ S.extraEntries := by
  rw [mem_extraEntries_iff, cellOf_minEntry]
  exact not_not.mpr rfl

@[simp, grind =]
theorem card_extraEntries (S : SetValuedLinearExtension P k) :
    S.extraEntries.card = k := by
  rw [extraEntries_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ S.minEntry_injective, Finset.card_univ]
  omega

end Basic

/-- Set-valued linear extensions with $0$ extra entries are in canonical bijection with ordinary
linear extensions $\mathrm{Fin}\,|P| \simeq P$. -/
noncomputable def equivLinearExtensionZero (P : Type*) [PartialOrder P] [Fintype P] :
    SetValuedLinearExtension P 0 ≃ {T : Fin (Fintype.card P) ≃ P // T.IsLinearExtension} where
  toFun S :=
    let e0 : Fin (Fintype.card P) ≃ Fin (Fintype.card P + 0) := finCongr (Nat.add_zero _).symm
    have hbij : Function.Bijective (S.cellOf ∘ e0) := by
      refine (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨S.cellOf_surjective.comp e0.surjective, by simp⟩
    ⟨Equiv.ofBijective (S.cellOf ∘ e0) hbij,
      Equiv.isLinearExtension_iff_lt.mpr fun i j hij ↦
        Fin.lt_def.mpr (Fin.lt_def.mp (S.lt_of_cellOf_lt hij))⟩
  invFun T :=
    let e0 : Fin (Fintype.card P + 0) ≃ Fin (Fintype.card P) := finCongr (Nat.add_zero _)
    ofCellOf (T.1 ∘ e0) (T.1.surjective.comp e0.surjective) fun _ _ hij ↦
      Fin.lt_def.mpr (Fin.lt_def.mp (T.2.lt_of_lt hij))
  left_inv S := by
    refine ext fun p ↦ Finset.ext fun x ↦ ?_
    rw [mem_ofCellOf]
    change S.cellOf ⟨x.val, x.isLt⟩ = p ↔ x ∈ S p
    exact mem_iff_cellOf_eq.symm
  right_inv T := by
    ext i
    change (ofCellOf _ _ _).cellOf _ = T.1 i
    rw [cellOf_ofCellOf]
    rfl

@[simp]
theorem coe_equivLinearExtensionZero_apply {P : Type*} [PartialOrder P] [Fintype P]
    (S : SetValuedLinearExtension P 0) (i : Fin (Fintype.card P)) :
    (equivLinearExtensionZero P S).1 i =
      S.cellOf (finCongr (Nat.add_zero (Fintype.card P)).symm i) :=
  (rfl)

@[simp, grind =]
theorem cellOf_equivLinearExtensionZero_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (T : {T : Fin (Fintype.card P) ≃ P // T.IsLinearExtension})
    (x : Fin (Fintype.card P + 0)) :
    ((equivLinearExtensionZero P).symm T).cellOf x =
      T.1 (finCongr (Nat.add_zero (Fintype.card P)) x) := by
  dsimp only [equivLinearExtensionZero, Equiv.coe_fn_symm_mk]
  rw [cellOf_ofCellOf]
  rfl

@[grind =]
theorem mem_equivLinearExtensionZero_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (T : {T : Fin (Fintype.card P) ≃ P // T.IsLinearExtension})
    (p : P) (x : Fin (Fintype.card P + 0)) :
    x ∈ (equivLinearExtensionZero P).symm T p ↔
      T.1 (finCongr (Nat.add_zero (Fintype.card P)) x) = p := by
  rw [mem_iff_cellOf_eq, cellOf_equivLinearExtensionZero_symm_apply]

section OrderIso

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]

/-- Functorial equivalence between set-valued linear extensions induced by an order isomorphism
$e : P \simeq_{\mathrm{o}} Q$. -/
def orderIsoEquiv (e : P ≃o Q) (k : ℕ) :
    SetValuedLinearExtension P k ≃ SetValuedLinearExtension Q k :=
  let hc : Fintype.card P + k = Fintype.card Q + k :=
    congrArg (· + k) (Fintype.card_congr e.toEquiv)
  { toFun := fun S ↦
      { toFun := fun q ↦ (S (e.symm q)).map (finCongr hc).toEmbedding
        nonempty_apply := fun q ↦ (S.nonempty_apply (e.symm q)).map
        pairwise_disjoint := fun q₁ q₂ hne ↦
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            rcases Finset.mem_map.mp hx₁ with ⟨x₁, hx₁', hEq₁⟩
            rcases Finset.mem_map.mp hx₂ with ⟨x₂, hx₂', hEq₂⟩
            have hxEq : x₁ = x₂ := (finCongr hc).injective (hEq₁.trans hEq₂.symm)
            exact Finset.disjoint_left.mp
              (S.pairwise_disjoint fun h ↦ hne (e.symm.injective h)) hx₁' (hxEq ▸ hx₂')
        mem_exists := fun y ↦ by
          obtain ⟨p, hp⟩ := S.mem_exists ((finCongr hc).symm y)
          refine ⟨e p, Finset.mem_map.mpr ⟨(finCongr hc).symm y, ?_, by simp⟩⟩
          change (finCongr hc).symm y ∈ S.toFun (e.symm (e p))
          simpa only [OrderIso.symm_apply_apply, toFun_apply] using hp
        max_lt_min := fun q₁ q₂ hlt ↦
          max'_lt_min'_of_forall _ _ fun x hx y hy ↦ by
            rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
            exact Fin.lt_def.mpr (Fin.lt_def.mp
              (S.lt_of_mem_of_lt hx' hy' (e.symm.lt_iff_lt.mpr hlt))) }
    invFun := fun S ↦
      { toFun := fun p ↦ (S (e p)).map (finCongr hc.symm).toEmbedding
        nonempty_apply := fun p ↦ (S.nonempty_apply (e p)).map
        pairwise_disjoint := fun p₁ p₂ hne ↦
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            rcases Finset.mem_map.mp hx₁ with ⟨x₁, hx₁', hEq₁⟩
            rcases Finset.mem_map.mp hx₂ with ⟨x₂, hx₂', hEq₂⟩
            have hxEq : x₁ = x₂ := (finCongr hc.symm).injective (hEq₁.trans hEq₂.symm)
            exact Finset.disjoint_left.mp
              (S.pairwise_disjoint fun h ↦ hne (e.injective h)) hx₁' (hxEq ▸ hx₂')
        mem_exists := fun x ↦ by
          obtain ⟨q, hq⟩ := S.mem_exists (finCongr hc x)
          refine ⟨e.symm q, Finset.mem_map.mpr ⟨finCongr hc x, ?_, by simp⟩⟩
          change finCongr hc x ∈ S.toFun (e (e.symm q))
          simpa only [OrderIso.apply_symm_apply, toFun_apply] using hq
        max_lt_min := fun p₁ p₂ hlt ↦
          max'_lt_min'_of_forall _ _ fun x hx y hy ↦ by
            rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
            exact Fin.lt_def.mpr (Fin.lt_def.mp
              (S.lt_of_mem_of_lt hx' hy' (e.lt_iff_lt.mpr hlt))) }
    left_inv := fun S ↦ by
      refine ext fun p ↦ Finset.ext fun x ↦ ?_
      change x ∈ Finset.map _ (Finset.map _ (S (e.symm (e p)))) ↔ x ∈ S p
      simp only [OrderIso.symm_apply_apply, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx ↦ ⟨finCongr hc x, ⟨x, hx, rfl⟩, by simp⟩⟩
    right_inv := fun S ↦ by
      refine ext fun q ↦ Finset.ext fun y ↦ ?_
      change y ∈ Finset.map _ (Finset.map _ (S (e (e.symm q)))) ↔ y ∈ S q
      simp only [OrderIso.apply_symm_apply, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy ↦ ⟨(finCongr hc).symm y, ⟨y, hy, rfl⟩, by simp⟩⟩ }

@[simp]
theorem orderIsoEquiv_apply (e : P ≃o Q) (k : ℕ) (S : SetValuedLinearExtension P k) (q : Q) :
    orderIsoEquiv e k S q =
      (S (e.symm q)).map
        (finCongr (congrArg (· + k) (Fintype.card_congr e.toEquiv))).toEmbedding :=
  (rfl)

@[simp]
theorem orderIsoEquiv_symm_apply (e : P ≃o Q) (k : ℕ) (S : SetValuedLinearExtension Q k) (p : P) :
    (orderIsoEquiv e k).symm S p =
      (S (e p)).map
        (finCongr (congrArg (· + k) (Fintype.card_congr e.toEquiv)).symm).toEmbedding :=
  (rfl)

@[simp]
theorem cellOf_orderIsoEquiv (e : P ≃o Q) (k : ℕ) (S : SetValuedLinearExtension P k)
    (y : Fin (Fintype.card Q + k)) :
    (orderIsoEquiv e k S).cellOf y =
      e (S.cellOf (finCongr (congrArg (· + k) (Fintype.card_congr e.toEquiv)).symm y)) := by
  rw [← mem_iff_cellOf_eq]
  change y ∈ Finset.map _ (S (e.symm (e _)))
  rw [OrderIso.symm_apply_apply, Finset.mem_map]
  exact ⟨_, S.mem_cellOf _, by simp⟩

end OrderIso

end SetValuedLinearExtension

/-! ### Compatible poset triples -/

/-- A compatible triple $(T, \overline{t}, \overline{p})$ for a finite poset $P$ of size $n$ and
$k$ extra entries: a linear extension $T : \mathrm{Fin}\,n \simeq P$, a weakly increasing tuple of
thresholds $0 < t_1 \le \dots \le t_k \le n$, and a tuple of elements $p_i \in P$ maximal in the
initial order ideal $\{p \in P \mid T^{-1}(p) < t_i\}$. -/
@[ext]
structure SetValuedLinTriple (P : Type*) [PartialOrder P] [Fintype P] (n k : ℕ) where
  /-- The underlying ordinary linear extension $T : \mathrm{Fin}\,n \simeq P$. -/
  linExt : Fin n ≃ P
  /-- Proof that `linExt` is a linear extension of $P$. -/
  isLinearExtension : linExt.IsLinearExtension
  /-- The weakly increasing threshold sequence $\overline{t} : \mathrm{Fin}\,k \to \mathbb{N}$. -/
  thresholds : Fin k → ℕ
  /-- Every threshold is strictly positive ($0 < t_i$). -/
  thresholds_pos : ∀ i : Fin k, 0 < thresholds i
  /-- Every threshold is bounded above by $n$ ($t_i \le n$). -/
  thresholds_le : ∀ i : Fin k, thresholds i ≤ n
  /-- The threshold sequence is weakly increasing ($t_1 \le \dots \le t_k$). -/
  thresholds_mono : Monotone thresholds
  /-- The sequence of maximal elements $\overline{p} : \mathrm{Fin}\,k \to P$. -/
  cells : Fin k → P
  /-- For each $i$, `cells i` is maximal in $\{p \in P \mid (T^{-1}(p)).\mathrm{val} < t_i\}$. -/
  cells_maximal : ∀ i : Fin k,
    Maximal (fun p : P ↦ (linExt.symm p).val < thresholds i) (cells i)

namespace SetValuedLinTriple

/-- `SetValuedLinTriple P n k` is finite whenever $P$ is a `Fintype`. -/
noncomputable instance instFintype (P : Type*) [PartialOrder P] [Fintype P] (n k : ℕ) :
    Fintype (SetValuedLinTriple P n k) := by
  classical
  refine Fintype.ofInjective
    (fun X : SetValuedLinTriple P n k ↦
      (X.linExt,
       (fun i : Fin k ↦ (⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩ : Fin (n + 1))),
       X.cells)) ?_
  intro X Y h
  rcases Prod.mk.inj h with ⟨hlin, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hthr, hcells⟩
  ext1
  · exact hlin
  · funext i
    exact congrArg Fin.val (congrFun hthr i)
  · exact hcells

end SetValuedLinTriple

end Papers.arxiv_2410_04860
