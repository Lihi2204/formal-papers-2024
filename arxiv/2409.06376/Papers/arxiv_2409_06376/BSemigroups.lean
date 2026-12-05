module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Rosales, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A computational approach to the study of finite-complement submonids of an
   affine cone", arXiv:2409.06376, https://arxiv.org/abs/2409.06376. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.ConeSemigroup.MonomialInvariants

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# $\mathcal{B}$-Semigroups, Their Rooted Tree, and Genus Bounds

This module formalizes Section 2 of Rosales, Tapia-Ramos, and Vigneron-Tenorio,
*A computational approach to the study of finite-complement submonids of an affine cone*
(`arXiv:2409.06376`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_06376.boxClosure`, `Papers.arxiv_2409_06376.IsBSemigroup`,
  `Papers.arxiv_2409_06376.bSemigroupsWithFb`,
  `Papers.arxiv_2409_06376.bSemigroupsWithFbGenus`,
  `Papers.arxiv_2409_06376.bSemigroupsWithGenus`,
  `Papers.arxiv_2409_06376.bFrobeniusSetOfGenus`: box closure $\mathcal{O}(S)$,
  $\mathcal{B}$-semigroups, and fixed-invariant families.
- `Papers.arxiv_2409_06376.bRoot`, `Papers.arxiv_2409_06376.alphaElem`,
  `Papers.arxiv_2409_06376.bTreeEdge`, `Papers.arxiv_2409_06376.bTreeParent`,
  `Papers.arxiv_2409_06376.IsDirectedPath`, `Papers.arxiv_2409_06376.thm_tree`: root
  semigroup, minimal nonzero box element $\alpha(S)$, directed tree structure, and Theorem `tree`.
- `Papers.arxiv_2409_06376.algBFrChildren`, `Papers.arxiv_2409_06376.algBFrLevel`,
  `Papers.arxiv_2409_06376.algComputeBFr`,
  `Papers.arxiv_2409_06376.algBFrLevel_eq_bSemigroupsWithFbGenus`,
  `Papers.arxiv_2409_06376.thm_algComputeBFr_eq`: breadth-first level algorithm (`AlgcomputeCFr`)
  and exact level-genus correspondence.
- `Papers.arxiv_2409_06376.prop_cotaBsemig`,
  `Papers.arxiv_2409_06376.coro_cotaBsemig_orthant`,
  `Papers.arxiv_2409_06376.bFrobeniusSetOfGenus_eq`,
  `Papers.arxiv_2409_06376.bSemigroupGenusStrictMonoConjecture`: non-emptiness bounds
  (`cotaBsemig`), orthant corollary, Frobenius set $\mathcal{F}_\mathfrak{B}(g)$, and the open
  genus strict-monotonicity conjecture.
-/

public section

namespace Papers.arxiv_2409_06376

open ConeSemigroup

section BoxClosureAndBSemigroups

variable {p : ℕ}

/-- The *box closure* `boxClosure C S f = (S ∩ C) ∪ (C \ coneBox C f)` of a submonoid `S`
relative to an ambient submonoid `C` and element `f`. When `S ≤ C`, this equals
`S ∪ (C \ coneBox C f)`. -/
noncomputable def boxClosure (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    AddSubmonoid (Fin p →₀ ℕ) where
  carrier :=
    ((S ⊓ C : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ)) ∪
      ((C : Set (Fin p →₀ ℕ)) \ coneBox C f)
  zero_mem' := Or.inl (S ⊓ C).zero_mem
  add_mem' {a b} ha hb := by
    rcases ha with ⟨haS, haC⟩ | ⟨haC, haB⟩
    · rcases hb with ⟨hbS, hbC⟩ | ⟨hbC, hbB⟩
      · exact Or.inl ⟨S.add_mem haS hbS, C.add_mem haC hbC⟩
      · refine Or.inr ⟨C.add_mem haC hbC, fun hab ↦ hbB ⟨hbC, ?_⟩⟩
        obtain ⟨z, hzC, hzab⟩ := hab.2
        exact ⟨a + z, C.add_mem haC hzC, by rw [← add_assoc, add_comm b a, hzab]⟩
    · rcases hb with ⟨_, hbC⟩ | ⟨hbC, _⟩
      · refine Or.inr ⟨C.add_mem haC hbC, fun hab ↦ haB ⟨haC, ?_⟩⟩
        obtain ⟨z, hzC, hzab⟩ := hab.2
        exact ⟨b + z, C.add_mem hbC hzC, by rw [← add_assoc, hzab]⟩
      · refine Or.inr ⟨C.add_mem haC hbC, fun hab ↦ haB ⟨haC, ?_⟩⟩
        obtain ⟨z, hzC, hzab⟩ := hab.2
        exact ⟨b + z, C.add_mem hbC hzC, by rw [← add_assoc, hzab]⟩

/-- Explicit set-level description of `boxClosure`. -/
theorem boxClosure_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    (boxClosure C S f : Set (Fin p →₀ ℕ)) =
      ((S ⊓ C : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ)) ∪
        ((C : Set (Fin p →₀ ℕ)) \ coneBox C f) := by rfl

/-- Membership characterization for `boxClosure`. -/
@[simp]
theorem mem_boxClosure {C S : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ} :
    x ∈ boxClosure C S f ↔ x ∈ C ∧ (x ∈ S ∨ ¬ coneLe C x f) := by
  change x ∈ ((S ⊓ C : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ)) ∪
    ((C : Set (Fin p →₀ ℕ)) \ coneBox C f) ↔ _
  simp only [Set.mem_union, SetLike.mem_coe, AddSubmonoid.mem_inf, Set.mem_sdiff, mem_coneBox]
  tauto

/-- Simplified membership characterization for `boxClosure` when `S ≤ C`. -/
theorem mem_boxClosure_of_le {C S : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C)
    {f x : Fin p →₀ ℕ} :
    x ∈ boxClosure C S f ↔ x ∈ S ∨ (x ∈ C ∧ ¬ coneLe C x f) := by
  rw [mem_boxClosure]
  exact ⟨fun ⟨hxC, h⟩ ↦ h.elim Or.inl fun hnc ↦ Or.inr ⟨hxC, hnc⟩,
    fun h ↦ h.elim (fun hxS ↦ ⟨hSC hxS, Or.inl hxS⟩) fun ⟨hxC, hnc⟩ ↦ ⟨hxC, Or.inr hnc⟩⟩

/-- Every box closure `boxClosure C S f` is contained in `C`. -/
theorem boxClosure_le_cone (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    boxClosure C S f ≤ C := fun _ hx ↦ (mem_boxClosure.mp hx).1

/-- When `S ≤ C`, `S` is contained in `boxClosure C S f`. -/
theorem le_boxClosure {C S : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C) (f : Fin p →₀ ℕ) :
    S ≤ boxClosure C S f := fun _ hx ↦ mem_boxClosure.mpr ⟨hSC hx, Or.inl hx⟩

/-- Box closure is idempotent. -/
@[simp]
theorem boxClosure_idem (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    boxClosure C (boxClosure C S f) f = boxClosure C S f := by
  ext x; simp only [mem_boxClosure]; tauto

/-- The gaps of `boxClosure C S f` in `C` are the gaps of `S` lying inside `coneBox C f`. -/
theorem gaps_boxClosure (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    gaps C (boxClosure C S f) = gaps C S ∩ coneBox C f := by
  ext x; simp only [mem_gaps, mem_boxClosure, Set.mem_inter_iff, mem_coneBox]; tauto

/-- Every box closure `boxClosure C S f` is a `C`-semigroup. -/
theorem isConeSemigroup_boxClosure (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    IsConeSemigroup C (boxClosure C S f) := by
  refine ⟨boxClosure_le_cone C S f, ?_⟩
  change (gaps C (boxClosure C S f)).Finite
  rw [gaps_boxClosure]
  exact (finite_coneBox C f).inter_of_right _

/-- If `S` has Frobenius element `f` for `m`, then `boxClosure C S f` has a Frobenius element. -/
theorem hasFrobenius_boxClosure {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hF : HasFrobenius C S) (hf : frobenius C S m = f) :
    HasFrobenius C (boxClosure C S f) :=
  (hasFrobenius_def C (boxClosure C S f)).mpr
    ⟨isConeSemigroup_boxClosure C S f,
      ⟨f, by rw [gaps_boxClosure]; exact ⟨hf ▸ frobenius_mem_gaps hF,
        self_mem_coneBox (hf ▸ frobenius_mem_cone hF)⟩⟩⟩

/-- If `S` has Frobenius element `f` for `m`, then `boxClosure C S f` also has Frobenius `f`. -/
theorem frobenius_boxClosure {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hF : HasFrobenius C S) (hf : frobenius C S m = f) :
    frobenius C (boxClosure C S f) m = f := by
  refine (frobenius_eq_iff (hasFrobenius_boxClosure hF hf)).mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [gaps_boxClosure]
    exact ⟨hf ▸ frobenius_mem_gaps hF, self_mem_coneBox (hf ▸ frobenius_mem_cone hF)⟩
  · rw [gaps_boxClosure] at hx
    exact coneLe_imp_toSyn_le m hx.2.2

/-- A `C`-semigroup `S` with a Frobenius element is a *$\mathcal{B}$-semigroup* for `m` if it
equals its own box closure relative to its Frobenius element. -/
def IsBSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) : Prop :=
  HasFrobenius C S ∧ boxClosure C S (frobenius C S m) = S

/-- Explicit unfolding of `IsBSemigroup`. -/
theorem isBSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    IsBSemigroup C S m ↔ HasFrobenius C S ∧ boxClosure C S (frobenius C S m) = S := by rfl

/-- Every `B`-semigroup has a Frobenius element relative to `C`. -/
theorem IsBSemigroup.hasFrobenius {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : IsBSemigroup C S m) : HasFrobenius C S := h.1

/-- Every `B`-semigroup is a `C`-semigroup. -/
theorem IsBSemigroup.isConeSemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : IsBSemigroup C S m) : IsConeSemigroup C S := h.1.isConeSemigroup

/-- A proper `C`-semigroup `S` is a `B`-semigroup for `m` if and only if all of its gaps lie in
`coneBox C (frobenius C S m)`. -/
theorem isBSemigroup_iff_gaps_subset_coneBox {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    IsBSemigroup C S m ↔ gaps C S ⊆ coneBox C (frobenius C S m) := by
  rw [isBSemigroup_def]
  refine ⟨fun ⟨_, heq⟩ x hx ↦ ?_, fun hsub ↦ ⟨hF, ?_⟩⟩
  · rw [← heq, gaps_boxClosure] at hx; exact hx.2
  · apply le_antisymm _ (le_boxClosure hF.isConeSemigroup.le _)
    intro x hx
    rw [mem_boxClosure] at hx
    rcases hx with ⟨hxC, hxS | hnc⟩
    · exact hxS
    · by_contra hxnot
      exact hnc (hsub ⟨hxC, hxnot⟩).2

/-- The box closure of any proper `C`-semigroup at its Frobenius element is a `B`-semigroup. -/
theorem isBSemigroup_boxClosure {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) : IsBSemigroup C (boxClosure C S (frobenius C S m)) m := by
  refine ⟨hasFrobenius_boxClosure hF rfl, ?_⟩
  rw [frobenius_boxClosure hF rfl, boxClosure_idem]

/-- For nonzero `f ∈ C`, the extremal irreducible semigroup `irreducibleDelta C m f` is a
`B`-semigroup. -/
theorem isBSemigroup_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    IsBSemigroup C (irreducibleDelta C m f) m := by
  have hF := hasFrobenius_irreducibleDelta (C := C) (m := m) hfC hf0
  rw [isBSemigroup_iff_gaps_subset_coneBox hF, frobenius_irreducibleDelta hfC hf0]
  exact gaps_irreducibleDelta_subset_coneBox hfC hf0

/-- The set of `B`-semigroups in `C` with fixed Frobenius element `f` for `m`. -/
def bSemigroupsWithFb (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | IsBSemigroup C S m ∧ frobenius C S m = f}

/-- Explicit unfolding of `bSemigroupsWithFb`. -/
theorem bSemigroupsWithFb_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    bSemigroupsWithFb C m f = {S | IsBSemigroup C S m ∧ frobenius C S m = f} := by rfl

/-- Membership characterization for `bSemigroupsWithFb`. -/
@[simp]
theorem mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} :
    S ∈ bSemigroupsWithFb C m f ↔ IsBSemigroup C S m ∧ frobenius C S m = f := by rfl

/-- The set of `B`-semigroups in `C` with fixed Frobenius element `f` and genus `g`. -/
def bSemigroupsWithFbGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | S ∈ bSemigroupsWithFb C m f ∧ genus C S = g}

/-- Explicit unfolding of `bSemigroupsWithFbGenus`. -/
theorem bSemigroupsWithFbGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) :
    bSemigroupsWithFbGenus C m f g = {S | S ∈ bSemigroupsWithFb C m f ∧ genus C S = g} := by rfl

/-- Membership characterization for `bSemigroupsWithFbGenus`. -/
@[simp]
theorem mem_bSemigroupsWithFbGenus {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {g : ℕ} :
    S ∈ bSemigroupsWithFbGenus C m f g ↔
      (IsBSemigroup C S m ∧ frobenius C S m = f) ∧ genus C S = g := by rfl

/-- The set of all `B`-semigroups in `C` of genus `g` for `m`. -/
def bSemigroupsWithGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | IsBSemigroup C S m ∧ genus C S = g}

/-- Explicit unfolding of `bSemigroupsWithGenus`. -/
theorem bSemigroupsWithGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) :
    bSemigroupsWithGenus C m g = {S | IsBSemigroup C S m ∧ genus C S = g} := by rfl

/-- Membership characterization for `bSemigroupsWithGenus`. -/
@[simp]
theorem mem_bSemigroupsWithGenus {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {g : ℕ} :
    S ∈ bSemigroupsWithGenus C m g ↔ IsBSemigroup C S m ∧ genus C S = g := by rfl

/-- The set of Frobenius elements realized by `B`-semigroups in `C` of genus `g`. -/
def bFrobeniusSetOfGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) : Set (Fin p →₀ ℕ) :=
  {f | ∃ S ∈ bSemigroupsWithGenus C m g, frobenius C S m = f}

/-- Explicit unfolding of `bFrobeniusSetOfGenus`. -/
theorem bFrobeniusSetOfGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) :
    bFrobeniusSetOfGenus C m g = {f | ∃ S ∈ bSemigroupsWithGenus C m g, frobenius C S m = f} := by
  rfl

/-- Membership characterization for `bFrobeniusSetOfGenus`. -/
@[simp]
theorem mem_bFrobeniusSetOfGenus {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {g : ℕ} {f : Fin p →₀ ℕ} :
    f ∈ bFrobeniusSetOfGenus C m g ↔
      ∃ S, (IsBSemigroup C S m ∧ genus C S = g) ∧ frobenius C S m = f := by rfl

private lemma mem_cone_of_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    f ∈ C :=
  hS.2 ▸ frobenius_mem_cone hS.1.hasFrobenius

private lemma ne_zero_of_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    f ≠ 0 :=
  hS.2 ▸ frobenius_ne_zero hS.1.hasFrobenius

private lemma gaps_subset_coneBox_of_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    gaps C S ⊆ coneBox C f :=
  hS.2 ▸ (isBSemigroup_iff_gaps_subset_coneBox hS.1.hasFrobenius).mp hS.1

private lemma mem_gaps_of_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    f ∈ gaps C S :=
  hS.2 ▸ frobenius_mem_gaps hS.1.hasFrobenius

end BoxClosureAndBSemigroups

section RootAlphaAndTree

variable {p : ℕ}

/-- The root `B`-semigroup `(C \ coneBox C f) ∪ {0}` with Frobenius element `f`. -/
noncomputable def bRoot (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    AddSubmonoid (Fin p →₀ ℕ) :=
  boxClosure C ⊥ f

/-- Explicit unfolding of `bRoot`. -/
theorem bRoot_def (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    bRoot C f = boxClosure C ⊥ f := by rfl

/-- Membership characterization for `bRoot`. -/
@[simp]
theorem mem_bRoot {C : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ} :
    x ∈ bRoot C f ↔ x = 0 ∨ (x ∈ C ∧ ¬ coneLe C x f) := by
  rw [bRoot_def, mem_boxClosure, AddSubmonoid.mem_bot]
  exact ⟨fun ⟨hxC, h⟩ ↦ h.elim Or.inl fun hnc ↦ Or.inr ⟨hxC, hnc⟩,
    fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ C.zero_mem, Or.inl h0⟩) fun ⟨hxC, hnc⟩ ↦ ⟨hxC, Or.inr hnc⟩⟩

/-- `bRoot C f` is contained in `C`. -/
theorem bRoot_le_cone (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) : bRoot C f ≤ C :=
  boxClosure_le_cone C ⊥ f

/-- `bRoot C f` is always a `C`-semigroup. -/
theorem isConeSemigroup_bRoot (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    IsConeSemigroup C (bRoot C f) :=
  isConeSemigroup_boxClosure C ⊥ f

/-- The gap set of `bRoot C f` in `C` equals `coneBox C f \ {0}`. -/
theorem gaps_bRoot (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    gaps C (bRoot C f) = coneBox C f \ {0} := by
  ext x; simp only [mem_gaps, mem_bRoot, Set.mem_sdiff, mem_coneBox, Set.mem_singleton_iff]
  tauto

/-- For `f ∈ C`, the genus of `bRoot C f` equals `(coneBox C f).ncard - 1`. -/
theorem genus_bRoot {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ} (hfC : f ∈ C) :
    genus C (bRoot C f) = (coneBox C f).ncard - 1 := by
  have hins : insert (0 : Fin p →₀ ℕ) (coneBox C f \ {0}) = coneBox C f := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_mem_coneBox hfC) And.left, fun hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hx0⟩
  have hcard : (coneBox C f \ {0}).ncard + 1 = (coneBox C f).ncard := by
    rw [← Set.ncard_insert_of_notMem (a := (0 : Fin p →₀ ℕ)) (s := coneBox C f \ {0}) (by simp)
      (finite_coneBox C f).sdiff, hins]
  rw [genus_def, gaps_bRoot]
  omega

/-- For nonzero `f ∈ C`, `bRoot C f` belongs to `bSemigroupsWithFb C m f`. -/
theorem bRoot_mem_bSemigroupsWithFb {C : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    bRoot C f ∈ bSemigroupsWithFb C m f := by
  have hf_gap : f ∈ gaps C (bRoot C f) := by
    rw [gaps_bRoot]; exact ⟨self_mem_coneBox hfC, hf0⟩
  have hF : HasFrobenius C (bRoot C f) :=
    (hasFrobenius_def C (bRoot C f)).mpr ⟨isConeSemigroup_bRoot C f, ⟨f, hf_gap⟩⟩
  have hfr : frobenius C (bRoot C f) m = f := by
    refine (frobenius_eq_iff hF).mpr ⟨hf_gap, fun x hx ↦ ?_⟩
    rw [gaps_bRoot] at hx
    exact coneLe_imp_toSyn_le m hx.1.2
  refine ⟨(isBSemigroup_iff_gaps_subset_coneBox hF).mpr ?_, hfr⟩
  rw [hfr, gaps_bRoot]
  exact Set.sdiff_subset

/-- `bRoot C f` is the minimum element of `bSemigroupsWithFb C m f` under inclusion. -/
theorem bRoot_le_of_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    bRoot C f ≤ S := by
  intro x hx
  rw [mem_bRoot] at hx
  rcases hx with rfl | ⟨hxC, hnc⟩
  · exact S.zero_mem
  · by_contra hxS
    exact hnc (gaps_subset_coneBox_of_mem_bSemigroupsWithFb hS ⟨hxC, hxS⟩).2

private lemma genus_le_genus_bRoot {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    genus C S ≤ genus C (bRoot C f) := by
  rw [genus_def, genus_def]
  refine Set.ncard_le_ncard (fun x ⟨hxC, hxS⟩ ↦ ⟨hxC, fun hxR ↦ hxS ?_⟩)
    (isConeSemigroup_bRoot C f).finite_gaps
  exact bRoot_le_of_mem_bSemigroupsWithFb hS hxR

private lemma eq_bRoot_of_genus_eq {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hg : genus C S = genus C (bRoot C f)) : S = bRoot C f := by
  have hsub : gaps C S ⊆ gaps C (bRoot C f) :=
    fun _ hx ↦ ⟨hx.1, fun hxR ↦ hx.2 (bRoot_le_of_mem_bSemigroupsWithFb hS hxR)⟩
  have hgaps : gaps C S = gaps C (bRoot C f) :=
    Set.eq_of_subset_of_ncard_le hsub (by simpa [genus_def] using hg.ge)
      (isConeSemigroup_bRoot C f).finite_gaps
  refine le_antisymm ?_ (bRoot_le_of_mem_bSemigroupsWithFb hS)
  intro x hxS
  have hxC : x ∈ C := hS.1.isConeSemigroup.le hxS
  by_contra hxR
  have hxG : x ∈ gaps C (bRoot C f) := ⟨hxC, hxR⟩
  rw [← hgaps] at hxG
  exact hxG.2 hxS

private noncomputable def minAlphaSet (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p))
    (hne : (m.toSyn ''
      {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}).Nonempty) :
    Fin p →₀ ℕ :=
  m.toSyn.symm (WellFounded.min wellFounded_lt _ hne)

private lemma minAlphaSet_spec (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (hne : (m.toSyn ''
      {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}).Nonempty) :
    minAlphaSet C S m hne ∈ S ∧ minAlphaSet C S m hne ≠ 0 ∧
      minAlphaSet C S m hne ∈ coneBox C (frobenius C S m) ∧
      ∀ y ∈ S, y ≠ 0 → y ∈ coneBox C (frobenius C S m) →
        m.toSyn (minAlphaSet C S m hne) ≤ m.toSyn y := by
  obtain ⟨g, ⟨hgS, hg0, hgB⟩, hgm⟩ := WellFounded.min_mem wellFounded_lt _ hne
  have hEq : minAlphaSet C S m hne = g := by
    dsimp only [minAlphaSet]; rw [← hgm, AddEquiv.symm_apply_apply]
  refine ⟨hEq ▸ hgS, hEq ▸ hg0, hEq ▸ hgB, fun y hyS hy0 hyB ↦ ?_⟩
  dsimp only [minAlphaSet]; rw [AddEquiv.apply_symm_apply]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ (by exact ⟨y, ⟨hyS, hy0, hyB⟩, rfl⟩))

/-- The minimum nonzero element of `S` in `coneBox C (frobenius C S m)` under `m`, defaulting to
`frobenius C S m` when `S ∩ coneBox C (frobenius C S m) = {0}`. -/
noncomputable def alphaElem (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    Fin p →₀ ℕ :=
  @dite _
    ({x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty)
    (Classical.propDecidable _)
    (fun hne ↦ minAlphaSet C S m (hne.image m.toSyn))
    (fun _ ↦ frobenius C S m)

private lemma alphaElem_nonempty_iff_ne_bRoot {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty ↔
      S ≠ bRoot C f := by
  rw [hS.2]
  constructor
  · rintro ⟨x, hxS, hx0, hxB⟩ rfl
    rw [mem_bRoot] at hxS
    rcases hxS with rfl | ⟨-, hnc⟩
    · exact hx0 rfl
    · exact hnc hxB.2
  · intro hne
    by_contra hemp
    apply hne
    refine le_antisymm ?_ (bRoot_le_of_mem_bSemigroupsWithFb hS)
    intro x hxS
    by_cases hx0 : x = 0
    · exact mem_bRoot.mpr (Or.inl hx0)
    · have hxnotB : x ∉ coneBox C f := fun hxB ↦ hemp ⟨x, hxS, hx0, hxB⟩
      have hxC : x ∈ C := hS.1.isConeSemigroup.le hxS
      exact mem_bRoot.mpr (Or.inr ⟨hxC, fun hcone ↦ hxnotB ⟨hxC, hcone⟩⟩)

private lemma alphaElem_eq_minAlphaSet {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)}
    (hne : {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty) :
    alphaElem C S m = minAlphaSet C S m (hne.image m.toSyn) := by
  rw [alphaElem]; split_ifs; rfl

private lemma alphaElem_eq_frobenius_of_empty {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)}
    (hemp : ¬ {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty) :
    alphaElem C S m = frobenius C S m := by
  rw [alphaElem]; split_ifs; rfl

/-- For `S ∈ bSemigroupsWithFb C m f`, `alphaElem C S m = f` if and only if `S = bRoot C f`. -/
theorem alphaElem_eq_frobenius_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    alphaElem C S m = f ↔ S = bRoot C f := by
  constructor
  · intro hα
    by_contra hne
    have hnon :
        {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty :=
      (alphaElem_nonempty_iff_ne_bRoot hS).mpr hne
    have hmem : alphaElem C S m ∈ S := by
      rw [alphaElem_eq_minAlphaSet hnon]; exact (minAlphaSet_spec C S m _).1
    rw [hα] at hmem
    exact (mem_gaps_of_mem_bSemigroupsWithFb hS).2 hmem
  · intro heq
    have hemp :
        ¬ {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty := by
      rw [alphaElem_nonempty_iff_ne_bRoot hS]; exact not_not.mpr heq
    rw [alphaElem_eq_frobenius_of_empty hemp, hS.2]

/-- Specification of `alphaElem C S m` when `S ∈ bSemigroupsWithFb C m f` and `S ≠ bRoot C f`. -/
theorem alphaElem_mem_box_of_ne_bRoot {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hne : S ≠ bRoot C f) :
    alphaElem C S m ∈ S ∧ alphaElem C S m ≠ 0 ∧ alphaElem C S m ∈ coneBox C f ∧
      m.toSyn (alphaElem C S m) < m.toSyn f ∧
      ∀ y ∈ S, y ≠ 0 → y ∈ coneBox C f → m.toSyn (alphaElem C S m) ≤ m.toSyn y := by
  have hnon :
      {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0 ∧ x ∈ coneBox C (frobenius C S m)}.Nonempty :=
    (alphaElem_nonempty_iff_ne_bRoot hS).mpr hne
  have hspec := minAlphaSet_spec C S m (hnon.image m.toSyn)
  rw [← alphaElem_eq_minAlphaSet hnon, hS.2] at hspec
  have hne_f : alphaElem C S m ≠ f :=
    fun heq ↦ (mem_gaps_of_mem_bSemigroupsWithFb hS).2 (heq ▸ hspec.1)
  have hlt : m.toSyn (alphaElem C S m) < m.toSyn f :=
    lt_of_le_of_ne (coneLe_imp_toSyn_le m hspec.2.2.1.2) (mt m.toSyn.injective.eq_iff.mp hne_f)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hlt, hspec.2.2.2⟩

private lemma alphaElem_toSyn_le_frobenius {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f) :
    m.toSyn (alphaElem C S m) ≤ m.toSyn f := by
  by_cases hne : S = bRoot C f
  · rw [(alphaElem_eq_frobenius_iff hS).mpr hne]
  · exact (alphaElem_mem_box_of_ne_bRoot hS hne).2.2.2.1.le

/-- When `S ∈ bSemigroupsWithFb C m f` and `S ≠ bRoot C f`, `alphaElem C S m` is a minimal
generator of `S`. -/
theorem alphaElem_mem_msg_of_ne_bRoot {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hne : S ≠ bRoot C f) :
    alphaElem C S m ∈ msg S := by
  obtain ⟨hmem, hne0, hbox, -, hmin⟩ := alphaElem_mem_box_of_ne_bRoot hS hne
  refine ⟨hmem, hne0, fun y hy z hz hsum ↦ ?_⟩
  by_contra! hboth
  have hyB : y ∈ coneBox C f :=
    ⟨hS.1.isConeSemigroup.le hy,
      coneLe_trans ⟨z, hS.1.isConeSemigroup.le hz, hsum.symm⟩ hbox.2⟩
  have hle : m.toSyn (alphaElem C S m) ≤ m.toSyn y := hmin y hy hboth.1 hyB
  have hlt : m.toSyn y < m.toSyn (alphaElem C S m) := by
    rw [hsum, map_add]
    exact lt_add_of_pos_right _ (zero_toSyn_lt hboth.2)
  exact not_lt_of_ge hle hlt

/-- Erasing `alphaElem C S m` from `S ∈ bSemigroupsWithFb C m f \ {bRoot C f}` stays inside
`bSemigroupsWithFb C m f`. -/
theorem eraseGenerator_alphaElem_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hne : S ≠ bRoot C f) :
    eraseGenerator S (alphaElem_mem_msg_of_ne_bRoot hS hne) ∈ bSemigroupsWithFb C m f := by
  set hmsg := alphaElem_mem_msg_of_ne_bRoot hS hne
  set T := eraseGenerator S hmsg
  have hTcone : IsConeSemigroup C T := hS.1.isConeSemigroup.eraseGenerator hmsg
  have hf_gap : f ∈ gaps C T := by
    rw [gaps_eraseGenerator hS.1.isConeSemigroup.le hmsg]
    exact Set.mem_insert_of_mem _ (mem_gaps_of_mem_bSemigroupsWithFb hS)
  have hTF : HasFrobenius C T := (hasFrobenius_def C T).mpr ⟨hTcone, ⟨f, hf_gap⟩⟩
  have hlt : m.toSyn (alphaElem C S m) < m.toSyn (frobenius C S m) := by
    rw [hS.2]; exact (alphaElem_mem_box_of_ne_bRoot hS hne).2.2.2.1
  have hTfr : frobenius C T m = f := by
    rw [← hS.2]
    exact frobenius_eraseGenerator hS.1.isConeSemigroup hS.1.hasFrobenius hmsg hlt
  refine ⟨(isBSemigroup_iff_gaps_subset_coneBox hTF).mpr ?_, hTfr⟩
  rw [hTfr, gaps_eraseGenerator hS.1.isConeSemigroup.le hmsg]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hxS
  · exact (alphaElem_mem_box_of_ne_bRoot hS hne).2.2.1
  · exact gaps_subset_coneBox_of_mem_bSemigroupsWithFb hS hxS

/-- Erasing `alphaElem C S m` increases genus by `1`. -/
theorem genus_eraseGenerator_alphaElem {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hne : S ≠ bRoot C f) :
    genus C (eraseGenerator S (alphaElem_mem_msg_of_ne_bRoot hS hne)) = genus C S + 1 :=
  genus_eraseGenerator hS.1.isConeSemigroup (alphaElem_mem_msg_of_ne_bRoot hS hne)

/-- Directed edge relation of the tree $G(\mathfrak{B}(\mathrm{Fb}=f))$: `(S, T)` is an edge
when `S, T ∈ bSemigroupsWithFb C m f`, `S ≠ T`, and `T = S \ {alphaElem C S m}`. -/
def bTreeEdge (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ)
    (S T : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  S ∈ bSemigroupsWithFb C m f ∧ T ∈ bSemigroupsWithFb C m f ∧ S ≠ T ∧
    (T : Set (Fin p →₀ ℕ)) = (S : Set (Fin p →₀ ℕ)) \ {alphaElem C S m}

/-- Explicit unfolding of `bTreeEdge`. -/
theorem bTreeEdge_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S T : AddSubmonoid (Fin p →₀ ℕ)) :
    bTreeEdge C m f S T ↔
      S ∈ bSemigroupsWithFb C m f ∧ T ∈ bSemigroupsWithFb C m f ∧ S ≠ T ∧
        (T : Set (Fin p →₀ ℕ)) = (S : Set (Fin p →₀ ℕ)) \ {alphaElem C S m} := by rfl

/-- The unique parent map in $G(\mathfrak{B}(\mathrm{Fb}=f))$, sending `S ≠ bRoot C f` in
`bSemigroupsWithFb C m f` to `S \ {alphaElem C S m}` and fixing all other submonoids. -/
noncomputable def bTreeParent (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) : AddSubmonoid (Fin p →₀ ℕ) :=
  @dite _ (S ∈ bSemigroupsWithFb C m f ∧ S ≠ bRoot C f) (Classical.propDecidable _)
    (fun h ↦ eraseGenerator S (alphaElem_mem_msg_of_ne_bRoot h.1 h.2))
    (fun _ ↦ S)

/-- Unfolding of `bTreeParent` on non-root vertices in `bSemigroupsWithFb C m f`. -/
theorem bTreeParent_eq_eraseGenerator {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ bSemigroupsWithFb C m f)
    (hne : S ≠ bRoot C f) :
    bTreeParent C m f S = eraseGenerator S (alphaElem_mem_msg_of_ne_bRoot hS hne) := by
  rw [bTreeParent]; split_ifs with h'; exacts [rfl, (h' ⟨hS, hne⟩).elim]

/-- `bTreeParent` fixes `bRoot C f` and any submonoid outside `bSemigroupsWithFb C m f`. -/
theorem bTreeParent_eq_self {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (h : ¬ (S ∈ bSemigroupsWithFb C m f ∧ S ≠ bRoot C f)) :
    bTreeParent C m f S = S := by
  rw [bTreeParent]; split_ifs; rfl

/-- Characterization of outgoing tree edges in terms of `bTreeParent`. -/
theorem bTreeEdge_iff_eq_bTreeParent {C S T : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} :
    bTreeEdge C m f S T ↔
      S ∈ bSemigroupsWithFb C m f ∧ S ≠ bRoot C f ∧ T = bTreeParent C m f S := by
  constructor
  · rintro ⟨hS, -, hST, hset⟩
    have hne : S ≠ bRoot C f := by
      intro heq
      apply hST
      apply SetLike.coe_injective
      rw [hset, (alphaElem_eq_frobenius_iff hS).mpr heq]
      ext x
      simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun hxS ↦ ⟨hxS, fun hxf ↦ (mem_gaps_of_mem_bSemigroupsWithFb hS).2 (hxf ▸ hxS)⟩,
        fun hx ↦ hx.1⟩
    refine ⟨hS, hne, SetLike.coe_injective ?_⟩
    rw [bTreeParent_eq_eraseGenerator hS hne, eraseGenerator_def, hset]
  · rintro ⟨hS, hne, rfl⟩
    rw [bTreeParent_eq_eraseGenerator hS hne]
    refine ⟨hS, eraseGenerator_alphaElem_mem_bSemigroupsWithFb hS hne, fun heq ↦ ?_,
      eraseGenerator_def S _⟩
    have hmem := (alphaElem_mem_box_of_ne_bRoot hS hne).1
    have hnot : alphaElem C S m ∉ eraseGenerator S (alphaElem_mem_msg_of_ne_bRoot hS hne) := by
      simp
    exact hnot (heq ▸ hmem)

/-- `IsDirectedPath E l u v` holds when `l` is a duplicate-free `E`-chain starting at `u` and
ending at `v`. -/
def IsDirectedPath {α : Type*} (E : α → α → Prop) (l : List α) (u v : α) : Prop :=
  l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain E ∧ l.Nodup

/-- Explicit unfolding of `IsDirectedPath`. -/
theorem isDirectedPath_def {α : Type*} (E : α → α → Prop) (l : List α) (u v : α) :
    IsDirectedPath E l u v ↔ l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain E ∧ l.Nodup := by
  rfl

private lemma not_bTreeEdge_bRoot {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} : ¬ ∃ T, bTreeEdge C m f (bRoot C f) T := by
  rintro ⟨T, h⟩
  rw [bTreeEdge_iff_eq_bTreeParent] at h
  exact h.2.1 rfl

private lemma directedPath_bRoot_unique {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} :
    ∀ {l₁ l₂ : List (AddSubmonoid (Fin p →₀ ℕ))} {S : AddSubmonoid (Fin p →₀ ℕ)},
      IsDirectedPath (bTreeEdge C m f) l₁ S (bRoot C f) →
      IsDirectedPath (bTreeEdge C m f) l₂ S (bRoot C f) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro _ _ h1 _
    cases h1.1
  | cons a t ih =>
    intro l₂ S h1 h2
    obtain ⟨h1_hd, h1_last, h1_ch, h1_nd⟩ := h1
    obtain ⟨h2_hd, h2_last, h2_ch, h2_nd⟩ := h2
    simp only [List.head?_cons, Option.some.injEq] at h1_hd h2_hd
    subst h1_hd
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h1_last
      subst h1_last
      cases l₂ with
      | nil => cases h2_hd
      | cons a' t' =>
        simp only [List.head?_cons, Option.some.injEq] at h2_hd
        subst h2_hd
        cases t' with
        | nil => rfl
        | cons b' _ =>
          rw [List.isChain_cons_cons] at h2_ch
          exact (not_bTreeEdge_bRoot ⟨b', h2_ch.1⟩).elim
    | cons b t' =>
      rw [List.isChain_cons_cons] at h1_ch
      have hne : a ≠ bRoot C f := fun heq ↦ not_bTreeEdge_bRoot ⟨b, heq ▸ h1_ch.1⟩
      cases l₂ with
      | nil => cases h2_hd
      | cons a' t₂ =>
        simp only [List.head?_cons, Option.some.injEq] at h2_hd
        subst h2_hd
        cases t₂ with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at h2_last
          exact (hne h2_last).elim
        | cons b' t₂' =>
          rw [List.isChain_cons_cons] at h2_ch
          have hb_eq : b = b' := by
            have h1e := bTreeEdge_iff_eq_bTreeParent.mp h1_ch.1
            have h2e := bTreeEdge_iff_eq_bTreeParent.mp h2_ch.1
            rw [h1e.2.2, h2e.2.2]
          subst hb_eq
          have hlast1 : (b :: t').getLast? = some (bRoot C f) := by
            simpa [List.getLast?_cons_cons] using h1_last
          have hlast2 : (b :: t₂').getLast? = some (bRoot C f) := by
            simpa [List.getLast?_cons_cons] using h2_last
          have ht_eq := ih
            ⟨rfl, hlast1, h1_ch.2, (List.nodup_cons.mp h1_nd).2⟩
            ⟨rfl, hlast2, h2_ch.2, (List.nodup_cons.mp h2_nd).2⟩
          exact congrArg (a' :: ·) ht_eq

private lemma exists_directedPath_bRoot_aux {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} :
    ∀ n : ℕ, ∀ S : AddSubmonoid (Fin p →₀ ℕ),
      S ∈ bSemigroupsWithFb C m f → genus C (bRoot C f) - genus C S = n →
      ∃ l, IsDirectedPath (bTreeEdge C m f) l S (bRoot C f) ∧
        ∀ x ∈ l, genus C S ≤ genus C x := by
  intro n
  induction n with
  | zero =>
    intro S hS hdiff
    have hle := genus_le_genus_bRoot hS
    have heq : S = bRoot C f := eq_bRoot_of_genus_eq hS (by omega)
    subst heq
    exact ⟨[bRoot C f], ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩,
      fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]⟩
  | succ k ih =>
    intro S hS hdiff
    have hne : S ≠ bRoot C f := by
      rintro rfl
      omega
    set T := bTreeParent C m f S
    have hTEdge : bTreeEdge C m f S T :=
      bTreeEdge_iff_eq_bTreeParent.mpr ⟨hS, hne, rfl⟩
    have hT : T ∈ bSemigroupsWithFb C m f := hTEdge.2.1
    have hTgen : genus C T = genus C S + 1 := by
      change genus C (bTreeParent C m f S) = genus C S + 1
      rw [bTreeParent_eq_eraseGenerator hS hne]
      exact genus_eraseGenerator_alphaElem hS hne
    have hleR := genus_le_genus_bRoot hT
    obtain ⟨l, ⟨hl_hd, hl_last, hl_ch, hl_nd⟩, hl_min⟩ :=
      ih T hT (by omega)
    cases l with
    | nil => cases hl_hd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hl_hd
      subst hl_hd
      have hS_notMem : S ∉ T :: t := fun hmem ↦ by
        have := hl_min S hmem
        omega
      refine ⟨S :: T :: t, ⟨rfl, ?_, List.isChain_cons_cons.mpr ⟨hTEdge, hl_ch⟩,
        List.nodup_cons.mpr ⟨hS_notMem, hl_nd⟩⟩, fun x hx ↦ ?_⟩
      · simpa [List.getLast?_cons_cons] using hl_last
      · rcases List.mem_cons.mp hx with rfl | hx_tail
        · exact le_rfl
        · exact le_trans (by omega) (hl_min x hx_tail)

private lemma bTreeEdge_children_eq {C T : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hT : T ∈ bSemigroupsWithFb C m f) :
    {S | bTreeEdge C m f S T} =
      {S | ∃ x, ∃ hx : x ∈ specialGaps C T,
        m.toSyn x < m.toSyn (alphaElem C T m) ∧ S = adjoinSpecialGap hx} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hEdge
    obtain ⟨hS, -, hST, hset⟩ := hEdge
    have hne : S ≠ bRoot C f := by
      intro heq
      have := bTreeEdge_iff_eq_bTreeParent.mp ⟨hS, hT, hST, hset⟩
      exact this.2.1 heq
    have hα_mem := (alphaElem_mem_box_of_ne_bRoot hS hne).1
    have hα_notT : alphaElem C S m ∉ T := by
      intro hm
      have hm' : alphaElem C S m ∈ (T : Set (Fin p →₀ ℕ)) := hm
      rw [hset] at hm'
      exact hm'.2 rfl
    have hα_gap : alphaElem C S m ∈ gaps C T :=
      ⟨hS.1.isConeSemigroup.le hα_mem, hα_notT⟩
    have hS_eq : (S : Set (Fin p →₀ ℕ)) = insert (alphaElem C S m) (T : Set (Fin p →₀ ℕ)) := by
      ext y
      simp only [Set.mem_insert_iff, SetLike.mem_coe]
      constructor
      · intro hyS
        by_cases hyα : y = alphaElem C S m
        · exact Or.inl hyα
        · refine Or.inr ?_
          change y ∈ (T : Set (Fin p →₀ ℕ))
          rw [hset]
          exact ⟨hyS, hyα⟩
      · rintro (rfl | hyT)
        · exact hα_mem
        · have hyT' : y ∈ (T : Set (Fin p →₀ ℕ)) := hyT
          rw [hset] at hyT'
          exact hyT'.1
    have hxSG : alphaElem C S m ∈ specialGaps C T :=
      mem_specialGaps_of_insert_submonoid hα_gap hS_eq
    have hlt : m.toSyn (alphaElem C S m) < m.toSyn (alphaElem C T m) := by
      by_cases hTR : T = bRoot C f
      · rw [(alphaElem_eq_frobenius_iff hT).mpr hTR]
        exact (alphaElem_mem_box_of_ne_bRoot hS hne).2.2.2.1
      · obtain ⟨hTα_mem, hTα_ne0, hTα_box, -, -⟩ := alphaElem_mem_box_of_ne_bRoot hT hTR
        have hTα_S : alphaElem C T m ∈ S := by
          change alphaElem C T m ∈ (S : Set (Fin p →₀ ℕ))
          rw [hS_eq]
          exact Set.mem_insert_of_mem _ hTα_mem
        have hne_α : alphaElem C S m ≠ alphaElem C T m :=
          fun heq ↦ hα_notT (heq ▸ hTα_mem)
        have hle := (alphaElem_mem_box_of_ne_bRoot hS hne).2.2.2.2 _ hTα_S hTα_ne0 hTα_box
        exact lt_of_le_of_ne hle (mt m.toSyn.injective.eq_iff.mp hne_α)
    refine ⟨alphaElem C S m, hxSG, hlt, SetLike.coe_injective ?_⟩
    rw [adjoinSpecialGap_def, hS_eq]
  · rintro ⟨x, hx, hlt, rfl⟩
    have hx_lt_f : m.toSyn x < m.toSyn f := lt_of_lt_of_le hlt (alphaElem_toSyn_le_frobenius hT)
    have hxf : x ≠ f := fun heq ↦ lt_irrefl _ (heq ▸ hx_lt_f)
    have hScone : IsConeSemigroup C (adjoinSpecialGap hx) :=
      hT.1.isConeSemigroup.adjoinSpecialGap hx
    have hf_gap : f ∈ gaps C (adjoinSpecialGap hx) := by
      rw [gaps_adjoinSpecialGap]
      exact ⟨mem_gaps_of_mem_bSemigroupsWithFb hT, hxf.symm⟩
    have hSF : HasFrobenius C (adjoinSpecialGap hx) :=
      (hasFrobenius_def C (adjoinSpecialGap hx)).mpr ⟨hScone, ⟨f, hf_gap⟩⟩
    have hSfr : frobenius C (adjoinSpecialGap hx) m = f := by
      rw [← hT.2]
      exact frobenius_adjoinSpecialGap hT.1.isConeSemigroup hT.1.hasFrobenius hx (hT.2.symm ▸ hxf)
    have hSB : adjoinSpecialGap hx ∈ bSemigroupsWithFb C m f := by
      refine ⟨(isBSemigroup_iff_gaps_subset_coneBox hSF).mpr ?_, hSfr⟩
      rw [hSfr, gaps_adjoinSpecialGap]
      exact Set.sdiff_subset.trans (gaps_subset_coneBox_of_mem_bSemigroupsWithFb hT)
    have hxB : x ∈ coneBox C f :=
      gaps_subset_coneBox_of_mem_bSemigroupsWithFb hT hx.1
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C T (h0 ▸ hx.1)
    have hSneR : adjoinSpecialGap hx ≠ bRoot C f := by
      intro heq
      have hxR : x ∈ bRoot C f := heq ▸ (mem_adjoinSpecialGap hx).mpr (Or.inl rfl)
      rw [mem_bRoot] at hxR
      rcases hxR with rfl | ⟨-, hnc⟩
      · exact hx0 rfl
      · exact hnc hxB.2
    have hα_x : alphaElem C (adjoinSpecialGap hx) m = x := by
      obtain ⟨hαS, hα0, hαB, -, hαmin⟩ := alphaElem_mem_box_of_ne_bRoot hSB hSneR
      have hle1 : m.toSyn (alphaElem C (adjoinSpecialGap hx) m) ≤ m.toSyn x :=
        hαmin x ((mem_adjoinSpecialGap hx).mpr (Or.inl rfl)) hx0 hxB
      have hle2 : m.toSyn x ≤ m.toSyn (alphaElem C (adjoinSpecialGap hx) m) := by
        rcases (mem_adjoinSpecialGap hx).mp hαS with heq | hαT
        · rw [heq]
        · by_cases hTR : T = bRoot C f
          · exfalso
            have hαR : alphaElem C (adjoinSpecialGap hx) m ∈ bRoot C f := hTR ▸ hαT
            rw [mem_bRoot] at hαR
            rcases hαR with h0 | ⟨-, hnc⟩
            · exact hα0 h0
            · exact hnc hαB.2
          · have hminT := (alphaElem_mem_box_of_ne_bRoot hT hTR).2.2.2.2
            exact hlt.le.trans (hminT _ hαT hα0 hαB)
      exact m.toSyn.injective (le_antisymm hle1 hle2)
    have hSneT : adjoinSpecialGap hx ≠ T := fun heq ↦
      hx.1.2 (heq ▸ (mem_adjoinSpecialGap hx).mpr (Or.inl rfl))
    refine ⟨hSB, hT, hSneT, ?_⟩
    rw [adjoinSpecialGap_def, hα_x]
    ext y
    simp only [Set.mem_sdiff, Set.mem_insert_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hyT ↦ ⟨Or.inr hyT, fun hyx ↦ hx.1.2 (hyx ▸ hyT)⟩, ?_⟩
    rintro ⟨rfl | hyT, hyx⟩
    · exact (hyx rfl).elim
    · exact hyT

/-- Structure theorem for the directed graph $G(\mathfrak{B}(\mathrm{Fb}=f))$: for nonzero
`f ∈ C`, every vertex in `bSemigroupsWithFb C m f` has a unique directed path to `bRoot C f`,
`bRoot C f` has no outgoing edges, and the children of every vertex `T` are obtained by adjoining
special gaps strictly smaller than `alphaElem C T m`. -/
theorem thm_tree {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    (bRoot C f ∈ bSemigroupsWithFb C m f) ∧
    (∀ S ∈ bSemigroupsWithFb C m f,
      ∃! l, IsDirectedPath (bTreeEdge C m f) l S (bRoot C f)) ∧
    (¬ ∃ T, bTreeEdge C m f (bRoot C f) T) ∧
    (∀ T ∈ bSemigroupsWithFb C m f,
      {S | bTreeEdge C m f S T} =
        {S | ∃ x, ∃ hx : x ∈ specialGaps C T,
          m.toSyn x < m.toSyn (alphaElem C T m) ∧ S = adjoinSpecialGap hx}) := by
  refine ⟨bRoot_mem_bSemigroupsWithFb m hfC hf0, fun S hS ↦ ?_, not_bTreeEdge_bRoot,
    fun _ hT ↦ bTreeEdge_children_eq hT⟩
  obtain ⟨l, hl, -⟩ :=
    exists_directedPath_bRoot_aux ((coneBox C f).ncard - 1 - genus C S) S hS
      (by rw [genus_bRoot hfC])
  exact ⟨l, hl, fun l' hl' ↦ directedPath_bRoot_unique hl' hl⟩

end RootAlphaAndTree

section AlgorithmAndBounds

variable {p : ℕ}

/-- One breadth-first expansion step in the tree-generation algorithm: all `B`-semigroups obtained
by adjoining a special gap `x ∈ specialGaps C T` strictly below `alphaElem C T m` in `m`. -/
def algBFrChildren (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (T : AddSubmonoid (Fin p →₀ ℕ)) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | ∃ x, ∃ hx : x ∈ specialGaps C T,
    m.toSyn x < m.toSyn (alphaElem C T m) ∧ S = adjoinSpecialGap hx}

/-- Explicit unfolding of `algBFrChildren`. -/
theorem algBFrChildren_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (T : AddSubmonoid (Fin p →₀ ℕ)) :
    algBFrChildren C m T = {S | ∃ x, ∃ hx : x ∈ specialGaps C T,
      m.toSyn x < m.toSyn (alphaElem C T m) ∧ S = adjoinSpecialGap hx} := by rfl

/-- Membership characterization for `algBFrChildren`. -/
theorem mem_algBFrChildren {C T S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)} :
    S ∈ algBFrChildren C m T ↔ ∃ x, ∃ hx : x ∈ specialGaps C T,
      m.toSyn x < m.toSyn (alphaElem C T m) ∧ S = adjoinSpecialGap hx := by rfl

private lemma bTreeEdge_iff_mem_algBFrChildren {C S T : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hT : T ∈ bSemigroupsWithFb C m f) :
    bTreeEdge C m f S T ↔ S ∈ algBFrChildren C m T := by
  have h := Set.ext_iff.mp (bTreeEdge_children_eq hT) S
  simpa [algBFrChildren_def, mem_algBFrChildren] using h

/-- Level `k` of the breadth-first tree generation starting from `bRoot C f`. -/
noncomputable def algBFrLevel (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : ℕ → Set (AddSubmonoid (Fin p →₀ ℕ))
  | 0 => {bRoot C f}
  | k + 1 => ⋃ T ∈ algBFrLevel C m f k, algBFrChildren C m T

/-- Level `0` of `algBFrLevel` is the singleton `{bRoot C f}`. -/
@[simp]
theorem algBFrLevel_zero (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : algBFrLevel C m f 0 = {bRoot C f} := by rfl

/-- Successor level of `algBFrLevel`. -/
@[simp]
theorem algBFrLevel_succ (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (k : ℕ) :
    algBFrLevel C m f (k + 1) = ⋃ T ∈ algBFrLevel C m f k, algBFrChildren C m T := by rfl

/-- Union of all tree levels below `(coneBox C f).ncard`, computing `bSemigroupsWithFb C m f`. -/
noncomputable def algComputeBFr (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  ⋃ k ∈ Finset.range (coneBox C f).ncard, algBFrLevel C m f k

/-- Explicit unfolding of `algComputeBFr`. -/
theorem algComputeBFr_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    algComputeBFr C m f = ⋃ k ∈ Finset.range (coneBox C f).ncard, algBFrLevel C m f k := by rfl

/-- Membership characterization for `algComputeBFr`. -/
@[simp]
theorem mem_algComputeBFr {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} :
    S ∈ algComputeBFr C m f ↔
      ∃ k < (coneBox C f).ncard, S ∈ algBFrLevel C m f k := by
  simp [algComputeBFr_def]

/-- Exact level-genus correspondence: for `k ≤ (coneBox C f).ncard - 1`, level `k` of
`algBFrLevel` equals `bSemigroupsWithFbGenus C m f ((coneBox C f).ncard - 1 - k)`. -/
theorem algBFrLevel_eq_bSemigroupsWithFbGenus {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ∀ {k : ℕ}, k ≤ (coneBox C f).ncard - 1 →
      algBFrLevel C m f k = bSemigroupsWithFbGenus C m f ((coneBox C f).ncard - 1 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [algBFrLevel_zero, Nat.sub_zero]
    ext S
    simp only [Set.mem_singleton_iff, mem_bSemigroupsWithFbGenus]
    refine ⟨fun hS ↦ hS ▸ ⟨bRoot_mem_bSemigroupsWithFb m hfC hf0, genus_bRoot hfC⟩, ?_⟩
    rintro ⟨hS, hgen⟩
    exact eq_bRoot_of_genus_eq hS (hgen.trans (genus_bRoot hfC).symm)
  | succ k ih =>
    intro hk
    rw [algBFrLevel_succ, ih (Nat.le_of_succ_le hk)]
    ext S
    simp only [Set.mem_iUnion, mem_bSemigroupsWithFbGenus, exists_prop]
    constructor
    · rintro ⟨T, ⟨hT, hTgen⟩, hST⟩
      have hEdge : bTreeEdge C m f S T := (bTreeEdge_iff_mem_algBFrChildren hT).mpr hST
      obtain ⟨hS, hne, hpar⟩ := bTreeEdge_iff_eq_bTreeParent.mp hEdge
      have hpar_gen : genus C T = genus C S + 1 := by
        rw [hpar, bTreeParent_eq_eraseGenerator hS hne]
        exact genus_eraseGenerator_alphaElem hS hne
      exact ⟨hS, by omega⟩
    · rintro ⟨hS, hSgen⟩
      have hne : S ≠ bRoot C f := by
        intro heq
        rw [heq, genus_bRoot hfC] at hSgen
        omega
      set T := bTreeParent C m f S
      have hEdge : bTreeEdge C m f S T := bTreeEdge_iff_eq_bTreeParent.mpr ⟨hS, hne, rfl⟩
      have hT : T ∈ bSemigroupsWithFb C m f := hEdge.2.1
      have hTgen : genus C T = (coneBox C f).ncard - 1 - k := by
        change genus C (bTreeParent C m f S) = _
        rw [bTreeParent_eq_eraseGenerator hS hne, genus_eraseGenerator_alphaElem hS hne]
        omega
      exact ⟨T, ⟨hT, hTgen⟩, (bTreeEdge_iff_mem_algBFrChildren hT).mp hEdge⟩

/-- Correctness of the breadth-first tree algorithm: for nonzero `f ∈ C`, `algComputeBFr C m f`
equals `bSemigroupsWithFb C m f`. -/
theorem thm_algComputeBFr_eq {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    algComputeBFr C m f = bSemigroupsWithFb C m f := by
  have hcard : 2 ≤ (coneBox C f).ncard := by
    have hpair : ({0, f} : Set (Fin p →₀ ℕ)) ⊆ coneBox C f := by
      rintro x (rfl | rfl)
      · exact zero_mem_coneBox hfC
      · exact self_mem_coneBox hfC
    rw [← Set.ncard_pair hf0.symm]
    exact Set.ncard_le_ncard hpair (finite_coneBox C f)
  ext S
  rw [mem_algComputeBFr]
  constructor
  · rintro ⟨k, hk, hkS⟩
    have hk_le : k ≤ (coneBox C f).ncard - 1 := by omega
    rw [algBFrLevel_eq_bSemigroupsWithFbGenus hfC hf0 hk_le] at hkS
    exact hkS.1
  · intro hS
    have hgen_le : genus C S ≤ (coneBox C f).ncard - 1 :=
      (genus_le_genus_bRoot hS).trans_eq (genus_bRoot hfC)
    refine ⟨(coneBox C f).ncard - 1 - genus C S, by omega, ?_⟩
    rw [algBFrLevel_eq_bSemigroupsWithFbGenus hfC hf0 (Nat.sub_le _ _)]
    exact ⟨hS, by omega⟩

private lemma bTreeParent_iterate_mem_and_genus {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hfC : f ∈ C) :
    ∀ k : ℕ, ∀ S ∈ bSemigroupsWithFb C m f,
      genus C S + k ≤ (coneBox C f).ncard - 1 →
      (bTreeParent C m f)^[k] S ∈ bSemigroupsWithFb C m f ∧
        genus C ((bTreeParent C m f)^[k] S) = genus C S + k := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    exact ⟨hS, rfl⟩
  | succ k ih =>
    intro S hS hk
    obtain ⟨hT, hTgen⟩ := ih S hS (by omega)
    set T := (bTreeParent C m f)^[k] S
    have hne : T ≠ bRoot C f := by
      intro heq
      rw [heq, genus_bRoot hfC] at hTgen
      omega
    have hEdge : bTreeEdge C m f T (bTreeParent C m f T) :=
      bTreeEdge_iff_eq_bTreeParent.mpr ⟨hT, hne, rfl⟩
    rw [Function.iterate_succ_apply']
    refine ⟨hEdge.2.1, ?_⟩
    change genus C (bTreeParent C m f T) = _
    rw [bTreeParent_eq_eraseGenerator hT hne, genus_eraseGenerator_alphaElem hT hne]
    omega

/-- Non-emptiness characterization of `bSemigroupsWithFbGenus C m f g`: for nonzero `f ∈ C` and
`0 < g`, a `B`-semigroup with Frobenius `f` and genus `g` exists if and only if
`((coneBox C f).ncard + 1) / 2 ≤ g ≤ (coneBox C f).ncard - 1`. -/
theorem prop_cotaBsemig {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {g : ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) (hg : 0 < g) :
    (bSemigroupsWithFbGenus C m f g).Nonempty ↔
      ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ (coneBox C f).ncard - 1 := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨ceil_half_coneBox_le_genus hS.1.isConeSemigroup (mem_gaps_of_mem_bSemigroupsWithFb hS),
      ?_⟩
    exact (genus_le_genus_bRoot hS).trans_eq (genus_bRoot hfC)
  · rintro ⟨hlo, hhi⟩
    set S₀ := irreducibleDelta C m f
    have hS₀ : S₀ ∈ bSemigroupsWithFb C m f :=
      ⟨isBSemigroup_irreducibleDelta hfC hf0, frobenius_irreducibleDelta hfC hf0⟩
    have hS₀_gen : genus C S₀ = ((coneBox C f).ncard + 1) / 2 :=
      genus_irreducibleDelta hfC hf0
    have hk_le : genus C S₀ + (g - genus C S₀) ≤ (coneBox C f).ncard - 1 := by omega
    obtain ⟨hiter_mem, hiter_gen⟩ :=
      bTreeParent_iterate_mem_and_genus hfC (g - genus C S₀) S₀ hS₀ hk_le
    exact ⟨(bTreeParent C m f)^[g - genus C S₀] S₀, hiter_mem, by omega⟩

/-- Specialization of `prop_cotaBsemig` to the full orthant `⊤ : AddSubmonoid (Fin p →₀ ℕ)`. -/
theorem coro_cotaBsemig_orthant {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} {g : ℕ}
    (hf0 : f ≠ 0) (hg : 0 < g) :
    (bSemigroupsWithFbGenus ⊤ m f g).Nonempty ↔
      ((∏ i : Fin p, (f i + 1)) + 1) / 2 ≤ g ∧ g < ∏ i : Fin p, (f i + 1) := by
  rw [prop_cotaBsemig (C := ⊤) trivial hf0 hg, ncard_coneBox_top]
  have hprod : 0 < ∏ i : Fin p, (f i + 1) := Finset.prod_pos fun i _ ↦ Nat.succ_pos (f i)
  omega

/-- Explicit characterization of the Frobenius set `bFrobeniusSetOfGenus C m g` for `0 < g`. -/
theorem bFrobeniusSetOfGenus_eq (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    {g : ℕ} (hg : 0 < g) :
    bFrobeniusSetOfGenus C m g =
      {f | f ∈ C ∧ ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ (coneBox C f).ncard - 1} := by
  ext f
  simp only [mem_bFrobeniusSetOfGenus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, ⟨hSB, hSgen⟩, hSfr⟩
    have hS : S ∈ bSemigroupsWithFb C m f := ⟨hSB, hSfr⟩
    have hfC : f ∈ C := mem_cone_of_mem_bSemigroupsWithFb hS
    have hf0 : f ≠ 0 := ne_zero_of_mem_bSemigroupsWithFb hS
    have hne : (bSemigroupsWithFbGenus C m f g).Nonempty := ⟨S, hS, hSgen⟩
    exact ⟨hfC, (prop_cotaBsemig hfC hf0 hg).mp hne⟩
  · rintro ⟨hfC, hlo, hhi⟩
    have hf0 : f ≠ 0 := by
      rintro rfl
      have hbox0 : coneBox C 0 = {0} := by
        ext x; simp only [mem_coneBox, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ le_antisymm (coneLe_imp_le h) (fun _ ↦ Nat.zero_le _),
          by rintro rfl; exact ⟨C.zero_mem, coneLe_refl C 0⟩⟩
      rw [hbox0, Set.ncard_singleton] at hhi
      omega
    obtain ⟨S, hS, hSgen⟩ := (prop_cotaBsemig hfC hf0 hg).mpr ⟨hlo, hhi⟩
    exact ⟨S, ⟨hS.1, hSgen⟩, hS.2⟩

/-- Decomposition of `bSemigroupsWithGenus C m g` into fixed-Frobenius fibers indexed by
`bFrobeniusSetOfGenus C m g`. -/
theorem bSemigroupsWithGenus_eq_iUnion (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (g : ℕ) :
    bSemigroupsWithGenus C m g =
      ⋃ f ∈ bFrobeniusSetOfGenus C m g, bSemigroupsWithFbGenus C m f g := by
  ext S
  simp only [mem_bSemigroupsWithGenus, Set.mem_iUnion, mem_bFrobeniusSetOfGenus,
    mem_bSemigroupsWithFbGenus, exists_prop]
  constructor
  · rintro ⟨hSB, hSgen⟩
    exact ⟨frobenius C S m, ⟨S, ⟨hSB, hSgen⟩, rfl⟩, ⟨hSB, rfl⟩, hSgen⟩
  · rintro ⟨_, -, ⟨hSB, -⟩, hSgen⟩
    exact ⟨hSB, hSgen⟩

/-- Open conjecture on strict monotonicity of `B`-semigroup counts by genus: for every nontrivial
affine integer cone `C ⊆ Fin p →₀ ℕ`, every monomial order `m`, and every positive integer `g`,
the cardinality of `bSemigroupsWithGenus C m g` is strictly less than that of
`bSemigroupsWithGenus C m (g + 1)`. This conjecture is never assumed in any proof. -/
def bSemigroupGenusStrictMonoConjecture.{u} : Prop :=
  ∀ (p : ℕ) (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C]
    (m : MonomialOrder.{0, u} (Fin p)), C ≠ ⊥ → ∀ g : ℕ, 0 < g →
      (bSemigroupsWithGenus C m g).ncard < (bSemigroupsWithGenus C m (g + 1)).ncard

/-- Explicit unfolding of `bSemigroupGenusStrictMonoConjecture`. -/
theorem bSemigroupGenusStrictMonoConjecture_def.{u} :
    bSemigroupGenusStrictMonoConjecture.{u} ↔
      ∀ (p : ℕ) (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C]
        (m : MonomialOrder.{0, u} (Fin p)), C ≠ ⊥ → ∀ g : ℕ, 0 < g →
          (bSemigroupsWithGenus C m g).ncard < (bSemigroupsWithGenus C m (g + 1)).ncard := by rfl

end AlgorithmAndBounds

section Examples

/-- Example instantiation in `Fin 2 →₀ ℕ`: for `f = (2, 2)` and `degLex`, the root `bRoot ⊤ f`
has genus `8` and `bSemigroupsWithFbGenus ⊤ degLex f g` is nonempty iff `5 ≤ g ≤ 8`. -/
theorem example_box_two_two_nonempty_iff {g : ℕ} (hg : 0 < g) :
    (bSemigroupsWithFbGenus ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) g).Nonempty ↔
      5 ≤ g ∧ g ≤ 8 := by
  have hf0 : vec2 2 2 ≠ 0 := by simp
  rw [coro_cotaBsemig_orthant hf0 hg, Fin.prod_univ_two]
  simp only [vec2_apply_zero, vec2_apply_one]
  omega

/-- Example instantiation in `Fin 2 →₀ ℕ`: `bRoot ⊤ (vec2 2 2)` is a `B`-semigroup with
Frobenius `(2, 2)` and genus `8`. -/
theorem example_bRoot_two_two :
    bRoot ⊤ (vec2 2 2) ∈
        bSemigroupsWithFb ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) ∧
      genus ⊤ (bRoot ⊤ (vec2 2 2)) = 8 := by
  refine ⟨bRoot_mem_bSemigroupsWithFb _ trivial (by simp), ?_⟩
  rw [genus_bRoot (C := ⊤) trivial, ncard_coneBox_top, Fin.prod_univ_two]
  simp

end Examples

end Papers.arxiv_2409_06376
