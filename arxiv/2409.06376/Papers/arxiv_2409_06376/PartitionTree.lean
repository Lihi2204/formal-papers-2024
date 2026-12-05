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

public import Papers.arxiv_2409_06376.FixedFrobeniusGenus
public import Papers.arxiv_2409_06376.BSemigroups

/-!
# Section 3: Partition of `\mathfrak{C}(Fb = f)` and Class Trees

This module formalizes Section 3 of Rosales, Tapia-Ramos, and
Vigneron-Tenorio, *A computational approach to the study of finite-complement submonids of an
affine cone* (`arXiv:2409.06376`), proved completely under standard Lean axioms.

## Main declarations

- `boxRel`, `boxSetoid`, `boxClass`, `boxQuotient`: the box-closure equivalence relation `~`,
  the equivalence classes `[S]`, and the quotient partition `\mathfrak{C}(Fb = f)/_\sim`.
- `prop_PropUnion_quotient`, `prop_PropUnion_disjoint`, `prop_PropUnion_inter_eq_empty`,
  `semigroupsWithFb_eq_biUnion_boxClass`: Proposition `PropUnion`, indexing the quotient by
  `bSemigroupsWithFb C m f` and decomposing `semigroupsWithFb C m f` as a disjoint union.
- `outsideBoxGaps`, `lambdaElem`, `adjoinLambda`, `lemma_adjoin_lambda`: the outside-box
  maximum gap `\lambda(S)`, special-gap adjunction `S \cup \{\lambda(S)\}`, and invariance of
  `[R]` under `adjoinLambda`.
- `classTreeEdge`, `paperClassChildrenSet`, `paperClassChildrenWithoutBoxGuard`,
  `erratum_classTree_root_empty_under_paper_formula`,
  `erratum_classTree_without_box_guard_leaves_class`, `thm_classTree`: the directed tree
  `G([R])`, two counterexamples to the unguarded children formula in the source text, and the
  repaired structure theorem for `G([R])`.
- `algClassChildren`, `algClassLevel`, `algComputeClass`, `algClassLevel_eq`,
  `thm_algComputeClass_eq`, `thm_algComputeFb_eq`: repaired Algorithm 3 (`AlgCompute[R]`) and
  exact computation of `\mathfrak{C}(Fb = f)`.
-/

public section

namespace Papers.arxiv_2409_06376

open ConeSemigroup

/-! ### Box-closure equivalence relation, classes, and Proposition `PropUnion` -/

section EquivalenceAndPartition

variable {p : ℕ}

private lemma bSemigroupsWithFb_isBSemigroup {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    IsBSemigroup C R m :=
  (mem_bSemigroupsWithFb.mp hR).1

private lemma bSemigroupsWithFb_frobenius {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    frobenius C R m = f :=
  (mem_bSemigroupsWithFb.mp hR).2

private lemma bSemigroupsWithFb_hasFrobenius {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    HasFrobenius C R :=
  (bSemigroupsWithFb_isBSemigroup hR).hasFrobenius

private lemma bSemigroupsWithFb_mem_semigroupsWithFb {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    R ∈ semigroupsWithFb C m f :=
  mem_semigroupsWithFb.mpr ⟨bSemigroupsWithFb_hasFrobenius hR, bSemigroupsWithFb_frobenius hR⟩

private lemma boxClosure_eq_of_mem_bSemigroupsWithFb {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    boxClosure C R f = R := by
  rw [← bSemigroupsWithFb_frobenius hR]
  exact ((isBSemigroup_def C R m).mp (bSemigroupsWithFb_isBSemigroup hR)).2

/-- The box-closure equivalence relation `S ~ T` on submonoids relative to `(C, f)`:
`boxClosure C S f = boxClosure C T f`. -/
def boxRel (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ)
    (S T : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  boxClosure C S f = boxClosure C T f

/-- Explicit unfolding of `boxRel`. -/
theorem boxRel_def (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ)
    (S T : AddSubmonoid (Fin p →₀ ℕ)) :
    boxRel C f S T ↔ boxClosure C S f = boxClosure C T f := by rfl

/-- For submonoids `S, T ≤ C`, `boxRel C f S T` holds if and only if `S` and `T` agree on
`coneBox C f`. -/
theorem boxRel_iff_inter_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ}
    {S T : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C) (hTC : T ≤ C) :
    boxRel C f S T ↔
      (S : Set (Fin p →₀ ℕ)) ∩ coneBox C f = (T : Set (Fin p →₀ ℕ)) ∩ coneBox C f := by
  rw [boxRel_def]
  constructor
  · intro h
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_coneBox]
    constructor
    · rintro ⟨hxS, hxC, hcone⟩
      have hx_cl : x ∈ boxClosure C T f := h ▸ le_boxClosure hSC f hxS
      rcases (mem_boxClosure_of_le hTC).mp hx_cl with hxT | ⟨-, hnc⟩
      · exact ⟨hxT, hxC, hcone⟩
      · exact (hnc hcone).elim
    · rintro ⟨hxT, hxC, hcone⟩
      have hx_cl : x ∈ boxClosure C S f := h.symm ▸ le_boxClosure hTC f hxT
      rcases (mem_boxClosure_of_le hSC).mp hx_cl with hxS | ⟨-, hnc⟩
      · exact ⟨hxS, hxC, hcone⟩
      · exact (hnc hcone).elim
  · intro h
    apply SetLike.coe_injective
    ext x
    simp only [SetLike.mem_coe, mem_boxClosure_of_le hSC, mem_boxClosure_of_le hTC]
    constructor
    · rintro (hxS | ⟨hxC, hnc⟩)
      · by_cases hcone : coneLe C x f
        · have hx_inter : x ∈ (T : Set (Fin p →₀ ℕ)) ∩ coneBox C f :=
            h ▸ ⟨hxS, hSC hxS, hcone⟩
          exact Or.inl hx_inter.1
        · exact Or.inr ⟨hSC hxS, hcone⟩
      · exact Or.inr ⟨hxC, hnc⟩
    · rintro (hxT | ⟨hxC, hnc⟩)
      · by_cases hcone : coneLe C x f
        · have hx_inter : x ∈ (S : Set (Fin p →₀ ℕ)) ∩ coneBox C f :=
            h.symm ▸ ⟨hxT, hTC hxT, hcone⟩
          exact Or.inl hx_inter.1
        · exact Or.inr ⟨hTC hxT, hcone⟩
      · exact Or.inr ⟨hxC, hnc⟩

/-- Reflexivity of `boxRel`. -/
theorem boxRel_refl (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ)
    (S : AddSubmonoid (Fin p →₀ ℕ)) : boxRel C f S S :=
  (boxRel_def C f S S).mpr rfl

/-- Symmetry of `boxRel`. -/
theorem boxRel_symm {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ}
    {S T : AddSubmonoid (Fin p →₀ ℕ)} (h : boxRel C f S T) : boxRel C f T S :=
  h.symm

/-- Transitivity of `boxRel`. -/
theorem boxRel_trans {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ}
    {S T U : AddSubmonoid (Fin p →₀ ℕ)} (h₁ : boxRel C f S T) (h₂ : boxRel C f T U) :
    boxRel C f S U :=
  h₁.trans h₂

/-- Every submonoid is `boxRel`-equivalent to its own box closure. -/
theorem boxRel_boxClosure (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    boxRel C f (boxClosure C S f) S :=
  boxClosure_idem C S f

/-- The setoid induced by `boxRel C f` on `semigroupsWithFb C m f`. -/
def boxSetoid (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Setoid {S // S ∈ semigroupsWithFb C m f} where
  r S T := boxRel C f S.1 T.1
  iseqv := ⟨fun S ↦ boxRel_refl C f S.1, fun h ↦ boxRel_symm h, fun h₁ h₂ ↦ boxRel_trans h₁ h₂⟩

/-- The `~`-equivalence class `[S]` inside `semigroupsWithFb C m f`. -/
def boxClass (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ)
    (S : AddSubmonoid (Fin p →₀ ℕ)) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {T | T ∈ semigroupsWithFb C m f ∧ boxRel C f S T}

/-- Explicit unfolding of `boxClass`. -/
theorem boxClass_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) :
    boxClass C m f S = {T | T ∈ semigroupsWithFb C m f ∧ boxRel C f S T} := by rfl

/-- Membership characterization for `boxClass` using `semigroupsWithFb`. -/
theorem mem_boxClass_iff {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S T : AddSubmonoid (Fin p →₀ ℕ)} :
    T ∈ boxClass C m f S ↔ T ∈ semigroupsWithFb C m f ∧ boxRel C f S T := by rfl

/-- Simp-normal membership characterization for `boxClass`. -/
@[simp]
theorem mem_boxClass {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S T : AddSubmonoid (Fin p →₀ ℕ)} :
    T ∈ boxClass C m f S ↔
      HasFrobenius C T ∧ frobenius C T m = f ∧ boxRel C f S T := by
  rw [mem_boxClass_iff, mem_semigroupsWithFb, and_assoc]

/-- Replacing `S` by `boxClosure C S f` does not change `boxClass C m f S`. -/
theorem boxClass_boxClosure (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) :
    boxClass C m f (boxClosure C S f) = boxClass C m f S := by
  ext T
  simp only [mem_boxClass_iff, boxRel_def, boxClosure_idem]

/-- `boxClosure C S f` belongs to `bSemigroupsWithFb C m f` whenever
`S ∈ semigroupsWithFb C m f`. -/
theorem boxClosure_mem_bSemigroupsWithFb {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : S ∈ semigroupsWithFb C m f) :
    boxClosure C S f ∈ bSemigroupsWithFb C m f := by
  rw [mem_semigroupsWithFb] at hS
  rw [mem_bSemigroupsWithFb]
  exact ⟨hS.2 ▸ isBSemigroup_boxClosure hS.1, frobenius_boxClosure hS.1 hS.2⟩

/-- `boxClosure C S f` belongs to `boxClass C m f S` whenever `S ∈ semigroupsWithFb C m f`. -/
theorem boxClosure_mem_boxClass {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)} (hS : S ∈ semigroupsWithFb C m f) :
    boxClosure C S f ∈ boxClass C m f S := by
  have hB := boxClosure_mem_bSemigroupsWithFb hS
  exact mem_boxClass_iff.mpr
    ⟨bSemigroupsWithFb_mem_semigroupsWithFb hB, (boxRel_boxClosure C S f).symm⟩

/-- Every `S ∈ semigroupsWithFb C m f` belongs to its own box class `boxClass C m f S`. -/
theorem self_mem_boxClass {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)} (hS : S ∈ semigroupsWithFb C m f) :
    S ∈ boxClass C m f S :=
  mem_boxClass_iff.mpr ⟨hS, boxRel_refl C f S⟩

/-- Equal box closures induce equal box classes. -/
theorem boxClass_eq_of_boxRel {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S T : AddSubmonoid (Fin p →₀ ℕ)} (h : boxRel C f S T) :
    boxClass C m f S = boxClass C m f T := by
  ext U
  simp only [mem_boxClass_iff]
  exact ⟨fun ⟨hU, hSU⟩ ↦ ⟨hU, boxRel_trans (boxRel_symm h) hSU⟩,
    fun ⟨hU, hTU⟩ ↦ ⟨hU, boxRel_trans h hTU⟩⟩

/-- The partition `\mathfrak{C}(Fb = f)/_\sim` of `semigroupsWithFb C m f` into `~`-classes. -/
def boxQuotient (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Set (Set (AddSubmonoid (Fin p →₀ ℕ))) :=
  {K | ∃ S ∈ semigroupsWithFb C m f, K = boxClass C m f S}

/-- Explicit unfolding of `boxQuotient`. -/
theorem boxQuotient_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    boxQuotient C m f = {K | ∃ S ∈ semigroupsWithFb C m f, K = boxClass C m f S} := by rfl

/-- Simp-normal membership characterization for `boxQuotient`. -/
@[simp]
theorem mem_boxQuotient {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {K : Set (AddSubmonoid (Fin p →₀ ℕ))} :
    K ∈ boxQuotient C m f ↔
      ∃ S, (HasFrobenius C S ∧ frobenius C S m = f) ∧ K = boxClass C m f S := by
  simp only [boxQuotient_def, Set.mem_ofPred_eq, mem_semigroupsWithFb]

/-- Proposition `PropUnion` (quotient image): the set of `~`-classes in `semigroupsWithFb C m f`
is the image of `bSemigroupsWithFb C m f` under `boxClass C m f`. -/
theorem prop_PropUnion_quotient (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    boxQuotient C m f = (boxClass C m f) '' bSemigroupsWithFb C m f := by
  ext K
  rw [boxQuotient_def, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨boxClosure C S f, boxClosure_mem_bSemigroupsWithFb hS, boxClass_boxClosure C m f S⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, bSemigroupsWithFb_mem_semigroupsWithFb hR, rfl⟩

/-- Proposition `PropUnion` (disjointness): distinct `B`-semigroups in `bSemigroupsWithFb C m f`
have disjoint `~`-classes. -/
theorem prop_PropUnion_disjoint {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {R₁ R₂ : AddSubmonoid (Fin p →₀ ℕ)}
    (hR₁ : R₁ ∈ bSemigroupsWithFb C m f) (hR₂ : R₂ ∈ bSemigroupsWithFb C m f) (hne : R₁ ≠ R₂) :
    Disjoint (boxClass C m f R₁) (boxClass C m f R₂) := by
  rw [Set.disjoint_left]
  intro S hS₁ hS₂
  rw [mem_boxClass_iff, boxRel_def, boxClosure_eq_of_mem_bSemigroupsWithFb hR₁] at hS₁
  rw [mem_boxClass_iff, boxRel_def, boxClosure_eq_of_mem_bSemigroupsWithFb hR₂] at hS₂
  exact hne (hS₁.2.trans hS₂.2.symm)

/-- Intersection form of `prop_PropUnion_disjoint`. -/
theorem prop_PropUnion_inter_eq_empty {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} {R₁ R₂ : AddSubmonoid (Fin p →₀ ℕ)}
    (hR₁ : R₁ ∈ bSemigroupsWithFb C m f) (hR₂ : R₂ ∈ bSemigroupsWithFb C m f) (hne : R₁ ≠ R₂) :
    boxClass C m f R₁ ∩ boxClass C m f R₂ = ∅ :=
  (prop_PropUnion_disjoint hR₁ hR₂ hne).inter_eq

/-- Partition of `semigroupsWithFb C m f` as the union of `boxClass C m f R` over
`R ∈ bSemigroupsWithFb C m f`. -/
theorem semigroupsWithFb_eq_biUnion_boxClass (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) :
    semigroupsWithFb C m f = ⋃ R ∈ bSemigroupsWithFb C m f, boxClass C m f R := by
  ext S
  rw [Set.mem_iUnion₂]
  constructor
  · intro hS
    refine ⟨boxClosure C S f, boxClosure_mem_bSemigroupsWithFb hS, ?_⟩
    exact mem_boxClass_iff.mpr ⟨hS, boxRel_boxClosure C S f⟩
  · rintro ⟨R, -, hSR⟩
    exact (mem_boxClass_iff.mp hSR).1

end EquivalenceAndPartition

/-! ### Outside-box maximum gap `λ(S)` and Lemma `adjoinLambda` -/

section OutsideBoxAndLambda

variable {p : ℕ}

/-- The set `(C \ B_C(f)) ∩ H_C(S) = gaps C S \ coneBox C f` of gaps of `S` outside the box
`coneBox C f`. -/
noncomputable def outsideBoxGaps (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    Set (Fin p →₀ ℕ) :=
  gaps C S \ coneBox C f

/-- Explicit unfolding of `outsideBoxGaps`. -/
theorem outsideBoxGaps_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    outsideBoxGaps C S f = gaps C S \ coneBox C f := by rfl

/-- Membership characterization for `outsideBoxGaps` without expanding `gaps` or `coneBox`. -/
theorem mem_outsideBoxGaps_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ} :
    x ∈ outsideBoxGaps C S f ↔ x ∈ gaps C S ∧ x ∉ coneBox C f := by rfl

/-- Simp-normal membership characterization for `outsideBoxGaps`. -/
@[simp]
theorem mem_outsideBoxGaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ} :
    x ∈ outsideBoxGaps C S f ↔ x ∈ C ∧ x ∉ S ∧ ¬ coneLe C x f := by
  simp only [outsideBoxGaps_def, Set.mem_sdiff, mem_gaps, mem_coneBox]
  tauto

/-- For `S ∈ semigroupsWithFb C m f`, `outsideBoxGaps C S f = ∅` if and only if
`S = boxClosure C S f`. -/
theorem outsideBoxGaps_eq_empty_iff {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    outsideBoxGaps C S f = ∅ ↔ S = boxClosure C S f := by
  rw [mem_semigroupsWithFb] at hS
  rw [outsideBoxGaps_def, Set.sdiff_eq_empty, ← hS.2,
    ← isBSemigroup_iff_gaps_subset_coneBox hS.1, isBSemigroup_def, hS.2]
  exact ⟨fun ⟨_, heq⟩ ↦ heq.symm, fun heq ↦ ⟨hS.1, heq.symm⟩⟩

/-- For `S ∈ semigroupsWithFb C m f`, `S = boxClosure C S f` if and only if
`S ∈ bSemigroupsWithFb C m f`. -/
theorem eq_boxClosure_iff_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    S = boxClosure C S f ↔ S ∈ bSemigroupsWithFb C m f := by
  rw [mem_semigroupsWithFb] at hS
  rw [mem_bSemigroupsWithFb]
  constructor
  · intro heq
    refine ⟨(isBSemigroup_def C S m).mpr ⟨hS.1, ?_⟩, hS.2⟩
    rw [hS.2]
    exact heq.symm
  · intro hB
    have hcl := ((isBSemigroup_def C S m).mp hB.1).2
    rw [hS.2] at hcl
    exact hcl.symm

/-- For `S ∈ semigroupsWithFb C m f`, `outsideBoxGaps C S f = ∅` if and only if
`S ∈ bSemigroupsWithFb C m f`. -/
theorem outsideBoxGaps_eq_empty_iff_mem_bSemigroupsWithFb {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    outsideBoxGaps C S f = ∅ ↔ S ∈ bSemigroupsWithFb C m f :=
  (outsideBoxGaps_eq_empty_iff hS).trans (eq_boxClosure_iff_mem_bSemigroupsWithFb hS)

private noncomputable def maxOutsideBoxGap (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p))
    (h : HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty) :
    Fin p →₀ ℕ := by
  classical
  have hfin : (outsideBoxGaps C S (frobenius C S m)).Finite :=
    h.1.isConeSemigroup.finite_gaps.sdiff
  exact m.toSyn.symm ((hfin.toFinset.image m.toSyn).max'
    (by simpa [Set.Nonempty] using h.2))

private lemma maxOutsideBoxGap_spec {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty) :
    maxOutsideBoxGap C S m h ∈ outsideBoxGaps C S (frobenius C S m) ∧
      ∀ y ∈ outsideBoxGaps C S (frobenius C S m),
        m.toSyn y ≤ m.toSyn (maxOutsideBoxGap C S m h) := by
  classical
  have hfin : (outsideBoxGaps C S (frobenius C S m)).Finite :=
    h.1.isConeSemigroup.finite_gaps.sdiff
  set F : Finset m.syn := hfin.toFinset.image m.toSyn
  have hFne : F.Nonempty := by simpa [F, Set.Nonempty] using h.2
  obtain ⟨g, hgF, hgm⟩ := Finset.mem_image.mp (Finset.max'_mem F hFne)
  have hEq : maxOutsideBoxGap C S m h = g := by
    dsimp only [maxOutsideBoxGap]
    rw [← hgm, AddEquiv.symm_apply_apply]
  refine ⟨hEq ▸ hfin.mem_toFinset.mp hgF, fun y hy ↦ ?_⟩
  dsimp only [maxOutsideBoxGap]
  rw [AddEquiv.apply_symm_apply]
  exact Finset.le_max' F (m.toSyn y) (Finset.mem_image_of_mem m.toSyn (hfin.mem_toFinset.mpr hy))

/-- The maximum gap `\lambda(S)` of `S` outside `coneBox C (frobenius C S m)` under `m`,
defaulting to `0` when `S` has no Frobenius element or no outside-box gaps. -/
noncomputable def lambdaElem (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Fin p →₀ ℕ :=
  @dite _ (HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty)
    (Classical.propDecidable _) (maxOutsideBoxGap C S m) (fun _ ↦ 0)

private lemma lambdaElem_eq_maxOutsideBoxGap {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty) :
    lambdaElem C S m = maxOutsideBoxGap C S m h := by
  rw [lambdaElem]
  split_ifs
  rfl

private lemma lambdaElem_eq_zero_of_not {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)}
    (h : ¬ (HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty)) :
    lambdaElem C S m = 0 := by
  rw [lambdaElem]
  split_ifs
  rfl

private lemma lambdaElem_spec_of_hasFrobenius {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S)
    (hne : (outsideBoxGaps C S (frobenius C S m)).Nonempty) :
    lambdaElem C S m ∈ gaps C S \ coneBox C (frobenius C S m) ∧
      lambdaElem C S m ≠ 0 ∧
      m.toSyn (lambdaElem C S m) < m.toSyn (frobenius C S m) ∧
      ∀ y ∈ gaps C S \ coneBox C (frobenius C S m),
        m.toSyn y ≤ m.toSyn (lambdaElem C S m) := by
  have hspec := maxOutsideBoxGap_spec ⟨hF, hne⟩
  rw [← lambdaElem_eq_maxOutsideBoxGap ⟨hF, hne⟩] at hspec
  have hlam_mem : lambdaElem C S m ∈ gaps C S \ coneBox C (frobenius C S m) := hspec.1
  have hlam_ne0 : lambdaElem C S m ≠ 0 :=
    fun h0 ↦ zero_notMem_gaps C S (h0 ▸ hlam_mem.1)
  have hlam_ne_f : lambdaElem C S m ≠ frobenius C S m := by
    intro heq
    rw [heq] at hlam_mem
    exact hlam_mem.2 (self_mem_coneBox (frobenius_mem_cone hF))
  have hlam_lt_f : m.toSyn (lambdaElem C S m) < m.toSyn (frobenius C S m) :=
    lt_of_le_of_ne (le_frobenius_of_mem_gaps hF hlam_mem.1)
      (mt m.toSyn.injective.eq_iff.mp hlam_ne_f)
  exact ⟨hlam_mem, hlam_ne0, hlam_lt_f, hspec.2⟩

private lemma lambdaElem_mem_specialGaps_of_hasFrobenius {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S)
    (hne : (outsideBoxGaps C S (frobenius C S m)).Nonempty) :
    lambdaElem C S m ∈ specialGaps C S := by
  obtain ⟨hlam_mem, hlam_ne0, -, hlam_max⟩ := lambdaElem_spec_of_hasFrobenius hF hne
  refine ⟨hlam_mem.1, ?_, fun s hs hs0 ↦ ?_⟩
  · by_contra h2not
    have h2_gap : 2 • lambdaElem C S m ∈ gaps C S := ⟨nsmul_mem hlam_mem.1.1 2, h2not⟩
    have h2_notBox : 2 • lambdaElem C S m ∉ coneBox C (frobenius C S m) := by
      intro hbox
      apply hlam_mem.2
      exact ⟨hlam_mem.1.1, coneLe_trans ⟨lambdaElem C S m, hlam_mem.1.1, (two_nsmul _).symm⟩ hbox.2⟩
    have hle := hlam_max (2 • lambdaElem C S m) ⟨h2_gap, h2_notBox⟩
    have hlt : m.toSyn (lambdaElem C S m) < m.toSyn (2 • lambdaElem C S m) := by
      rw [two_nsmul, map_add]
      exact lt_add_of_pos_right _ (zero_toSyn_lt hlam_ne0)
    exact not_lt_of_ge hle hlt
  · by_contra hsum_not
    have hsum_gap : lambdaElem C S m + s ∈ gaps C S :=
      ⟨C.add_mem hlam_mem.1.1 (hF.isConeSemigroup.le hs), hsum_not⟩
    have hsum_notBox : lambdaElem C S m + s ∉ coneBox C (frobenius C S m) := by
      intro hbox
      apply hlam_mem.2
      exact ⟨hlam_mem.1.1, coneLe_trans ⟨s, hF.isConeSemigroup.le hs, rfl⟩ hbox.2⟩
    have hle := hlam_max (lambdaElem C S m + s) ⟨hsum_gap, hsum_notBox⟩
    have hlt : m.toSyn (lambdaElem C S m) < m.toSyn (lambdaElem C S m + s) := by
      rw [map_add]
      exact lt_add_of_pos_right _ (zero_toSyn_lt hs0)
    exact not_lt_of_ge hle hlt

/-- For `S ∈ semigroupsWithFb C m f`, `lambdaElem C S m = 0` if and only if
`S = boxClosure C S f`. -/
theorem lambdaElem_eq_zero_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    lambdaElem C S m = 0 ↔ S = boxClosure C S f := by
  have hS' := mem_semigroupsWithFb.mp hS
  rw [← outsideBoxGaps_eq_empty_iff hS, ← Set.not_nonempty_iff_eq_empty, ← hS'.2]
  constructor
  · intro h0 hne
    exact (lambdaElem_spec_of_hasFrobenius hS'.1 hne).2.1 h0
  · intro hemp
    exact lambdaElem_eq_zero_of_not fun h ↦ hemp h.2

/-- Specification of `lambdaElem C S m` when `S ∈ semigroupsWithFb C m f` and
`S ≠ boxClosure C S f`. -/
theorem lambdaElem_mem_outsideBoxGaps_of_ne {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f)
    (hne : S ≠ boxClosure C S f) :
    lambdaElem C S m ∈ gaps C S \ coneBox C f ∧
      lambdaElem C S m ≠ 0 ∧
      m.toSyn (lambdaElem C S m) < m.toSyn f ∧
      ∀ y ∈ gaps C S \ coneBox C f, m.toSyn y ≤ m.toSyn (lambdaElem C S m) := by
  have hS' := mem_semigroupsWithFb.mp hS
  have hnon : (outsideBoxGaps C S (frobenius C S m)).Nonempty := by
    rw [hS'.2, Set.nonempty_iff_ne_empty, ne_eq, outsideBoxGaps_eq_empty_iff hS]
    exact hne
  have hspec := lambdaElem_spec_of_hasFrobenius hS'.1 hnon
  rwa [hS'.2] at hspec

/-- Whenever `S ∈ semigroupsWithFb C m f` and `S ≠ boxClosure C S f`, `lambdaElem C S m` is a
special gap of `S` in `C`. -/
theorem lambdaElem_mem_specialGaps_of_ne {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f)
    (hne : S ≠ boxClosure C S f) :
    lambdaElem C S m ∈ specialGaps C S := by
  have hS' := mem_semigroupsWithFb.mp hS
  have hnon : (outsideBoxGaps C S (frobenius C S m)).Nonempty := by
    rw [hS'.2, Set.nonempty_iff_ne_empty, ne_eq, outsideBoxGaps_eq_empty_iff hS]
    exact hne
  exact lambdaElem_mem_specialGaps_of_hasFrobenius hS'.1 hnon

/-- The submonoid obtained by adjoining `lambdaElem C S m` to `S` when `S` has outside-box gaps,
and returning `S` otherwise. -/
noncomputable def adjoinLambda (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : AddSubmonoid (Fin p →₀ ℕ) :=
  @dite _ (HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ adjoinSpecialGap (lambdaElem_mem_specialGaps_of_hasFrobenius h.1 h.2))
    (fun _ ↦ S)

/-- The carrier of `adjoinLambda C S m` is always `insert (lambdaElem C S m) (S : Set _)`. -/
theorem coe_adjoinLambda (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    (adjoinLambda C S m : Set (Fin p →₀ ℕ)) =
      insert (lambdaElem C S m) (S : Set (Fin p →₀ ℕ)) := by
  by_cases h : HasFrobenius C S ∧ (outsideBoxGaps C S (frobenius C S m)).Nonempty
  · have hadj : adjoinLambda C S m =
        adjoinSpecialGap (lambdaElem_mem_specialGaps_of_hasFrobenius h.1 h.2) := by
      rw [adjoinLambda]
      split_ifs
      rfl
    rw [hadj, adjoinSpecialGap_def, lambdaElem_eq_maxOutsideBoxGap h]
  · have hadj : adjoinLambda C S m = S := by
      rw [adjoinLambda]
      split_ifs
      rfl
    rw [hadj, lambdaElem_eq_zero_of_not h]
    exact (Set.insert_eq_self.mpr S.zero_mem).symm

/-- Membership characterization for `adjoinLambda`. -/
@[simp]
theorem mem_adjoinLambda {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {x : Fin p →₀ ℕ} :
    x ∈ adjoinLambda C S m ↔ x = lambdaElem C S m ∨ x ∈ S := by
  change x ∈ (adjoinLambda C S m : Set (Fin p →₀ ℕ)) ↔ _
  rw [coe_adjoinLambda, Set.mem_insert_iff, SetLike.mem_coe]

/-- Adjoining `lambdaElem C S m` to `S ∈ semigroupsWithFb C m f` preserves the box closure
`boxClosure C S f`. -/
theorem boxClosure_adjoinLambda {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    boxClosure C (adjoinLambda C S m) f = boxClosure C S f := by
  by_cases hne : S = boxClosure C S f
  · have hS' := mem_semigroupsWithFb.mp hS
    have hemp : ¬ (outsideBoxGaps C S (frobenius C S m)).Nonempty := by
      rw [hS'.2, Set.not_nonempty_iff_eq_empty, outsideBoxGaps_eq_empty_iff hS]
      exact hne
    have hadj : adjoinLambda C S m = S := by
      rw [adjoinLambda]
      split_ifs with hcond
      · exact (hemp hcond.2).elim
      · rfl
    rw [hadj]
  · obtain ⟨hlam_mem, -, -, -⟩ := lambdaElem_mem_outsideBoxGaps_of_ne hS hne
    apply SetLike.coe_injective
    ext x
    simp only [SetLike.mem_coe, mem_boxClosure, mem_adjoinLambda]
    constructor
    · rintro ⟨hxC, (rfl | hxS) | hnc⟩
      · exact ⟨hxC, Or.inr fun hcone ↦ hlam_mem.2 ⟨hlam_mem.1.1, hcone⟩⟩
      · exact ⟨hxC, Or.inl hxS⟩
      · exact ⟨hxC, Or.inr hnc⟩
    · rintro ⟨hxC, hxS | hnc⟩
      · exact ⟨hxC, Or.inl (Or.inr hxS)⟩
      · exact ⟨hxC, Or.inr hnc⟩

/-- Lemma L440–442: if `S ∈ boxClass C m f R`, then `adjoinLambda C S m ∈ boxClass C m f R`. -/
theorem lemma_adjoin_lambda {C R S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hS : S ∈ boxClass C m f R) :
    adjoinLambda C S m ∈ boxClass C m f R := by
  obtain ⟨hSFb, hrel⟩ := mem_boxClass_iff.mp hS
  have hSFb' := mem_semigroupsWithFb.mp hSFb
  have hrel' : boxRel C f R (adjoinLambda C S m) :=
    boxRel_trans hrel (boxClosure_adjoinLambda hSFb).symm
  by_cases hne : S = boxClosure C S f
  · have hlam0 : lambdaElem C S m = 0 := (lambdaElem_eq_zero_iff hSFb).mpr hne
    have hadj : adjoinLambda C S m = S := SetLike.coe_injective <| by
      rw [coe_adjoinLambda, hlam0, Set.insert_eq_self.mpr S.zero_mem]
    rwa [hadj]
  · have hnon : (outsideBoxGaps C S (frobenius C S m)).Nonempty := by
      rw [hSFb'.2, Set.nonempty_iff_ne_empty, ne_eq, outsideBoxGaps_eq_empty_iff hSFb]
      exact hne
    have hadj : adjoinLambda C S m =
        adjoinSpecialGap (lambdaElem_mem_specialGaps_of_hasFrobenius hSFb'.1 hnon) := by
      rw [adjoinLambda]
      split_ifs with hcond
      · rfl
      · exact (hcond ⟨hSFb'.1, hnon⟩).elim
    obtain ⟨hlam_mem, -, hlam_lt_f, -⟩ := lambdaElem_mem_outsideBoxGaps_of_ne hSFb hne
    have hlam_ne_f : lambdaElem C S m ≠ f :=
      fun heq ↦ (lt_irrefl (m.toSyn f)) (heq ▸ hlam_lt_f)
    have hCone' : IsConeSemigroup C (adjoinLambda C S m) := by
      rw [hadj]
      exact hSFb'.1.isConeSemigroup.adjoinSpecialGap _
    have hf_gap : f ∈ gaps C (adjoinLambda C S m) := by
      rw [hadj, gaps_adjoinSpecialGap]
      exact ⟨hSFb'.2 ▸ frobenius_mem_gaps hSFb'.1, hlam_ne_f.symm⟩
    have hF' : HasFrobenius C (adjoinLambda C S m) :=
      (hasFrobenius_def C _).mpr ⟨hCone', ⟨f, hf_gap⟩⟩
    have hf' : frobenius C (adjoinLambda C S m) m = f := by
      rw [hadj]
      exact (frobenius_adjoinSpecialGap hSFb'.1.isConeSemigroup hSFb'.1 _
        (hSFb'.2.symm ▸ hlam_ne_f)).trans hSFb'.2
    exact mem_boxClass_iff.mpr ⟨mem_semigroupsWithFb.mpr ⟨hF', hf'⟩, hrel'⟩

end OutsideBoxAndLambda

/-! ### Directed graph `G([R])`, Erratum 3 counterexamples, and Theorem L446–450 -/

section ClassTreeAndErratum3

variable {p : ℕ}

/-- Directed edge relation of `G([R])`: `(S, T)` is a directed edge when `S, T ∈ boxClass C m f R`,
`S ≠ T`, and `T = S ∪ {lambdaElem C S m}`. -/
def classTreeEdge (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (R S T : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  S ∈ boxClass C m f R ∧ T ∈ boxClass C m f R ∧ S ≠ T ∧
    (T : Set (Fin p →₀ ℕ)) = insert (lambdaElem C S m) (S : Set (Fin p →₀ ℕ))

/-- Explicit unfolding of `classTreeEdge`. -/
theorem classTreeEdge_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (R S T : AddSubmonoid (Fin p →₀ ℕ)) :
    classTreeEdge C m f R S T ↔
      S ∈ boxClass C m f R ∧ T ∈ boxClass C m f R ∧ S ≠ T ∧
        (T : Set (Fin p →₀ ℕ)) = insert (lambdaElem C S m) (S : Set (Fin p →₀ ℕ)) := by rfl

/-- The literal children set formula from Section 3 of `arXiv:2409.06376` (requiring
`0 ≠ λ(T) ≺ x ≺ f` and omitting `x ∉ coneBox C f`). -/
def paperClassChildrenSet (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | ∃ x, ∃ hx : x ∈ msg T, lambdaElem C T m ≠ 0 ∧
    m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
    S = eraseGenerator T hx}

/-- Explicit unfolding of `paperClassChildrenSet`. -/
theorem paperClassChildrenSet_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) :
    paperClassChildrenSet C m f T =
      {S | ∃ x, ∃ hx : x ∈ msg T, lambdaElem C T m ≠ 0 ∧
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx} := by rfl

/-- Membership characterization for `paperClassChildrenSet`. -/
theorem mem_paperClassChildrenSet {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {T S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ paperClassChildrenSet C m f T ↔
      ∃ x, ∃ hx : x ∈ msg T, lambdaElem C T m ≠ 0 ∧
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx := by rfl

/-- Variant of the children formula dropping `λ(T) ≠ 0` while still omitting `x ∉ coneBox C f`. -/
def paperClassChildrenWithoutBoxGuard (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) :
    Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | ∃ x, ∃ hx : x ∈ msg T,
    m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
    S = eraseGenerator T hx}

/-- Explicit unfolding of `paperClassChildrenWithoutBoxGuard`. -/
theorem paperClassChildrenWithoutBoxGuard_def (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) :
    paperClassChildrenWithoutBoxGuard C m f T =
      {S | ∃ x, ∃ hx : x ∈ msg T,
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx} := by rfl

/-- Membership characterization for `paperClassChildrenWithoutBoxGuard`. -/
theorem mem_paperClassChildrenWithoutBoxGuard {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} {T S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ paperClassChildrenWithoutBoxGuard C m f T ↔
      ∃ x, ∃ hx : x ∈ msg T,
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx := by rfl

private lemma genus_le_of_mem_boxClass {C R S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f)
    (hS : S ∈ boxClass C m f R) : genus C R ≤ genus C S := by
  obtain ⟨hSFb, hrel⟩ := mem_boxClass_iff.mp hS
  have hSFb' := mem_semigroupsWithFb.mp hSFb
  have hS_le_R : S ≤ R := by
    calc S ≤ boxClosure C S f := le_boxClosure hSFb'.1.isConeSemigroup.le f
      _ = boxClosure C R f := hrel.symm
      _ = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
  rw [genus_def, genus_def]
  exact Set.ncard_le_ncard (fun _ ⟨hxC, hxR⟩ ↦ ⟨hxC, fun hxS ↦ hxR (hS_le_R hxS)⟩)
    hSFb'.1.isConeSemigroup.finite_gaps

private lemma eq_root_of_genus_eq_of_mem_boxClass {C R S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f)
    (hS : S ∈ boxClass C m f R) (hgen : genus C S = genus C R) : S = R := by
  obtain ⟨hSFb, hrel⟩ := mem_boxClass_iff.mp hS
  have hSFb' := mem_semigroupsWithFb.mp hSFb
  have hRCone := (bSemigroupsWithFb_hasFrobenius hR).isConeSemigroup
  have hS_le_R : S ≤ R := by
    calc S ≤ boxClosure C S f := le_boxClosure hSFb'.1.isConeSemigroup.le f
      _ = boxClosure C R f := hrel.symm
      _ = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
  have hsub : gaps C R ⊆ gaps C S := fun _ ⟨hxC, hxR⟩ ↦ ⟨hxC, fun hxS ↦ hxR (hS_le_R hxS)⟩
  have hgaps : gaps C R = gaps C S :=
    Set.eq_of_subset_of_ncard_le hsub (by simpa [genus_def] using hgen.le)
      hSFb'.1.isConeSemigroup.finite_gaps
  refine le_antisymm hS_le_R fun x hxR ↦ ?_
  have hxC : x ∈ C := hRCone.le hxR
  by_contra hxS
  have hxG : x ∈ gaps C S := ⟨hxC, hxS⟩
  rw [← hgaps] at hxG
  exact hxG.2 hxR

private lemma classTreeEdge_iff_eq_adjoinLambda {C R S T : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    classTreeEdge C m f R S T ↔ S ∈ boxClass C m f R ∧ S ≠ R ∧ T = adjoinLambda C S m := by
  constructor
  · rintro ⟨hS, -, hST, hset⟩
    have hT_eq : T = adjoinLambda C S m :=
      SetLike.coe_injective (hset.trans (coe_adjoinLambda C S m).symm)
    have hne : S ≠ R := by
      rintro rfl
      apply hST
      have hS_eq : S = boxClosure C S f := (boxClosure_eq_of_mem_bSemigroupsWithFb hR).symm
      have hlam0 : lambdaElem C S m = 0 :=
        (lambdaElem_eq_zero_iff (mem_boxClass_iff.mp hS).1).mpr hS_eq
      rw [hT_eq]
      exact SetLike.coe_injective
        (by rw [coe_adjoinLambda, hlam0, Set.insert_eq_self.mpr S.zero_mem])
    exact ⟨hS, hne, hT_eq⟩
  · rintro ⟨hS, hne, rfl⟩
    have hS_ne_cl : S ≠ boxClosure C S f := by
      intro heq
      apply hne
      calc S = boxClosure C S f := heq
        _ = boxClosure C R f := (mem_boxClass_iff.mp hS).2.symm
        _ = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
    obtain ⟨hlam_mem, -, -, -⟩ :=
      lambdaElem_mem_outsideBoxGaps_of_ne (mem_boxClass_iff.mp hS).1 hS_ne_cl
    have hmem : lambdaElem C S m ∈ adjoinLambda C S m := mem_adjoinLambda.mpr (Or.inl rfl)
    have hSne : S ≠ adjoinLambda C S m := by
      intro heq
      rw [← heq] at hmem
      exact hlam_mem.1.2 hmem
    exact ⟨hS, lemma_adjoin_lambda hS, hSne, coe_adjoinLambda C S m⟩

private lemma genus_adjoinLambda_of_ne {C R S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f)
    (hS : S ∈ boxClass C m f R) (hne : S ≠ R) :
    genus C (adjoinLambda C S m) = genus C S - 1 ∧ 1 ≤ genus C S := by
  have hSFb := (mem_boxClass_iff.mp hS).1
  have hSFb' := mem_semigroupsWithFb.mp hSFb
  have hS_ne_cl : S ≠ boxClosure C S f := by
    intro heq
    apply hne
    calc S = boxClosure C S f := heq
      _ = boxClosure C R f := (mem_boxClass_iff.mp hS).2.symm
      _ = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
  have hnon : (outsideBoxGaps C S (frobenius C S m)).Nonempty := by
    rw [hSFb'.2, Set.nonempty_iff_ne_empty, ne_eq, outsideBoxGaps_eq_empty_iff hSFb]
    exact hS_ne_cl
  have hadj : adjoinLambda C S m =
      adjoinSpecialGap (lambdaElem_mem_specialGaps_of_hasFrobenius hSFb'.1 hnon) := by
    rw [adjoinLambda]
    split_ifs with hcond
    · rfl
    · exact (hcond ⟨hSFb'.1, hnon⟩).elim
  have hpos : 0 < genus C S := (hasFrobenius_iff_genus_pos.mp hSFb'.1).2
  rw [hadj]
  exact ⟨genus_adjoinSpecialGap hSFb'.1.isConeSemigroup _, hpos⟩

private lemma not_classTreeEdge_root {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    ¬ ∃ T, classTreeEdge C m f R R T := by
  rintro ⟨T, h⟩
  exact ((classTreeEdge_iff_eq_adjoinLambda hR).mp h).2.1 rfl

private lemma directedPath_classTree_unique {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    ∀ {l₁ l₂ : List (AddSubmonoid (Fin p →₀ ℕ))} {S : AddSubmonoid (Fin p →₀ ℕ)},
      IsDirectedPath (classTreeEdge C m f R) l₁ S R →
      IsDirectedPath (classTreeEdge C m f R) l₂ S R → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro _ _ h1 _
    rw [isDirectedPath_def] at h1
    cases h1.1
  | cons a t ih =>
    intro l₂ S h1 h2
    rw [isDirectedPath_def] at h1 h2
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
          exact (not_classTreeEdge_root hR ⟨b', h2_ch.1⟩).elim
    | cons b t' =>
      rw [List.isChain_cons_cons] at h1_ch
      have hne : a ≠ R := fun heq ↦ not_classTreeEdge_root hR ⟨b, heq ▸ h1_ch.1⟩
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
            have h1e := (classTreeEdge_iff_eq_adjoinLambda hR).mp h1_ch.1
            have h2e := (classTreeEdge_iff_eq_adjoinLambda hR).mp h2_ch.1
            rw [h1e.2.2, h2e.2.2]
          subst hb_eq
          have hlast1 : (b :: t').getLast? = some R := by
            simpa [List.getLast?_cons_cons] using h1_last
          have hlast2 : (b :: t₂').getLast? = some R := by
            simpa [List.getLast?_cons_cons] using h2_last
          have ht_eq := ih
            ((isDirectedPath_def _ _ _ _).mpr
              ⟨rfl, hlast1, h1_ch.2, (List.nodup_cons.mp h1_nd).2⟩)
            ((isDirectedPath_def _ _ _ _).mpr
              ⟨rfl, hlast2, h2_ch.2, (List.nodup_cons.mp h2_nd).2⟩)
          exact congrArg (a' :: ·) ht_eq

private lemma exists_directedPath_classTree_aux {C R : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    ∀ n : ℕ, ∀ S : AddSubmonoid (Fin p →₀ ℕ),
      S ∈ boxClass C m f R → genus C S - genus C R = n →
      ∃ l, IsDirectedPath (classTreeEdge C m f R) l S R ∧ ∀ x ∈ l, genus C x ≤ genus C S := by
  intro n
  induction n with
  | zero =>
    intro S hS hdiff
    have hle := genus_le_of_mem_boxClass hR hS
    have heq : S = R := eq_root_of_genus_eq_of_mem_boxClass hR hS (by omega)
    refine ⟨[R], (isDirectedPath_def _ _ _ _).mpr
      ⟨by simp [heq], rfl, List.isChain_singleton _, List.nodup_singleton _⟩, fun x hx ↦ ?_⟩
    simp only [List.mem_singleton] at hx
    rw [hx, heq]
  | succ k ih =>
    intro S hS hdiff
    have hne : S ≠ R := by
      rintro rfl
      omega
    set T := adjoinLambda C S m
    have hTEdge : classTreeEdge C m f R S T :=
      (classTreeEdge_iff_eq_adjoinLambda hR).mpr ⟨hS, hne, rfl⟩
    have hT : T ∈ boxClass C m f R := hTEdge.2.1
    have hTgen_pair := genus_adjoinLambda_of_ne hR hS hne
    have hTgen : genus C T = genus C S - 1 := hTgen_pair.1
    have hSpos : 1 ≤ genus C S := hTgen_pair.2
    have hRleT := genus_le_of_mem_boxClass hR hT
    obtain ⟨l, hl, hl_max⟩ := ih T hT (by omega)
    rw [isDirectedPath_def] at hl
    obtain ⟨hl_hd, hl_last, hl_ch, hl_nd⟩ := hl
    cases l with
    | nil => cases hl_hd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hl_hd
      subst hl_hd
      have hS_notMem : S ∉ T :: t := fun hmem ↦ by
        have := hl_max S hmem
        omega
      refine ⟨S :: T :: t, (isDirectedPath_def _ _ _ _).mpr
        ⟨rfl, ?_, List.isChain_cons_cons.mpr ⟨hTEdge, hl_ch⟩,
          List.nodup_cons.mpr ⟨hS_notMem, hl_nd⟩⟩, fun x hx ↦ ?_⟩
      · simpa [List.getLast?_cons_cons] using hl_last
      · rcases List.mem_cons.mp hx with rfl | hx_tail
        · exact le_rfl
        · exact le_trans (hl_max x hx_tail) (by omega)

private lemma classTreeEdge_children_eq {C R T : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f)
    (hT : T ∈ boxClass C m f R) :
    {S | classTreeEdge C m f R S T} =
      {S | ∃ x, ∃ hx : x ∈ msg T, x ∉ coneBox C f ∧
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hEdge
    obtain ⟨hS, hneR, hT_adj⟩ := (classTreeEdge_iff_eq_adjoinLambda hR).mp hEdge
    have hSFb := (mem_boxClass_iff.mp hS).1
    have hS_ne_cl : S ≠ boxClosure C S f := by
      intro heq
      apply hneR
      calc S = boxClosure C S f := heq
        _ = boxClosure C R f := (mem_boxClass_iff.mp hS).2.symm
        _ = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
    obtain ⟨hlam_mem, hlam_ne0, hlam_lt_f, hlam_max⟩ :=
      lambdaElem_mem_outsideBoxGaps_of_ne hSFb hS_ne_cl
    have hT_ins : (T : Set (Fin p →₀ ℕ)) = insert (lambdaElem C S m) (S : Set (Fin p →₀ ℕ)) := by
      rw [hT_adj, coe_adjoinLambda]
    have hlam_T : lambdaElem C S m ∈ T :=
      SetLike.mem_coe.mp (hT_ins ▸ Set.mem_insert _ _)
    have hlam_msg : lambdaElem C S m ∈ msg T := by
      refine ⟨hlam_T, hlam_ne0, fun y hy z hz hsum ↦ ?_⟩
      by_contra! hboth
      have hy_ne : y ≠ lambdaElem C S m := by
        intro heq
        rw [heq] at hsum
        exact hboth.2 (add_left_cancel (a := lambdaElem C S m) (by simpa using hsum.symm))
      have hz_ne : z ≠ lambdaElem C S m := by
        intro heq
        rw [heq] at hsum
        exact hboth.1 (add_right_cancel (b := lambdaElem C S m) (by simpa using hsum.symm))
      have hyS : y ∈ S := by
        have hy' : y ∈ (T : Set (Fin p →₀ ℕ)) := hy
        rw [hT_ins, Set.mem_insert_iff] at hy'
        exact hy'.resolve_left hy_ne
      have hzS : z ∈ S := by
        have hz' : z ∈ (T : Set (Fin p →₀ ℕ)) := hz
        rw [hT_ins, Set.mem_insert_iff] at hz'
        exact hz'.resolve_left hz_ne
      exact hlam_mem.1.2 (hsum ▸ S.add_mem hyS hzS)
    have hlamT_lt : m.toSyn (lambdaElem C T m) < m.toSyn (lambdaElem C S m) := by
      by_cases hT_cl : T = boxClosure C T f
      · rw [(lambdaElem_eq_zero_iff (mem_boxClass_iff.mp hT).1).mpr hT_cl, map_zero]
        exact zero_toSyn_lt hlam_ne0
      · obtain ⟨hlamT_mem, -, -, -⟩ :=
          lambdaElem_mem_outsideBoxGaps_of_ne (mem_boxClass_iff.mp hT).1 hT_cl
        have hS_le_T : S ≤ T := fun z hzS ↦
          SetLike.mem_coe.mp (hT_ins ▸ Set.mem_insert_of_mem _ hzS)
        have hlamT_in_S : lambdaElem C T m ∈ gaps C S \ coneBox C f :=
          ⟨⟨hlamT_mem.1.1, fun hmemS ↦ hlamT_mem.1.2 (hS_le_T hmemS)⟩, hlamT_mem.2⟩
        have hle := hlam_max (lambdaElem C T m) hlamT_in_S
        have hne_lam : lambdaElem C T m ≠ lambdaElem C S m :=
          fun heq ↦ hlamT_mem.1.2 (heq ▸ hlam_T)
        exact lt_of_le_of_ne hle (mt m.toSyn.injective.eq_iff.mp hne_lam)
    have hS_eq : S = eraseGenerator T hlam_msg := SetLike.coe_injective <| by
      rw [eraseGenerator_def, hT_ins]
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hzS ↦ ⟨Or.inr hzS, fun heq ↦ hlam_mem.1.2 (heq ▸ hzS)⟩, ?_⟩
      rintro ⟨rfl | hzS, hz_ne⟩
      · exact (hz_ne rfl).elim
      · exact hzS
    exact ⟨lambdaElem C S m, hlam_msg, hlam_mem.2, hlamT_lt, hlam_lt_f, hS_eq⟩
  · rintro ⟨x, hx_msg, hx_notBox, hlamT_lt, hx_lt_f, rfl⟩
    obtain ⟨hTFb, hTrel⟩ := mem_boxClass_iff.mp hT
    have hTFb' := mem_semigroupsWithFb.mp hTFb
    set S := eraseGenerator T hx_msg
    have hSCone : IsConeSemigroup C S := hTFb'.1.isConeSemigroup.eraseGenerator hx_msg
    have hf_gap : f ∈ gaps C S := by
      rw [gaps_eraseGenerator hTFb'.1.isConeSemigroup.le hx_msg]
      exact Set.mem_insert_of_mem _ (hTFb'.2 ▸ frobenius_mem_gaps hTFb'.1)
    have hSF : HasFrobenius C S := (hasFrobenius_def C S).mpr ⟨hSCone, ⟨f, hf_gap⟩⟩
    have hSfr : frobenius C S m = f :=
      (frobenius_eraseGenerator hTFb'.1.isConeSemigroup hTFb'.1 hx_msg
        (hTFb'.2.symm ▸ hx_lt_f)).trans hTFb'.2
    have hxC : x ∈ C := hTFb'.1.isConeSemigroup.le hx_msg.1
    have hbox_eq : boxClosure C S f = boxClosure C T f := by
      apply SetLike.coe_injective
      ext z
      simp only [SetLike.mem_coe, mem_boxClosure_of_le hSCone.le,
        mem_boxClosure_of_le hTFb'.1.isConeSemigroup.le, S, mem_eraseGenerator]
      constructor
      · rintro (⟨hzT, -⟩ | ⟨hzC, hnc⟩)
        · exact Or.inl hzT
        · exact Or.inr ⟨hzC, hnc⟩
      · rintro (hzT | ⟨hzC, hnc⟩)
        · by_cases hzx : z = x
          · subst hzx
            exact Or.inr ⟨hxC, fun hcone ↦ hx_notBox ⟨hxC, hcone⟩⟩
          · exact Or.inl ⟨hzT, hzx⟩
        · exact Or.inr ⟨hzC, hnc⟩
    have hS_mem : S ∈ boxClass C m f R :=
      mem_boxClass_iff.mpr ⟨mem_semigroupsWithFb.mpr ⟨hSF, hSfr⟩,
        boxRel_trans hTrel hbox_eq.symm⟩
    have hST : S ≠ T := by
      intro heq
      have hmem : x ∈ S := by rw [heq]; exact hx_msg.1
      exact ((mem_eraseGenerator hx_msg).mp hmem).2 rfl
    have hx_outside : x ∈ outsideBoxGaps C S (frobenius C S m) := by
      rw [hSfr, outsideBoxGaps_def, gaps_eraseGenerator hTFb'.1.isConeSemigroup.le hx_msg]
      exact ⟨Set.mem_insert x _, hx_notBox⟩
    have hlamS_non : (outsideBoxGaps C S (frobenius C S m)).Nonempty := ⟨x, hx_outside⟩
    have hlamS_eq : lambdaElem C S m = x := by
      obtain ⟨hlamS_mem, -, -, hlamS_max⟩ := lambdaElem_spec_of_hasFrobenius hSF hlamS_non
      rw [hSfr] at hlamS_mem hlamS_max
      have hle1 : m.toSyn x ≤ m.toSyn (lambdaElem C S m) :=
        hlamS_max x (hSfr ▸ hx_outside)
      have hle2 : m.toSyn (lambdaElem C S m) ≤ m.toSyn x := by
        have hlamS_gap : lambdaElem C S m ∈ insert x (gaps C T) := by
          rw [← gaps_eraseGenerator hTFb'.1.isConeSemigroup.le hx_msg]
          exact hlamS_mem.1
        rcases Set.mem_insert_iff.mp hlamS_gap with heq | hgapT
        · rw [heq]
        · have hnonT : (outsideBoxGaps C T (frobenius C T m)).Nonempty :=
            ⟨lambdaElem C S m, hTFb'.2 ▸ ⟨hgapT, hlamS_mem.2⟩⟩
          obtain ⟨-, -, -, hlamT_max⟩ := lambdaElem_spec_of_hasFrobenius hTFb'.1 hnonT
          have hleT := hlamT_max (lambdaElem C S m) (hTFb'.2 ▸ ⟨hgapT, hlamS_mem.2⟩)
          exact le_trans hleT hlamT_lt.le
      exact m.toSyn.injective (le_antisymm hle2 hle1)
    have hT_ins : (T : Set (Fin p →₀ ℕ)) = insert (lambdaElem C S m) (S : Set (Fin p →₀ ℕ)) := by
      rw [hlamS_eq]
      ext z
      simp only [SetLike.mem_coe, Set.mem_insert_iff, S, mem_eraseGenerator]
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hx_msg.1⟩
      · simp [hzx]
    exact ⟨hS_mem, hT, hST, hT_ins⟩

/-- Repaired Theorem L446–450: for any `R ∈ bSemigroupsWithFb C m f`, `G([R])` is a tree rooted
at `boxClosure C R f = R` with no outgoing edge from the root, a unique directed path from every
`S ∈ boxClass C m f R` to the root, and children of any `T ∈ boxClass C m f R` characterized by
erasing `x ∈ msg T \ coneBox C f` with `lambdaElem C T m ≺ x ≺ f`. -/
theorem thm_classTree {C R : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) :
    boxClosure C R f = R ∧
    R ∈ boxClass C m f R ∧
    (∀ S ∈ boxClass C m f R,
      ∃! l, IsDirectedPath (classTreeEdge C m f R) l S (boxClosure C R f)) ∧
    (¬ ∃ T, classTreeEdge C m f R (boxClosure C R f) T) ∧
    (∀ T ∈ boxClass C m f R,
      {S | classTreeEdge C m f R S T} =
        {S | ∃ x, ∃ hx : x ∈ msg T, x ∉ coneBox C f ∧
          m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
          S = eraseGenerator T hx}) := by
  have hcl : boxClosure C R f = R := boxClosure_eq_of_mem_bSemigroupsWithFb hR
  have hR_cls : R ∈ boxClass C m f R :=
    self_mem_boxClass (bSemigroupsWithFb_mem_semigroupsWithFb hR)
  refine ⟨hcl, hR_cls, ?_, ?_, fun _ hT ↦ classTreeEdge_children_eq hR hT⟩
  · intro S hS
    rw [hcl]
    obtain ⟨l, hl, -⟩ := exists_directedPath_classTree_aux hR (genus C S - genus C R) S hS rfl
    exact ⟨l, hl, fun l' hl' ↦ directedPath_classTree_unique hR hl' hl⟩
  · rw [hcl]
    exact not_classTreeEdge_root hR

/-- Erratum 3, Counterexample 1: at `C = ⊤ ⊆ ℕ²`, `m = degLex`, `f = (2, 2)`, and
`R = bRoot ⊤ (2, 2)`, we have `λ(R) = 0`, so the literal paper formula
`paperClassChildrenSet ⊤ degLex f R` is `∅`, even though `R` has a genuine child in `G([R])`
obtained by erasing `(0, 3) ∈ msg R \ coneBox ⊤ f`. -/
theorem erratum_classTree_root_empty_under_paper_formula :
    bRoot (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (vec2 2 2) ∈
        bSemigroupsWithFb ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) ∧
      paperClassChildrenSet ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2)
          (bRoot ⊤ (vec2 2 2)) = ∅ ∧
      ∃ hx : vec2 0 3 ∈ msg (bRoot (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (vec2 2 2)),
        eraseGenerator (bRoot ⊤ (vec2 2 2)) hx ∈
            boxClass ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2)
              (bRoot ⊤ (vec2 2 2)) ∧
          classTreeEdge ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2)
            (bRoot ⊤ (vec2 2 2)) (eraseGenerator (bRoot ⊤ (vec2 2 2)) hx)
            (bRoot ⊤ (vec2 2 2)) := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  let f := vec2 2 2
  let R := bRoot (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) f
  have hR : R ∈ bSemigroupsWithFb ⊤ m f :=
    bRoot_mem_bSemigroupsWithFb m trivial (by simp [f, vec2_eq_zero_iff])
  have hRFb : R ∈ semigroupsWithFb ⊤ m f := bSemigroupsWithFb_mem_semigroupsWithFb hR
  have hlam0 : lambdaElem ⊤ R m = 0 :=
    (lambdaElem_eq_zero_iff hRFb).mpr (boxClosure_eq_of_mem_bSemigroupsWithFb hR).symm
  have hpaper_empty : paperClassChildrenSet ⊤ m f R = ∅ := by
    ext S
    simp only [mem_paperClassChildrenSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, hne0, -⟩
    exact hne0 hlam0
  have hx_mem : vec2 0 3 ∈ R := by
    rw [mem_bRoot]
    refine Or.inr ⟨trivial, fun hle ↦ ?_⟩
    rw [coneLe_top_iff, vec2_le_vec2] at hle
    omega
  have hx_msg : vec2 0 3 ∈ msg R := by
    refine ⟨hx_mem, by simp [vec2_eq_zero_iff], fun y hy z hz hsum ↦ ?_⟩
    by_contra! hboth
    rw [mem_bRoot] at hy hz
    rcases hy with rfl | ⟨-, hyn⟩
    · exact hboth.1 rfl
    rcases hz with rfl | ⟨-, hzn⟩
    · exact hboth.2 rfl
    rw [coneLe_top_iff, eq_vec2 y, vec2_le_vec2] at hyn
    rw [coneLe_top_iff, eq_vec2 z, vec2_le_vec2] at hzn
    have hy0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hsum
    have hy1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hsum
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_apply_zero, vec2_apply_one] at hy0 hy1
    omega
  have hx_notBox : vec2 0 3 ∉ coneBox (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) f := by
    rw [mem_coneBox, coneLe_top_iff, vec2_le_vec2]
    omega
  have hlam_lt : m.toSyn (lambdaElem ⊤ R m) < m.toSyn (vec2 0 3) := by
    rw [hlam0, map_zero]
    exact zero_toSyn_lt (by simp [vec2_eq_zero_iff])
  have hx_lt_f : m.toSyn (vec2 0 3) < m.toSyn f := by
    change m.toSyn (vec2 0 3) < m.toSyn (vec2 2 2)
    rw [degLex_vec2_lt_iff]
    omega
  obtain ⟨-, hR_cls, -, -, hchildren⟩ := thm_classTree hR
  have hchild : eraseGenerator R hx_msg ∈ {S | classTreeEdge ⊤ m f R S R} := by
    rw [hchildren R hR_cls]
    exact ⟨vec2 0 3, hx_msg, hx_notBox, hlam_lt, hx_lt_f, rfl⟩
  exact ⟨hR, hpaper_empty, hx_msg, hchild.1, hchild⟩

/-- The `B`-semigroup `\mathcal{O}(S)` from Example L485 of `arXiv:2409.06376`, with gaps
`{(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}` in `ℕ²`. -/
def erratum3BSemigroup : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier :=
    {x : Fin 2 →₀ ℕ |
      ¬ ((x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ x 1 = 2) ∨ (x 0 = 1 ∧ x 1 = 0) ∨
        (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 2 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 2))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at ha hb ⊢
    omega

/-- Explicit carrier description of `erratum3BSemigroup`. -/
theorem erratum3BSemigroup_def :
    (erratum3BSemigroup : Set (Fin 2 →₀ ℕ)) =
      {x : Fin 2 →₀ ℕ |
        ¬ ((x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ x 1 = 2) ∨ (x 0 = 1 ∧ x 1 = 0) ∨
          (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 2 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 2))} := by
  rfl

/-- Membership characterization for `erratum3BSemigroup`. -/
@[simp]
theorem mem_erratum3BSemigroup {x : Fin 2 →₀ ℕ} :
    x ∈ erratum3BSemigroup ↔
      ¬ ((x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ x 1 = 2) ∨ (x 0 = 1 ∧ x 1 = 0) ∨
        (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 2 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 2)) := by
  rfl

private def erratum3GapPairs : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}

private lemma erratum3GapPairs_mem_iff {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    (a, b) ∈ erratum3GapPairs ↔
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
        (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 2) := by
  have h : ∀ (u v : Fin 3),
      (u.val, v.val) ∈ erratum3GapPairs ↔
        (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 0) ∨
          (u.val = 1 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 0) ∨ (u.val = 2 ∧ v.val = 2) := by
    decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private lemma mem_gaps_erratum3BSemigroup_iff {x : Fin 2 →₀ ℕ} :
    x ∈ gaps ⊤ erratum3BSemigroup ↔
      x ∈ (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' (erratum3GapPairs : Set (ℕ × ℕ)) := by
  rw [eq_vec2 x]
  simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_erratum3BSemigroup, not_not,
    vec2_apply_zero, vec2_apply_one, Set.mem_image, Finset.mem_coe, vec2_inj]
  constructor
  · intro h
    have hx0 : x 0 < 3 := by omega
    have hx1 : x 1 < 3 := by omega
    exact ⟨(x 0, x 1), (erratum3GapPairs_mem_iff hx0 hx1).mpr h, rfl, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
    rw [← ha, ← hb]
    have hsub : ∀ p ∈ erratum3GapPairs,
        (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 0) ∨
          (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 2) := by decide
    exact hsub (a, b) hab

/-- `erratum3BSemigroup` belongs to `bSemigroupsWithFb ⊤ degLex (vec2 2 2)`. -/
theorem erratum3BSemigroup_mem_bSemigroupsWithFb :
    erratum3BSemigroup ∈
      bSemigroupsWithFb ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  have hCone : IsConeSemigroup ⊤ erratum3BSemigroup := by
    refine ⟨le_top, ?_⟩
    have hgaps : gaps ⊤ erratum3BSemigroup =
        (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' (erratum3GapPairs : Set (ℕ × ℕ)) :=
      Set.ext fun _ ↦ mem_gaps_erratum3BSemigroup_iff
    change (gaps ⊤ erratum3BSemigroup).Finite
    rw [hgaps]
    exact erratum3GapPairs.finite_toSet.image _
  have hf_gap : vec2 2 2 ∈ gaps ⊤ erratum3BSemigroup := by
    simp [mem_gaps]
  have hF : HasFrobenius ⊤ erratum3BSemigroup :=
    (hasFrobenius_def ⊤ erratum3BSemigroup).mpr ⟨hCone, ⟨vec2 2 2, hf_gap⟩⟩
  have hfr : frobenius ⊤ erratum3BSemigroup m = vec2 2 2 := by
    refine (frobenius_eq_iff hF).mpr ⟨hf_gap, fun x hx ↦ ?_⟩
    rw [eq_vec2 x, degLex_vec2_le_iff]
    simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_erratum3BSemigroup, not_not] at hx
    omega
  rw [mem_bSemigroupsWithFb, isBSemigroup_iff_gaps_subset_coneBox hF]
  refine ⟨fun x hx ↦ ?_, hfr⟩
  rw [hfr]
  simp only [mem_coneBox, AddSubmonoid.mem_top, true_and, coneLe_top_iff]
  rw [eq_vec2 x, vec2_le_vec2]
  simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_erratum3BSemigroup, not_not] at hx
  omega

/-- Erratum 3, Counterexample 2: omitting `x ∉ coneBox C f` from the children formula allows
erasing `(1, 2) ∈ msg R ∩ coneBox ⊤ (2, 2)` from `R = erratum3BSemigroup`, which satisfies
`λ(R) = 0 ≺ (1, 2) ≺ (2, 2)` yet leaves the equivalence class `[R]`. -/
theorem erratum_classTree_without_box_guard_leaves_class :
    erratum3BSemigroup ∈
        bSemigroupsWithFb ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) ∧
      ∃ hx : vec2 1 2 ∈ msg erratum3BSemigroup,
        (MonomialOrder.degLex (σ := Fin 2)).toSyn
            (lambdaElem ⊤ erratum3BSemigroup (MonomialOrder.degLex (σ := Fin 2))) <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 1 2) ∧
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 1 2) <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 2 2) ∧
        eraseGenerator erratum3BSemigroup hx ∈
          paperClassChildrenWithoutBoxGuard ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2)
            erratum3BSemigroup ∧
        eraseGenerator erratum3BSemigroup hx ∉
          boxClass ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) erratum3BSemigroup := by
  let m := MonomialOrder.degLex (σ := Fin 2)
  let f := vec2 2 2
  let R := erratum3BSemigroup
  have hR : R ∈ bSemigroupsWithFb ⊤ m f := erratum3BSemigroup_mem_bSemigroupsWithFb
  have hRFb : R ∈ semigroupsWithFb ⊤ m f := bSemigroupsWithFb_mem_semigroupsWithFb hR
  have hlam0 : lambdaElem ⊤ R m = 0 :=
    (lambdaElem_eq_zero_iff hRFb).mpr (boxClosure_eq_of_mem_bSemigroupsWithFb hR).symm
  have hx_mem : vec2 1 2 ∈ R := by
    simp [R]
  have hx_msg : vec2 1 2 ∈ msg R := by
    refine ⟨hx_mem, by simp [vec2_eq_zero_iff], fun y hy z hz hsum ↦ ?_⟩
    have hy0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hsum
    have hy1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hsum
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_apply_zero, vec2_apply_one] at hy0 hy1
    simp only [R, mem_erratum3BSemigroup] at hy hz
    by_cases hyz0 : y = 0
    · exact Or.inl hyz0
    · by_cases hzz0 : z = 0
      · exact Or.inr hzz0
      · exfalso
        have hy_ne : ¬ (y 0 = 0 ∧ y 1 = 0) := fun h ↦ hyz0 (eq_vec2 y ▸ by simp [h.1, h.2])
        have hz_ne : ¬ (z 0 = 0 ∧ z 1 = 0) := fun h ↦ hzz0 (eq_vec2 z ▸ by simp [h.1, h.2])
        omega
  have hlam_lt : m.toSyn (lambdaElem ⊤ R m) < m.toSyn (vec2 1 2) := by
    rw [hlam0, map_zero]
    exact zero_toSyn_lt (by simp [vec2_eq_zero_iff])
  have hx_lt_f : m.toSyn (vec2 1 2) < m.toSyn f := by
    change m.toSyn (vec2 1 2) < m.toSyn (vec2 2 2)
    rw [degLex_vec2_lt_iff]
    omega
  have hmem_paper : eraseGenerator R hx_msg ∈ paperClassChildrenWithoutBoxGuard ⊤ m f R :=
    ⟨vec2 1 2, hx_msg, hlam_lt, hx_lt_f, rfl⟩
  have hnot_cls : eraseGenerator R hx_msg ∉ boxClass ⊤ m f R := by
    intro hcls
    have hrel := (mem_boxClass_iff.mp hcls).2
    rw [boxRel_def, boxClosure_eq_of_mem_bSemigroupsWithFb hR] at hrel
    have hmem_cl : vec2 1 2 ∈ boxClosure ⊤ (eraseGenerator R hx_msg) f := hrel ▸ hx_mem
    rw [mem_boxClosure, coneLe_top_iff, vec2_le_vec2, mem_eraseGenerator] at hmem_cl
    rcases hmem_cl.2 with ⟨-, hne⟩ | hnc
    · exact hne rfl
    · exact hnc ⟨by decide, by decide⟩
  exact ⟨hR, hx_msg, hlam_lt, hx_lt_f, hmem_paper, hnot_cls⟩

end ClassTreeAndErratum3

/-! ### Repaired Algorithm 3 (`AlgCompute[R]`) and full computation of `\mathfrak{C}(Fb = f)` -/

section Algorithm3

variable {p : ℕ}

/-- Repaired child-expansion step of Algorithm 3: given `T`, return all `T \ {x}` for
`x ∈ msg T \ coneBox C f` with `m.toSyn (lambdaElem C T m) < m.toSyn x < m.toSyn f`. -/
def algClassChildren (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | ∃ x, ∃ hx : x ∈ msg T, x ∉ coneBox C f ∧
    m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
    S = eraseGenerator T hx}

/-- Explicit unfolding of `algClassChildren`. -/
theorem algClassChildren_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (T : AddSubmonoid (Fin p →₀ ℕ)) :
    algClassChildren C m f T =
      {S | ∃ x, ∃ hx : x ∈ msg T, x ∉ coneBox C f ∧
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx} := by rfl

/-- Membership characterization for `algClassChildren`. -/
theorem mem_algClassChildren {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {T S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ algClassChildren C m f T ↔
      ∃ x, ∃ hx : x ∈ msg T, x ∉ coneBox C f ∧
        m.toSyn (lambdaElem C T m) < m.toSyn x ∧ m.toSyn x < m.toSyn f ∧
        S = eraseGenerator T hx := by rfl

/-- Level `k` of the breadth-first expansion starting from `boxClosure C S f`. -/
noncomputable def algClassLevel (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) :
    ℕ → Set (AddSubmonoid (Fin p →₀ ℕ))
  | 0 => {boxClosure C S f}
  | k + 1 => ⋃ T ∈ algClassLevel C m f S k, algClassChildren C m f T

/-- Level `0` of `algClassLevel` is `{boxClosure C S f}`. -/
@[simp]
theorem algClassLevel_zero (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) :
    algClassLevel C m f S 0 = {boxClosure C S f} := by rfl

/-- Successor level of `algClassLevel`. -/
@[simp]
theorem algClassLevel_succ (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) (k : ℕ) :
    algClassLevel C m f S (k + 1) =
      ⋃ T ∈ algClassLevel C m f S k, algClassChildren C m f T := by rfl

private lemma algClassLevel_boxClosure (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) (k : ℕ) :
    algClassLevel C m f (boxClosure C S f) k = algClassLevel C m f S k := by
  induction k with
  | zero => simp [boxClosure_idem]
  | succ k ih => simp [algClassLevel_succ, ih]

/-- Repaired Algorithm 3 (`AlgCompute[R]`): union of `algClassLevel C m f S k` for all
`k ≤ frobeniusRank C m f`. -/
noncomputable def algComputeClass (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  ⋃ k ∈ Finset.range (frobeniusRank C m f + 1), algClassLevel C m f S k

/-- Explicit unfolding of `algComputeClass`. -/
theorem algComputeClass_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (S : AddSubmonoid (Fin p →₀ ℕ)) :
    algComputeClass C m f S =
      ⋃ k ∈ Finset.range (frobeniusRank C m f + 1), algClassLevel C m f S k := by rfl

/-- Membership characterization for `algComputeClass`. -/
@[simp]
theorem mem_algComputeClass {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S T : AddSubmonoid (Fin p →₀ ℕ)} :
    T ∈ algComputeClass C m f S ↔
      ∃ k < frobeniusRank C m f + 1, T ∈ algClassLevel C m f S k := by
  simp [algComputeClass_def]

/-- Exact level-genus characterization: for `R ∈ bSemigroupsWithFb C m f` and any `k : ℕ`,
`algClassLevel C m f R k` consists of the members of `boxClass C m f R` of genus `genus C R + k`. -/
theorem algClassLevel_eq {C R : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hR : R ∈ bSemigroupsWithFb C m f) (k : ℕ) :
    algClassLevel C m f R k = {T | T ∈ boxClass C m f R ∧ genus C T = genus C R + k} := by
  induction k with
  | zero =>
    rw [algClassLevel_zero, boxClosure_eq_of_mem_bSemigroupsWithFb hR, Nat.add_zero]
    ext T
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hT ↦ ?_, fun ⟨hT, hgen⟩ ↦ eq_root_of_genus_eq_of_mem_boxClass hR hT hgen⟩
    rw [hT]
    exact ⟨self_mem_boxClass (bSemigroupsWithFb_mem_semigroupsWithFb hR), rfl⟩
  | succ k ih =>
    rw [algClassLevel_succ, ih]
    obtain ⟨-, -, -, -, hchildren⟩ := thm_classTree hR
    ext U
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨T, ⟨hT, hTgen⟩, hUT⟩
      have hEdge : classTreeEdge C m f R U T := by
        have hch := Set.ext_iff.mp (hchildren T hT) U
        exact hch.mpr hUT
      obtain ⟨hU, hneR, hpar⟩ := (classTreeEdge_iff_eq_adjoinLambda hR).mp hEdge
      obtain ⟨hgen_par, hUpos⟩ := genus_adjoinLambda_of_ne hR hU hneR
      rw [← hpar] at hgen_par
      exact ⟨hU, by omega⟩
    · rintro ⟨hU, hUgen⟩
      have hneR : U ≠ R := by
        rintro rfl
        omega
      set T := adjoinLambda C U m
      have hEdge : classTreeEdge C m f R U T :=
        (classTreeEdge_iff_eq_adjoinLambda hR).mpr ⟨hU, hneR, rfl⟩
      have hT : T ∈ boxClass C m f R := hEdge.2.1
      obtain ⟨hTgen, hUpos⟩ := genus_adjoinLambda_of_ne hR hU hneR
      have hUT : U ∈ algClassChildren C m f T := by
        have hch := Set.ext_iff.mp (hchildren T hT) U
        exact hch.mp hEdge
      exact ⟨T, ⟨hT, by change genus C (adjoinLambda C U m) = _; omega⟩, hUT⟩

/-- Exact correctness of repaired Algorithm 3: under `HasFiniteInitialSegments C m`, for any
`S ∈ semigroupsWithFb C m f`, `algComputeClass C m f S = boxClass C m f S`. -/
theorem thm_algComputeClass_eq {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hS : S ∈ semigroupsWithFb C m f) :
    algComputeClass C m f S = boxClass C m f S := by
  let R := boxClosure C S f
  have hR : R ∈ bSemigroupsWithFb C m f := boxClosure_mem_bSemigroupsWithFb hS
  rw [← boxClass_boxClosure C m f S]
  ext T
  rw [mem_algComputeClass]
  constructor
  · rintro ⟨k, -, hkT⟩
    rw [← algClassLevel_boxClosure C m f S k, algClassLevel_eq hR k] at hkT
    exact hkT.1
  · intro hT
    have hTFb := mem_semigroupsWithFb.mp (mem_boxClass_iff.mp hT).1
    have hTgen_le : genus C T ≤ frobeniusRank C m f :=
      hTFb.2 ▸ genus_le_frobeniusRank hfin hTFb.1
    have hRleT := genus_le_of_mem_boxClass hR hT
    refine ⟨genus C T - genus C R, by omega, ?_⟩
    rw [← algClassLevel_boxClosure C m f S, algClassLevel_eq hR]
    exact ⟨hT, by omega⟩

/-- Combined correctness of Algorithms 2 and 3: under `HasFiniteInitialSegments C m`, for any
nonzero `f ∈ C`, the union of `algComputeClass C m f R` over `R ∈ algComputeBFr C m f` equals
`semigroupsWithFb C m f`. -/
theorem thm_algComputeFb_eq {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    (⋃ R ∈ algComputeBFr C m f, algComputeClass C m f R) = semigroupsWithFb C m f := by
  rw [thm_algComputeBFr_eq hfC hf0, semigroupsWithFb_eq_biUnion_boxClass]
  ext S
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨R, hR, hSR⟩
    have hRFb : R ∈ semigroupsWithFb C m f := bSemigroupsWithFb_mem_semigroupsWithFb hR
    rw [thm_algComputeClass_eq hfin hRFb] at hSR
    exact ⟨R, hR, hSR⟩
  · rintro ⟨R, hR, hSR⟩
    have hRFb : R ∈ semigroupsWithFb C m f := bSemigroupsWithFb_mem_semigroupsWithFb hR
    refine ⟨R, hR, ?_⟩
    rwa [thm_algComputeClass_eq hfin hRFb]

end Algorithm3

end Papers.arxiv_2409_06376
