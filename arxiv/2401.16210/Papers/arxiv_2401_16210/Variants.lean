module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.NcpdConjecture
public import Papers.arxiv_2401_16210.PartialResult
public import Papers.arxiv_2401_16210.TightLattice
public import Papers.arxiv_2401_16210.UnionLattice

/-!
# Extensions, Decomposability, and Strengthened Conjectures (`final.tex`)

This module formalizes Section 7 (`final.tex`) of `arXiv:2401.16210`:

- Non-trivial covering zeros $\mathrm{NTCZ}_{\mathbb{B}_S, \mathcal{I}}(X)$
  (`Papers.arxiv_2401_16210.ntcz`), $k$-decomposability
  (`Papers.arxiv_2401_16210.IsKDecomposable`), the $2$-decomposable $\mathrm{NCPD}$ conjecture
  (`Papers.arxiv_2401_16210.TwoDecomposableNCPDConjecture`, `conj:main`), and the settled
  $|\mathrm{NTZ}| \le 1$ case.
- Strengthenings of $\mathrm{NCI}$ and $\mathrm{NCPD}$ (`final.tex` §7):
  - Polarity-matched witnessing trees (`Papers.arxiv_2401_16210.DotTree.IsPolarityMatched`,
    `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNci`,
    `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNcpd`).
  - Left-linear partial dot-algebras (`Papers.arxiv_2401_16210.MemLeftDotAlgebra`) and
    `Papers.arxiv_2401_16210.DotTree.IsLeftLinear`), and their equivalence
    (`Papers.arxiv_2401_16210.memLeftDotAlgebra_iff_exists_dotTree_isLeftLinear`).
  - The polarity-matched, left-linear, and strong variants of the $\mathrm{NCI}$ and $\mathrm{NCPD}$
    conjectures and their implication hierarchy.
- The left-linear adjustment of `fact:annoyingfact`
  (`Papers.arxiv_2401_16210.memLeftDotAlgebra_nti_of_subsingleton_minFiber`,
  `Papers.arxiv_2401_16210.memLeftDotAlgebra_nti_of_isTight`).

## Source correspondence

Source file: `final.tex` (`arXiv:2401.16210`):

- `\label{def:covering-zeros}`: `Papers.arxiv_2401_16210.ntcz`,
  `Papers.arxiv_2401_16210.mem_ntcz_iff`,
  `Papers.arxiv_2401_16210.ntcz_eq_empty_of_notMem`.
- `\label{def:2decomp}`: `Papers.arxiv_2401_16210.IsKDecomposable`,
  `Papers.arxiv_2401_16210.isKDecomposable_def`.
- `\label{conj:main}`: `Papers.arxiv_2401_16210.TwoDecomposableNCPDConjecture`,
  `Papers.arxiv_2401_16210.isKDecomposable_one_of_card_ntz_le_one`,
  `Papers.arxiv_2401_16210.memDotAlgebra_ncpd_of_isKDecomposable_two_of_card_ntz_le_one`.
- Section 7 ("Strengthenings"): `Papers.arxiv_2401_16210.MemLeftDotAlgebra`,
  `Papers.arxiv_2401_16210.DotTree.IsPolarityMatched`,
  `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNci`,
  `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNcpd`,
  `Papers.arxiv_2401_16210.DotTree.IsLeftLinear`,
  `Papers.arxiv_2401_16210.LeftLinearNCIConjecture`,
  `Papers.arxiv_2401_16210.PolarityMatchedNCIConjecture`,
  `Papers.arxiv_2401_16210.StrongNCIConjecture`,
  `Papers.arxiv_2401_16210.LeftLinearNCPDConjecture`,
  `Papers.arxiv_2401_16210.PolarityMatchedNCPDConjecture`,
  `Papers.arxiv_2401_16210.StrongNCPDConjecture`,
  `Papers.arxiv_2401_16210.memLeftDotAlgebra_nti_of_subsingleton_minFiber`,
  `Papers.arxiv_2401_16210.memLeftDotAlgebra_nti_of_isTight`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Non-trivial covering zeros and $k$-decomposability (`final.tex`) -/

section Decomposability

variable {S : Type*} [Fintype S]

/-- Non-trivial covering zeros $\mathrm{NTCZ}_{\mathbb{B}_S, \mathcal{I}}(X)$ of `X` relative to
a downset `I`: minimal elements of `ntz I` strictly above `X`. -/
noncomputable def ntcz (I : Finset (Finset S)) (X : Finset S) : Finset (Finset S) :=
  let : DecidableEq S := Classical.decEq _
  let : DecidableEq (Finset S) := Classical.decEq _
  (ntz I).filter fun Z ↦ X ⊂ Z ∧ ∀ Z' ∈ ntz I, X ⊂ Z' → ¬ Z' ⊂ Z

/-- Membership characterization for `Papers.arxiv_2401_16210.ntcz`. -/
@[simp, grind =]
theorem mem_ntcz_iff {I : Finset (Finset S)} {X Z : Finset S} :
    Z ∈ ntcz I X ↔ Z ∈ ntz I ∧ X ⊂ Z ∧ ∀ Z' ∈ ntz I, X ⊂ Z' → ¬ Z' ⊂ Z := by
  classical
  simp [ntcz]

/-- Whenever `X ∉ I` (for a downset `I`), `ntcz I X = ∅`. -/
theorem ntcz_eq_empty_of_notMem {I : Finset (Finset S)}
    (hI : IsLowerSet (I : Set (Finset S))) {X : Finset S} (hX : X ∉ I) :
    ntcz I X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Z hZ
  rw [mem_ntcz_iff] at hZ
  exact hX (hI hZ.2.1.le (ntz_subset I hZ.1))

/-- A downset `I` of `Finset S` is `k`-decomposable if every `X` in the Boolean lattice has at most
`k` non-trivial covering zeros relative to `I`. -/
def IsKDecomposable (I : Finset (Finset S)) (k : ℕ) : Prop :=
  IsLowerSet (I : Set (Finset S)) ∧ ∀ X : Finset S, (ntcz I X).card ≤ k

/-- Unfolding characterization of `Papers.arxiv_2401_16210.IsKDecomposable`. -/
theorem isKDecomposable_def {I : Finset (Finset S)} {k : ℕ} :
    IsKDecomposable I k ↔
      IsLowerSet (I : Set (Finset S)) ∧ ∀ X : Finset S, (ntcz I X).card ≤ k :=
  Iff.rfl

universe u in
/-- **Conjecture `conj:main` ($2$-decomposable $\mathrm{NCPD}$ conjecture)**: every
`2`-decomposable downset `I` of a finite Boolean lattice belongs to
$\bullet(\mathrm{NCPD}_{\mathbb{B}_S}(I))$. -/
def TwoDecomposableNCPDConjecture : Prop :=
  ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
    IsKDecomposable I 2 → MemDotAlgebra (ncpd I) (I : Set (Finset S))

universe u in
/-- Unfolding characterization of `Papers.arxiv_2401_16210.TwoDecomposableNCPDConjecture`. -/
theorem twoDecomposableNCPDConjecture_def :
    TwoDecomposableNCPDConjecture.{u} ↔
      ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
        IsKDecomposable I 2 → MemDotAlgebra (ncpd I) (I : Set (Finset S)) :=
  Iff.rfl

/-- Any downset with at most one non-trivial zero is `1`-decomposable. -/
theorem isKDecomposable_one_of_card_ntz_le_one {I : Finset (Finset S)}
    (hI : IsLowerSet (I : Set (Finset S))) (hcard : (ntz I).card ≤ 1) :
    IsKDecomposable I 1 := by
  refine ⟨hI, fun X ↦ (Finset.card_le_card ?_).trans hcard⟩
  intro Z hZ
  exact (mem_ntcz_iff.1 hZ).1

/-- Any `2`-decomposable downset with at most one global zero satisfies $\mathrm{NCPD}$ membership
by `Papers.arxiv_2401_16210.memDotAlgebra_ncpd_of_card_ntz_le_one`. -/
theorem memDotAlgebra_ncpd_of_isKDecomposable_two_of_card_ntz_le_one {I : Finset (Finset S)}
    (hk : IsKDecomposable I 2) (hcard : (ntz I).card ≤ 1) :
    MemDotAlgebra (ncpd I) (I : Set (Finset S)) :=
  memDotAlgebra_ncpd_of_card_ntz_le_one hk.1 hcard

end Decomposability

/-! ### 2. Left-linear and polarity-matched strengthenings (`final.tex` §7) -/

section Strengthenings

/-- Left-linear partial dot-algebra $\bullet_{\mathrm{lin}}(F)$ generated by `F`: generated from
`∅` and `F` by iterating single steps of disjoint union with a generator `Y ∈ F` or subset
complement by a generator `Y ∈ F`. -/
inductive MemLeftDotAlgebra {α : Type*} (F : Set (Set α)) : Set α → Prop
  | empty : MemLeftDotAlgebra F ∅
  | mem {X : Set α} : X ∈ F → MemLeftDotAlgebra F X
  | disjUnion_right {X Y : Set α} :
      MemLeftDotAlgebra F X → Y ∈ F → Disjoint X Y → MemLeftDotAlgebra F (X ∪ Y)
  | sdiff_right {X Y : Set α} :
      MemLeftDotAlgebra F X → Y ∈ F → Y ⊆ X → MemLeftDotAlgebra F (X \ Y)

/-- Every left-linear dot-algebra expression gives membership in `MemDotAlgebra F X`. -/
theorem MemLeftDotAlgebra.memDotAlgebra {α : Type*} {F : Set (Set α)} {X : Set α}
    (hX : MemLeftDotAlgebra F X) : MemDotAlgebra F X := by
  induction hX with
  | empty => exact .empty
  | mem h => exact .mem h
  | disjUnion_right _ hY hdisj ih => exact .disjUnion ih (.mem hY) hdisj
  | sdiff_right _ hY hsub ih => exact .sdiff ih (.mem hY) hsub

/-- Monotonicity of `Papers.arxiv_2401_16210.MemLeftDotAlgebra` with respect to generating
family inclusion. -/
theorem MemLeftDotAlgebra.mono {α : Type*} {F₁ F₂ : Set (Set α)} {X : Set α} (hF : F₁ ⊆ F₂)
    (hX : MemLeftDotAlgebra F₁ X) : MemLeftDotAlgebra F₂ X := by
  induction hX with
  | empty => exact .empty
  | mem h => exact .mem (hF h)
  | disjUnion_right _ hY hdisj ih => exact .disjUnion_right ih (hF hY) hdisj
  | sdiff_right _ hY hsub ih => exact .sdiff_right ih (hF hY) hsub

/-- In a witnessing tree `T`, every leaf labeled by a set `U` occurs only with polarity matching
the sign of a prescribed weight function `w : Set α → ℤ`: leaves with `w U > 0` only appear at
even right-depth, and leaves with `w U < 0` only appear at odd right-depth. -/
def DotTree.IsPolarityMatched {α : Type*} (w : Set α → ℤ) (T : DotTree α) : Prop :=
  ∀ p ∈ T.leavesWithRightDepth 0,
    (0 < w p.1 → Even p.2) ∧ (w p.1 < 0 → Odd p.2)

/-- Polarity matching for `NCI(F)`: every intersection `U ∈ intersectionLatticeCarrier F` is used
only positively when `-posetMu U ⊤ > 0` (`posetMu U ⊤ < 0`) and only negatively when
`-posetMu U ⊤ < 0` (`posetMu U ⊤ > 0`). -/
noncomputable def DotTree.IsPolarityMatchedNci {α : Type*} (F : Finset (Set α))
    (T : DotTree α) : Prop :=
  T.IsPolarityMatched fun U ↦
    let : Decidable (U ∈ intersectionLatticeCarrier F) := Classical.propDecidable _
    if hU : U ∈ intersectionLatticeCarrier F then
      -posetMu (⟨U, hU⟩ : IntersectionLattice F) ⊤
    else 0

/-- Leafwise characterization of `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNci`. -/
theorem DotTree.isPolarityMatchedNci_iff {α : Type*} {F : Finset (Set α)} {T : DotTree α} :
    T.IsPolarityMatchedNci F ↔
      ∀ p ∈ T.leavesWithRightDepth 0, ∀ hU : p.1 ∈ intersectionLatticeCarrier F,
        (posetMu (⟨p.1, hU⟩ : IntersectionLattice F) ⊤ < 0 → Even p.2) ∧
        (0 < posetMu (⟨p.1, hU⟩ : IntersectionLattice F) ⊤ → Odd p.2) := by
  classical
  constructor
  · intro h p hp hU
    have hp' := h p hp
    dsimp only at hp'
    rw [dite_eq_left hU] at hp'
    simpa [neg_pos, neg_lt_zero] using hp'
  · intro h p hp
    dsimp only
    split_ifs with hU
    · simpa [neg_pos, neg_lt_zero] using h p hp hU
    · simp

/-- Polarity matching for `NCPD(I)`: every principal downset `Set.Iic X` is used only positively
when `muHat I X > 0` and only negatively when `muHat I X < 0`. -/
noncomputable def DotTree.IsPolarityMatchedNcpd {S : Type*} [Fintype S] (I : Finset (Finset S))
    (T : DotTree (Finset S)) : Prop :=
  T.IsPolarityMatched fun U ↦
    let : Decidable (∃ X : Finset S, Set.Iic X = U) := Classical.propDecidable _
    if h : ∃ X : Finset S, Set.Iic X = U then muHat I (Classical.choose h) else 0

/-- Leafwise characterization of `Papers.arxiv_2401_16210.DotTree.IsPolarityMatchedNcpd`. -/
theorem DotTree.isPolarityMatchedNcpd_iff {S : Type*} [Fintype S] {I : Finset (Finset S)}
    {T : DotTree (Finset S)} :
    T.IsPolarityMatchedNcpd I ↔
      ∀ p ∈ T.leavesWithRightDepth 0, ∀ X : Finset S, Set.Iic X = p.1 →
        (0 < muHat I X → Even p.2) ∧ (muHat I X < 0 → Odd p.2) := by
  classical
  constructor
  · intro h p hp X hX
    have hp' := h p hp
    have hex : ∃ Y : Finset S, Set.Iic Y = p.1 := ⟨X, hX⟩
    dsimp only at hp'
    rw [dite_eq_left hex] at hp'
    have hchoose : Classical.choose hex = X := by
      have hspec : Set.Iic (Classical.choose hex) = Set.Iic X :=
        (Classical.choose_spec hex).trans hX.symm
      exact le_antisymm
        (Set.mem_Iic.1 (hspec ▸ Set.mem_Iic.2 le_rfl))
        (Set.mem_Iic.1 (hspec.symm ▸ Set.mem_Iic.2 le_rfl))
    rwa [hchoose] at hp'
  · intro h p hp
    dsimp only
    split_ifs with hex
    · exact h p hp (Classical.choose hex) (Classical.choose_spec hex)
    · simp

/-- Left-linear witnessing tree: built from `∅` or a leaf, where every union node has `[l, leaf]`
and every complement node has a single `leaf` as its right child. -/
def DotTree.IsLeftLinear {α : Type*} : DotTree α → Prop
  | .empty => True
  | .leaf _ => True
  | .disjUnion [l, .leaf _] => l.IsLeftLinear
  | .disjUnion _ => False
  | .sdiff l (.leaf _) => l.IsLeftLinear
  | .sdiff _ _ => False

/-- An empty witnessing tree is left-linear. -/
@[simp]
theorem DotTree.isLeftLinear_empty {α : Type*} :
    (DotTree.empty : DotTree α).IsLeftLinear := by
  simp [DotTree.IsLeftLinear]

/-- A single-leaf witnessing tree is left-linear. -/
@[simp]
theorem DotTree.isLeftLinear_leaf {α : Type*} (U : Set α) :
    (DotTree.leaf U).IsLeftLinear := by
  simp [DotTree.IsLeftLinear]

/-- A binary disjoint union `[l, leaf U]` is left-linear iff `l` is left-linear. -/
@[simp]
theorem DotTree.isLeftLinear_disjUnion_pair_leaf {α : Type*} (l : DotTree α) (U : Set α) :
    (DotTree.disjUnion [l, .leaf U]).IsLeftLinear ↔ l.IsLeftLinear := by
  simp [DotTree.IsLeftLinear]

/-- A subset complement `sdiff l (leaf U)` is left-linear iff `l` is left-linear. -/
@[simp]
theorem DotTree.isLeftLinear_sdiff_leaf {α : Type*} (l : DotTree α) (U : Set α) :
    (DotTree.sdiff l (.leaf U)).IsLeftLinear ↔ l.IsLeftLinear := by
  simp [DotTree.IsLeftLinear]

/-- A valid left-linear witnessing tree evaluates to an element of `MemLeftDotAlgebra F`. -/
theorem DotTree.IsValid.memLeftDotAlgebra_of_isLeftLinear {α : Type*} {F : Set (Set α)}
    {T : DotTree α} (hvalid : T.IsValid F) (hlin : T.IsLeftLinear) :
    MemLeftDotAlgebra F T.eval := by
  match T with
  | .empty =>
      rw [DotTree.eval_empty]
      exact .empty
  | .leaf U =>
      rw [DotTree.eval_leaf]
      exact .mem ((DotTree.isValid_leaf F U).1 hvalid)
  | .disjUnion [l, .leaf U] =>
      rw [DotTree.isValid_disjUnion] at hvalid
      rcases hvalid with ⟨hmem, hpair⟩
      have hlvalid := hmem l (by simp)
      have hUvalid : U ∈ F := (DotTree.isValid_leaf F U).1 (hmem (.leaf U) (by simp))
      have hlin_l : l.IsLeftLinear := hlin
      have hdisj : Disjoint l.eval U := by
        simpa using hpair
      have heval : (DotTree.disjUnion [l, .leaf U]).eval = l.eval ∪ U := by
        simp [DotTree.eval_disjUnion]
      rw [heval]
      exact .disjUnion_right (hlvalid.memLeftDotAlgebra_of_isLeftLinear hlin_l) hUvalid hdisj
  | .disjUnion [] =>
      simp [DotTree.IsLeftLinear] at hlin
  | .disjUnion [l] =>
      cases l <;> simp [DotTree.IsLeftLinear] at hlin
  | .disjUnion [_, .empty] =>
      simp [DotTree.IsLeftLinear] at hlin
  | .disjUnion [_, .disjUnion _] =>
      simp [DotTree.IsLeftLinear] at hlin
  | .disjUnion [_, .sdiff _ _] =>
      simp [DotTree.IsLeftLinear] at hlin
  | .disjUnion (_ :: _ :: _ :: _) =>
      simp [DotTree.IsLeftLinear] at hlin
  | .sdiff l (.leaf U) =>
      rw [DotTree.isValid_sdiff] at hvalid
      rcases hvalid with ⟨hlvalid, hUvalid, hsub⟩
      have hUF : U ∈ F := (DotTree.isValid_leaf F U).1 hUvalid
      have hlin_l : l.IsLeftLinear := hlin
      rw [DotTree.eval_leaf] at hsub
      rw [DotTree.eval_sdiff, DotTree.eval_leaf]
      exact .sdiff_right (hlvalid.memLeftDotAlgebra_of_isLeftLinear hlin_l) hUF hsub
  | .sdiff _ .empty =>
      simp [DotTree.IsLeftLinear] at hlin
  | .sdiff _ (.disjUnion _) =>
      simp [DotTree.IsLeftLinear] at hlin
  | .sdiff _ (.sdiff _ _) =>
      simp [DotTree.IsLeftLinear] at hlin

/-- Membership in `MemLeftDotAlgebra F X` holds if and only if there exists a valid left-linear
witnessing tree over `F` evaluating to `X`. -/
theorem memLeftDotAlgebra_iff_exists_dotTree_isLeftLinear {α : Type*} {F : Set (Set α)}
    {X : Set α} :
    MemLeftDotAlgebra F X ↔
      ∃ T : DotTree α, T.IsValid F ∧ T.IsLeftLinear ∧ T.eval = X := by
  constructor
  · intro hX
    induction hX with
    | empty => exact ⟨.empty, DotTree.isValid_empty F, trivial, DotTree.eval_empty⟩
    | mem h => exact ⟨.leaf _, (DotTree.isValid_leaf F _).2 h, trivial, DotTree.eval_leaf _⟩
    | @disjUnion_right _ Y _ hY hdisj ih =>
        obtain ⟨l, hlvalid, hllin, rfl⟩ := ih
        refine ⟨.disjUnion [l, .leaf Y], ?_, hllin, ?_⟩
        · rw [DotTree.isValid_disjUnion]
          refine ⟨fun t ht ↦ ?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hlvalid
            · exact (DotTree.isValid_leaf F Y).2 hY
          · simp [hdisj]
        · simp [DotTree.eval_disjUnion]
    | @sdiff_right _ Y _ hY hsub ih =>
        obtain ⟨l, hlvalid, hllin, rfl⟩ := ih
        exact ⟨.sdiff l (.leaf Y),
          (DotTree.isValid_sdiff F l (.leaf Y)).2 ⟨hlvalid, (DotTree.isValid_leaf F Y).2 hY,
            by simpa only [DotTree.eval_leaf] using hsub⟩,
          hllin, by simp only [DotTree.eval_sdiff, DotTree.eval_leaf]⟩
  · rintro ⟨T, hvalid, hlin, rfl⟩
    exact hvalid.memLeftDotAlgebra_of_isLeftLinear hlin

universe u in
/-- **Left-linear $\mathrm{NCI}$ conjecture** (`final.tex` §7):
$\hat{1}_L \in \bullet_{\mathrm{lin}}(\mathrm{NCI}(L))$. -/
def LeftLinearNCIConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsNonTrivialFamily F → MemLeftDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α)))

universe u in
/-- **Polarity-matched $\mathrm{NCI}$ conjecture** (`final.tex` §7). -/
def PolarityMatchedNCIConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsNonTrivialFamily F →
      ∃ T : DotTree α, T.IsValid (nci F : Set (Set α)) ∧
        T.eval = ⋃₀ (F : Set (Set α)) ∧ T.IsPolarityMatchedNci F

universe u in
/-- **Strong $\mathrm{NCI}$ conjecture** (`final.tex` §7): combines left-linearity and exact
polarity matching. -/
def StrongNCIConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsNonTrivialFamily F →
      ∃ T : DotTree α, T.IsValid (nci F : Set (Set α)) ∧
        T.eval = ⋃₀ (F : Set (Set α)) ∧ T.IsLeftLinear ∧ T.IsPolarityMatchedNci F

universe u in
/-- **Left-linear $\mathrm{NCPD}$ conjecture** (`final.tex` §7). -/
def LeftLinearNCPDConjecture : Prop :=
  ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
    IsLowerSet (I : Set (Finset S)) → MemLeftDotAlgebra (ncpd I) (I : Set (Finset S))

universe u in
/-- **Polarity-matched $\mathrm{NCPD}$ conjecture** (`final.tex` §7). -/
def PolarityMatchedNCPDConjecture : Prop :=
  ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
    IsLowerSet (I : Set (Finset S)) →
      ∃ T : DotTree (Finset S), T.IsValid (ncpd I) ∧
        T.eval = (I : Set (Finset S)) ∧ T.IsPolarityMatchedNcpd I

universe u in
/-- **Strong $\mathrm{NCPD}$ conjecture** (`final.tex` §7). -/
def StrongNCPDConjecture : Prop :=
  ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
    IsLowerSet (I : Set (Finset S)) →
      ∃ T : DotTree (Finset S), T.IsValid (ncpd I) ∧
        T.eval = (I : Set (Finset S)) ∧ T.IsLeftLinear ∧ T.IsPolarityMatchedNcpd I

universe u in
/-- `StrongNCIConjecture` implies `LeftLinearNCIConjecture`. -/
theorem StrongNCIConjecture.leftLinear (h : StrongNCIConjecture.{u}) :
    LeftLinearNCIConjecture.{u} := by
  intro α F hF
  obtain ⟨T, hvalid, heval, hlin, _⟩ := h hF
  exact heval ▸ hvalid.memLeftDotAlgebra_of_isLeftLinear hlin

universe u in
/-- `StrongNCIConjecture` implies `PolarityMatchedNCIConjecture`. -/
theorem StrongNCIConjecture.polarityMatched (h : StrongNCIConjecture.{u}) :
    PolarityMatchedNCIConjecture.{u} := by
  intro α F hF
  obtain ⟨T, hvalid, heval, _, hpol⟩ := h hF
  exact ⟨T, hvalid, heval, hpol⟩

universe u in
/-- `LeftLinearNCIConjecture` implies `NonCancellingIntersectionsConjecture`. -/
theorem LeftLinearNCIConjecture.nonCancellingIntersections (h : LeftLinearNCIConjecture.{u}) :
    NonCancellingIntersectionsConjecture.{u} := by
  rw [nonCancellingIntersectionsConjecture_def]
  exact fun hF ↦ (h hF).memDotAlgebra

universe u in
/-- `PolarityMatchedNCIConjecture` implies `NonCancellingIntersectionsConjecture`. -/
theorem PolarityMatchedNCIConjecture.nonCancellingIntersections
    (h : PolarityMatchedNCIConjecture.{u}) :
    NonCancellingIntersectionsConjecture.{u} := by
  rw [nonCancellingIntersectionsConjecture_def]
  intro α F hF
  obtain ⟨T, hvalid, heval, _⟩ := h hF
  exact heval ▸ hvalid.eval_memDotAlgebra

universe u in
/-- `StrongNCPDConjecture` implies `LeftLinearNCPDConjecture`. -/
theorem StrongNCPDConjecture.leftLinear (h : StrongNCPDConjecture.{u}) :
    LeftLinearNCPDConjecture.{u} := by
  intro S _ I hI
  obtain ⟨T, hvalid, heval, hlin, _⟩ := h hI
  exact heval ▸ hvalid.memLeftDotAlgebra_of_isLeftLinear hlin

universe u in
/-- `StrongNCPDConjecture` implies `PolarityMatchedNCPDConjecture`. -/
theorem StrongNCPDConjecture.polarityMatched (h : StrongNCPDConjecture.{u}) :
    PolarityMatchedNCPDConjecture.{u} := by
  intro S _ I hI
  obtain ⟨T, hvalid, heval, _, hpol⟩ := h hI
  exact ⟨T, hvalid, heval, hpol⟩

universe u in
/-- `LeftLinearNCPDConjecture` implies `NonCancellingPrincipalDownsetsConjecture`. -/
theorem LeftLinearNCPDConjecture.nonCancellingPrincipalDownsets (h : LeftLinearNCPDConjecture.{u}) :
    NonCancellingPrincipalDownsetsConjecture.{u} := by
  rw [nonCancellingPrincipalDownsetsConjecture_def]
  exact fun hI ↦ (h hI).memDotAlgebra

universe u in
/-- `PolarityMatchedNCPDConjecture` implies `NonCancellingPrincipalDownsetsConjecture`. -/
theorem PolarityMatchedNCPDConjecture.nonCancellingPrincipalDownsets
    (h : PolarityMatchedNCPDConjecture.{u}) :
    NonCancellingPrincipalDownsetsConjecture.{u} := by
  rw [nonCancellingPrincipalDownsetsConjecture_def]
  intro S _ I hI
  obtain ⟨T, hvalid, heval, _⟩ := h hI
  exact heval ▸ hvalid.eval_memDotAlgebra

private lemma memLeftDotAlgebra_toggle_aux {α : Type*} {F : Finset (Set α)}
    (hsub : ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Subsingleton) :
    ∀ (n : ℕ) (D : Finset (IntersectionLattice F)),
      D.card ≤ n → IsLowerSet (D : Set (IntersectionLattice F)) →
      (⊤ : IntersectionLattice F) ∉ D →
      ∀ (Fbig : Set (Set α)),
      ((D.image Subtype.val : Finset (Set α)) : Set (Set α)) ⊆ Fbig →
      ∀ X Y : Set α, X ⊆ ⋃ U ∈ D, minFiber F U →
        MemLeftDotAlgebra Fbig Y →
        MemLeftDotAlgebra Fbig ((Y \ X) ∪ (X \ Y)) := by
  classical
  intro n
  induction n with
  | zero =>
      intro D hcard _ _ Fbig _ X Y hX hY
      have hD0 : D = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      subst hD0
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at hX
      subst hX
      simpa using hY
  | succ n ih =>
      intro D hcard hlower htop Fbig hFbig X Y hX hY
      by_cases hDe : D = ∅
      · subst hDe
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.subset_empty_iff] at hX
        subst hX
        simpa using hY
      · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.2 hDe
        obtain ⟨U, hUD, hUmax⟩ :=
          D.exists_max_image (fun V : IntersectionLattice F ↦ (Finset.Iic V).card) hDne
        have hUmax_poset : ∀ V ∈ D, U ≤ V → V = U := by
          intro V hVD hUV
          by_contra hne
          have hlt : Finset.Iic U ⊂ Finset.Iic V :=
            Finset.ssubset_iff_subset_ne.2 ⟨Finset.Iic_subset_Iic.2 hUV, fun heq ↦ by
              have hmem : V ∈ Finset.Iic U := heq ▸ Finset.mem_Iic.2 le_rfl
              exact hne (le_antisymm (Finset.mem_Iic.1 hmem) hUV)⟩
          have hcard_lt : (Finset.Iic U).card < (Finset.Iic V).card := Finset.card_lt_card hlt
          exact absurd (hUmax V hVD) (not_le_of_gt hcard_lt)
        let D' := D.erase U
        have hD'card : D'.card ≤ n := by
          have hcard_eq : D'.card = D.card - 1 := Finset.card_erase_of_mem hUD
          omega
        have hD'lower : IsLowerSet (D' : Set (IntersectionLattice F)) := by
          intro V W hWV hVD'
          rw [Finset.mem_coe, Finset.mem_erase] at hVD' ⊢
          refine ⟨fun hWU ↦ hVD'.1 (hUmax_poset V hVD'.2 (hWU ▸ hWV)), hlower hWV hVD'.2⟩
        have hD'top : (⊤ : IntersectionLattice F) ∉ D' := fun h ↦ htop (Finset.erase_subset _ _ h)
        have hD'sub : ((D'.image Subtype.val : Finset (Set α)) : Set (Set α)) ⊆ Fbig := by
          intro W hW
          rw [Finset.mem_coe, Finset.mem_image] at hW
          obtain ⟨V, hVD', rfl⟩ := hW
          exact hFbig (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.erase_subset _ _ hVD')))
        have hUne : U ≠ ⊤ := fun heq ↦ htop (heq ▸ hUD)
        have hUD_mem : U.1 ∈ Fbig := hFbig (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hUD))
        by_cases hfib : (minFiber F U).Nonempty
        · obtain ⟨x, hxU⟩ := hfib
          have hxU_val : x ∈ U.1 := minFiber_subset_val U hxU
          have hU_sub_D' : U.1 \ {x} ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y ⟨hyU, hyx⟩
            have hy_union : y ∈ ⋃₀ (F : Set (Set α)) :=
              subset_sUnion_of_mem_intersectionLatticeCarrier U.2 hyU
            let V := minContaining F y
            have hVU : V ≤ U := (minContaining_le_iff hy_union U).2 hyU
            have hVne : V ≠ U :=
              fun heq ↦ hyx (hsub U hUne (mem_minFiber.2 ⟨hy_union, heq⟩) hxU)
            have hVD' : V ∈ D' := Finset.mem_erase.2 ⟨hVne, hlower hVU hUD⟩
            exact Set.mem_biUnion hVD' (mem_minFiber.2 ⟨hy_union, rfl⟩)
          have hXD' : X \ {x} ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y ⟨hyX, hyx⟩
            obtain ⟨V, hV⟩ := Set.mem_iUnion.1 (hX hyX)
            obtain ⟨hVD, hyV⟩ := Set.mem_iUnion.1 hV
            have hVU : V ≠ U := fun heq ↦ hyx (hsub U hUne (heq ▸ hyV) hxU)
            exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hVU, hVD⟩) hyV
          by_cases hxX : x ∈ X
          · have htoggle_sing : ∀ {Z : Set α}, MemLeftDotAlgebra Fbig Z →
                MemLeftDotAlgebra Fbig ((Z \ {x}) ∪ ({x} \ Z)) := by
              intro Z hZ
              by_cases hxZ : x ∈ Z
              · have hKsub : U.1 \ Z ⊆ ⋃ V ∈ D', minFiber F V :=
                  fun y hy ↦ hU_sub_D' ⟨hy.1, fun hyx ↦ hy.2 (hyx ▸ hxZ)⟩
                have hstep1 := ih D' hD'card hD'lower hD'top Fbig hD'sub (U.1 \ Z) Z hKsub hZ
                have hUsub : U.1 ⊆ (Z \ (U.1 \ Z)) ∪ ((U.1 \ Z) \ Z) := by
                  intro y hyU
                  by_cases hyZ : y ∈ Z
                  · exact Or.inl ⟨hyZ, fun h ↦ h.2 hyZ⟩
                  · exact Or.inr ⟨⟨hyU, hyZ⟩, hyZ⟩
                have hstep2 : MemLeftDotAlgebra Fbig
                    (((Z \ (U.1 \ Z)) ∪ ((U.1 \ Z) \ Z)) \ U.1) :=
                  .sdiff_right hstep1 hUD_mem hUsub
                have heq2 : ((Z \ (U.1 \ Z)) ∪ ((U.1 \ Z) \ Z)) \ U.1 = Z \ U.1 := by
                  ext y
                  simp only [Set.mem_sdiff, Set.mem_union]
                  tauto
                rw [heq2] at hstep2
                have hK'sub : Z ∩ (U.1 \ {x}) ⊆ ⋃ V ∈ D', minFiber F V :=
                  fun _ hy ↦ hU_sub_D' hy.2
                have hstep3 := ih D' hD'card hD'lower hD'top Fbig hD'sub
                  (Z ∩ (U.1 \ {x})) (Z \ U.1) hK'sub hstep2
                have heq3 :
                    ((Z \ U.1) \ (Z ∩ (U.1 \ {x}))) ∪ ((Z ∩ (U.1 \ {x})) \ (Z \ U.1)) =
                    (Z \ {x}) ∪ ({x} \ Z) := by
                  ext y
                  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff,
                    Set.mem_singleton_iff]
                  constructor
                  · rintro (⟨⟨hyZ, hyU⟩, _⟩ | ⟨⟨hyZ, hyU, hyx⟩, _⟩)
                    · exact Or.inl ⟨hyZ, fun hyx ↦ hyU (hyx ▸ hxU_val)⟩
                    · exact Or.inl ⟨hyZ, hyx⟩
                  · rintro (⟨hyZ, hyx⟩ | ⟨rfl, hyZ⟩)
                    · by_cases hyU : y ∈ U.1
                      · exact Or.inr ⟨⟨hyZ, hyU, hyx⟩, fun h ↦ h.2 hyU⟩
                      · exact Or.inl ⟨⟨hyZ, hyU⟩, fun h ↦ hyU h.2.1⟩
                    · exact absurd hxZ hyZ
                rwa [heq3] at hstep3
              · have hKsub : Z ∩ U.1 ⊆ ⋃ V ∈ D', minFiber F V :=
                  fun y hy ↦ hU_sub_D' ⟨hy.2, fun hyx ↦ hxZ (hyx ▸ hy.1)⟩
                have hstep1 := ih D' hD'card hD'lower hD'top Fbig hD'sub (Z ∩ U.1) Z hKsub hZ
                have heq1 : (Z \ (Z ∩ U.1)) ∪ ((Z ∩ U.1) \ Z) = Z \ U.1 := by
                  ext y
                  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
                  tauto
                rw [heq1] at hstep1
                have hstep2 : MemLeftDotAlgebra Fbig ((Z \ U.1) ∪ U.1) :=
                  .disjUnion_right hstep1 hUD_mem Set.disjoint_sdiff_left
                have hK'sub : (U.1 \ {x}) \ Z ⊆ ⋃ V ∈ D', minFiber F V :=
                  fun _ hy ↦ hU_sub_D' hy.1
                have hstep3 := ih D' hD'card hD'lower hD'top Fbig hD'sub
                  ((U.1 \ {x}) \ Z) ((Z \ U.1) ∪ U.1) hK'sub hstep2
                have heq3 : ((((Z \ U.1) ∪ U.1) \ ((U.1 \ {x}) \ Z)) ∪
                    (((U.1 \ {x}) \ Z) \ ((Z \ U.1) ∪ U.1))) = (Z \ {x}) ∪ ({x} \ Z) := by
                  ext y
                  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
                  constructor
                  · rintro (⟨(⟨hyZ, _⟩ | hyU), hnot⟩ | ⟨⟨⟨hyU, _⟩, _⟩, hnot⟩)
                    · exact Or.inl ⟨hyZ, fun hyx ↦ hxZ (hyx ▸ hyZ)⟩
                    · by_cases hyZ : y ∈ Z
                      · exact Or.inl ⟨hyZ, fun hyx ↦ hxZ (hyx ▸ hyZ)⟩
                      · by_cases hyx : y = x
                        · exact Or.inr ⟨hyx, hyZ⟩
                        · exact absurd ⟨⟨hyU, hyx⟩, hyZ⟩ hnot
                    · exact absurd (Or.inr hyU) hnot
                  · rintro (⟨hyZ, _⟩ | ⟨rfl, _⟩)
                    · refine Or.inl ⟨?_, fun h ↦ h.2 hyZ⟩
                      by_cases hyU : y ∈ U.1
                      · exact Or.inr hyU
                      · exact Or.inl ⟨hyZ, hyU⟩
                    · exact Or.inl ⟨Or.inr hxU_val, fun h ↦ h.1.2 rfl⟩
                rwa [heq3] at hstep3
            have hstepA := htoggle_sing hY
            have hstepB := ih D' hD'card hD'lower hD'top Fbig hD'sub
              (X \ {x}) ((Y \ {x}) ∪ ({x} \ Y)) hXD' hstepA
            have heqAB : ((((Y \ {x}) ∪ ({x} \ Y)) \ (X \ {x})) ∪
                ((X \ {x}) \ ((Y \ {x}) ∪ ({x} \ Y)))) = (Y \ X) ∪ (X \ Y) := by
              ext y
              simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
              by_cases hyx : y = x
              · subst hyx
                simp [hxX]
              · simp only [hyx, not_false_eq_true, and_true, false_and, or_false]
            rwa [heqAB] at hstepB
          · have hXsub' : X ⊆ ⋃ V ∈ D', minFiber F V :=
              fun y hyX ↦ hXD' ⟨hyX, fun hyx ↦ hxX (hyx ▸ hyX)⟩
            exact ih D' hD'card hD'lower hD'top Fbig hD'sub X Y hXsub' hY
        · rw [Set.not_nonempty_iff_eq_empty] at hfib
          have hXD' : X ⊆ ⋃ V ∈ D', minFiber F V := by
            intro y hyX
            obtain ⟨V, hV⟩ := Set.mem_iUnion.1 (hX hyX)
            obtain ⟨hVD, hyV⟩ := Set.mem_iUnion.1 hV
            have hVU : V ≠ U := fun heq ↦ by
              rw [heq, hfib] at hyV
              exact hyV
            exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hVU, hVD⟩) hyV
          exact ih D' hD'card hD'lower hD'top Fbig hD'sub X Y hXD' hY

/-- **Left-linear strengthening of `fact:annoyingfact`** (`final.tex` §7): if `F` is a
non-trivial set family such that at most one element of $\bigcup \mathcal{F}$ has $\min_L(x) = U$
for every $U \neq \hat{1}$, then every subset of $\bigcup \mathcal{F}$ belongs to the left-linear
partial dot-algebra $\bullet_{\mathrm{lin}}(\mathrm{NTI}(L))$. -/
theorem memLeftDotAlgebra_nti_of_subsingleton_minFiber {α : Type*} {F : Finset (Set α)}
    (hF : IsNonTrivialFamily F)
    (hsub : ∀ U : IntersectionLattice F, U ≠ ⊤ → (minFiber F U).Subsingleton)
    {X : Set α} (hX : X ⊆ ⋃₀ (F : Set (Set α))) :
    MemLeftDotAlgebra (nti F : Set (Set α)) X := by
  classical
  have hlower : IsLowerSet (nonTopElems F : Set (IntersectionLattice F)) := by
    intro U V hVU hU
    rw [Finset.mem_coe, mem_nonTopElems] at hU ⊢
    exact fun hVtop ↦ hU (top_unique (hVtop ▸ hVU))
  have htop : (⊤ : IntersectionLattice F) ∉ nonTopElems F := top_notMem_nonTopElems F
  have hXsub : X ⊆ ⋃ U ∈ nonTopElems F, minFiber F U := by
    intro x hxX
    have hx := hX hxX
    exact Set.mem_biUnion (mem_nonTopElems.2 (minContaining_ne_top hF hx))
      (mem_minFiber.2 ⟨hx, rfl⟩)
  have himg : (nonTopElems F).image Subtype.val = nti F := by
    ext U
    rw [Finset.mem_image, mem_nti_iff]
    constructor
    · rintro ⟨V, hV, rfl⟩
      rw [mem_nonTopElems] at hV
      exact ⟨V.2, fun heq ↦ hV (Subtype.ext heq)⟩
    · rintro ⟨hU, hUne⟩
      refine ⟨⟨U, hU⟩, mem_nonTopElems.2 (fun heq ↦ hUne (congrArg Subtype.val heq)), rfl⟩
  have hFbig : ((nonTopElems F).image Subtype.val : Set (Set α)) ⊆ (nti F : Set (Set α)) := by
    rw [himg]
  have hmem := memLeftDotAlgebra_toggle_aux hsub (nonTopElems F).card (nonTopElems F) le_rfl
    hlower htop (nti F : Set (Set α)) hFbig X ∅ hXsub .empty
  have hsimp : (∅ \ X) ∪ (X \ ∅) = X := by
    ext y
    simp
  rwa [hsimp] at hmem

/-- **Left-linear `fact:annoyingfact` on tight lattices** (`final.tex` §7). -/
theorem memLeftDotAlgebra_nti_of_isTight {α : Type*} {F : Finset (Set α)}
    (hF : IsNonTrivialFamily F) (hT : IsTight F) {X : Set α} (hX : X ⊆ ⋃₀ (F : Set (Set α))) :
    MemLeftDotAlgebra (nti F : Set (Set α)) X :=
  memLeftDotAlgebra_nti_of_subsingleton_minFiber hF hT.subsingleton_minFiber hX

end Strengthenings

end

end Papers.arxiv_2401_16210
