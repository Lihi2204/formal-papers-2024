module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Ruijun Wang, and Tianhao Wang, "Continuous Edge Chromatic Numbers of Abelian Group
Actions", arXiv:2406.02825v1 (2024-06-04), https://arxiv.org/abs/2406.02825v1. Original paper
copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Grid.IntRect

/-!
# Color Palette, Edge Predicates, Conditions, and Symmetries for Integer Rectangles

Foundational definitions and API for Section 4.1 of Gao--Wang--Wang (`arXiv:2406.02825v1`) on
`SimpleGraph.intLatticeGraph n` and `Combinatorics.Grid.GenIntRect n`: $(2n+1)$-color palette,
rectangle edge predicates, boundary/core/$t$-shifted core conditions, and lattice symmetries.

## Main declarations

- `RectColor`, `boundaryColor`, `interiorColor`, `coreSpecialColor`, `IsNonCoreColor`,
  `nonCoreColorEquiv`, `liftRectColor`, `swapBoundaryColor`: $(2n+1)$-color palette and $2n$-color
  non-core subpalette.
- `IsParallelEdge`, `IsParallelSym2Edge`, `InRectEdge`, `InRectSym2Edge`, `AdjToRectEdge`,
  `InOrAdjRectEdge`, `InOrAdjRectSym2Edge`, `BoundaryRectEdge`: rectangle edge predicates.
- `IsProperOnRectAndAdj`, `SatisfiesBoundaryCondition`, `rectShiftedCore`, `rectCore`,
  `rectCoreOpt`, `SatisfiesShiftedCoreCondition`, `SatisfiesCoreCondition`: coloring conditions.
- `translateRect`, `swapCoordRect`, `satisfiesBoundaryCondition_translate`,
  `satisfiesShiftedCoreCondition_translate`, `satisfiesCoreCondition_translate`,
  `satisfiesBoundaryCondition_swapCoord`: translation and coordinate-permutation symmetries.

## Source correspondence

- `main.tex` (Section 4.1, lines 315--330, 521--530, 595--605),
  `arXiv:2406.02825v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02825

open SimpleGraph Combinatorics.Grid

section ColorPalette

/-- The $(2n+1)$-element color palette $\{c_0, \dots, c_{n-1}\} \sqcup \{0, \dots, n\}$. -/
abbrev RectColor (n : ℕ) : Type := Fin n ⊕ Fin (n + 1)
lemma card_rectColor (n : ℕ) : Fintype.card (RectColor n) = 2 * n + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Boundary color $c_i$ for edges adjacent to a rectangle and parallel to $\mathbf{e}_i$. -/
def boundaryColor {n : ℕ} (i : Fin n) : RectColor n := Sum.inl i
lemma boundaryColor_def {n : ℕ} (i : Fin n) : boundaryColor i = Sum.inl i := by rfl
@[simp, grind =] lemma boundaryColor_inj {n : ℕ} {i j : Fin n} :
    boundaryColor i = boundaryColor j ↔ i = j := by exact Sum.inl.injEq i j ▸ Iff.rfl

/-- Interior color corresponding to index $j \in \mathrm{Fin}\,(n + 1)$. -/
def interiorColor {n : ℕ} (j : Fin (n + 1)) : RectColor n := Sum.inr j
lemma interiorColor_def {n : ℕ} (j : Fin (n + 1)) : interiorColor j = Sum.inr j := by rfl
@[simp, grind =] lemma interiorColor_inj {n : ℕ} {i j : Fin (n + 1)} :
    interiorColor i = interiorColor j ↔ i = j := by exact Sum.inr.injEq i j ▸ Iff.rfl
@[simp] lemma boundaryColor_ne_interiorColor {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    boundaryColor i ≠ interiorColor j := by simp [boundaryColor_def, interiorColor_def]
@[simp] lemma interiorColor_ne_boundaryColor {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    interiorColor j ≠ boundaryColor i := by simp [boundaryColor_def, interiorColor_def]

lemma rectColor_eq_cases {n : ℕ} (col : RectColor n) :
    (∃ i : Fin n, col = boundaryColor i) ∨ ∃ j : Fin (n + 1), col = interiorColor j := by
  rcases col with i | j <;> [exact Or.inl ⟨i, by rfl⟩; exact Or.inr ⟨j, by rfl⟩]

/-- Distinguished $(n+1)$-st interior color, permitted only on edges of the (shifted) core. -/
def coreSpecialColor (n : ℕ) : RectColor n := Sum.inr (Fin.last n)
lemma coreSpecialColor_def (n : ℕ) : coreSpecialColor n = Sum.inr (Fin.last n) := by rfl
@[simp] lemma boundaryColor_ne_coreSpecialColor {n : ℕ} (i : Fin n) :
    boundaryColor i ≠ coreSpecialColor n := by simp [boundaryColor_def, coreSpecialColor_def]
@[simp] lemma coreSpecialColor_ne_boundaryColor {n : ℕ} (i : Fin n) :
    coreSpecialColor n ≠ boundaryColor i := by simp [boundaryColor_def, coreSpecialColor_def]
@[simp] lemma interiorColor_castSucc_ne_coreSpecialColor {n : ℕ} (j : Fin n) :
    interiorColor j.castSucc ≠ coreSpecialColor n := by
  simp [interiorColor_def, coreSpecialColor_def, Fin.castSucc_ne_last]

/-- Predicate holding on the $2n$ non-core colors (excluding `coreSpecialColor`). -/
def IsNonCoreColor {n : ℕ} (col : RectColor n) : Prop := col ≠ coreSpecialColor n
lemma isNonCoreColor_def {n : ℕ} (col : RectColor n) :
    IsNonCoreColor col = (col ≠ coreSpecialColor n) := by rfl
@[simp, grind =] lemma isNonCoreColor_iff {n : ℕ} {col : RectColor n} :
    IsNonCoreColor col ↔ col ≠ coreSpecialColor n := by rfl
instance instDecidablePredIsNonCoreColor (n : ℕ) : DecidablePred (@IsNonCoreColor n) :=
  fun col ↦ inferInstanceAs (Decidable (col ≠ coreSpecialColor n))
lemma isNonCoreColor_boundaryColor {n : ℕ} (i : Fin n) : IsNonCoreColor (boundaryColor i) := by
  simp [isNonCoreColor_iff]
lemma isNonCoreColor_interiorColor_castSucc {n : ℕ} (j : Fin n) :
    IsNonCoreColor (interiorColor j.castSucc) := by simp [isNonCoreColor_iff]
lemma not_isNonCoreColor_coreSpecialColor (n : ℕ) : ¬ IsNonCoreColor (coreSpecialColor n) := by
  simp [isNonCoreColor_iff]
lemma isNonCoreColor_iff_exists {n : ℕ} {col : RectColor n} :
    IsNonCoreColor col ↔
      (∃ i : Fin n, col = boundaryColor i) ∨ ∃ j : Fin n, col = interiorColor j.castSucc := by
  rcases col with i | j
  · exact ⟨fun _ ↦ Or.inl ⟨i, by rfl⟩, fun _ ↦ isNonCoreColor_boundaryColor i⟩
  · refine Fin.lastCases (by simp [isNonCoreColor_iff, coreSpecialColor_def, interiorColor_def,
        boundaryColor_def, (Fin.castSucc_ne_last _).symm])
      (fun j' ↦ ⟨fun _ ↦ Or.inr ⟨j', by rfl⟩, fun _ ↦ isNonCoreColor_interiorColor_castSucc j'⟩) j

private def nonCoreToFun {n : ℕ} (c : {col : RectColor n // IsNonCoreColor col}) :
    Fin n ⊕ Fin n :=
  match h : c.1 with
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr ⟨j.val, Nat.lt_of_le_of_ne (Fin.is_le j) fun heq ↦
      (isNonCoreColor_iff.mp c.2) (by rw [h, coreSpecialColor_def]; congr 1; exact Fin.ext heq)⟩

/-- Equivalence between `{col : RectColor n // IsNonCoreColor col}` and `Fin n ⊕ Fin n`. -/
def nonCoreColorEquiv (n : ℕ) : {col : RectColor n // IsNonCoreColor col} ≃ Fin n ⊕ Fin n where
  toFun := nonCoreToFun
  invFun x := match x with
    | Sum.inl i => ⟨boundaryColor i, isNonCoreColor_boundaryColor i⟩
    | Sum.inr j => ⟨interiorColor j.castSucc, isNonCoreColor_interiorColor_castSucc j⟩
  left_inv c := Subtype.ext <| by
    rcases c with ⟨i | j, hc⟩ <;> simp [nonCoreToFun, boundaryColor_def, interiorColor_def]
  right_inv := by
    rintro (i | j)
    · have h : (⟨boundaryColor i, isNonCoreColor_boundaryColor i⟩ :
          {col : RectColor n // IsNonCoreColor col}).1 = Sum.inl i := boundaryColor_def i
      dsimp [nonCoreToFun]; split <;> simp_all
    · have h : (⟨interiorColor j.castSucc, isNonCoreColor_interiorColor_castSucc j⟩ :
          {col : RectColor n // IsNonCoreColor col}).1 = Sum.inr j.castSucc :=
        interiorColor_def j.castSucc
      dsimp [nonCoreToFun]; split <;> simp_all

lemma nonCoreColorEquiv_apply {n : ℕ} (c : {col : RectColor n // IsNonCoreColor col}) :
    nonCoreColorEquiv n c = match h : c.1 with
      | Sum.inl i => Sum.inl i
      | Sum.inr j => Sum.inr ⟨j.val, Nat.lt_of_le_of_ne (Fin.is_le j) fun heq ↦
          (isNonCoreColor_iff.mp c.2)
            (by rw [h, coreSpecialColor_def]; congr 1; exact Fin.ext heq)⟩ := by rfl
@[simp, grind =] lemma nonCoreColorEquiv_symm_inl {n : ℕ} (i : Fin n) :
    (nonCoreColorEquiv n).symm (Sum.inl i) =
      ⟨boundaryColor i, isNonCoreColor_boundaryColor i⟩ := by rfl
@[simp, grind =] lemma nonCoreColorEquiv_symm_inr {n : ℕ} (j : Fin n) :
    (nonCoreColorEquiv n).symm (Sum.inr j) =
      ⟨interiorColor j.castSucc, isNonCoreColor_interiorColor_castSucc j⟩ := by rfl
@[simp, grind =] lemma nonCoreColorEquiv_apply_boundaryColor {n : ℕ} (i : Fin n) :
    nonCoreColorEquiv n ⟨boundaryColor i, isNonCoreColor_boundaryColor i⟩ = Sum.inl i := by
  rw [← nonCoreColorEquiv_symm_inl]; exact (nonCoreColorEquiv n).apply_symm_apply _
@[simp, grind =] lemma nonCoreColorEquiv_apply_interiorColor {n : ℕ} (j : Fin n) :
    nonCoreColorEquiv n ⟨interiorColor j.castSucc, isNonCoreColor_interiorColor_castSucc j⟩ =
      Sum.inr j := by
  rw [← nonCoreColorEquiv_symm_inr]; exact (nonCoreColorEquiv n).apply_symm_apply _
lemma card_nonCoreColor (n : ℕ) :
    Fintype.card {col : RectColor n // IsNonCoreColor col} = 2 * n := by
  rw [Fintype.card_congr (nonCoreColorEquiv n), Fintype.card_sum, Fintype.card_fin]; omega

/-- Embedding of `RectColor n` into `RectColor (n + 1)` avoiding `boundaryColor (Fin.last n)`
and `coreSpecialColor (n + 1)`. -/
def liftRectColor {n : ℕ} (col : RectColor n) : RectColor (n + 1) :=
  Sum.map Fin.castSucc Fin.castSucc col
lemma liftRectColor_def {n : ℕ} (col : RectColor n) :
    liftRectColor col = Sum.map Fin.castSucc Fin.castSucc col := by rfl
@[simp, grind =] lemma liftRectColor_boundaryColor {n : ℕ} (i : Fin n) :
    liftRectColor (boundaryColor i) = boundaryColor i.castSucc := by rfl
@[simp, grind =] lemma liftRectColor_interiorColor {n : ℕ} (j : Fin (n + 1)) :
    liftRectColor (interiorColor j) = interiorColor j.castSucc := by rfl
lemma liftRectColor_injective (n : ℕ) : Function.Injective (@liftRectColor n) := by
  rw [show (@liftRectColor n) = Sum.map Fin.castSucc Fin.castSucc from rfl]
  exact Sum.map_injective.mpr ⟨Fin.castSucc_injective n, Fin.castSucc_injective (n + 1)⟩
@[simp, grind =] lemma liftRectColor_inj {n : ℕ} {a b : RectColor n} :
    liftRectColor a = liftRectColor b ↔ a = b := (liftRectColor_injective n).eq_iff
@[simp] lemma liftRectColor_ne_boundaryColor_last {n : ℕ} (col : RectColor n) :
    liftRectColor col ≠ boundaryColor (Fin.last n) := by
  rcases col with i | j <;> simp [liftRectColor_def, boundaryColor_def, Fin.castSucc_ne_last]
@[simp] lemma liftRectColor_ne_coreSpecialColor {n : ℕ} (col : RectColor n) :
    liftRectColor col ≠ coreSpecialColor (n + 1) := by
  rcases col with i | j <;> simp [liftRectColor_def, coreSpecialColor_def, Fin.castSucc_ne_last]

/-- Permuting boundary colors along $\sigma : \mathrm{Fin}\,n \simeq \mathrm{Fin}\,n$. -/
def swapBoundaryColor {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (RectColor n) :=
  Equiv.sumCongr σ (Equiv.refl (Fin (n + 1)))
lemma swapBoundaryColor_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    swapBoundaryColor σ = Equiv.sumCongr σ (Equiv.refl (Fin (n + 1))) := by rfl
@[simp, grind =] lemma swapBoundaryColor_boundaryColor {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) : swapBoundaryColor σ (boundaryColor i) = boundaryColor (σ i) := by rfl
@[simp, grind =] lemma swapBoundaryColor_interiorColor {n : ℕ} (σ : Equiv.Perm (Fin n))
    (j : Fin (n + 1)) : swapBoundaryColor σ (interiorColor j) = interiorColor j := by rfl
@[simp, grind =] lemma swapBoundaryColor_coreSpecialColor {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    swapBoundaryColor σ (coreSpecialColor n) = coreSpecialColor n := by rfl
@[simp, grind =] lemma swapBoundaryColor_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (swapBoundaryColor σ).symm = swapBoundaryColor σ.symm := by rfl
@[grind =] lemma isNonCoreColor_swapBoundaryColor {n : ℕ} (σ : Equiv.Perm (Fin n))
    {col : RectColor n} : IsNonCoreColor (swapBoundaryColor σ col) ↔ IsNonCoreColor col := by
  simp only [isNonCoreColor_iff, ne_eq]; nth_rw 1 [← swapBoundaryColor_coreSpecialColor σ]
  rw [(swapBoundaryColor σ).apply_eq_iff_eq]

end ColorPalette

section RectEdges

/-- An edge $(u, v)$ is parallel to $\mathbf{e}_i$ if $v = u + \mathbf{e}_i$ or
$u = v + \mathbf{e}_i$. -/
def IsParallelEdge {n : ℕ} (i : Fin n) (u v : Fin n → ℤ) : Prop :=
  v = u + stdBasisVec n i ∨ u = v + stdBasisVec n i
lemma isParallelEdge_def {n : ℕ} (i : Fin n) (u v : Fin n → ℤ) :
    IsParallelEdge i u v = (v = u + stdBasisVec n i ∨ u = v + stdBasisVec n i) := by rfl
@[simp, grind =] lemma isParallelEdge_iff {n : ℕ} {i : Fin n} {u v : Fin n → ℤ} :
    IsParallelEdge i u v ↔ v = u + stdBasisVec n i ∨ u = v + stdBasisVec n i := by rfl
lemma isParallelEdge_symm {n : ℕ} {i : Fin n} {u v : Fin n → ℤ}
    (h : IsParallelEdge i u v) : IsParallelEdge i v u := h.symm
lemma isParallelEdge_iff_coords {n : ℕ} {i : Fin n} {u v : Fin n → ℤ} :
    IsParallelEdge i u v ↔ (∀ j : Fin n, j ≠ i → u j = v j) ∧ |u i - v i| = 1 := by
  refine ⟨fun h ↦ ⟨fun j hj ↦ by rcases h with rfl | rfl <;> simp [stdBasisVec_ne hj],
    by rcases h with rfl | rfl <;> (simp only [Pi.add_apply, stdBasisVec_self,
      sub_add_cancel_left, add_sub_cancel_left, Int.reduceNeg, abs_neg]; decide)⟩,
    fun ⟨heq, habs⟩ ↦ ?_⟩
  have hcases : u i - v i = 1 ∨ u i - v i = -1 := by
    rcases le_or_gt 0 (u i - v i) with hnn | hneg
    · rw [abs_of_nonneg hnn] at habs; exact Or.inl habs
    · rw [abs_of_neg hneg] at habs; exact Or.inr (by omega)
  rcases hcases with h1 | h1 <;> [right; left] <;> ext j <;> by_cases hji : j = i
  · subst hji; simp only [Pi.add_apply, stdBasisVec_self]; omega
  · simp only [Pi.add_apply, stdBasisVec_ne hji, add_zero]; exact heq j hji
  · subst hji; simp only [Pi.add_apply, stdBasisVec_self]; omega
  · simp only [Pi.add_apply, stdBasisVec_ne hji, add_zero]; exact (heq j hji).symm
lemma IsParallelEdge.adj {n : ℕ} {i : Fin n} {u v : Fin n → ℤ} (h : IsParallelEdge i u v) :
    (intLatticeGraph n).Adj u v :=
  intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i, isParallelEdge_iff_coords.mp h⟩
lemma intLatticeGraph_adj_iff_exists_isParallelEdge {n : ℕ} {u v : Fin n → ℤ} :
    (intLatticeGraph n).Adj u v ↔ ∃ i : Fin n, IsParallelEdge i u v :=
  intLatticeGraph_adj_iff_exists_unique_coord.trans
    (exists_congr fun _ ↦ isParallelEdge_iff_coords.symm)

private lemma sym2Edge_mk {n : ℕ} {P : (Fin n → ℤ) → (Fin n → ℤ) → Prop}
    (hsym : ∀ u v, P u v → P v u) {u v : Fin n → ℤ} :
    (∃ u' v' : Fin n → ℤ, s(u, v) = s(u', v') ∧ P u' v') ↔ P u v :=
  ⟨fun ⟨_, _, heq, hp⟩ ↦ (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hp)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hsym _ _ hp), fun h ↦ ⟨u, v, rfl, h⟩⟩

/-- `Sym2`-level predicate that $e$ is parallel to $\mathbf{e}_i$. -/
def IsParallelSym2Edge {n : ℕ} (i : Fin n) (e : Sym2 (Fin n → ℤ)) : Prop :=
  ∃ u v : Fin n → ℤ, e = s(u, v) ∧ IsParallelEdge i u v
lemma isParallelSym2Edge_def {n : ℕ} (i : Fin n) (e : Sym2 (Fin n → ℤ)) :
    IsParallelSym2Edge i e = (∃ u v : Fin n → ℤ, e = s(u, v) ∧ IsParallelEdge i u v) := by rfl
@[simp, grind =] lemma isParallelSym2Edge_mk {n : ℕ} {i : Fin n} {u v : Fin n → ℤ} :
    IsParallelSym2Edge i s(u, v) ↔ IsParallelEdge i u v :=
  sym2Edge_mk fun _ _ ↦ isParallelEdge_symm

/-- An edge $(u, v)$ lies in $R$ if $u \sim v$ in `intLatticeGraph n` and $u, v \in R$. -/
def InRectEdge {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) : Prop :=
  (intLatticeGraph n).Adj u v ∧ u ∈ R.toSet ∧ v ∈ R.toSet
lemma inRectEdge_def {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) :
    InRectEdge R u v = ((intLatticeGraph n).Adj u v ∧ u ∈ R.toSet ∧ v ∈ R.toSet) := by rfl
@[simp, grind =] lemma inRectEdge_iff {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    InRectEdge R u v ↔ (intLatticeGraph n).Adj u v ∧ u ∈ R.toSet ∧ v ∈ R.toSet := by rfl
lemma inRectEdge_symm {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : InRectEdge R u v) : InRectEdge R v u := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- `Sym2`-level predicate that $e$ lies in $R$. -/
def InRectSym2Edge {n : ℕ} (R : GenIntRect n) (e : Sym2 (Fin n → ℤ)) : Prop :=
  ∃ u v : Fin n → ℤ, e = s(u, v) ∧ InRectEdge R u v
lemma inRectSym2Edge_def {n : ℕ} (R : GenIntRect n) (e : Sym2 (Fin n → ℤ)) :
    InRectSym2Edge R e = ∃ u v : Fin n → ℤ, e = s(u, v) ∧ InRectEdge R u v := by rfl
@[simp, grind =] lemma inRectSym2Edge_mk {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    InRectSym2Edge R s(u, v) ↔ InRectEdge R u v := sym2Edge_mk fun _ _ ↦ inRectEdge_symm

/-- An edge $(u, v)$ is adjacent to $R$ if it is an edge not in $R$ sharing a vertex with an
edge of $R$. -/
def AdjToRectEdge {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) : Prop :=
  (intLatticeGraph n).Adj u v ∧ ¬ (u ∈ R.toSet ∧ v ∈ R.toSet) ∧
    (∃ w x : Fin n → ℤ, InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x))
lemma adjToRectEdge_def {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) :
    AdjToRectEdge R u v = ((intLatticeGraph n).Adj u v ∧ ¬ (u ∈ R.toSet ∧ v ∈ R.toSet) ∧
      (∃ w x : Fin n → ℤ, InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x))) := by rfl
@[simp, grind =] lemma adjToRectEdge_iff {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    AdjToRectEdge R u v ↔ (intLatticeGraph n).Adj u v ∧ ¬ (u ∈ R.toSet ∧ v ∈ R.toSet) ∧
      (∃ w x : Fin n → ℤ, InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x)) := by rfl
lemma adjToRectEdge_symm {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : AdjToRectEdge R u v) : AdjToRectEdge R v u := by
  obtain ⟨h1, h2, w, x, hwx, hEq⟩ := h
  exact ⟨h1.symm, fun ⟨hv, hu⟩ ↦ h2 ⟨hu, hv⟩, w, x, hwx, by tauto⟩

private lemma exists_inRectEdge_of_mem_of_isNondegen {n : ℕ} {R : GenIntRect n}
    (hR : R.IsNondegen) (i : Fin n) {u : Fin n → ℤ} (hu : u ∈ R.toSet) :
    ∃ x : Fin n → ℤ, InRectEdge R u x := by
  by_cases hlt : u i < R.upper i
  · refine ⟨u + stdBasisVec n i, IsParallelEdge.adj (Or.inl rfl), hu, fun j ↦ ?_⟩
    by_cases hji : j = i <;> [subst hji; skip] <;> have := hu j <;> simp [stdBasisVec_apply, *]
    · omega
  · have := hR i; have := hu i
    refine ⟨u - stdBasisVec n i, IsParallelEdge.adj (Or.inr (sub_add_cancel u _).symm), hu,
      fun j ↦ ?_⟩
    by_cases hji : j = i <;> [subst hji; skip] <;> have := hu j <;> simp [stdBasisVec_apply, *]
    · omega

/-- For a nondegenerate rectangle $R$, $(u, v)$ is adjacent to $R$ iff $u \sim v$ and exactly
one of $u, v$ lies in $R$. -/
lemma adjToRectEdge_iff_of_isNondegen {n : ℕ} {R : GenIntRect n} (hR : R.IsNondegen)
    {u v : Fin n → ℤ} :
    AdjToRectEdge R u v ↔ (intLatticeGraph n).Adj u v ∧
      ((u ∈ R.toSet ∧ v ∉ R.toSet) ∨ (v ∈ R.toSet ∧ u ∉ R.toSet)) := by
  refine ⟨fun ⟨hadj, _, w, x, ⟨_, hw, hx⟩, hEq⟩ ↦ ⟨hadj, by rcases hEq with rfl | rfl | rfl | rfl
    <;> tauto⟩, fun ⟨hadj, hmem⟩ ↦ ?_⟩
  obtain ⟨i, _⟩ := intLatticeGraph_adj_iff_exists_isParallelEdge.mp hadj
  rcases hmem with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · obtain ⟨x, hx⟩ := exists_inRectEdge_of_mem_of_isNondegen hR i hu
    exact ⟨hadj, fun ⟨_, hv'⟩ ↦ hv hv', u, x, hx, Or.inl rfl⟩
  · obtain ⟨x, hx⟩ := exists_inRectEdge_of_mem_of_isNondegen hR i hv
    exact ⟨hadj, fun ⟨hu', _⟩ ↦ hu hu', v, x, hx, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Predicate that $(u, v)$ is either in $R$ or adjacent to $R$. -/
def InOrAdjRectEdge {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) : Prop :=
  InRectEdge R u v ∨ AdjToRectEdge R u v
lemma inOrAdjRectEdge_def {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) :
    InOrAdjRectEdge R u v = (InRectEdge R u v ∨ AdjToRectEdge R u v) := by rfl
@[simp, grind =] lemma inOrAdjRectEdge_iff {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    InOrAdjRectEdge R u v ↔ InRectEdge R u v ∨ AdjToRectEdge R u v := by rfl
lemma inOrAdjRectEdge_symm {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : InOrAdjRectEdge R u v) : InOrAdjRectEdge R v u :=
  h.elim (fun h1 ↦ Or.inl (inRectEdge_symm h1)) (fun h2 ↦ Or.inr (adjToRectEdge_symm h2))
lemma InOrAdjRectEdge.mem_left_or_right {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : InOrAdjRectEdge R u v) : u ∈ R.toSet ∨ v ∈ R.toSet := by
  rcases h with ⟨_, hu, _⟩ | ⟨_, _, w, x, ⟨_, hw, hx⟩, hEq⟩
  · exact Or.inl hu
  · rcases hEq with rfl | rfl | rfl | rfl <;> tauto
lemma InOrAdjRectEdge.adj {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : InOrAdjRectEdge R u v) : (intLatticeGraph n).Adj u v :=
  h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)
lemma InOrAdjRectEdge.of_in {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : InRectEdge R u v) : InOrAdjRectEdge R u v := Or.inl h
lemma InOrAdjRectEdge.of_adj {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : AdjToRectEdge R u v) : InOrAdjRectEdge R u v := Or.inr h
lemma inOrAdjRectEdge_iff_of_isNondegen {n : ℕ} {R : GenIntRect n} (hR : R.IsNondegen)
    {u v : Fin n → ℤ} :
    InOrAdjRectEdge R u v ↔ (intLatticeGraph n).Adj u v ∧ (u ∈ R.toSet ∨ v ∈ R.toSet) := by
  rw [inOrAdjRectEdge_iff, inRectEdge_iff, adjToRectEdge_iff_of_isNondegen hR]; tauto

/-- `Sym2`-level predicate that $e$ is in or adjacent to $R$. -/
def InOrAdjRectSym2Edge {n : ℕ} (R : GenIntRect n) (e : Sym2 (Fin n → ℤ)) : Prop :=
  ∃ u v : Fin n → ℤ, e = s(u, v) ∧ InOrAdjRectEdge R u v
lemma inOrAdjRectSym2Edge_def {n : ℕ} (R : GenIntRect n) (e : Sym2 (Fin n → ℤ)) :
    InOrAdjRectSym2Edge R e = ∃ u v : Fin n → ℤ, e = s(u, v) ∧ InOrAdjRectEdge R u v := by rfl
@[simp, grind =] lemma inOrAdjRectSym2Edge_mk {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    InOrAdjRectSym2Edge R s(u, v) ↔ InOrAdjRectEdge R u v :=
  sym2Edge_mk fun _ _ ↦ inOrAdjRectEdge_symm

/-- Boundary $\partial R$: edges in $R$ sharing a vertex with an edge not in $R$. -/
def BoundaryRectEdge {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) : Prop :=
  InRectEdge R u v ∧ ∃ w x : Fin n → ℤ,
    (intLatticeGraph n).Adj w x ∧ ¬ InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x)
lemma boundaryRectEdge_def {n : ℕ} (R : GenIntRect n) (u v : Fin n → ℤ) :
    BoundaryRectEdge R u v = (InRectEdge R u v ∧ ∃ w x : Fin n → ℤ, (intLatticeGraph n).Adj w x ∧
      ¬ InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x)) := by rfl
@[simp, grind =] lemma boundaryRectEdge_iff {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ} :
    BoundaryRectEdge R u v ↔ InRectEdge R u v ∧ ∃ w x : Fin n → ℤ, (intLatticeGraph n).Adj w x ∧
      ¬ InRectEdge R w x ∧ (u = w ∨ u = x ∨ v = w ∨ v = x) := by rfl
lemma boundaryRectEdge_symm {n : ℕ} {R : GenIntRect n} {u v : Fin n → ℤ}
    (h : BoundaryRectEdge R u v) : BoundaryRectEdge R v u := by
  obtain ⟨hin, w, x, hadj, hnot, hEq⟩ := h
  exact ⟨inRectEdge_symm hin, w, x, hadj, hnot, by tauto⟩

/-- An exterior vertex $v \notin R$ has at most one neighbor inside $R$. -/
lemma adj_unique_mem_of_notMem {n : ℕ} {R : GenIntRect n} {v w₁ w₂ : Fin n → ℤ}
    (hv : v ∉ R.toSet) (hw₁ : w₁ ∈ R.toSet) (hw₂ : w₂ ∈ R.toSet)
    (h₁ : (intLatticeGraph n).Adj v w₁) (h₂ : (intLatticeGraph n).Adj v w₂) : w₁ = w₂ := by
  rw [GenIntRect.mem_toSet] at hv; push Not at hv; obtain ⟨i, hi⟩ := hv
  obtain ⟨j₁, hj₁eq, hj₁abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp h₁
  obtain ⟨j₂, hj₂eq, hj₂abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp h₂
  have hij : ∀ {w j}, w ∈ R.toSet → (∀ k ≠ j, v k = w k) → j = i := fun {w j} hw hjeq ↦ by
    by_contra hne; have := hjeq i fun h ↦ hne h.symm; have := hw i; have := hi (by omega); omega
  have hj₁i := hij hw₁ hj₁eq; have hj₂i := hij hw₂ hj₂eq
  rw [hj₁i] at hj₁eq hj₁abs; rw [hj₂i] at hj₂eq hj₂abs
  ext k; by_cases hki : k = i
  · rw [hki] at *; have := hw₁ i; have := hw₂ i
    rcases lt_or_ge (v i) (R.lower i) with hlt | hge
    · rw [abs_of_neg (by omega)] at hj₁abs hj₂abs; omega
    · have := hi hge; rw [abs_of_nonneg (by omega)] at hj₁abs hj₂abs; omega
  · exact (hj₁eq k hki).symm.trans (hj₂eq k hki)

end RectEdges

section BoundaryAndCoreConditions

/-- An edge labeling $c$ is proper on $R$ and its adjacent edges if distinct incident edges in
`InOrAdjRectEdge` $R$ receive distinct colors. -/
def IsProperOnRectAndAdj {n : ℕ} (R : GenIntRect n) {K : Type*}
    (c : (intLatticeGraph n).EdgeLabeling K) : Prop :=
  ∀ v w₁ w₂ (h₁ : (intLatticeGraph n).Adj v w₁) (h₂ : (intLatticeGraph n).Adj v w₂),
    InOrAdjRectEdge R v w₁ → InOrAdjRectEdge R v w₂ → c.get v w₁ h₁ = c.get v w₂ h₂ → w₁ = w₂
lemma isProperOnRectAndAdj_def {n : ℕ} (R : GenIntRect n) {K : Type*}
    (c : (intLatticeGraph n).EdgeLabeling K) :
    IsProperOnRectAndAdj R c = (∀ v w₁ w₂ (h₁ : (intLatticeGraph n).Adj v w₁)
      (h₂ : (intLatticeGraph n).Adj v w₂), InOrAdjRectEdge R v w₁ → InOrAdjRectEdge R v w₂ →
        c.get v w₁ h₁ = c.get v w₂ h₂ → w₁ = w₂) := by rfl
@[simp, grind =] lemma isProperOnRectAndAdj_iff {n : ℕ} {R : GenIntRect n} {K : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K} :
    IsProperOnRectAndAdj R c ↔ ∀ v w₁ w₂ (h₁ : (intLatticeGraph n).Adj v w₁)
      (h₂ : (intLatticeGraph n).Adj v w₂), InOrAdjRectEdge R v w₁ → InOrAdjRectEdge R v w₂ →
        c.get v w₁ h₁ = c.get v w₂ h₂ → w₁ = w₂ := by rfl
lemma IsProperOnRectAndAdj.eq_of_eq {n : ℕ} {R : GenIntRect n} {K : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K} (hc : IsProperOnRectAndAdj R c)
    {v w₁ w₂ : Fin n → ℤ} (h₁ : (intLatticeGraph n).Adj v w₁) (h₂ : (intLatticeGraph n).Adj v w₂)
    (hr₁ : InOrAdjRectEdge R v w₁) (hr₂ : InOrAdjRectEdge R v w₂)
    (hcol : c.get v w₁ h₁ = c.get v w₂ h₂) : w₁ = w₂ := hc v w₁ w₂ h₁ h₂ hr₁ hr₂ hcol
lemma isProperOnRectAndAdj_of_mem {n : ℕ} {R : GenIntRect n} {K : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K}
    (hmem : ∀ v ∈ R.toSet, ∀ w₁ w₂ (h₁ : (intLatticeGraph n).Adj v w₁)
      (h₂ : (intLatticeGraph n).Adj v w₂), InOrAdjRectEdge R v w₁ → InOrAdjRectEdge R v w₂ →
      c.get v w₁ h₁ = c.get v w₂ h₂ → w₁ = w₂) : IsProperOnRectAndAdj R c := by
  intro v w₁ w₂ h₁ h₂ hr₁ hr₂ hcol; by_cases hv : v ∈ R.toSet
  · exact hmem v hv w₁ w₂ h₁ h₂ hr₁ hr₂ hcol
  · exact adj_unique_mem_of_notMem hv (hr₁.mem_left_or_right.resolve_left hv)
      (hr₂.mem_left_or_right.resolve_left hv) h₁ h₂
lemma isProperOnRectAndAdj_of_isProperEdgeColoring {n : ℕ} (R : GenIntRect n) {K : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K} (hc : (intLatticeGraph n).IsProperEdgeColoring c) :
    IsProperOnRectAndAdj R c := by
  rw [isProperEdgeColoring_iff_forall_adj] at hc; exact fun v w₁ w₂ h₁ h₂ _ _ ↦ hc v w₁ w₂ h₁ h₂
lemma isProperOnRectAndAdj_compRight_of_injective {n : ℕ} {R : GenIntRect n} {K K' : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K} (hc : IsProperOnRectAndAdj R c)
    {f : K → K'} (hf : Function.Injective f) : IsProperOnRectAndAdj R (c.compRight f) :=
  fun v w₁ w₂ h₁ h₂ hr₁ hr₂ hcol ↦ hc v w₁ w₂ h₁ h₂ hr₁ hr₂ (hf hcol)

/-- An edge labeling satisfies the boundary condition for $R$ if it is proper on $R$ and its
adjacent edges, and assigns `boundaryColor i` to every edge adjacent to $R$ parallel to
$\mathbf{e}_i$. -/
def SatisfiesBoundaryCondition {n : ℕ} (R : GenIntRect n)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) : Prop :=
  IsProperOnRectAndAdj R c ∧ ∀ (i : Fin n) (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v),
    AdjToRectEdge R u v → IsParallelEdge i u v → c.get u v h = boundaryColor i
lemma satisfiesBoundaryCondition_def {n : ℕ} (R : GenIntRect n)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) :
    SatisfiesBoundaryCondition R c = (IsProperOnRectAndAdj R c ∧
      ∀ (i : Fin n) (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v),
        AdjToRectEdge R u v → IsParallelEdge i u v → c.get u v h = boundaryColor i) := by rfl
@[simp, grind =] lemma satisfiesBoundaryCondition_iff {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)} :
    SatisfiesBoundaryCondition R c ↔ IsProperOnRectAndAdj R c ∧
      ∀ (i : Fin n) (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v),
        AdjToRectEdge R u v → IsParallelEdge i u v → c.get u v h = boundaryColor i := by rfl
lemma SatisfiesBoundaryCondition.isProper {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesBoundaryCondition R c) : IsProperOnRectAndAdj R c := hc.1
lemma SatisfiesBoundaryCondition.adj_eq {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesBoundaryCondition R c) {i : Fin n} {u v : Fin n → ℤ}
    (h : (intLatticeGraph n).Adj u v) (hadj : AdjToRectEdge R u v)
    (hpar : IsParallelEdge i u v) : c.get u v h = boundaryColor i := hc.2 i u v h hadj hpar

/-- The $t$-shifted core $K + t$ of a rectangle $R$, with side length $2$ in every coordinate. -/
def rectShiftedCore {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ) : GenIntRect n where
  lower := fun i ↦ R.lower i + (R.sideLen i : ℤ) / 2 - 1 + t i
  upper := fun i ↦ R.lower i + (R.sideLen i : ℤ) / 2 + 1 + t i
  le := fun i ↦ by omega
@[simp, grind =] lemma rectShiftedCore_lower {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ)
    (i : Fin n) :
    (rectShiftedCore R t).lower i = R.lower i + (R.sideLen i : ℤ) / 2 - 1 + t i := by rfl
@[simp, grind =] lemma rectShiftedCore_upper {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ)
    (i : Fin n) :
    (rectShiftedCore R t).upper i = R.lower i + (R.sideLen i : ℤ) / 2 + 1 + t i := by rfl
@[simp, grind =] lemma rectShiftedCore_sideLen {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ)
    (i : Fin n) : (rectShiftedCore R t).sideLen i = 2 := by
  simp only [GenIntRect.sideLen_def, rectShiftedCore_upper, rectShiftedCore_lower]; omega
lemma isNondegen_rectShiftedCore {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ) :
    (rectShiftedCore R t).IsNondegen := fun i ↦ by
  simp only [rectShiftedCore_lower, rectShiftedCore_upper]; omega
lemma rectShiftedCore_subset {n : ℕ} {R : GenIntRect n} {t : Fin n → ℤ}
    (heven : ∀ i, Even (R.sideLen i)) (hpos : R.IsNondegen)
    (ht : ∀ i, -(R.sideLen i : ℤ) / 2 + 1 ≤ t i ∧ t i ≤ (R.sideLen i : ℤ) / 2 - 1) :
    (rectShiftedCore R t).toSet ⊆ R.toSet := by
  intro x hx i; have := R.natCast_sideLen i; obtain ⟨m, _⟩ := heven i
  have : (R.sideLen i : ℤ) = 2 * (m : ℤ) := by omega
  have := (GenIntRect.isNondegen_iff_one_le_sideLen.mp hpos) i; have := ht i; have := hx i
  simp only [rectShiftedCore_lower, rectShiftedCore_upper] at *; omega

/-- The core $K$ of a rectangle $R$, defined as `rectShiftedCore R 0`. -/
def rectCore {n : ℕ} (R : GenIntRect n) : GenIntRect n := rectShiftedCore R 0
lemma rectCore_def {n : ℕ} (R : GenIntRect n) : rectCore R = rectShiftedCore R 0 := by rfl
@[simp, grind =] lemma rectCore_lower {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    (rectCore R).lower i = R.lower i + (R.sideLen i : ℤ) / 2 - 1 := by simp [rectCore_def]
@[simp, grind =] lemma rectCore_upper {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    (rectCore R).upper i = R.lower i + (R.sideLen i : ℤ) / 2 + 1 := by simp [rectCore_def]
@[simp, grind =] lemma rectCore_sideLen {n : ℕ} (R : GenIntRect n) (i : Fin n) :
    (rectCore R).sideLen i = 2 := rectShiftedCore_sideLen R 0 i
lemma isNondegen_rectCore {n : ℕ} (R : GenIntRect n) : (rectCore R).IsNondegen :=
  isNondegen_rectShiftedCore R 0
lemma rectCore_subset {n : ℕ} {R : GenIntRect n} (heven : ∀ i, Even (R.sideLen i))
    (hpos : R.IsNondegen) : (rectCore R).toSet ⊆ R.toSet :=
  rectShiftedCore_subset heven hpos fun i ↦ by
    obtain ⟨m, _⟩ := heven i; have := (GenIntRect.isNondegen_iff_one_le_sideLen.mp hpos) i
    have : (R.sideLen i : ℤ) = 2 * (m : ℤ) := by omega
    have : -(R.sideLen i : ℤ) = 2 * -(m : ℤ) := by omega
    simp only [Pi.zero_apply]; omega

/-- Vertex set of the $t$-shifted core when all side lengths are positive and even, else `∅`. -/
def rectCoreOpt {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x | ∀ i : Fin n, 2 ∣ R.sideLen i ∧ 1 ≤ R.sideLen i ∧
    R.lower i + (R.sideLen i : ℤ) / 2 - 1 + t i ≤ x i ∧
    x i ≤ R.lower i + (R.sideLen i : ℤ) / 2 + 1 + t i}
lemma rectCoreOpt_def {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ) :
    rectCoreOpt R t = {x | ∀ i : Fin n, 2 ∣ R.sideLen i ∧ 1 ≤ R.sideLen i ∧
      R.lower i + (R.sideLen i : ℤ) / 2 - 1 + t i ≤ x i ∧
      x i ≤ R.lower i + (R.sideLen i : ℤ) / 2 + 1 + t i} := by rfl
@[simp, grind =] lemma mem_rectCoreOpt {n : ℕ} {R : GenIntRect n} {t x : Fin n → ℤ} :
    x ∈ rectCoreOpt R t ↔ ∀ i : Fin n, 2 ∣ R.sideLen i ∧ 1 ≤ R.sideLen i ∧
      R.lower i + (R.sideLen i : ℤ) / 2 - 1 + t i ≤ x i ∧
      x i ≤ R.lower i + (R.sideLen i : ℤ) / 2 + 1 + t i := by rfl
lemma rectCoreOpt_eq_toSet {n : ℕ} {R : GenIntRect n} (t : Fin n → ℤ)
    (heven : ∀ i, Even (R.sideLen i)) (hpos : R.IsNondegen) :
    rectCoreOpt R t = (rectShiftedCore R t).toSet := by
  ext x; simp only [mem_rectCoreOpt, GenIntRect.mem_toSet, rectShiftedCore_lower,
    rectShiftedCore_upper]
  refine forall_congr' fun i ↦ ?_
  have := even_iff_two_dvd.mp (heven i)
  have := (GenIntRect.isNondegen_iff_one_le_sideLen.mp hpos) i; tauto

/-- An edge labeling satisfies the $t$-shifted core condition for $R$ if it is proper on $R$ and
its adjacent edges, and uses `coreSpecialColor n` only inside `rectCoreOpt R t`. -/
def SatisfiesShiftedCoreCondition {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) : Prop :=
  IsProperOnRectAndAdj R c ∧ ∀ (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v),
    InOrAdjRectEdge R u v → c.get u v h = coreSpecialColor n →
      u ∈ rectCoreOpt R t ∧ v ∈ rectCoreOpt R t
lemma satisfiesShiftedCoreCondition_def {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) :
    SatisfiesShiftedCoreCondition R t c = (IsProperOnRectAndAdj R c ∧
      ∀ (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v), InOrAdjRectEdge R u v →
        c.get u v h = coreSpecialColor n → u ∈ rectCoreOpt R t ∧ v ∈ rectCoreOpt R t) := by rfl
@[simp, grind =] lemma satisfiesShiftedCoreCondition_iff {n : ℕ} {R : GenIntRect n}
    {t : Fin n → ℤ} {c : (intLatticeGraph n).EdgeLabeling (RectColor n)} :
    SatisfiesShiftedCoreCondition R t c ↔ IsProperOnRectAndAdj R c ∧
      ∀ (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v), InOrAdjRectEdge R u v →
        c.get u v h = coreSpecialColor n → u ∈ rectCoreOpt R t ∧ v ∈ rectCoreOpt R t := by rfl
lemma SatisfiesShiftedCoreCondition.isProper {n : ℕ} {R : GenIntRect n} {t : Fin n → ℤ}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesShiftedCoreCondition R t c) : IsProperOnRectAndAdj R c := hc.1
lemma SatisfiesShiftedCoreCondition.core_mem {n : ℕ} {R : GenIntRect n} {t : Fin n → ℤ}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesShiftedCoreCondition R t c) {u v : Fin n → ℤ}
    (h : (intLatticeGraph n).Adj u v) (hr : InOrAdjRectEdge R u v)
    (hcol : c.get u v h = coreSpecialColor n) :
    u ∈ rectCoreOpt R t ∧ v ∈ rectCoreOpt R t := hc.2 u v h hr hcol

/-- An edge labeling satisfies the core condition for $R$ if it satisfies the $0$-shifted core
condition. -/
def SatisfiesCoreCondition {n : ℕ} (R : GenIntRect n)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) : Prop :=
  SatisfiesShiftedCoreCondition R 0 c
lemma satisfiesCoreCondition_def {n : ℕ} (R : GenIntRect n)
    (c : (intLatticeGraph n).EdgeLabeling (RectColor n)) :
    SatisfiesCoreCondition R c = SatisfiesShiftedCoreCondition R 0 c := by rfl
@[simp, grind =] lemma satisfiesCoreCondition_iff {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)} :
    SatisfiesCoreCondition R c ↔ SatisfiesShiftedCoreCondition R 0 c := by rfl
lemma SatisfiesCoreCondition.isProper {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesCoreCondition R c) : IsProperOnRectAndAdj R c := hc.1
lemma SatisfiesCoreCondition.core_mem {n : ℕ} {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesCoreCondition R c) {u v : Fin n → ℤ}
    (h : (intLatticeGraph n).Adj u v) (hr : InOrAdjRectEdge R u v)
    (hcol : c.get u v h = coreSpecialColor n) :
    u ∈ rectCoreOpt R 0 ∧ v ∈ rectCoreOpt R 0 := hc.2 u v h hr hcol

end BoundaryAndCoreConditions

section Symmetries

private lemma inRectEdge_iso {n : ℕ} (φ : intLatticeGraph n ≃g intLatticeGraph n)
    {R R' : GenIntRect n} (hmem : ∀ x, φ x ∈ R'.toSet ↔ x ∈ R.toSet) {u v : Fin n → ℤ} :
    InRectEdge R' (φ u) (φ v) ↔ InRectEdge R u v := by
  simp only [inRectEdge_iff, φ.map_rel_iff, hmem]

private lemma adjToRectEdge_iso {n : ℕ} (φ : intLatticeGraph n ≃g intLatticeGraph n)
    {R R' : GenIntRect n} (hmem : ∀ x, φ x ∈ R'.toSet ↔ x ∈ R.toSet) {u v : Fin n → ℤ} :
    AdjToRectEdge R' (φ u) (φ v) ↔ AdjToRectEdge R u v := by
  simp only [adjToRectEdge_iff, φ.map_rel_iff, hmem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, x, hwx, hEq⟩
    exact ⟨φ.symm w, φ.symm x, (inRectEdge_iso φ hmem).mp (by simpa using hwx),
      by rcases hEq with rfl | rfl | rfl | rfl <;> simp⟩
  · rintro ⟨w, x, hwx, hEq⟩
    exact ⟨φ w, φ x, (inRectEdge_iso φ hmem).mpr hwx,
      by rcases hEq with rfl | rfl | rfl | rfl <;> simp⟩

private lemma inOrAdjRectEdge_iso {n : ℕ} (φ : intLatticeGraph n ≃g intLatticeGraph n)
    {R R' : GenIntRect n} (hmem : ∀ x, φ x ∈ R'.toSet ↔ x ∈ R.toSet) {u v : Fin n → ℤ} :
    InOrAdjRectEdge R' (φ u) (φ v) ↔ InOrAdjRectEdge R u v := by
  simp only [inOrAdjRectEdge_iff, inRectEdge_iso φ hmem, adjToRectEdge_iso φ hmem]

private lemma isProperOnRectAndAdj_iso {n : ℕ} (φ : intLatticeGraph n ≃g intLatticeGraph n)
    {R R' : GenIntRect n} (hmem : ∀ x, φ x ∈ R'.toSet ↔ x ∈ R.toSet) {K : Type*}
    {c : (intLatticeGraph n).EdgeLabeling K} (hc : IsProperOnRectAndAdj R' c) :
    IsProperOnRectAndAdj R (c.pullback φ.toHom) := by
  intro v w₁ w₂ h₁ h₂ hr₁ hr₂ hcol; rw [← inOrAdjRectEdge_iso φ hmem] at hr₁ hr₂
  simp only [EdgeLabeling.get_pullback, RelIso.coe_toRelEmbedding] at hcol
  exact φ.injective (hc _ _ _ (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂) hr₁ hr₂ hcol)

/-- Translating a generalized integer rectangle $R$ by $g \in \mathbb{Z}^n$. -/
def translateRect {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) : GenIntRect n where
  lower := R.lower + g; upper := R.upper + g; le := fun i ↦ add_le_add (R.le i) le_rfl
lemma translateRect_def {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) :
    translateRect g R = ⟨R.lower + g, R.upper + g, fun i ↦ add_le_add (R.le i) le_rfl⟩ := by rfl
@[simp, grind =] lemma translateRect_lower {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (translateRect g R).lower i = R.lower i + g i := by rfl
@[simp, grind =] lemma translateRect_upper {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (translateRect g R).upper i = R.upper i + g i := by rfl
@[simp, grind =] lemma translateRect_sideLen {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n)
    (i : Fin n) : (translateRect g R).sideLen i = R.sideLen i := by
  simp only [GenIntRect.sideLen_def, translateRect_upper, translateRect_lower]; omega
lemma mem_translateRect_toSet {n : ℕ} {g : Fin n → ℤ} {R : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ (translateRect g R).toSet ↔ x - g ∈ R.toSet := by
  simp only [GenIntRect.mem_toSet, translateRect_lower, translateRect_upper, Pi.sub_apply]
  exact forall_congr' fun _ ↦ ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩⟩
lemma isNondegen_translateRect {n : ℕ} {g : Fin n → ℤ} {R : GenIntRect n}
    (hR : R.IsNondegen) : (translateRect g R).IsNondegen := fun i ↦ by
  have := hR i; simp only [translateRect_lower, translateRect_upper]; omega
@[simp, grind =] lemma rectShiftedCore_translateRect {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n)
    (t : Fin n → ℤ) :
    rectShiftedCore (translateRect g R) t = translateRect g (rectShiftedCore R t) := by
  ext i <;> simp <;> omega
lemma rectShiftedCore_eq_translateRect_rectCore {n : ℕ} (R : GenIntRect n) (t : Fin n → ℤ) :
    rectShiftedCore R t = translateRect t (rectCore R) := by ext i <;> simp
lemma mem_rectCoreOpt_translateRect {n : ℕ} {g : Fin n → ℤ} {R : GenIntRect n} {t x : Fin n → ℤ} :
    x ∈ rectCoreOpt (translateRect g R) t ↔ x - g ∈ rectCoreOpt R t := by
  simp only [mem_rectCoreOpt, translateRect_sideLen, translateRect_lower, Pi.sub_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2, by omega, by omega⟩,
    fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2, by omega, by omega⟩⟩

private lemma translate_symm_mem {n : ℕ} {g : Fin n → ℤ} {R : GenIntRect n} (x : Fin n → ℤ) :
    (intLatticeTranslateIso g).symm x ∈ R.toSet ↔ x ∈ (translateRect g R).toSet := by
  simpa only [intLatticeTranslateIso_symm_apply] using mem_translateRect_toSet.symm

private lemma isParallelEdge_translate_symm {n : ℕ} {g : Fin n → ℤ} {i : Fin n}
    {u v : Fin n → ℤ} :
    IsParallelEdge i ((intLatticeTranslateIso g).symm u) ((intLatticeTranslateIso g).symm v) ↔
      IsParallelEdge i u v := by
  simp only [isParallelEdge_iff, intLatticeTranslateIso_symm_apply]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl <| by ext j; have := congr_fun h1 j; simp at this ⊢; omega)
    (fun h2 ↦ Or.inr <| by ext j; have := congr_fun h2 j; simp at this ⊢; omega),
    fun h ↦ h.elim (fun h1 ↦ Or.inl <| by rw [h1, add_sub_right_comm])
    (fun h2 ↦ Or.inr <| by rw [h2, add_sub_right_comm])⟩

/-- The boundary condition is invariant under lattice translation. -/
theorem satisfiesBoundaryCondition_translate {n : ℕ} (g : Fin n → ℤ) {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)} (hc : SatisfiesBoundaryCondition R c) :
    SatisfiesBoundaryCondition (translateRect g R)
      (c.pullback (intLatticeTranslateIso g).symm.toHom) := by
  refine ⟨isProperOnRectAndAdj_iso (intLatticeTranslateIso g).symm translate_symm_mem hc.1,
    fun i u v h hadj hpar ↦ ?_⟩
  rw [← adjToRectEdge_iso (intLatticeTranslateIso g).symm translate_symm_mem] at hadj
  rw [← isParallelEdge_translate_symm (g := g)] at hpar
  simp only [EdgeLabeling.get_pullback, RelIso.coe_toRelEmbedding]
  exact hc.2 i _ _ ((intLatticeTranslateIso g).symm.map_rel_iff.mpr h) hadj hpar

/-- The $t$-shifted core condition is invariant under lattice translation (keeping $t$ fixed). -/
theorem satisfiesShiftedCoreCondition_translate {n : ℕ} (g : Fin n → ℤ) {R : GenIntRect n}
    {t : Fin n → ℤ} {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesShiftedCoreCondition R t c) :
    SatisfiesShiftedCoreCondition (translateRect g R) t
      (c.pullback (intLatticeTranslateIso g).symm.toHom) := by
  refine ⟨isProperOnRectAndAdj_iso (intLatticeTranslateIso g).symm translate_symm_mem hc.1,
    fun u v h hr hcol ↦ ?_⟩
  rw [← inOrAdjRectEdge_iso (intLatticeTranslateIso g).symm translate_symm_mem] at hr
  simp only [EdgeLabeling.get_pullback, RelIso.coe_toRelEmbedding] at hcol
  have hmem := hc.2 _ _ ((intLatticeTranslateIso g).symm.map_rel_iff.mpr h) hr hcol
  simp only [intLatticeTranslateIso_symm_apply] at hmem
  exact ⟨mem_rectCoreOpt_translateRect.mpr hmem.1, mem_rectCoreOpt_translateRect.mpr hmem.2⟩

/-- The core condition is invariant under lattice translation. -/
theorem satisfiesCoreCondition_translate {n : ℕ} (g : Fin n → ℤ) {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)} (hc : SatisfiesCoreCondition R c) :
    SatisfiesCoreCondition (translateRect g R)
      (c.pullback (intLatticeTranslateIso g).symm.toHom) :=
  satisfiesShiftedCoreCondition_translate g hc

/-- Permuting the coordinates of $R$ by $\sigma : \mathrm{Fin}\,n \simeq \mathrm{Fin}\,n$. -/
def swapCoordRect {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : GenIntRect n) : GenIntRect n where
  lower := fun i ↦ R.lower (σ.symm i); upper := fun i ↦ R.upper (σ.symm i)
  le := fun i ↦ R.le (σ.symm i)
lemma swapCoordRect_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : GenIntRect n) :
    swapCoordRect σ R = ⟨fun i ↦ R.lower (σ.symm i), fun i ↦ R.upper (σ.symm i),
      fun i ↦ R.le (σ.symm i)⟩ := by rfl
@[simp, grind =] lemma swapCoordRect_lower {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : GenIntRect n)
    (i : Fin n) : (swapCoordRect σ R).lower i = R.lower (σ.symm i) := by rfl
@[simp, grind =] lemma swapCoordRect_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : GenIntRect n)
    (i : Fin n) : (swapCoordRect σ R).upper i = R.upper (σ.symm i) := by rfl
@[simp, grind =] lemma swapCoordRect_sideLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : GenIntRect n)
    (i : Fin n) : (swapCoordRect σ R).sideLen i = R.sideLen (σ.symm i) := by rfl
lemma isNondegen_swapCoordRect {n : ℕ} {σ : Equiv.Perm (Fin n)} {R : GenIntRect n}
    (hR : R.IsNondegen) : (swapCoordRect σ R).IsNondegen := fun i ↦ hR (σ.symm i)
lemma mem_swapCoordRect_toSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {R : GenIntRect n}
    {x : Fin n → ℤ} : x ∈ (swapCoordRect σ R).toSet ↔ (fun i ↦ x (σ i)) ∈ R.toSet := by
  simp only [GenIntRect.mem_toSet, swapCoordRect_lower, swapCoordRect_upper]
  exact ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ by simpa using h (σ.symm i)⟩

private lemma swapCoord_symm_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} {R : GenIntRect n}
    (x : Fin n → ℤ) : intLatticeSwapCoordIso σ x ∈ (swapCoordRect σ R).toSet ↔ x ∈ R.toSet := by
  simp only [mem_swapCoordRect_toSet, intLatticeSwapCoordIso_apply, Equiv.symm_apply_apply]

private lemma isParallelEdge_swapCoord {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    {u v : Fin n → ℤ} :
    IsParallelEdge (σ i) (intLatticeSwapCoordIso σ u) (intLatticeSwapCoordIso σ v) ↔
      IsParallelEdge i u v := by
  simp only [isParallelEdge_iff]
  have hbasis : stdBasisVec n (σ i) = fun k ↦ stdBasisVec n i (σ.symm k) := by
    ext k; simp only [stdBasisVec_apply, Equiv.symm_apply_eq]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ?_) (fun h2 ↦ Or.inr ?_),
    fun h ↦ h.elim (fun h1 ↦ Or.inl ?_) (fun h2 ↦ Or.inr ?_)⟩ <;> ext k
  · simpa [intLatticeSwapCoordIso_apply, hbasis] using congr_fun h1 (σ k)
  · simpa [intLatticeSwapCoordIso_apply, hbasis] using congr_fun h2 (σ k)
  · simpa [intLatticeSwapCoordIso_apply, hbasis] using congr_fun h1 (σ.symm k)
  · simpa [intLatticeSwapCoordIso_apply, hbasis] using congr_fun h2 (σ.symm k)

/-- Permuting coordinates transfers the boundary condition when boundary colors are permuted
accordingly. -/
theorem satisfiesBoundaryCondition_swapCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) {R : GenIntRect n}
    {c : (intLatticeGraph n).EdgeLabeling (RectColor n)}
    (hc : SatisfiesBoundaryCondition (swapCoordRect σ R) c) :
    SatisfiesBoundaryCondition R
      ((c.pullback (intLatticeSwapCoordIso σ).toHom).compRight (swapBoundaryColor σ.symm)) := by
  refine ⟨isProperOnRectAndAdj_compRight_of_injective
    (isProperOnRectAndAdj_iso (intLatticeSwapCoordIso σ) swapCoord_symm_mem hc.1)
    (swapBoundaryColor σ.symm).injective, fun i u v h hadj hpar ↦ ?_⟩
  rw [← adjToRectEdge_iso (intLatticeSwapCoordIso σ) swapCoord_symm_mem] at hadj
  rw [← isParallelEdge_swapCoord (σ := σ)] at hpar
  simp only [EdgeLabeling.compRight_get, EdgeLabeling.get_pullback, RelIso.coe_toRelEmbedding]
  rw [hc.2 (σ i) _ _ ((intLatticeSwapCoordIso σ).map_rel_iff.mpr h) hadj hpar]; simp

end Symmetries

end Papers.arxiv_2406_02825
