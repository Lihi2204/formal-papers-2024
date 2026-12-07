module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristen Mazur, Angelica M. Osorno,
   Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro, "Uniquely
   compatible transfer systems for cyclic groups of order $p^rq^s$", arXiv:2401.13523,
   https://arxiv.org/abs/2401.13523v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13523.GridBridge

/-!
# Lexicographic Minimality and Connected-Component Shapes on the Grid

Lexicographic ordering on vertices of the $(r + 1) \times (s + 1)$ subgroup-lattice grid,
coordinate-wise minimality and outgoing edges of lexicographically smallest component vertices,
rectangularity of the top component $[(r, s)]_T$, classification of zero-component shapes in
two-component grid transfer systems, coordinate-swap symmetry, and prime-power subgroup
correspondence for `arXiv:2401.13523v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13523.GridLexLt`, `Papers.arxiv_2401_13523.existsUnique_gridLexMin`:
  strict lexicographic order $<_L$ on `Fin (r + 1) × Fin (s + 1)` and existence and uniqueness of
  lexicographic minima on nonempty grid subsets.
- `Papers.arxiv_2401_13523.le_of_isGridLexMin_component`,
  `Papers.arxiv_2401_13523.smallestVertex`, `Papers.arxiv_2401_13523.rel_smallestVertex`,
  `Papers.arxiv_2401_13523.gridTopComponent_eq_Ici`: coordinate-wise minimality of the
  lexicographically smallest vertex in a connected component, existence of a directed edge from
  the smallest vertex to every vertex in its component, and rectangularity of $[(r, s)]_T$.
- `Papers.arxiv_2401_13523.vertRect`, `Papers.arxiv_2401_13523.horizRect`,
  `Papers.arxiv_2401_13523.lShape`, `Papers.arxiv_2401_13523.two_components_partition`,
  `Papers.arxiv_2401_13523.gridZeroComponent_two_components_shapes`: vertical-rectangle,
  horizontal-rectangle, and L-shaped subsets $V_\ell$, $H_k$, $L_{(\ell, k)}$, component
  partition for two-component grid transfer systems, and classification of $[(0, 0)]_T$.
- `Papers.arxiv_2401_13523.gridSwapEquiv`, `Papers.arxiv_2401_13523.gridSwapOrderIso`,
  `Papers.arxiv_2401_13523.pPowerSubgroups`, `Papers.arxiv_2401_13523.qPowerSubgroups`,
  `Papers.arxiv_2401_13523.componentSet_bot_eq_pPowerSubgroups_iff`,
  `Papers.arxiv_2401_13523.componentSet_bot_eq_qPowerSubgroups_iff`: coordinate-swap symmetry
  between $V_\ell$ and $H_k$ and subgroup-level correspondence for $\{e, C_p, \dots, C_{p^r}\}$
  and $\{e, C_q, \dots, C_{q^s}\}$.

## Source correspondence

- Introduction, second `Theorem*` (`main.tex`, lines 350–352):
  `pPowerSubgroups`, `qPowerSubgroups`, `componentSet_bot_eq_pPowerSubgroups_iff`,
  `componentSet_bot_eq_qPowerSubgroups_iff`.
- Section 4, Definition  (lines 1491–1496): `GridLexLt`,
  `gridLexLt_of_lt`, `gridLexLt_of_rel_of_ne`, `not_gridLexLt_zero`, `not_gridLexLt_of_last`,
  `existsUnique_gridLexMin`.
- Section 4, Proposition  (lines 1502–1514):
  `le_of_isGridLexMin_component`, `smallestVertex_le_of_mem`.
- Section 4, Smallest vertex definition (lines 1519–1520): `smallestVertex`.
- Section 4, Corollary  (lines 1524–1530): `gridTopComponent_eq_Ici`.
- Section 4, Lemma  (lines 1544–1553): `rel_smallestVertex`,
  `rel_smallestVertex_of_mem`.
- Section 4, Definition  (lines 1699–1707): `vertRect`, `horizRect`,
  `lShape`.
- Section 4, Proposition  (lines 1780–1785):
  `two_components_partition`, `gridZeroComponent_two_components_shapes`.
- Section 4, Remark  (lines 1788–1789): `gridSwapEquiv`,
  `gridSwapOrderIso`, `natCard_latticeComponent_gridSwapOrderIso`,
  `latticeIsLesserSimplyPaired_gridSwapOrderIso_iff`,
  `gridZeroComponent_gridSwapOrderIso_eq_horizRect_iff`,
  `gridZeroComponent_gridSwapOrderIso_eq_vertRect_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13523

open AlgebraicTopology

/-! ### 1. Lexicographic Order on the Grid -/

section GridLexOrder

variable {r s : ℕ}

/-- Strict lexicographic order $<_L$ on vertices of the $(r + 1) \times (s + 1)$ grid, ordering
columns left to right and rows bottom to top within each column. -/
def GridLexLt (u v : Fin (r + 1) × Fin (s + 1)) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

theorem gridLexLt_def : @GridLexLt r s = fun u v ↦ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) := by rfl

@[simp] theorem gridLexLt_iff {u v : Fin (r + 1) × Fin (s + 1)} :
    GridLexLt u v ↔ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) := by rfl

theorem GridLexLt.irrefl (u : Fin (r + 1) × Fin (s + 1)) : ¬ GridLexLt u u := by simp

theorem GridLexLt.trans {u v w : Fin (r + 1) × Fin (s + 1)}
    (h₁ : GridLexLt u v) (h₂ : GridLexLt v w) : GridLexLt u w := by
  rw [gridLexLt_iff] at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨h₁₁, h₁₂⟩ <;> rcases h₂ with h₂ | ⟨h₂₁, h₂₂⟩
  · exact Or.inl (lt_trans h₁ h₂)
  · exact Or.inl (h₂₁ ▸ h₁)
  · exact Or.inl (h₁₁.symm ▸ h₂)
  · exact Or.inr ⟨h₁₁.trans h₂₁, lt_trans h₁₂ h₂₂⟩

theorem GridLexLt.asymm {u v : Fin (r + 1) × Fin (s + 1)} (h : GridLexLt u v) :
    ¬ GridLexLt v u := fun h' ↦ GridLexLt.irrefl u (h.trans h')

theorem GridLexLt.ne {u v : Fin (r + 1) × Fin (s + 1)} (h : GridLexLt u v) : u ≠ v := by
  rintro rfl; exact GridLexLt.irrefl u h

/-- Trichotomy of `GridLexLt` on the $(r + 1) \times (s + 1)$ grid. -/
theorem gridLexLt_trichotomy (u v : Fin (r + 1) × Fin (s + 1)) :
    GridLexLt u v ∨ u = v ∨ GridLexLt v u := by
  rcases lt_trichotomy u.1 v.1 with h₁ | h₁ | h₁
  · exact Or.inl (gridLexLt_iff.mpr (Or.inl h₁))
  · rcases lt_trichotomy u.2 v.2 with h₂ | h₂ | h₂
    · exact Or.inl (gridLexLt_iff.mpr (Or.inr ⟨h₁, h₂⟩))
    · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
    · exact Or.inr (Or.inr (gridLexLt_iff.mpr (Or.inr ⟨h₁.symm, h₂⟩)))
  · exact Or.inr (Or.inr (gridLexLt_iff.mpr (Or.inl h₁)))

theorem gridLexLt_of_le_of_ne {u v : Fin (r + 1) × Fin (s + 1)} (hle : u ≤ v) (hne : u ≠ v) :
    GridLexLt u v := by
  rw [gridLexLt_iff]
  rcases lt_or_eq_of_le hle.1 with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr ⟨h₁, lt_of_le_of_ne hle.2 fun h₂ ↦ hne (Prod.ext h₁ h₂)⟩

theorem gridLexLt_of_lt {u v : Fin (r + 1) × Fin (s + 1)} (h : u < v) : GridLexLt u v :=
  gridLexLt_of_le_of_ne h.le h.ne

/-- Every non-identity directed edge $u \to v$ in a grid transfer system satisfies $u <_L v$. -/
theorem gridLexLt_of_rel_of_ne {T : GridTransferSystem r s} {u v : Fin (r + 1) × Fin (s + 1)}
    (hrel : T.rel u v) (hne : u ≠ v) : GridLexLt u v :=
  gridLexLt_of_le_of_ne (T.le_of_rel hrel) hne

theorem not_gridLexLt_zero (v : Fin (r + 1) × Fin (s + 1)) : ¬ GridLexLt v (0, 0) := by
  rw [gridLexLt_iff]; rintro (h | ⟨_, h⟩) <;> exact Fin.not_lt_zero _ h

theorem not_gridLexLt_of_last (v : Fin (r + 1) × Fin (s + 1)) :
    ¬ GridLexLt (Fin.last r, Fin.last s) v := by
  rw [gridLexLt_iff]
  rintro (h | ⟨_, h⟩)
  · exact not_lt_of_ge (Fin.le_last v.1) h
  · exact not_lt_of_ge (Fin.le_last v.2) h

private def gridLexRank (v : Fin (r + 1) × Fin (s + 1)) : ℕ :=
  (v.1 : ℕ) * (s + 1) + (v.2 : ℕ)

private theorem gridLexLt_iff_gridLexRank_lt {u v : Fin (r + 1) × Fin (s + 1)} :
    GridLexLt u v ↔ gridLexRank u < gridLexRank v := by
  have hlt : ∀ {x y : Fin (r + 1) × Fin (s + 1)},
      GridLexLt x y → gridLexRank x < gridLexRank y := fun {x y} hxy ↦ by
    rw [gridLexLt_iff] at hxy; dsimp [gridLexRank]
    rcases hxy with h₁ | ⟨h₁, h₂⟩
    · have h₁' : (x.1 : ℕ) + 1 ≤ (y.1 : ℕ) := h₁
      calc (x.1 : ℕ) * (s + 1) + (x.2 : ℕ)
          < (x.1 : ℕ) * (s + 1) + (s + 1) := Nat.add_lt_add_left x.2.isLt _
        _ = ((x.1 : ℕ) + 1) * (s + 1) := by ring
        _ ≤ (y.1 : ℕ) * (s + 1) := Nat.mul_le_mul_right (s + 1) h₁'
        _ ≤ (y.1 : ℕ) * (s + 1) + (y.2 : ℕ) := Nat.le_add_right _ _
    · rw [congrArg Fin.val h₁]; exact Nat.add_lt_add_left h₂ _
  refine ⟨hlt, fun h ↦ ?_⟩
  rcases gridLexLt_trichotomy u v with huv | rfl | hvu
  · exact huv
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (hlt hvu)) (lt_irrefl _)

/-- Every nonempty subset of the $(r + 1) \times (s + 1)$ grid has a unique lexicographically
smallest element. -/
theorem existsUnique_gridLexMin {S : Set (Fin (r + 1) × Fin (s + 1))} (hS : S.Nonempty) :
    ∃! m : Fin (r + 1) × Fin (s + 1), m ∈ S ∧ ∀ v ∈ S, ¬ GridLexLt v m := by
  have hwf : WellFounded (InvImage (· < ·) (@gridLexRank r s)) :=
    InvImage.wf gridLexRank Nat.lt_wfRel.wf
  obtain ⟨m, hmS, hmin⟩ := hwf.has_min S hS
  refine ⟨m, ⟨hmS, fun v hvS hvm ↦ hmin v hvS (gridLexLt_iff_gridLexRank_lt.mp hvm)⟩, ?_⟩
  rintro m' ⟨hm'S, hm'min⟩
  rcases gridLexLt_trichotomy m' m with h | h | h
  · exact absurd (gridLexLt_iff_gridLexRank_lt.mp h) (hmin m' hm'S)
  · exact h
  · exact absurd h (hm'min m hmS)

end GridLexOrder

/-! ### 2. Smallest Vertex of a Connected Component and Top-Component Rectangularity -/

section SmallestVertex

variable {r s : ℕ}

private theorem eq_of_rel_isGridLexMin_component (T : GridTransferSystem r s)
    {a z : Fin (r + 1) × Fin (s + 1)}
    (ha : ∀ v ∈ gridComponent T a, ¬ GridLexLt v a) (hza : T.rel z a) : z = a := by
  by_contra hne
  exact ha z ((mem_gridComponent_iff T).mpr (LatticeSameComponent.of_rel_symm hza))
    (gridLexLt_of_rel_of_ne hza hne)

/-- If $a$ is lexicographically smallest in its connected component $[(a)]_T$, then $a$ is also
coordinate-wise smallest in $[(a)]_T$: every $x \in [(a)]_T$ satisfies $a \le x$. -/
theorem le_of_isGridLexMin_component (T : GridTransferSystem r s)
    {a x : Fin (r + 1) × Fin (s + 1)}
    (ha : ∀ v ∈ gridComponent T a, ¬ GridLexLt v a) (hx : x ∈ gridComponent T a) : a ≤ x := by
  rcases lattice_zigzag T ((mem_gridComponent_iff T).mp hx) with ⟨u, hau, hux⟩
  have hau' : T.rel a u := ((latticeUndirectedEdge_iff T).mp hau).elim id
    fun h ↦ (eq_of_rel_isGridLexMin_component T ha h) ▸ T.refl a
  rcases (latticeUndirectedEdge_iff T).mp hux with hux' | hxu'
  · exact T.le_of_rel (T.trans hau' hux')
  · by_contra hnotle
    have hax_lex : GridLexLt a x := by
      rcases gridLexLt_trichotomy x a with hlt | rfl | hgt
      · exact absurd hlt (ha x hx)
      · exact absurd le_rfl hnotle
      · exact hgt
    rw [Prod.le_def, not_and_or, not_le, not_le] at hnotle
    have ha1x1 : a.1 < x.1 := (gridLexLt_iff.mp hax_lex).elim id fun ⟨h₁, h₂⟩ ↦
      hnotle.elim (fun h₁' ↦ absurd (h₁ ▸ h₁') (lt_irrefl _))
        fun h₂' ↦ absurd (lt_trans h₂ h₂') (lt_irrefl _)
    have hx2a2 : x.2 < a.2 :=
      hnotle.elim (fun h₁' ↦ absurd (lt_trans ha1x1 h₁') (lt_irrefl _)) id
    have hres : T.rel (a ⊓ x) x := T.res_of_le (T.le_of_rel hxu') hau'
    have hinf_mem : a ⊓ x ∈ gridComponent T a := (mem_gridComponent_iff T).mpr
      (((mem_gridComponent_iff T).mp hx).trans (LatticeSameComponent.of_rel_symm hres))
    have hinf_lex : GridLexLt (a ⊓ x) a := by
      rw [gridLexLt_iff]; refine Or.inr ⟨min_eq_left ha1x1.le, ?_⟩
      change min a.2 x.2 < a.2; rw [min_eq_right hx2a2.le]; exact hx2a2
    exact ha (a ⊓ x) hinf_mem hinf_lex

/-- The lexicographically smallest vertex of the connected component $[(v)]_T$ of $v$ in a grid
transfer system $T$. -/
noncomputable def smallestVertex (T : GridTransferSystem r s)
    (v : Fin (r + 1) × Fin (s + 1)) : Fin (r + 1) × Fin (s + 1) :=
  (existsUnique_gridLexMin ⟨v, self_mem_gridComponent T v⟩).choose

theorem smallestVertex_mem (T : GridTransferSystem r s) (v : Fin (r + 1) × Fin (s + 1)) :
    smallestVertex T v ∈ gridComponent T v :=
  (existsUnique_gridLexMin ⟨v, self_mem_gridComponent T v⟩).choose_spec.1.1

theorem not_gridLexLt_smallestVertex (T : GridTransferSystem r s)
    {v w : Fin (r + 1) × Fin (s + 1)} (hw : w ∈ gridComponent T v) :
    ¬ GridLexLt w (smallestVertex T v) :=
  (existsUnique_gridLexMin ⟨v, self_mem_gridComponent T v⟩).choose_spec.1.2 w hw

theorem smallestVertex_eq_iff {T : GridTransferSystem r s} {v m : Fin (r + 1) × Fin (s + 1)} :
    smallestVertex T v = m ↔
      m ∈ gridComponent T v ∧ ∀ w ∈ gridComponent T v, ¬ GridLexLt w m :=
  ⟨by rintro rfl; exact ⟨smallestVertex_mem T v, fun _ hw ↦ not_gridLexLt_smallestVertex T hw⟩,
    fun hm ↦ ((existsUnique_gridLexMin ⟨v, self_mem_gridComponent T v⟩).choose_spec.2 m hm).symm⟩

theorem smallestVertex_eq_of_sameComponent {T : GridTransferSystem r s}
    {u v : Fin (r + 1) × Fin (s + 1)} (h : LatticeSameComponent T u v) :
    smallestVertex T u = smallestVertex T v := by
  rw [smallestVertex_eq_iff, (gridComponent_eq_iff T).mpr h]
  exact ⟨smallestVertex_mem T v, fun _ hw ↦ not_gridLexLt_smallestVertex T hw⟩

@[simp] theorem smallestVertex_smallestVertex (T : GridTransferSystem r s)
    (v : Fin (r + 1) × Fin (s + 1)) :
    smallestVertex T (smallestVertex T v) = smallestVertex T v :=
  smallestVertex_eq_of_sameComponent ((mem_gridComponent_iff T).mp (smallestVertex_mem T v)).symm

/-- Every vertex $x$ in the connected component of $v$ dominates `smallestVertex T v` in the
coordinate-wise product order. -/
theorem smallestVertex_le_of_mem (T : GridTransferSystem r s)
    {v x : Fin (r + 1) × Fin (s + 1)} (hx : x ∈ gridComponent T v) : smallestVertex T v ≤ x := by
  have hcomp : gridComponent T (smallestVertex T v) = gridComponent T v :=
    (gridComponent_eq_iff T).mpr ((mem_gridComponent_iff T).mp (smallestVertex_mem T v)).symm
  exact le_of_isGridLexMin_component T
    (fun _ hw ↦ not_gridLexLt_smallestVertex T (hcomp ▸ hw)) (hcomp.symm ▸ hx)

theorem smallestVertex_le (T : GridTransferSystem r s) (v : Fin (r + 1) × Fin (s + 1)) :
    smallestVertex T v ≤ v :=
  smallestVertex_le_of_mem T (self_mem_gridComponent T v)

@[simp] theorem smallestVertex_zero (T : GridTransferSystem r s) :
    smallestVertex T (0, 0) = (0, 0) :=
  smallestVertex_eq_iff.mpr ⟨self_mem_gridComponent T (0, 0), fun w _ ↦ not_gridLexLt_zero w⟩

/-- In any grid transfer system $T$, there is a directed edge from `smallestVertex T u` to every
vertex $v \in [(u)]_T$. -/
theorem rel_smallestVertex_of_mem (T : GridTransferSystem r s)
    {u v : Fin (r + 1) × Fin (s + 1)} (hv : v ∈ gridComponent T u) :
    T.rel (smallestVertex T u) v := by
  set a := smallestVertex T u
  have hcomp : gridComponent T a = gridComponent T u :=
    (gridComponent_eq_iff T).mpr ((mem_gridComponent_iff T).mp (smallestVertex_mem T u)).symm
  have ha_min : ∀ w ∈ gridComponent T a, ¬ GridLexLt w a :=
    fun _ hw ↦ not_gridLexLt_smallestVertex T (hcomp ▸ hw)
  rcases lattice_zigzag T ((mem_gridComponent_iff T).mp (hcomp.symm ▸ hv)) with ⟨w, haw, hwv⟩
  have haw' : T.rel a w := ((latticeUndirectedEdge_iff T).mp haw).elim id
    fun h ↦ (eq_of_rel_isGridLexMin_component T ha_min h) ▸ T.refl a
  rcases (latticeUndirectedEdge_iff T).mp hwv with hwv' | hvw'
  · exact T.trans haw' hwv'
  · exact T.rel_of_le_of_rel (smallestVertex_le_of_mem T hv) (T.le_of_rel hvw') haw'

/-- In any grid transfer system $T$, there is a directed edge from `smallestVertex T v` to $v$. -/
theorem rel_smallestVertex (T : GridTransferSystem r s) (v : Fin (r + 1) × Fin (s + 1)) :
    T.rel (smallestVertex T v) v :=
  rel_smallestVertex_of_mem T (self_mem_gridComponent T v)

/-- The connected component $[(r, s)]_T$ of the top-right vertex is the upper rectangle of all
vertices dominating `smallestVertex T (Fin.last r, Fin.last s)`. -/
theorem gridTopComponent_eq_Ici (T : GridTransferSystem r s) :
    gridTopComponent T =
      {v : Fin (r + 1) × Fin (s + 1) | smallestVertex T (Fin.last r, Fin.last s) ≤ v} := by
  ext v
  rw [gridTopComponent_def, Set.mem_ofPred]
  refine ⟨smallestVertex_le_of_mem T, fun hle ↦ ?_⟩
  have hav : T.rel (smallestVertex T (Fin.last r, Fin.last s)) v :=
    T.rel_of_le_of_rel hle ⟨Fin.le_last v.1, Fin.le_last v.2⟩
      (rel_smallestVertex T (Fin.last r, Fin.last s))
  have ha_mem : LatticeSameComponent T (Fin.last r, Fin.last s)
      (smallestVertex T (Fin.last r, Fin.last s)) :=
    (mem_gridComponent_iff T).mp (smallestVertex_mem T (Fin.last r, Fin.last s))
  exact (mem_gridComponent_iff T).mpr (ha_mem.trans (LatticeSameComponent.of_rel hav))

theorem gridZeroComponent_eq_univ_iff_isConnected (T : GridTransferSystem r s) :
    gridZeroComponent T = Set.univ ↔ LatticeIsConnected T := by
  rw [Set.eq_univ_iff_forall, latticeIsConnected_def]
  exact ⟨fun h x y ↦ ((mem_gridZeroComponent_iff T).mp (h x)).symm.trans
      ((mem_gridZeroComponent_iff T).mp (h y)),
    fun h v ↦ (mem_gridZeroComponent_iff T).mpr (h (0, 0) v)⟩

theorem not_sameComponent_zero_last_of_not_isConnected {T : GridTransferSystem r s}
    (h : ¬ LatticeIsConnected T) : ¬ LatticeSameComponent T (0, 0) (Fin.last r, Fin.last s) := by
  intro hsame; apply h
  rw [← gridZeroComponent_eq_univ_iff_isConnected, Set.eq_univ_iff_forall]
  have hrel : T.rel (0, 0) (Fin.last r, Fin.last s) := by
    have h' := rel_smallestVertex_of_mem T ((mem_gridComponent_iff T).mpr hsame)
    rwa [smallestVertex_zero] at h'
  exact fun v ↦ (mem_gridZeroComponent_iff T).mpr (LatticeSameComponent.of_rel
    (T.rel_of_le_of_rel ⟨Fin.zero_le v.1, Fin.zero_le v.2⟩
      ⟨Fin.le_last v.1, Fin.le_last v.2⟩ hrel))

private theorem eq_of_natCard_eq_two {α : Type*} [Finite α] (h2 : Nat.card α = 2)
    {a b : α} (hab : a ≠ b) (x : α) : x = a ∨ x = b := by
  classical
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card] at h2
  by_contra hx; push Not at hx
  have hcard : ({x, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hab]
    · simp [hx.1, hx.2]
  have hle : ({x, a, b} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- When a grid transfer system $T$ has exactly two connected components, those components are
the distinct, disjoint sets $[(0, 0)]_T$ and $[(r, s)]_T$ partitioning the entire grid. -/
theorem two_components_partition {T : GridTransferSystem r s}
    (h2 : Nat.card (LatticeComponent T) = 2) :
    gridZeroComponent T ≠ gridTopComponent T ∧
      gridZeroComponent T ∪ gridTopComponent T = Set.univ ∧
      Disjoint (gridZeroComponent T) (gridTopComponent T) := by
  have hnotconn : ¬ LatticeIsConnected T := by
    rw [latticeIsConnected_iff_natCard_eq_one, h2]; decide
  have hne_same : ¬ LatticeSameComponent T (0, 0) (Fin.last r, Fin.last s) :=
    not_sameComponent_zero_last_of_not_isConnected hnotconn
  have hne_set : gridZeroComponent T ≠ gridTopComponent T := by
    rwa [gridZeroComponent_def, gridTopComponent_def, ne_eq, gridComponent_eq_iff]
  have hdisj : Disjoint (gridZeroComponent T) (gridTopComponent T) :=
    Set.disjoint_left.mpr fun _ hv0 hvtop ↦ hne_same
      (((mem_gridZeroComponent_iff T).mp hv0).trans
        ((mem_gridTopComponent_iff T).mp hvtop).symm)
  refine ⟨hne_set, Set.eq_univ_iff_forall.mpr fun v ↦ ?_, hdisj⟩
  have hmk_ne : latticeComponentMk T (0, 0) ≠ latticeComponentMk T (Fin.last r, Fin.last s) := by
    rwa [ne_eq, latticeComponentMk_eq_iff]
  rcases eq_of_natCard_eq_two h2 hmk_ne (latticeComponentMk T v) with hv0 | hvtop
  · exact Or.inl ((mem_gridZeroComponent_iff T).mpr ((latticeComponentMk_eq_iff T).mp hv0).symm)
  · exact Or.inr ((mem_gridTopComponent_iff T).mpr ((latticeComponentMk_eq_iff T).mp hvtop).symm)

theorem mem_gridTopComponent_iff_not_mem_gridZeroComponent {T : GridTransferSystem r s}
    (h2 : Nat.card (LatticeComponent T) = 2) {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ gridTopComponent T ↔ v ∉ gridZeroComponent T := by
  rcases two_components_partition h2 with ⟨_, huniv, hdisj⟩
  exact ⟨fun hvtop hv0 ↦ Set.disjoint_left.mp hdisj hv0 hvtop,
    fun hv0 ↦ (huniv ▸ Set.mem_univ v).resolve_left hv0⟩

end SmallestVertex

/-! ### 3. Component Shapes $V_\ell$, $H_k$, $L_{(\ell, k)}$ and Two-Component Classification -/

/-- Vertical rectangle $V_\ell = \{(i, j) \mid i \le \ell\}$ consisting of columns $0, \dots,
\ell$ of the $(r + 1) \times (s + 1)$ grid. -/
def vertRect (r s ℓ : ℕ) : Set (Fin (r + 1) × Fin (s + 1)) := {v | (v.1 : ℕ) ≤ ℓ}

theorem vertRect_def (r s ℓ : ℕ) :
    vertRect r s ℓ = {v : Fin (r + 1) × Fin (s + 1) | (v.1 : ℕ) ≤ ℓ} := by rfl

@[simp] theorem mem_vertRect_iff {r s ℓ : ℕ} {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ vertRect r s ℓ ↔ (v.1 : ℕ) ≤ ℓ := by rfl

/-- Horizontal rectangle $H_k = \{(i, j) \mid j \le k\}$ consisting of rows $0, \dots, k$ of the
$(r + 1) \times (s + 1)$ grid. -/
def horizRect (r s k : ℕ) : Set (Fin (r + 1) × Fin (s + 1)) := {v | (v.2 : ℕ) ≤ k}

theorem horizRect_def (r s k : ℕ) :
    horizRect r s k = {v : Fin (r + 1) × Fin (s + 1) | (v.2 : ℕ) ≤ k} := by rfl

@[simp] theorem mem_horizRect_iff {r s k : ℕ} {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ horizRect r s k ↔ (v.2 : ℕ) ≤ k := by rfl

/-- L-shaped subset $L_{(\ell, k)} = \{(i, j) \mid i \le \ell \text{ or } j \le k\}$ consisting of
columns $0, \dots, \ell$ together with rows $0, \dots, k$ of the $(r + 1) \times (s + 1)$ grid. -/
def lShape (r s ℓ k : ℕ) : Set (Fin (r + 1) × Fin (s + 1)) :=
  {v | (v.1 : ℕ) ≤ ℓ ∨ (v.2 : ℕ) ≤ k}

theorem lShape_def (r s ℓ k : ℕ) :
    lShape r s ℓ k = {v : Fin (r + 1) × Fin (s + 1) | (v.1 : ℕ) ≤ ℓ ∨ (v.2 : ℕ) ≤ k} := by rfl

@[simp] theorem mem_lShape_iff {r s ℓ k : ℕ} {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ lShape r s ℓ k ↔ (v.1 : ℕ) ≤ ℓ ∨ (v.2 : ℕ) ≤ k := by rfl

theorem lShape_eq_union (r s ℓ k : ℕ) :
    lShape r s ℓ k = vertRect r s ℓ ∪ horizRect r s k := by ext v; simp

/-- If a grid transfer system $T$ has exactly two connected components, then $[(0, 0)]_T$ is
either $V_\ell$ for some $\ell < r$, $H_k$ for some $k < s$, or $L_{(\ell, k)}$ for some
$\ell < r$ and $k < s$. -/
theorem gridZeroComponent_two_components_shapes {r s : ℕ} (T : GridTransferSystem r s)
    (h2 : Nat.card (LatticeComponent T) = 2) :
    (∃ ℓ < r, gridZeroComponent T = vertRect r s ℓ) ∨
      (∃ k < s, gridZeroComponent T = horizRect r s k) ∨
      (∃ ℓ < r, ∃ k < s, gridZeroComponent T = lShape r s ℓ k) := by
  set a := smallestVertex T (Fin.last r, Fin.last s)
  have hmem_zero : ∀ v : Fin (r + 1) × Fin (s + 1),
      v ∈ gridZeroComponent T ↔ (v.1 : ℕ) < (a.1 : ℕ) ∨ (v.2 : ℕ) < (a.2 : ℕ) := fun v ↦ by
    have hnot : v ∈ gridZeroComponent T ↔ v ∉ gridTopComponent T := by
      rw [mem_gridTopComponent_iff_not_mem_gridZeroComponent h2, not_not]
    rw [hnot, gridTopComponent_eq_Ici, Set.mem_ofPred, Prod.le_def, not_and_or, not_le, not_le]
    rfl
  have ha_ne_zero : a ≠ (0, 0) := fun ha0 ↦ by
    have h0top : (0, 0) ∈ gridTopComponent T := by
      rw [gridTopComponent_def, ← ha0]
      exact smallestVertex_mem T (Fin.last r, Fin.last s)
    exact (mem_gridTopComponent_iff_not_mem_gridZeroComponent h2).mp h0top
      ((mem_gridZeroComponent_iff T).mpr (LatticeSameComponent.refl T (0, 0)))
  rcases Nat.eq_zero_or_pos (a.1 : ℕ) with ha1 | ha1 <;>
    rcases Nat.eq_zero_or_pos (a.2 : ℕ) with ha2 | ha2
  · exact absurd (Prod.ext (Fin.ext ha1) (Fin.ext ha2)) ha_ne_zero
  · refine Or.inr (Or.inl ⟨(a.2 : ℕ) - 1, by have := a.2.isLt; omega, ?_⟩)
    ext v; rw [hmem_zero, mem_horizRect_iff]; omega
  · refine Or.inl ⟨(a.1 : ℕ) - 1, by have := a.1.isLt; omega, ?_⟩
    ext v; rw [hmem_zero, mem_vertRect_iff]; omega
  · refine Or.inr (Or.inr ⟨(a.1 : ℕ) - 1, by have := a.1.isLt; omega,
      (a.2 : ℕ) - 1, by have := a.2.isLt; omega, ?_⟩)
    ext v; rw [hmem_zero, mem_lShape_iff]; omega

/-! ### 4. Coordinate-Swap Symmetry and Prime-Power Subgroup Families -/

/-- Coordinate-swapping order isomorphism $(i, j) \mapsto (j, i)$ between the
$(r + 1) \times (s + 1)$ and $(s + 1) \times (r + 1)$ grids. -/
def gridSwapEquiv (r s : ℕ) :
    Fin (r + 1) × Fin (s + 1) ≃o Fin (s + 1) × Fin (r + 1) where
  toEquiv := Equiv.prodComm (Fin (r + 1)) (Fin (s + 1))
  map_rel_iff' := by simp [Prod.le_def, and_comm]

@[simp] theorem gridSwapEquiv_apply {r s : ℕ} (v : Fin (r + 1) × Fin (s + 1)) :
    gridSwapEquiv r s v = (v.2, v.1) := by rfl

@[simp] theorem gridSwapEquiv_symm (r s : ℕ) :
    (gridSwapEquiv r s).symm = gridSwapEquiv s r := by rfl

/-- Order isomorphism between `GridTransferSystem r s` and `GridTransferSystem s r` induced by
swapping grid coordinates. -/
def gridSwapOrderIso (r s : ℕ) : GridTransferSystem r s ≃o GridTransferSystem s r :=
  LatticeTransferSystem.orderIsoOfOrderIso (gridSwapEquiv r s)

theorem gridSwapOrderIso_def (r s : ℕ) :
    gridSwapOrderIso r s = LatticeTransferSystem.orderIsoOfOrderIso (gridSwapEquiv r s) := by rfl

@[simp] theorem gridSwapOrderIso_symm (r s : ℕ) :
    (gridSwapOrderIso r s).symm = gridSwapOrderIso s r := by
  rw [gridSwapOrderIso_def, gridSwapOrderIso_def, LatticeTransferSystem.orderIsoOfOrderIso_symm,
    gridSwapEquiv_symm]

@[simp] theorem gridSwapOrderIso_rel_iff {r s : ℕ} (T : GridTransferSystem r s)
    {u v : Fin (s + 1) × Fin (r + 1)} :
    (gridSwapOrderIso r s T).rel u v ↔ T.rel (u.2, u.1) (v.2, v.1) := by
  rw [gridSwapOrderIso_def, LatticeTransferSystem.orderIsoOfOrderIso_rel_iff]; rfl

@[simp] theorem latticeSameComponent_gridSwapOrderIso_iff {r s : ℕ} (T : GridTransferSystem r s)
    {u v : Fin (s + 1) × Fin (r + 1)} :
    LatticeSameComponent (gridSwapOrderIso r s T) u v ↔
      LatticeSameComponent T (u.2, u.1) (v.2, v.1) := by
  rw [gridSwapOrderIso_def, latticeSameComponent_orderIsoOfOrderIso_iff]; rfl

@[simp] theorem natCard_latticeComponent_gridSwapOrderIso {r s : ℕ} (T : GridTransferSystem r s) :
    Nat.card (LatticeComponent (gridSwapOrderIso r s T)) = Nat.card (LatticeComponent T) := by
  rw [gridSwapOrderIso_def, natCard_latticeComponent_orderIsoOfOrderIso]

@[simp] theorem latticeIsConnected_gridSwapOrderIso_iff {r s : ℕ} (T : GridTransferSystem r s) :
    LatticeIsConnected (gridSwapOrderIso r s T) ↔ LatticeIsConnected T := by
  rw [gridSwapOrderIso_def, latticeIsConnected_orderIsoOfOrderIso_iff]

@[simp] theorem latticeIsLesserSimplyPaired_gridSwapOrderIso_iff {r s : ℕ}
    (T : GridTransferSystem r s) :
    LatticeIsLesserSimplyPaired (gridSwapOrderIso r s T) ↔ LatticeIsLesserSimplyPaired T := by
  rw [gridSwapOrderIso_def, latticeIsLesserSimplyPaired_orderIsoOfOrderIso_iff]

theorem mem_gridZeroComponent_gridSwapOrderIso_iff {r s : ℕ} (T : GridTransferSystem r s)
    {v : Fin (s + 1) × Fin (r + 1)} :
    v ∈ gridZeroComponent (gridSwapOrderIso r s T) ↔ (v.2, v.1) ∈ gridZeroComponent T := by simp

/-- Swapping coordinates exchanges vertical rectangles $V_\ell$ and horizontal rectangles
$H_\ell$ as zero components. -/
@[simp] theorem gridZeroComponent_gridSwapOrderIso_eq_horizRect_iff {r s : ℕ}
    {T : GridTransferSystem r s} {ℓ : ℕ} :
    gridZeroComponent (gridSwapOrderIso r s T) = horizRect s r ℓ ↔
      gridZeroComponent T = vertRect r s ℓ :=
  ⟨fun h ↦ Set.ext fun ⟨i, j⟩ ↦ by simpa using Set.ext_iff.mp h (j, i),
    fun h ↦ Set.ext fun ⟨j, i⟩ ↦ by simpa using Set.ext_iff.mp h (i, j)⟩

/-- Swapping coordinates exchanges horizontal rectangles $H_k$ and vertical rectangles $V_k$ as
zero components. -/
@[simp] theorem gridZeroComponent_gridSwapOrderIso_eq_vertRect_iff {r s : ℕ}
    {T : GridTransferSystem r s} {k : ℕ} :
    gridZeroComponent (gridSwapOrderIso r s T) = vertRect s r k ↔
      gridZeroComponent T = horizRect r s k :=
  ⟨fun h ↦ Set.ext fun ⟨i, j⟩ ↦ by simpa using Set.ext_iff.mp h (j, i),
    fun h ↦ Set.ext fun ⟨j, i⟩ ↦ by simpa using Set.ext_iff.mp h (i, j)⟩

/-- Swapping coordinates exchanges $L_{(\ell, k)}$ and $L_{(k, \ell)}$ as zero components. -/
@[simp] theorem gridZeroComponent_gridSwapOrderIso_eq_lShape_iff {r s : ℕ}
    {T : GridTransferSystem r s} {ℓ k : ℕ} :
    gridZeroComponent (gridSwapOrderIso r s T) = lShape s r k ℓ ↔
      gridZeroComponent T = lShape r s ℓ k :=
  ⟨fun h ↦ Set.ext fun ⟨i, j⟩ ↦ by simpa [or_comm] using Set.ext_iff.mp h (j, i),
    fun h ↦ Set.ext fun ⟨j, i⟩ ↦ by simpa [or_comm] using Set.ext_iff.mp h (i, j)⟩

/-- The set $\{H \le G \mid \exists i \le r,\, |H| = p^i\}$ of $p$-power-order subgroups up to
$p^r$ (representing $\{e, C_p, \dots, C_{p^r}\}$ in a cyclic group of order $p^r q^s$). -/
def pPowerSubgroups (G : Type*) [Group G] (p r : ℕ) : Set (Subgroup G) :=
  {H : Subgroup G | ∃ i ≤ r, Nat.card H = p ^ i}

theorem pPowerSubgroups_def (G : Type*) [Group G] (p r : ℕ) :
    pPowerSubgroups G p r = {H : Subgroup G | ∃ i ≤ r, Nat.card H = p ^ i} := by rfl

@[simp] theorem mem_pPowerSubgroups_iff {G : Type*} [Group G] {p r : ℕ} {H : Subgroup G} :
    H ∈ pPowerSubgroups G p r ↔ ∃ i ≤ r, Nat.card H = p ^ i := by rfl

/-- The set $\{H \le G \mid \exists j \le s,\, |H| = q^j\}$ of $q$-power-order subgroups up to
$q^s$ (representing $\{e, C_q, \dots, C_{q^s}\}$ in a cyclic group of order $p^r q^s$). -/
def qPowerSubgroups (G : Type*) [Group G] (q s : ℕ) : Set (Subgroup G) :=
  {H : Subgroup G | ∃ j ≤ s, Nat.card H = q ^ j}

theorem qPowerSubgroups_def (G : Type*) [Group G] (q s : ℕ) :
    qPowerSubgroups G q s = {H : Subgroup G | ∃ j ≤ s, Nat.card H = q ^ j} := by rfl

@[simp] theorem mem_qPowerSubgroups_iff {G : Type*} [Group G] {q s : ℕ} {H : Subgroup G} :
    H ∈ qPowerSubgroups G q s ↔ ∃ j ≤ s, Nat.card H = q ^ j := by rfl

section CyclicPrimePowerSubgroups

variable {G : Type*} [Group G] [IsCyclic G]

/-- Under the canonical grid isomorphism for a cyclic group $G$ of order $p^r q^s$, the connected
component of the trivial subgroup $\bot$ equals $\{e, C_p, \dots, C_{p^r}\}$ if and only if
$[(0, 0)]_T = H_0$. -/
theorem componentSet_bot_eq_pPowerSubgroups_iff {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) :
    componentSet T ⊥ = pPowerSubgroups G p r ↔
      gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) = horizRect r s 0 := by
  let e := IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG
  have hmem : ∀ H : Subgroup G,
      H ∈ pPowerSubgroups G p r ↔ e H ∈ horizRect r s 0 := fun H ↦ by
    rw [mem_pPowerSubgroups_iff,
      ← IsCyclic.subgroupOrderIsoFinProd_snd_eq_zero_iff hp hq hpq hG,
      mem_horizRect_iff, Nat.le_zero, Fin.ext_iff]; rfl
  refine ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h ↦ Set.ext fun H ↦ ?_⟩
  · obtain ⟨H, rfl⟩ := e.surjective v
    rw [mem_gridZeroComponent_transferSystemOrderIsoGrid_iff, ← mem_componentSet_iff, h, hmem]
  · rw [mem_componentSet_iff, ← mem_gridZeroComponent_transferSystemOrderIsoGrid_iff hp hq hpq hG,
      h, ← hmem]

/-- Under the canonical grid isomorphism for a cyclic group $G$ of order $p^r q^s$, the connected
component of the trivial subgroup $\bot$ equals $\{e, C_q, \dots, C_{q^s}\}$ if and only if
$[(0, 0)]_T = V_0$. -/
theorem componentSet_bot_eq_qPowerSubgroups_iff {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) :
    componentSet T ⊥ = qPowerSubgroups G q s ↔
      gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) = vertRect r s 0 := by
  let e := IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG
  have hmem : ∀ H : Subgroup G,
      H ∈ qPowerSubgroups G q s ↔ e H ∈ vertRect r s 0 := fun H ↦ by
    rw [mem_qPowerSubgroups_iff,
      ← IsCyclic.subgroupOrderIsoFinProd_fst_eq_zero_iff hp hq hpq hG,
      mem_vertRect_iff, Nat.le_zero, Fin.ext_iff]; rfl
  refine ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h ↦ Set.ext fun H ↦ ?_⟩
  · obtain ⟨H, rfl⟩ := e.surjective v
    rw [mem_gridZeroComponent_transferSystemOrderIsoGrid_iff, ← mem_componentSet_iff, h, hmem]
  · rw [mem_componentSet_iff, ← mem_gridZeroComponent_transferSystemOrderIsoGrid_iff hp hq hpq hG,
      h, ← hmem]

end CyclicPrimePowerSubgroups

end Papers.arxiv_2401_13523
