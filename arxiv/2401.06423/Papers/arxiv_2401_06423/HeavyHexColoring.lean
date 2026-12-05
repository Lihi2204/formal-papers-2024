module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Daniel J. Egger, Frauke
   Liers, "Optimized Noise Suppression for Quantum Circuits", arXiv:2401.06423v2,
   https://arxiv.org/abs/2401.06423v2, DOI: https://doi.org/10.1287/ijoc.2024.0551. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06423.Defs

/-!
# Optimal Crosstalk Coloring of Heavy-Hexagonal and 2D-Grid Lattices

Formalization of Section 2.2 (Lemma 1) from Friedrich Wagner, Daniel J. Egger,
and Frauke Liers, *Optimized Noise Suppression for Quantum Circuits* (`arXiv:2401.06423v2`):

1. **Subgraph monotonicity** (`interferenceGraph_colorable_mono`,
   `interferenceGraph_chromaticNumber_mono`): any subgraph inclusion `G₁ ≤ G₂` induces a graph
   homomorphism `interferenceGraph G₁ →g interferenceGraph G₂`, so colorability and chromatic
   number are monotone under subgraphs.
2. **Proper 6-coloring of the infinite heavy-hexagonal interference graph** (`heavyHexColoring`,
   `heavyHexGraph_colorable_six`): explicit periodic brick-wall 6-coloring of the edges of
   `heavyHexGraph` proving `(interferenceGraph heavyHexGraph).Colorable 6`.
3. **Exact chromatic number `χ(L(G)) = 6` for heavy-hexagonal subgraphs with two connected
   unit cells** (`six_le_chromaticNumber_of_twoConnectedUnitCells`,
   `chromaticNumber_interferenceGraph_heavyHex`): Lemma 1 (Section 2.2),
   exhibiting a 6-clique in `interferenceGraph G` around the shared degree-3 corner of two
   connected hexagonal unit cells.
4. **16-clique lower bound for 2D square grid subgraphs** (`sixteen_le_chromaticNumber_grid2D`):
   any subgraph `G ≤ grid2DGraph` containing the 16 edges within distance 2 of `(x₀, y₀)` has
   `16 ≤ (interferenceGraph G).chromaticNumber`.

## Source correspondence

- `content_v2.tex` (Section 2.2): `interferenceGraph_colorable_mono`,
  `interferenceGraph_chromaticNumber_mono`, `heavyHexColoring`,
  `heavyHexGraph_colorable_six`, `six_le_chromaticNumber_of_twoConnectedUnitCells`,
  `chromaticNumber_interferenceGraph_heavyHex` (Lemma 1), and
  `sixteen_le_chromaticNumber_grid2D`.
-/

public section

namespace Papers.arxiv_2401_06423

section Monotonicity

/-- If `G₁ ≤ G₂`, then every `n`-coloring of `interferenceGraph G₂` restricts to an
`n`-coloring of `interferenceGraph G₁`. -/
theorem interferenceGraph_colorable_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {n : ℕ} (hc : (interferenceGraph G₂).Colorable n) :
    (interferenceGraph G₁).Colorable n :=
  hc.of_hom (interferenceGraphInclusionHom h)

/-- If `G₁ ≤ G₂`, then the chromatic number of `interferenceGraph G₁` is at most that of
`interferenceGraph G₂`. -/
theorem interferenceGraph_chromaticNumber_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    (interferenceGraph G₁).chromaticNumber ≤ (interferenceGraph G₂).chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (interferenceGraphInclusionHom h)

end Monotonicity

section HeavyHexColoring

/-- Brick-wall periodic 6-coloring on ordered pairs of `HeavyHexVertex`: horizontal edges
`(.corner x y, .horiz x y)` take color `0` or `4` by corner parity, horizontal edges
`(.corner x y, .horiz (x - 1) y)` take color `1` or `5` by midpoint parity, and vertical edges
`(.corner x y, .vert x y)` / `(.corner x y, .vert x (y - 1))` take color `2` / `3`. -/
private def heavyHexPairColor : HeavyHexVertex → HeavyHexVertex → Fin 6
  | .corner x y, .horiz x' _ =>
      if x' = x then
        if (x + y) % 2 = 0 then 0 else 4
      else
        if ((x - 1) + y) % 2 = 0 then 1 else 5
  | .horiz x' _, .corner x y =>
      if x' = x then
        if (x + y) % 2 = 0 then 0 else 4
      else
        if ((x - 1) + y) % 2 = 0 then 1 else 5
  | .corner _ y, .vert _ y' => if y' = y then 2 else 3
  | .vert _ y', .corner _ y => if y' = y then 2 else 3
  | _, _ => 0

private lemma heavyHexPairColor_symm (u v : HeavyHexVertex) :
    heavyHexPairColor u v = heavyHexPairColor v u := by
  cases u <;> cases v <;> rfl

/-- Symmetric lift of `heavyHexPairColor` to unordered edges `Sym2 HeavyHexVertex`. -/
private def heavyHexEdgeColor : Sym2 HeavyHexVertex → Fin 6 :=
  Sym2.lift ⟨heavyHexPairColor, heavyHexPairColor_symm⟩

@[simp]
private lemma heavyHexEdgeColor_mk (u v : HeavyHexVertex) :
    heavyHexEdgeColor s(u, v) = heavyHexPairColor u v :=
  rfl

/-- Geometric characterization of a heavy-hex edge `e` and any vertex `w ∈ N[e]` according to
which of the 6 colors `heavyHexEdgeColor e` assigns. -/
private lemma edge_color_constraints {e : Sym2 HeavyHexVertex} (he : e ∈ heavyHexGraph.edgeSet)
    {w : HeavyHexVertex} (hw : w ∈ edgeClosedNeighborhood heavyHexGraph e) :
    (heavyHexEdgeColor e = 0 → ∃ x y : ℤ,
      e = s(.corner x y, .horiz x y) ∧ (x + y) % 2 = 0 ∧
      match w with
      | .corner cx cy => (cx = x ∨ cx = x + 1) ∧ cy = y
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y) ∧
    (heavyHexEdgeColor e = 4 → ∃ x y : ℤ,
      e = s(.corner x y, .horiz x y) ∧ (x + y) % 2 ≠ 0 ∧
      match w with
      | .corner cx cy => (cx = x ∨ cx = x + 1) ∧ cy = y
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y - 1) ∧
    (heavyHexEdgeColor e = 1 → ∃ x y : ℤ,
      e = s(.corner x y, .horiz (x - 1) y) ∧ ((x - 1) + y) % 2 = 0 ∧
      match w with
      | .corner cx cy => (cx = x ∨ cx = x - 1) ∧ cy = y
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y - 1) ∧
    (heavyHexEdgeColor e = 5 → ∃ x y : ℤ,
      e = s(.corner x y, .horiz (x - 1) y) ∧ ((x - 1) + y) % 2 ≠ 0 ∧
      match w with
      | .corner cx cy => (cx = x ∨ cx = x - 1) ∧ cy = y
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y) ∧
    (heavyHexEdgeColor e = 2 → ∃ x y : ℤ,
      e = s(.corner x y, .vert x y) ∧ (x + y) % 2 = 0 ∧
      match w with
      | .corner cx cy => cx = x ∧ (cy = y ∨ cy = y + 1)
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y) ∧
    (heavyHexEdgeColor e = 3 → ∃ x y : ℤ,
      e = s(.corner x y, .vert x (y - 1)) ∧ (x + (y - 1)) % 2 = 0 ∧
      match w with
      | .corner cx cy => cx = x ∧ (cy = y ∨ cy = y - 1)
      | .horiz hx hy => (hx = x ∨ hx = x - 1) ∧ hy = y
      | .vert vx vy => vx = x ∧ vy = y - 1) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : heavyHexAdj u v := (heavyHexAdj_def u v).mp he
    rw [mem_edgeClosedNeighborhood_iff] at hw
    rcases hw with ⟨z, hz, hzw⟩
    simp only [Sym2.mem_iff] at hz
    cases u with
    | corner x y =>
      cases v with
      | corner x' y' => simp at hadj
      | horiz x' y' =>
        simp only [heavyHexAdj_corner_horiz] at hadj
        rcases hadj with ⟨hx', hy'⟩
        subst y'
        simp only [heavyHexEdgeColor_mk, heavyHexPairColor]
        rcases hx' with hx' | hx'
        · subst x'
          simp only [↓reduceIte]
          split_ifs with hpar
          · refine ⟨fun _ => ⟨x, y, rfl, hpar, ?_⟩, by simp, by simp, by simp, by simp,
              by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
          · refine ⟨by simp, fun _ => ⟨x, y, rfl, hpar, ?_⟩, by simp, by simp, by simp,
              by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
        · subst x'
          have hne : x - 1 ≠ x := by omega
          simp only [hne, ↓reduceIte]
          split_ifs with hpar
          · refine ⟨by simp, by simp, fun _ => ⟨x, y, rfl, hpar, ?_⟩, by simp, by simp,
              by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
          · refine ⟨by simp, by simp, by simp, fun _ => ⟨x, y, rfl, hpar, ?_⟩, by simp,
              by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
      | vert x' y' =>
        simp only [heavyHexAdj_corner_vert] at hadj
        rcases hadj with ⟨hx', ⟨hy', hpar⟩ | ⟨hy', hpar⟩⟩
        · subst x' y'
          simp only [heavyHexEdgeColor_mk, heavyHexPairColor, ↓reduceIte]
          refine ⟨by simp, by simp, by simp, by simp,
            fun _ => ⟨x, y, rfl, hpar, ?_⟩, by simp⟩
          cases w <;> rcases hz with rfl | rfl <;>
            rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
        · subst x' y'
          have hne : y - 1 ≠ y := by omega
          simp only [heavyHexEdgeColor_mk, heavyHexPairColor, hne, ↓reduceIte]
          refine ⟨by simp, by simp, by simp, by simp, by simp,
            fun _ => ⟨x, y, rfl, hpar, ?_⟩⟩
          cases w <;> rcases hz with rfl | rfl <;>
            rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
    | horiz x' y' =>
      cases v with
      | corner x y =>
        simp only [heavyHexAdj_horiz_corner] at hadj
        rcases hadj with ⟨hx', hy'⟩
        subst y'
        simp only [heavyHexEdgeColor_mk, heavyHexPairColor]
        rcases hx' with hx' | hx'
        · subst x'
          simp only [↓reduceIte]
          split_ifs with hpar
          · refine ⟨fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩, by simp, by simp, by simp,
              by simp, by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
          · refine ⟨by simp, fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩, by simp, by simp,
              by simp, by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
        · subst x'
          have hne : x - 1 ≠ x := by omega
          simp only [hne, ↓reduceIte]
          split_ifs with hpar
          · refine ⟨by simp, by simp, fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩, by simp,
              by simp, by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
          · refine ⟨by simp, by simp, by simp, fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩,
              by simp, by simp⟩
            cases w <;> rcases hz with rfl | rfl <;>
              rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
      | horiz _ _ => simp at hadj
      | vert _ _ => simp at hadj
    | vert x' y' =>
      cases v with
      | corner x y =>
        simp only [heavyHexAdj_vert_corner] at hadj
        rcases hadj with ⟨hx', ⟨hy', hpar⟩ | ⟨hy', hpar⟩⟩
        · subst x' y'
          simp only [heavyHexEdgeColor_mk, heavyHexPairColor, ↓reduceIte]
          refine ⟨by simp, by simp, by simp, by simp,
            fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩, by simp⟩
          cases w <;> rcases hz with rfl | rfl <;>
            rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
        · subst x' y'
          have hne : y - 1 ≠ y := by omega
          simp only [heavyHexEdgeColor_mk, heavyHexPairColor, hne, ↓reduceIte]
          refine ⟨by simp, by simp, by simp, by simp, by simp,
            fun _ => ⟨x, y, Sym2.eq_swap, hpar, ?_⟩⟩
          cases w <;> rcases hz with rfl | rfl <;>
            rcases hzw with h | h <;> simp [heavyHexAdj_def] at h <;> omega
      | horiz _ _ => simp at hadj
      | vert _ _ => simp at hadj

/-- Distinct edges of `heavyHexGraph` receiving the same color under `heavyHexEdgeColor` have
disjoint closed neighborhoods and are non-adjacent in `interferenceGraph heavyHexGraph`. -/
private lemma heavyHexColoring_valid {e₁ e₂ : heavyHexGraph.edgeSet}
    (hadj : (interferenceGraph heavyHexGraph).Adj e₁ e₂) :
    heavyHexEdgeColor e₁.1 ≠ heavyHexEdgeColor e₂.1 := by
  intro hcol
  rw [interferenceGraph_adj_iff] at hadj
  rcases hadj with ⟨hne, w, hw₁, hw₂⟩
  have hc₁ := edge_color_constraints e₁.2 hw₁
  have hc₂ := edge_color_constraints e₂.2 hw₂
  have hval : heavyHexEdgeColor e₁.1 ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) := by
    generalize hc : heavyHexEdgeColor e₁.1 = c
    fin_cases c <;> simp
  rcases Finset.mem_insert.mp hval with h0 | h12345
  · obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.1 h0
    obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.1 (hcol.symm.trans h0)
    clear hc₁ hc₂
    have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
      cases w <;> dsimp at hw₁' hw₂' <;> omega
    exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))
  · rcases Finset.mem_insert.mp h12345 with h1 | h2345
    · obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.2.2.1 h1
      obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.2.2.1 (hcol.symm.trans h1)
      clear hc₁ hc₂
      have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
        cases w <;> dsimp at hw₁' hw₂' <;> omega
      exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))
    · rcases Finset.mem_insert.mp h2345 with h2 | h345
      · obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.2.2.2.2.1 h2
        obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.2.2.2.2.1 (hcol.symm.trans h2)
        clear hc₁ hc₂
        have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
          cases w <;> dsimp at hw₁' hw₂' <;> omega
        exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))
      · rcases Finset.mem_insert.mp h345 with h3 | h45
        · obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.2.2.2.2.2 h3
          obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.2.2.2.2.2 (hcol.symm.trans h3)
          clear hc₁ hc₂
          have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
            cases w <;> dsimp at hw₁' hw₂' <;> omega
          exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))
        · rcases Finset.mem_insert.mp h45 with h4 | h5
          · obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.2.1 h4
            obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.2.1 (hcol.symm.trans h4)
            clear hc₁ hc₂
            have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
              cases w <;> dsimp at hw₁' hw₂' <;> omega
            exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))
          · have h5' : heavyHexEdgeColor e₁.1 = 5 := Finset.mem_singleton.mp h5
            obtain ⟨x₁, y₁, he₁, hp₁, hw₁'⟩ := hc₁.2.2.2.1 h5'
            obtain ⟨x₂, y₂, he₂, hp₂, hw₂'⟩ := hc₂.2.2.2.1 (hcol.symm.trans h5')
            clear hc₁ hc₂
            have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
              cases w <;> dsimp at hw₁' hw₂' <;> omega
            exact hne (Subtype.ext (he₁.trans (by rw [hxy.1, hxy.2, ← he₂])))

/-- An explicit proper 6-coloring of `interferenceGraph heavyHexGraph`. -/
def heavyHexColoring : (interferenceGraph heavyHexGraph).Coloring (Fin 6) :=
  SimpleGraph.Coloring.mk (fun e => heavyHexEdgeColor e.1) fun hadj => heavyHexColoring_valid hadj

/-- The interference graph of the infinite heavy-hexagonal lattice is 6-colorable. -/
theorem heavyHexGraph_colorable_six : (interferenceGraph heavyHexGraph).Colorable 6 :=
  ⟨heavyHexColoring⟩

end HeavyHexColoring

section HeavyHexClique

/-- The 6 heavy-hex edges within edge-distance 2 of a corner `.corner cx cy` (when
`(cx + cy) % 2 = 0`), forming a 6-clique in the interference graph. -/
private def cornerBallEdges (cx cy : ℤ) : Fin 6 → Sym2 HeavyHexVertex
  | 0 => s(.corner cx cy, .horiz (cx - 1) cy)
  | 1 => s(.corner cx cy, .horiz cx cy)
  | 2 => s(.corner cx cy, .vert cx cy)
  | 3 => s(.horiz (cx - 1) cy, .corner (cx - 1) cy)
  | 4 => s(.horiz cx cy, .corner (cx + 1) cy)
  | 5 => s(.vert cx cy, .corner cx (cy + 1))

private lemma cornerBallEdges_injective (cx cy : ℤ) :
    Function.Injective (cornerBallEdges cx cy) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cornerBallEdges] at hij <;> omega

/-- If all 6 edges of `cornerBallEdges cx cy` belong to `G`, they all contain `.corner cx cy` in
their closed neighborhood in `G`, yielding `6 ≤ (interferenceGraph G).chromaticNumber`. -/
private lemma six_le_chromaticNumber_of_corner_ball {G : SimpleGraph HeavyHexVertex}
    {cx cy : ℤ} (hall : ∀ i : Fin 6, cornerBallEdges cx cy i ∈ G.edgeSet) :
    6 ≤ (interferenceGraph G).chromaticNumber := by
  let f : Fin 6 → G.edgeSet := fun i => ⟨cornerBallEdges cx cy i, hall i⟩
  have hfinj : Function.Injective f := fun i j hij =>
    cornerBallEdges_injective cx cy (congrArg Subtype.val hij)
  have hmem : ∀ i : Fin 6, HeavyHexVertex.corner cx cy ∈ edgeClosedNeighborhood G (f i).1 := by
    intro i
    fin_cases i
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · have hadj : G.Adj (.horiz (cx - 1) cy) (.corner cx cy) := (hall 0).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (.horiz cx cy) (.corner cx cy) := (hall 1).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (.vert cx cy) (.corner cx cy) := (hall 2).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f ?_
  intro i j hij
  exact interferenceGraph_adj_of_mem_common (hfinj.ne hij) (hmem i) (hmem j)

private lemma areConnectedUnitCells_symm {a₁ b₁ a₂ b₂ : ℤ}
    (h : AreConnectedUnitCells a₁ b₁ a₂ b₂) :
    AreConnectedUnitCells a₂ b₂ a₁ b₁ := by
  rw [areConnectedUnitCells_iff] at h ⊢
  rcases h with ⟨hp₁, hp₂, hrel⟩
  refine ⟨hp₂, hp₁, ?_⟩
  rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; left; exact ⟨by omega, rfl⟩
  · left; exact ⟨by omega, rfl⟩
  · right; right; right; right; right; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩

private lemma six_le_of_horizontal_adjacent_cells {G : SimpleGraph HeavyHexVertex}
    {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ = a₁ + 2) (hb : b₂ = b₁)
    (hedge : (unitCellEdges a₁ b₁ ∪ unitCellEdges a₂ b₂ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet) :
    6 ≤ (interferenceGraph G).chromaticNumber := by
  subst a₂ b₂
  refine six_le_chromaticNumber_of_corner_ball (cx := a₁ + 2) (cy := b₁) fun i => hedge ?_
  simp only [Set.mem_union, Finset.mem_coe]
  fin_cases i <;> simp only [cornerBallEdges, unitCellEdges_def]
  · left
    have heq : s(HeavyHexVertex.corner (a₁ + 2) b₁, .horiz (a₁ + 2 - 1) b₁) =
        s(.horiz (a₁ + 1) b₁, .corner (a₁ + 2) b₁) := by
      rw [show a₁ + 2 - 1 = a₁ + 1 by omega]; exact Sym2.eq_swap
    rw [heq]; simp
  · right; simp
  · left; simp
  · left
    have heq : s(HeavyHexVertex.horiz (a₁ + 2 - 1) b₁, .corner (a₁ + 2 - 1) b₁) =
        s(.corner (a₁ + 1) b₁, .horiz (a₁ + 1) b₁) := by
      rw [show a₁ + 2 - 1 = a₁ + 1 by omega]; exact Sym2.eq_swap
    rw [heq]; simp
  · right; simp
  · left; simp

private lemma six_le_of_diag_right_cells {G : SimpleGraph HeavyHexVertex}
    {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ = a₁ + 1) (hb : b₂ = b₁ + 1)
    (hedge : (unitCellEdges a₁ b₁ ∪ unitCellEdges a₂ b₂ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet) :
    6 ≤ (interferenceGraph G).chromaticNumber := by
  rcases ha with rfl
  rcases hb with rfl
  refine six_le_chromaticNumber_of_corner_ball (cx := a₁ + 1) (cy := b₁ + 1) fun i => hedge ?_
  simp only [Set.mem_union, Finset.mem_coe]
  fin_cases i <;> simp only [cornerBallEdges, unitCellEdges_def]
  · left
    rw [show a₁ + 1 - 1 = a₁ by omega]; simp
  · left
    rw [Sym2.eq_swap]; simp
  · right; simp
  · left
    rw [show a₁ + 1 - 1 = a₁ by omega]; simp
  · left
    rw [show a₁ + 1 + 1 = a₁ + 2 by omega, Sym2.eq_swap]; simp
  · right; simp

private lemma six_le_of_diag_left_cells {G : SimpleGraph HeavyHexVertex}
    {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ = a₁ - 1) (hb : b₂ = b₁ + 1)
    (hedge : (unitCellEdges a₁ b₁ ∪ unitCellEdges a₂ b₂ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet) :
    6 ≤ (interferenceGraph G).chromaticNumber := by
  rcases ha with rfl
  rcases hb with rfl
  refine six_le_chromaticNumber_of_corner_ball (cx := a₁ + 1) (cy := b₁ + 1) fun i => hedge ?_
  simp only [Set.mem_union, Finset.mem_coe]
  fin_cases i <;> simp only [cornerBallEdges, unitCellEdges_def]
  · left
    rw [show a₁ + 1 - 1 = a₁ by omega]; simp
  · left
    rw [Sym2.eq_swap]; simp
  · right
    rw [show a₁ - 1 + 2 = a₁ + 1 by omega]; simp
  · left
    rw [show a₁ + 1 - 1 = a₁ by omega]; simp
  · left
    rw [show a₁ + 1 + 1 = a₁ + 2 by omega, Sym2.eq_swap]; simp
  · right
    rw [show a₁ - 1 + 2 = a₁ + 1 by omega]; simp

/-- **Lemma 1 (`lem:hex_color`) lower bound**: any subgraph `G` of `heavyHexGraph` containing the
edges of two connected hexagonal unit cells has a 6-clique in `interferenceGraph G`, so
`6 ≤ (interferenceGraph G).chromaticNumber`. -/
theorem six_le_chromaticNumber_of_twoConnectedUnitCells {G : SimpleGraph HeavyHexVertex}
    (_hsub : G ≤ heavyHexGraph) {a₁ b₁ a₂ b₂ : ℤ}
    (hconn : AreConnectedUnitCells a₁ b₁ a₂ b₂)
    (hedge : (unitCellEdges a₁ b₁ ∪ unitCellEdges a₂ b₂ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet) :
    6 ≤ (interferenceGraph G).chromaticNumber := by
  have hconn' := hconn
  rw [areConnectedUnitCells_iff] at hconn'
  rcases hconn' with ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact six_le_of_horizontal_adjacent_cells ha hb hedge
  · have hsym := areConnectedUnitCells_symm hconn
    rw [areConnectedUnitCells_iff] at hsym
    have hedge' :
        (unitCellEdges a₂ b₂ ∪ unitCellEdges a₁ b₁ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet := by
      rwa [Set.union_comm]
    exact six_le_of_horizontal_adjacent_cells (by omega) hb.symm hedge'
  · exact six_le_of_diag_right_cells ha hb hedge
  · exact six_le_of_diag_left_cells ha hb hedge
  · have hedge' :
        (unitCellEdges a₂ b₂ ∪ unitCellEdges a₁ b₁ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet := by
      rwa [Set.union_comm]
    exact six_le_of_diag_left_cells (by omega) (by omega) hedge'
  · have hedge' :
        (unitCellEdges a₂ b₂ ∪ unitCellEdges a₁ b₁ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet := by
      rwa [Set.union_comm]
    exact six_le_of_diag_right_cells (by omega) (by omega) hedge'

/-- **Lemma 1 (`lem:hex_color`)**: if `G ≤ heavyHexGraph` contains two connected hexagonal unit
cells, then the interference graph `interferenceGraph G` has chromatic number exactly `6`. -/
theorem chromaticNumber_interferenceGraph_heavyHex {G : SimpleGraph HeavyHexVertex}
    (hsub : G ≤ heavyHexGraph) {a₁ b₁ a₂ b₂ : ℤ}
    (hconn : AreConnectedUnitCells a₁ b₁ a₂ b₂)
    (hedge : (unitCellEdges a₁ b₁ ∪ unitCellEdges a₂ b₂ : Set (Sym2 HeavyHexVertex)) ⊆ G.edgeSet) :
    (interferenceGraph G).chromaticNumber = 6 := by
  apply le_antisymm
  · exact (interferenceGraph_colorable_mono hsub heavyHexGraph_colorable_six).chromaticNumber_le
  · exact six_le_chromaticNumber_of_twoConnectedUnitCells hsub hconn hedge

end HeavyHexClique

section Grid2DClique

/-- Enumeration of the 16 edges of `gridRadiusTwoEdges x₀ y₀` within distance 2 of `(x₀, y₀)`. -/
private def gridRadiusTwoEdgeList (x₀ y₀ : ℤ) : Fin 16 → Sym2 (ℤ × ℤ) :=
  ![ s((x₀, y₀), (x₀ + 1, y₀)), s((x₀, y₀), (x₀ - 1, y₀)),
     s((x₀, y₀), (x₀, y₀ + 1)), s((x₀, y₀), (x₀, y₀ - 1)),
     s((x₀ + 1, y₀), (x₀ + 2, y₀)), s((x₀ + 1, y₀), (x₀ + 1, y₀ + 1)),
     s((x₀ + 1, y₀), (x₀ + 1, y₀ - 1)),
     s((x₀ - 1, y₀), (x₀ - 2, y₀)), s((x₀ - 1, y₀), (x₀ - 1, y₀ + 1)),
     s((x₀ - 1, y₀), (x₀ - 1, y₀ - 1)),
     s((x₀, y₀ + 1), (x₀, y₀ + 2)), s((x₀, y₀ + 1), (x₀ + 1, y₀ + 1)),
     s((x₀, y₀ + 1), (x₀ - 1, y₀ + 1)),
     s((x₀, y₀ - 1), (x₀, y₀ - 2)), s((x₀, y₀ - 1), (x₀ + 1, y₀ - 1)),
     s((x₀, y₀ - 1), (x₀ - 1, y₀ - 1)) ]

private lemma gridRadiusTwoEdgeList_mem (x₀ y₀ : ℤ) (i : Fin 16) :
    gridRadiusTwoEdgeList x₀ y₀ i ∈ gridRadiusTwoEdges x₀ y₀ := by
  fin_cases i <;> simp [gridRadiusTwoEdgeList, gridRadiusTwoEdges_def]

private lemma gridRadiusTwoEdgeList_injective (x₀ y₀ : ℤ) :
    Function.Injective (gridRadiusTwoEdgeList x₀ y₀) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [gridRadiusTwoEdgeList] at hij <;> omega

/-- Every subgraph `G ≤ grid2DGraph` containing the 16 edges within distance 2 of `(x₀, y₀)` has
a 16-clique in `interferenceGraph G` (all containing `(x₀, y₀)` in their closed neighborhood), so
`16 ≤ (interferenceGraph G).chromaticNumber`. -/
theorem sixteen_le_chromaticNumber_grid2D {G : SimpleGraph (ℤ × ℤ)}
    (_hsub : G ≤ grid2DGraph) {x₀ y₀ : ℤ}
    (hedge : (gridRadiusTwoEdges x₀ y₀ : Set (Sym2 (ℤ × ℤ))) ⊆ G.edgeSet) :
    16 ≤ (interferenceGraph G).chromaticNumber := by
  let f : Fin 16 → G.edgeSet := fun i =>
    ⟨gridRadiusTwoEdgeList x₀ y₀ i, hedge (gridRadiusTwoEdgeList_mem x₀ y₀ i)⟩
  have hfinj : Function.Injective f := fun i j hij =>
    gridRadiusTwoEdgeList_injective x₀ y₀ (congrArg Subtype.val hij)
  have hmem : ∀ i : Fin 16, (x₀, y₀) ∈ edgeClosedNeighborhood G (f i).1 := by
    intro i
    fin_cases i
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · exact mem_edgeClosedNeighborhood_of_mem (Sym2.mem_mk_left _ _)
    · have hadj : G.Adj (x₀ + 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 0)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀ + 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 0)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀ + 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 0)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀ - 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 1)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀ - 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 1)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀ - 1, y₀) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 1)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ + 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 2)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ + 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 2)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ + 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 2)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ - 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 3)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ - 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 3)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
    · have hadj : G.Adj (x₀, y₀ - 1) (x₀, y₀) :=
        (hedge (gridRadiusTwoEdgeList_mem x₀ y₀ 3)).symm
      exact mem_edgeClosedNeighborhood_of_adj (Sym2.mem_mk_left _ _) hadj
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f ?_
  intro i j hij
  exact interferenceGraph_adj_of_mem_common (hfinj.ne hij) (hmem i) (hmem j)

end Grid2DClique

end Papers.arxiv_2401_06423
