module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Reductions

/-!
# Three-Layer Stitching and Penultimate-Row Normalization

This module formalizes the three-layer inductive stitching constructions and supporting row and
auxiliary-vertex helpers from Sections 4.1 and 4.2 of *Loose Hamilton paths in the 3-uniform cube
hypergraph* (`arXiv:2406.00401`) under standard Lean axioms:

- `Papers.arxiv_2406_00401.layerSwitch`, `Papers.arxiv_2406_00401.liftEdge_triple_range`,
  `Papers.arxiv_2406_00401.layerVert_mem_liftEdge`,
  `Papers.arxiv_2406_00401.mem_layerLoosePath_vertexSet_iff`: layer-switching operations and
  membership characterizations for lifting edges and layer paths.
- `Papers.arxiv_2406_00401.stitch_case1`, `Papers.arxiv_2406_00401.stitch_case2`,
  `Papers.arxiv_2406_00401.stitch_case3`: three-layer loose-path stitching for canonical
  configurations of types $t_1(d + 1)$, $t_2(d + 1)$, and $t_3(d + 1)$.
- `Papers.arxiv_2406_00401.permutePenultAndNormalizeRow`,
  `Papers.arxiv_2406_00401.row_fourteen_cases`: penultimate-coordinate permutation and row
  normalization preserving the last coordinate and canonical type, together with the 14 normalized
  row patterns `r₁..r₁₄`.
- `Papers.arxiv_2406_00401.covered_of_isPhi`, `Papers.arxiv_2406_00401.covered_of_isType`,
  `Papers.arxiv_2406_00401.liftAuxPair_distinct`, `Papers.arxiv_2406_00401.lhp_of_condA`:
  covering extraction and auxiliary-pair lifting helpers for the inductive step.

## Source correspondence

- `main.tex`, Section 4:
  - 14 canonical penultimate rows (`main.tex:549-555`): `row_fourteen_cases`.
  - Three-layer stitching for `t₁, t₂, t₃` (`main.tex:560-636`, `Figure \ref{fig_lpind1}`):
    `stitch_case1`, `stitch_case2`, `stitch_case3`.
  - Auxiliary coordinate lifting (`main.tex:658-689`): `liftAuxPair_distinct`,
    `lhp_of_condA`.

## Formalization Notes

None in these stitching constructions.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section LayerSwitchingAndTripleRanges

/-- Replace the last coordinate of `u : Fin (d + 1) → Fin 3` with `s : Fin 3` (`u⟨s⟩`). -/
def layerSwitch {d : ℕ} (u : Fin (d + 1) → Fin 3) (s : Fin 3) : Fin (d + 1) → Fin 3 :=
  layerVert (Fin.init u) s

/-- Definitional equation for `layerSwitch`. -/
theorem layerSwitch_def {d : ℕ} (u : Fin (d + 1) → Fin 3) (s : Fin 3) :
    layerSwitch u s = layerVert (Fin.init u) s := by rfl

@[simp] theorem layerSwitch_castSucc {d : ℕ} (u : Fin (d + 1) → Fin 3) (s : Fin 3)
    (i : Fin d) : layerSwitch u s i.castSucc = u i.castSucc := by
  rw [layerSwitch_def, layerVert_castSucc]
  rfl

@[simp] theorem layerSwitch_last {d : ℕ} (u : Fin (d + 1) → Fin 3) (s : Fin 3) :
    layerSwitch u s (Fin.last d) = s := by
  rw [layerSwitch_def, layerVert_last]

@[simp] theorem init_layerSwitch {d : ℕ} (u : Fin (d + 1) → Fin 3) (s : Fin 3) :
    Fin.init (layerSwitch u s) = Fin.init u := by
  rw [layerSwitch_def, init_layerVert]

@[simp] theorem layerSwitch_self {d : ℕ} (u : Fin (d + 1) → Fin 3) :
    layerSwitch u (u (Fin.last d)) = u := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma fin3_eq_cases (s s₀ s₁ s₂ : Fin 3) (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂)
    (h12 : s₁ ≠ s₂) : s = s₀ ∨ s = s₁ ∨ s = s₂ := by
  fin_cases s <;> fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | decide

/-- Any three distinct layer indices `(s₀, s₁, s₂)` enumerate `liftEdge v` injectively as a
hyperedge of `Q3 (d + 1)`. -/
theorem liftEdge_triple_range {d : ℕ} (v : Fin d → Fin 3) {s₀ s₁ s₂ : Fin 3}
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    Set.range ![layerVert v s₀, layerVert v s₁, layerVert v s₂] = liftEdge v ∧
      liftEdge v ∈ E(Q3 (d + 1)) ∧
      Function.Injective ![layerVert v s₀, layerVert v s₁, layerVert v s₂] := by
  have hinj : Function.Injective ![layerVert v s₀, layerVert v s₁, layerVert v s₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (layerVert_inj.mp hij).2 h01
    · exact absurd (layerVert_inj.mp hij).2 h02
    · exact absurd (layerVert_inj.mp hij).2.symm h01
    · rfl
    · exact absurd (layerVert_inj.mp hij).2 h12
    · exact absurd (layerVert_inj.mp hij).2.symm h02
    · exact absurd (layerVert_inj.mp hij).2.symm h12
    · rfl
  have hrange : Set.range ![layerVert v s₀, layerVert v s₁, layerVert v s₂] = liftEdge v := by
    rw [liftEdge_eq_range]
    ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      rcases fin3_eq_cases s s₀ s₁ s₂ h01 h02 h12 with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  exact ⟨hrange, liftEdge_mem_edgeSet_Q3 v, hinj⟩

/-- Every lifted vertex `layerVert v s` lies in the lifting edge `liftEdge v`. -/
theorem layerVert_mem_liftEdge {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    layerVert v s ∈ liftEdge v := by
  rw [mem_liftEdge_iff, init_layerVert]

/-- Vertex-set membership characterization for a layer-embedded loose path
`layerLoosePath P s`. -/
theorem mem_layerLoosePath_vertexSet_iff {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3)
    (w : Fin (d + 1) → Fin 3) :
    w ∈ (layerLoosePath P s).vertexSet ↔ w (Fin.last d) = s ∧ Fin.init w ∈ P.vertexSet := by
  rw [layerLoosePath_vertexSet]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨layerVert_last v s, by rwa [init_layerVert]⟩
  · rintro ⟨hs, hinit⟩
    refine ⟨Fin.init w, hinit, ?_⟩
    rw [← hs, layerVert_def, Fin.snoc_init_self]

end LayerSwitchingAndTripleRanges

section ThreeLayerStitching

private lemma eq_iff_init_and_last {d : ℕ} (u v : Fin (d + 1) → Fin 3) :
    u = v ↔ Fin.init u = Fin.init v ∧ u (Fin.last d) = v (Fin.last d) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hinit, hlast⟩
    funext j
    refine Fin.lastCases hlast (fun i ↦ ?_) j
    simpa [Fin.init] using congrFun hinit i

private lemma fin3_val_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s <;> decide

private lemma layerVert_eq_of_init_last {d : ℕ} {z : Fin (d + 1) → Fin 3}
    {v : Fin d → Fin 3} {s : Fin 3} (hi : Fin.init z = v) (hl : z (Fin.last d) = s) :
    z = layerVert v s :=
  (eq_iff_init_and_last z (layerVert v s)).mpr
    ⟨by simpa using hi, by simpa using hl⟩

/-- Three-layer stitching for Case 1 (`t₁(d + 1)`): `(a, b, x, y)` in layers `(0, 1, 0, 2)`
stitched as `e_a · P₂ · e_v · P₀ · e_w · P₁`. -/
theorem stitch_case1 {d ℓ₀ ℓ₁ ℓ₂ : ℕ} (c : Config (d + 1))
    (ha : c.a (Fin.last d) = 0) (hb : c.b (Fin.last d) = 1)
    (hx : c.x (Fin.last d) = 0) (hy : c.y (Fin.last d) = 2)
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin d → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (P₀ : (Q3 d).LoosePath 3 ℓ₀) (hP₀a : P₀.startVertex = v) (hP₀b : P₀.endVertex = w)
    (hP₀v : P₀.vertexSet = Set.univ \ {Fin.init c.x, Fin.init c.a})
    (P₁ : (Q3 d).LoosePath 3 ℓ₁) (hP₁a : P₁.startVertex = w)
    (hP₁b : P₁.endVertex = Fin.init c.b)
    (hP₁v : P₁.vertexSet = Set.univ \ {Fin.init c.a, v})
    (P₂ : (Q3 d).LoosePath 3 ℓ₂) (hP₂a : P₂.startVertex = Fin.init c.a) (hP₂b : P₂.endVertex = v)
    (hP₂v : P₂.vertexSet = Set.univ \ {Fin.init c.y, w}) : c.Covered := by
  rw [covered_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_pref hv hw
  let a' := Fin.init c.a
  let L₀ := layerLoosePath P₀ 0
  let L₁ := layerLoosePath P₁ 1
  let L₂ := layerLoosePath P₂ 2
  let fa : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert a' 0, layerVert a' 1, layerVert a' 2]
  let fv : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert v 2, layerVert v 1, layerVert v 0]
  let fw : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert w 0, layerVert w 2, layerVert w 1]
  have hta := liftEdge_triple_range a' (s₀ := 0) (s₁ := 1) (s₂ := 2)
    (by decide) (by decide) (by decide)
  have htv := liftEdge_triple_range v (s₀ := 2) (s₁ := 1) (s₂ := 0)
    (by decide) (by decide) (by decide)
  have htw := liftEdge_triple_range w (s₀ := 0) (s₁ := 2) (s₂ := 1)
    (by decide) (by decide) (by decide)
  have hL₂a : L₂.startVertex = layerVert a' 2 := by simp [L₂, hP₂a, a']
  have hL₂b : L₂.endVertex = layerVert v 2 := by simp [L₂, hP₂b]
  have hL₀a : L₀.startVertex = layerVert v 0 := by simp [L₀, hP₀a]
  have hL₀b : L₀.endVertex = layerVert w 0 := by simp [L₀, hP₀b]
  have hL₁a : L₁.startVertex = layerVert w 1 := by simp [L₁, hP₁a]
  have hL₁b : L₁.endVertex = c.b := by
    simp only [L₁, layerLoosePath_endVertex, hP₁b]
    exact (layerVert_eq_of_init_last rfl hb).symm
  have hjoin_a : fa ⟨3 - 1, by decide⟩ = L₂.startVertex := by simp [fa, hL₂a]
  have hdisj_a : liftEdge a' ∩ L₂.vertexSet ⊆ {L₂.startVertex} := by
    intro z ⟨hze, hzL⟩
    rw [mem_liftEdge_iff] at hze
    dsimp only [L₂] at hzL
    rw [mem_layerLoosePath_vertexSet_iff] at hzL
    exact Set.mem_singleton_iff.mpr (hL₂a ▸ layerVert_eq_of_init_last hze hzL.1)
  let Q₂ := L₂.consEdge hta.2.1 fa hta.2.2 hta.1 hjoin_a hdisj_a
  have hQ₂a : Q₂.startVertex = c.a := by
    rw [LoosePath.consEdge_startVertex]
    exact (layerVert_eq_of_init_last rfl ha).symm
  have hQ₂b : Q₂.endVertex = layerVert v 2 := by
    rw [LoosePath.consEdge_endVertex, hL₂b]
  have hQ₂v : Q₂.vertexSet = liftEdge a' ∪ L₂.vertexSet :=
    LoosePath.consEdge_vertexSet L₂ hta.2.1 fa hta.2.2 hta.1 hjoin_a hdisj_a
  have hjoin_v : Q₂.endVertex = fv ⟨0, by decide⟩ := by simp [fv, hQ₂b]
  have hdisj_v : Q₂.vertexSet ∩ liftEdge v ⊆ {Q₂.endVertex} := by
    intro z ⟨hzQ, hze⟩
    rw [mem_liftEdge_iff] at hze
    rw [hQ₂v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₂, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with hza | ⟨hz2, _⟩
    · exact absurd (hze.symm.trans hza) hv.1
    · exact Set.mem_singleton_iff.mpr (hQ₂b ▸ layerVert_eq_of_init_last hze hz2)
  let Q₂' := Q₂.snocEdge htv.2.1 fv htv.2.2 htv.1 hjoin_v hdisj_v
  have hQ₂'a : Q₂'.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hQ₂a]
  have hQ₂'b : Q₂'.endVertex = layerVert v 0 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₂'v : Q₂'.vertexSet = (liftEdge a' ∪ L₂.vertexSet) ∪ liftEdge v := by
    rw [LoosePath.snocEdge_vertexSet, hQ₂v]
  have hjoin_0 : Q₂'.endVertex = L₀.startVertex := hQ₂'b.trans hL₀a.symm
  have hdisj_0 : Q₂'.vertexSet ∩ L₀.vertexSet ⊆ {Q₂'.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₀] at hzL
    rw [mem_layerLoosePath_vertexSet_iff, hP₀v] at hzL
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzL
    rw [hQ₂'v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₂, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with (hza | ⟨hz2, _⟩) | hzv
    · exact absurd hza hzL.2.2
    · exact absurd (hzL.1.symm.trans hz2) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₂'b ▸ layerVert_eq_of_init_last hzv hzL.1)
  let Q₀ := Q₂'.append L₀ hjoin_0 hdisj_0
  have hQ₀a : Q₀.startVertex = c.a := by
    rw [LoosePath.append_startVertex, hQ₂'a]
  have hQ₀b : Q₀.endVertex = layerVert w 0 := by
    rw [LoosePath.append_endVertex, hL₀b]
  have hQ₀v : Q₀.vertexSet = ((liftEdge a' ∪ L₂.vertexSet) ∪ liftEdge v) ∪ L₀.vertexSet := by
    rw [LoosePath.append_vertexSet, hQ₂'v]
  have hjoin_w : Q₀.endVertex = fw ⟨0, by decide⟩ := by simp [fw, hQ₀b]
  have hdisj_w : Q₀.vertexSet ∩ liftEdge w ⊆ {Q₀.endVertex} := by
    intro z ⟨hzQ, hze⟩
    rw [mem_liftEdge_iff] at hze
    rw [hQ₀v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₂, L₀, mem_layerLoosePath_vertexSet_iff,
      hP₂v, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzQ
    rcases hzQ with ((hza | ⟨_, _, hzw⟩) | hzv) | ⟨hz0, _⟩
    · exact absurd (hze.symm.trans hza) hw.1
    · exact absurd hze hzw
    · exact absurd (hzv.symm.trans hze) hvw
    · exact Set.mem_singleton_iff.mpr (hQ₀b ▸ layerVert_eq_of_init_last hze hz0)
  let Q₀' := Q₀.snocEdge htw.2.1 fw htw.2.2 htw.1 hjoin_w hdisj_w
  have hQ₀'a : Q₀'.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hQ₀a]
  have hQ₀'b : Q₀'.endVertex = layerVert w 1 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₀'v :
      Q₀'.vertexSet = (((liftEdge a' ∪ L₂.vertexSet) ∪ liftEdge v) ∪ L₀.vertexSet) ∪
        liftEdge w := by
    rw [LoosePath.snocEdge_vertexSet, hQ₀v]
  have hjoin_1 : Q₀'.endVertex = L₁.startVertex := hQ₀'b.trans hL₁a.symm
  have hdisj_1 : Q₀'.vertexSet ∩ L₁.vertexSet ⊆ {Q₀'.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₁] at hzL
    rw [mem_layerLoosePath_vertexSet_iff, hP₁v] at hzL
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzL
    rw [hQ₀'v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₂, L₀, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with (((hza | ⟨hz2, _⟩) | hzv) | ⟨hz0, _⟩) | hzw
    · exact absurd hza hzL.2.1
    · exact absurd (hzL.1.symm.trans hz2) (by decide)
    · exact absurd hzv hzL.2.2
    · exact absurd (hzL.1.symm.trans hz0) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₀'b ▸ layerVert_eq_of_init_last hzw hzL.1)
  let P := Q₀'.append L₁ hjoin_1 hdisj_1
  refine ⟨_, P, ?_, ?_, ?_⟩
  · rw [LoosePath.append_startVertex, hQ₀'a]
  · rw [LoosePath.append_endVertex, hL₁b]
  · rw [LoosePath.append_vertexSet, hQ₀'v]
    ext z
    simp only [Set.mem_union, mem_liftEdge_iff, L₀, L₁, L₂, mem_layerLoosePath_vertexSet_iff,
      hP₀v, hP₁v, hP₂v, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or, eq_iff_init_and_last z c.x, eq_iff_init_and_last z c.y, hx, hy]
    constructor
    · rintro (((((hza | ⟨hz2, hzy, _⟩) | hzv) | ⟨hz0, hzx, _⟩) | hzw) | ⟨hz1, _, _⟩)
      · exact ⟨fun h ↦ ha_pref.2.1 (hza.symm.trans h.1),
          fun h ↦ ha_pref.2.2 (hza.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz2.symm.trans h.2) (by decide), fun h ↦ hzy h.1⟩
      · exact ⟨fun h ↦ hv.2.2.1 (hzv.symm.trans h.1),
          fun h ↦ hv.2.2.2 (hzv.symm.trans h.1)⟩
      · exact ⟨fun h ↦ hzx h.1, fun h ↦ absurd (hz0.symm.trans h.2) (by decide)⟩
      · exact ⟨fun h ↦ hw.2.2.1 (hzw.symm.trans h.1),
          fun h ↦ hw.2.2.2 (hzw.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz1.symm.trans h.2) (by decide),
          fun h ↦ absurd (hz1.symm.trans h.2) (by decide)⟩
    · rintro ⟨hnx, hny⟩
      rcases fin3_val_cases (z (Fin.last d)) with hz | hz | hz
      · by_cases hza : Fin.init z = a'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hza))))
        · exact Or.inl (Or.inl (Or.inr ⟨hz, fun h ↦ hnx ⟨h, hz⟩, hza⟩))
      · by_cases hza : Fin.init z = a'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hza))))
        · by_cases hzv : Fin.init z = v
          · exact Or.inl (Or.inl (Or.inl (Or.inr hzv)))
          · exact Or.inr ⟨hz, hza, hzv⟩
      · by_cases hzw : Fin.init z = w
        · exact Or.inl (Or.inr hzw)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, fun h ↦ hny ⟨h, hz⟩, hzw⟩))))

/-- Three-layer stitching for Case 2 (`t₂(d + 1)`): `(a, b, x, y)` in layers `(0, 0, 1, 2)`
stitched as `e_a · P₁ · e_v · P₂ · e_w · P₀`. -/
theorem stitch_case2 {d ℓ₀ ℓ₁ ℓ₂ : ℕ} (c : Config (d + 1))
    (ha : c.a (Fin.last d) = 0) (hb : c.b (Fin.last d) = 0)
    (hx : c.x (Fin.last d) = 1) (hy : c.y (Fin.last d) = 2)
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin d → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (P₀ : (Q3 d).LoosePath 3 ℓ₀) (hP₀a : P₀.startVertex = w)
    (hP₀b : P₀.endVertex = Fin.init c.b)
    (hP₀v : P₀.vertexSet = Set.univ \ {Fin.init c.a, v})
    (P₁ : (Q3 d).LoosePath 3 ℓ₁) (hP₁a : P₁.startVertex = Fin.init c.a) (hP₁b : P₁.endVertex = v)
    (hP₁v : P₁.vertexSet = Set.univ \ {Fin.init c.x, w})
    (P₂ : (Q3 d).LoosePath 3 ℓ₂) (hP₂a : P₂.startVertex = v) (hP₂b : P₂.endVertex = w)
    (hP₂v : P₂.vertexSet = Set.univ \ {Fin.init c.y, Fin.init c.a}) : c.Covered := by
  rw [covered_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_pref hv hw
  let a' := Fin.init c.a
  let L₀ := layerLoosePath P₀ 0
  let L₁ := layerLoosePath P₁ 1
  let L₂ := layerLoosePath P₂ 2
  let fa : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert a' 0, layerVert a' 2, layerVert a' 1]
  let fv : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert v 1, layerVert v 0, layerVert v 2]
  let fw : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert w 2, layerVert w 1, layerVert w 0]
  have hta := liftEdge_triple_range a' (s₀ := 0) (s₁ := 2) (s₂ := 1)
    (by decide) (by decide) (by decide)
  have htv := liftEdge_triple_range v (s₀ := 1) (s₁ := 0) (s₂ := 2)
    (by decide) (by decide) (by decide)
  have htw := liftEdge_triple_range w (s₀ := 2) (s₁ := 1) (s₂ := 0)
    (by decide) (by decide) (by decide)
  have hL₁a : L₁.startVertex = layerVert a' 1 := by simp [L₁, hP₁a, a']
  have hL₁b : L₁.endVertex = layerVert v 1 := by simp [L₁, hP₁b]
  have hL₂a : L₂.startVertex = layerVert v 2 := by simp [L₂, hP₂a]
  have hL₂b : L₂.endVertex = layerVert w 2 := by simp [L₂, hP₂b]
  have hL₀a : L₀.startVertex = layerVert w 0 := by simp [L₀, hP₀a]
  have hL₀b : L₀.endVertex = c.b := by
    simp only [L₀, layerLoosePath_endVertex, hP₀b]
    exact (layerVert_eq_of_init_last rfl hb).symm
  have hjoin_a : fa ⟨3 - 1, by decide⟩ = L₁.startVertex := by simp [fa, hL₁a]
  have hdisj_a : liftEdge a' ∩ L₁.vertexSet ⊆ {L₁.startVertex} := by
    intro z ⟨hze, hzL⟩
    rw [mem_liftEdge_iff] at hze
    dsimp only [L₁] at hzL
    rw [mem_layerLoosePath_vertexSet_iff] at hzL
    exact Set.mem_singleton_iff.mpr (hL₁a ▸ layerVert_eq_of_init_last hze hzL.1)
  let Q₁ := L₁.consEdge hta.2.1 fa hta.2.2 hta.1 hjoin_a hdisj_a
  have hQ₁a : Q₁.startVertex = c.a := by
    rw [LoosePath.consEdge_startVertex]
    exact (layerVert_eq_of_init_last rfl ha).symm
  have hQ₁b : Q₁.endVertex = layerVert v 1 := by
    rw [LoosePath.consEdge_endVertex, hL₁b]
  have hQ₁v : Q₁.vertexSet = liftEdge a' ∪ L₁.vertexSet :=
    LoosePath.consEdge_vertexSet L₁ hta.2.1 fa hta.2.2 hta.1 hjoin_a hdisj_a
  have hjoin_v : Q₁.endVertex = fv ⟨0, by decide⟩ := by simp [fv, hQ₁b]
  have hdisj_v : Q₁.vertexSet ∩ liftEdge v ⊆ {Q₁.endVertex} := by
    intro z ⟨hzQ, hze⟩
    rw [mem_liftEdge_iff] at hze
    rw [hQ₁v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₁, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with hza | ⟨hz1, _⟩
    · exact absurd (hze.symm.trans hza) hv.1
    · exact Set.mem_singleton_iff.mpr (hQ₁b ▸ layerVert_eq_of_init_last hze hz1)
  let Q₁' := Q₁.snocEdge htv.2.1 fv htv.2.2 htv.1 hjoin_v hdisj_v
  have hQ₁'a : Q₁'.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hQ₁a]
  have hQ₁'b : Q₁'.endVertex = layerVert v 2 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₁'v : Q₁'.vertexSet = (liftEdge a' ∪ L₁.vertexSet) ∪ liftEdge v := by
    rw [LoosePath.snocEdge_vertexSet, hQ₁v]
  have hjoin_2 : Q₁'.endVertex = L₂.startVertex := hQ₁'b.trans hL₂a.symm
  have hdisj_2 : Q₁'.vertexSet ∩ L₂.vertexSet ⊆ {Q₁'.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₂] at hzL
    rw [mem_layerLoosePath_vertexSet_iff, hP₂v] at hzL
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzL
    rw [hQ₁'v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₁, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with (hza | ⟨hz1, _⟩) | hzv
    · exact absurd hza hzL.2.2
    · exact absurd (hzL.1.symm.trans hz1) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₁'b ▸ layerVert_eq_of_init_last hzv hzL.1)
  let Q₂ := Q₁'.append L₂ hjoin_2 hdisj_2
  have hQ₂a : Q₂.startVertex = c.a := by
    rw [LoosePath.append_startVertex, hQ₁'a]
  have hQ₂b : Q₂.endVertex = layerVert w 2 := by
    rw [LoosePath.append_endVertex, hL₂b]
  have hQ₂v : Q₂.vertexSet = ((liftEdge a' ∪ L₁.vertexSet) ∪ liftEdge v) ∪ L₂.vertexSet := by
    rw [LoosePath.append_vertexSet, hQ₁'v]
  have hjoin_w : Q₂.endVertex = fw ⟨0, by decide⟩ := by simp [fw, hQ₂b]
  have hdisj_w : Q₂.vertexSet ∩ liftEdge w ⊆ {Q₂.endVertex} := by
    intro z ⟨hzQ, hze⟩
    rw [mem_liftEdge_iff] at hze
    rw [hQ₂v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₁, L₂, mem_layerLoosePath_vertexSet_iff,
      hP₁v, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzQ
    rcases hzQ with ((hza | ⟨_, _, hzw⟩) | hzv) | ⟨hz2, _⟩
    · exact absurd (hze.symm.trans hza) hw.1
    · exact absurd hze hzw
    · exact absurd (hzv.symm.trans hze) hvw
    · exact Set.mem_singleton_iff.mpr (hQ₂b ▸ layerVert_eq_of_init_last hze hz2)
  let Q₂' := Q₂.snocEdge htw.2.1 fw htw.2.2 htw.1 hjoin_w hdisj_w
  have hQ₂'a : Q₂'.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hQ₂a]
  have hQ₂'b : Q₂'.endVertex = layerVert w 0 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₂'v :
      Q₂'.vertexSet = (((liftEdge a' ∪ L₁.vertexSet) ∪ liftEdge v) ∪ L₂.vertexSet) ∪
        liftEdge w := by
    rw [LoosePath.snocEdge_vertexSet, hQ₂v]
  have hjoin_0 : Q₂'.endVertex = L₀.startVertex := hQ₂'b.trans hL₀a.symm
  have hdisj_0 : Q₂'.vertexSet ∩ L₀.vertexSet ⊆ {Q₂'.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₀] at hzL
    rw [mem_layerLoosePath_vertexSet_iff, hP₀v] at hzL
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzL
    rw [hQ₂'v] at hzQ
    simp only [Set.mem_union, mem_liftEdge_iff, L₁, L₂, mem_layerLoosePath_vertexSet_iff] at hzQ
    rcases hzQ with (((hza | ⟨hz1, _⟩) | hzv) | ⟨hz2, _⟩) | hzw
    · exact absurd hza hzL.2.1
    · exact absurd (hzL.1.symm.trans hz1) (by decide)
    · exact absurd hzv hzL.2.2
    · exact absurd (hzL.1.symm.trans hz2) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₂'b ▸ layerVert_eq_of_init_last hzw hzL.1)
  let P := Q₂'.append L₀ hjoin_0 hdisj_0
  refine ⟨_, P, ?_, ?_, ?_⟩
  · rw [LoosePath.append_startVertex, hQ₂'a]
  · rw [LoosePath.append_endVertex, hL₀b]
  · rw [LoosePath.append_vertexSet, hQ₂'v]
    ext z
    simp only [Set.mem_union, mem_liftEdge_iff, L₀, L₁, L₂, mem_layerLoosePath_vertexSet_iff,
      hP₀v, hP₁v, hP₂v, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or, eq_iff_init_and_last z c.x, eq_iff_init_and_last z c.y, hx, hy]
    constructor
    · rintro (((((hza | ⟨hz1, hzx, _⟩) | hzv) | ⟨hz2, hzy, _⟩) | hzw) | ⟨hz0, _, _⟩)
      · exact ⟨fun h ↦ ha_pref.2.1 (hza.symm.trans h.1),
          fun h ↦ ha_pref.2.2 (hza.symm.trans h.1)⟩
      · exact ⟨fun h ↦ hzx h.1, fun h ↦ absurd (hz1.symm.trans h.2) (by decide)⟩
      · exact ⟨fun h ↦ hv.2.2.1 (hzv.symm.trans h.1),
          fun h ↦ hv.2.2.2 (hzv.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz2.symm.trans h.2) (by decide), fun h ↦ hzy h.1⟩
      · exact ⟨fun h ↦ hw.2.2.1 (hzw.symm.trans h.1),
          fun h ↦ hw.2.2.2 (hzw.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz0.symm.trans h.2) (by decide),
          fun h ↦ absurd (hz0.symm.trans h.2) (by decide)⟩
    · rintro ⟨hnx, hny⟩
      rcases fin3_val_cases (z (Fin.last d)) with hz | hz | hz
      · by_cases hza : Fin.init z = a'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hza))))
        · by_cases hzv : Fin.init z = v
          · exact Or.inl (Or.inl (Or.inl (Or.inr hzv)))
          · exact Or.inr ⟨hz, hza, hzv⟩
      · by_cases hzw : Fin.init z = w
        · exact Or.inl (Or.inr hzw)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, fun h ↦ hnx ⟨h, hz⟩, hzw⟩))))
      · by_cases hza : Fin.init z = a'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hza))))
        · exact Or.inl (Or.inl (Or.inr ⟨hz, fun h ↦ hny ⟨h, hz⟩, hza⟩))

/-- Three-layer stitching for Case 3 (`t₃(d + 1)`): `(a, b, x, y)` in layers `(0, 1, 0, 1)`
stitched as `P₀ · e_v · P₂ · e_w · P₁`. -/
theorem stitch_case3 {d ℓ₀ ℓ₁ ℓ₂ : ℕ} (c : Config (d + 1))
    (ha : c.a (Fin.last d) = 0) (hb : c.b (Fin.last d) = 1)
    (hx : c.x (Fin.last d) = 0) (hy : c.y (Fin.last d) = 1)
    (v w : Fin d → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (P₀ : (Q3 d).LoosePath 3 ℓ₀) (hP₀a : P₀.startVertex = Fin.init c.a) (hP₀b : P₀.endVertex = v)
    (hP₀v : P₀.vertexSet = Set.univ \ {w, Fin.init c.x})
    (P₁ : (Q3 d).LoosePath 3 ℓ₁) (hP₁a : P₁.startVertex = w)
    (hP₁b : P₁.endVertex = Fin.init c.b)
    (hP₁v : P₁.vertexSet = Set.univ \ {v, Fin.init c.y})
    (P₂ : (Q3 d).LoosePath 3 ℓ₂) (hP₂a : P₂.startVertex = v) (hP₂b : P₂.endVertex = w)
    (hP₂v : P₂.vertexSet = Set.univ) : c.Covered := by
  rw [covered_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv hw
  let L₀ := layerLoosePath P₀ 0
  let L₁ := layerLoosePath P₁ 1
  let L₂ := layerLoosePath P₂ 2
  let fv : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert v 0, layerVert v 1, layerVert v 2]
  let fw : Fin 3 → Fin (d + 1) → Fin 3 := ![layerVert w 2, layerVert w 0, layerVert w 1]
  have htv := liftEdge_triple_range v (s₀ := 0) (s₁ := 1) (s₂ := 2)
    (by decide) (by decide) (by decide)
  have htw := liftEdge_triple_range w (s₀ := 2) (s₁ := 0) (s₂ := 1)
    (by decide) (by decide) (by decide)
  have hL₀a : L₀.startVertex = c.a := by
    simp only [L₀, layerLoosePath_startVertex, hP₀a]
    exact (layerVert_eq_of_init_last rfl ha).symm
  have hL₀b : L₀.endVertex = layerVert v 0 := by simp [L₀, hP₀b]
  have hL₂a : L₂.startVertex = layerVert v 2 := by simp [L₂, hP₂a]
  have hL₂b : L₂.endVertex = layerVert w 2 := by simp [L₂, hP₂b]
  have hL₁a : L₁.startVertex = layerVert w 1 := by simp [L₁, hP₁a]
  have hL₁b : L₁.endVertex = c.b := by
    simp only [L₁, layerLoosePath_endVertex, hP₁b]
    exact (layerVert_eq_of_init_last rfl hb).symm
  have hjoin_v : L₀.endVertex = fv ⟨0, by decide⟩ := by simp [fv, hL₀b]
  have hdisj_v : L₀.vertexSet ∩ liftEdge v ⊆ {L₀.endVertex} := by
    intro z ⟨hzL, hze⟩
    rw [mem_liftEdge_iff] at hze
    dsimp only [L₀] at hzL
    rw [mem_layerLoosePath_vertexSet_iff] at hzL
    exact Set.mem_singleton_iff.mpr (hL₀b ▸ layerVert_eq_of_init_last hze hzL.1)
  let Q₀ := L₀.snocEdge htv.2.1 fv htv.2.2 htv.1 hjoin_v hdisj_v
  have hQ₀a : Q₀.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hL₀a]
  have hQ₀b : Q₀.endVertex = layerVert v 2 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₀v : Q₀.vertexSet = L₀.vertexSet ∪ liftEdge v :=
    LoosePath.snocEdge_vertexSet L₀ htv.2.1 fv htv.2.2 htv.1 hjoin_v hdisj_v
  have hjoin_2 : Q₀.endVertex = L₂.startVertex := hQ₀b.trans hL₂a.symm
  have hdisj_2 : Q₀.vertexSet ∩ L₂.vertexSet ⊆ {Q₀.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₂] at hzL
    rw [mem_layerLoosePath_vertexSet_iff] at hzL
    rw [hQ₀v] at hzQ
    simp only [Set.mem_union, L₀, mem_layerLoosePath_vertexSet_iff, mem_liftEdge_iff] at hzQ
    rcases hzQ with ⟨hz0, _⟩ | hzv
    · exact absurd (hzL.1.symm.trans hz0) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₀b ▸ layerVert_eq_of_init_last hzv hzL.1)
  let Q₂ := Q₀.append L₂ hjoin_2 hdisj_2
  have hQ₂a : Q₂.startVertex = c.a := by
    rw [LoosePath.append_startVertex, hQ₀a]
  have hQ₂b : Q₂.endVertex = layerVert w 2 := by
    rw [LoosePath.append_endVertex, hL₂b]
  have hQ₂v : Q₂.vertexSet = (L₀.vertexSet ∪ liftEdge v) ∪ L₂.vertexSet := by
    rw [LoosePath.append_vertexSet, hQ₀v]
  have hjoin_w : Q₂.endVertex = fw ⟨0, by decide⟩ := by simp [fw, hQ₂b]
  have hdisj_w : Q₂.vertexSet ∩ liftEdge w ⊆ {Q₂.endVertex} := by
    intro z ⟨hzQ, hze⟩
    rw [mem_liftEdge_iff] at hze
    rw [hQ₂v] at hzQ
    simp only [Set.mem_union, L₀, L₂, mem_layerLoosePath_vertexSet_iff, hP₀v, Set.mem_sdiff,
      Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or,
      mem_liftEdge_iff] at hzQ
    rcases hzQ with (⟨_, hzw, _⟩ | hzv) | ⟨hz2, _⟩
    · exact absurd hze hzw
    · exact absurd (hzv.symm.trans hze) hvw
    · exact Set.mem_singleton_iff.mpr (hQ₂b ▸ layerVert_eq_of_init_last hze hz2)
  let Q₂' := Q₂.snocEdge htw.2.1 fw htw.2.2 htw.1 hjoin_w hdisj_w
  have hQ₂'a : Q₂'.startVertex = c.a := by
    rw [LoosePath.snocEdge_startVertex, hQ₂a]
  have hQ₂'b : Q₂'.endVertex = layerVert w 1 := by
    rw [LoosePath.snocEdge_endVertex]; rfl
  have hQ₂'v : Q₂'.vertexSet = ((L₀.vertexSet ∪ liftEdge v) ∪ L₂.vertexSet) ∪ liftEdge w := by
    rw [LoosePath.snocEdge_vertexSet, hQ₂v]
  have hjoin_1 : Q₂'.endVertex = L₁.startVertex := hQ₂'b.trans hL₁a.symm
  have hdisj_1 : Q₂'.vertexSet ∩ L₁.vertexSet ⊆ {Q₂'.endVertex} := by
    intro z ⟨hzQ, hzL⟩
    dsimp only [L₁] at hzL
    rw [mem_layerLoosePath_vertexSet_iff, hP₁v] at hzL
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or] at hzL
    rw [hQ₂'v] at hzQ
    simp only [Set.mem_union, L₀, L₂, mem_layerLoosePath_vertexSet_iff, mem_liftEdge_iff] at hzQ
    rcases hzQ with ((⟨hz0, _⟩ | hzv) | ⟨hz2, _⟩) | hzw
    · exact absurd (hzL.1.symm.trans hz0) (by decide)
    · exact absurd hzv hzL.2.1
    · exact absurd (hzL.1.symm.trans hz2) (by decide)
    · exact Set.mem_singleton_iff.mpr (hQ₂'b ▸ layerVert_eq_of_init_last hzw hzL.1)
  let P := Q₂'.append L₁ hjoin_1 hdisj_1
  refine ⟨_, P, ?_, ?_, ?_⟩
  · rw [LoosePath.append_startVertex, hQ₂'a]
  · rw [LoosePath.append_endVertex, hL₁b]
  · rw [LoosePath.append_vertexSet, hQ₂'v]
    ext z
    simp only [Set.mem_union, mem_liftEdge_iff, L₀, L₁, L₂, mem_layerLoosePath_vertexSet_iff,
      hP₀v, hP₁v, hP₂v, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and, not_or, eq_iff_init_and_last z c.x, eq_iff_init_and_last z c.y, hx, hy]
    constructor
    · rintro ((((⟨hz0, _, hzx⟩ | hzv) | ⟨hz2, _⟩) | hzw) | ⟨hz1, _, hzy⟩)
      · exact ⟨fun h ↦ hzx h.1, fun h ↦ absurd (hz0.symm.trans h.2) (by decide)⟩
      · exact ⟨fun h ↦ hv.2.2.1 (hzv.symm.trans h.1),
          fun h ↦ hv.2.2.2 (hzv.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz2.symm.trans h.2) (by decide),
          fun h ↦ absurd (hz2.symm.trans h.2) (by decide)⟩
      · exact ⟨fun h ↦ hw.2.2.1 (hzw.symm.trans h.1),
          fun h ↦ hw.2.2.2 (hzw.symm.trans h.1)⟩
      · exact ⟨fun h ↦ absurd (hz1.symm.trans h.2) (by decide), fun h ↦ hzy h.1⟩
    · rintro ⟨hnx, hny⟩
      rcases fin3_val_cases (z (Fin.last d)) with hz | hz | hz
      · by_cases hzw : Fin.init z = w
        · exact Or.inl (Or.inr hzw)
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, hzw, fun h ↦ hnx ⟨h, hz⟩⟩)))
      · by_cases hzv : Fin.init z = v
        · exact Or.inl (Or.inl (Or.inl (Or.inr hzv)))
        · exact Or.inr ⟨hz, hzv, fun h ↦ hny ⟨h, hz⟩⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hz, trivial⟩))

end ThreeLayerStitching

section PenultimateRowAndHelpers

private def permutePenultSym {d : ℕ} (hd : 0 < d) (j : Fin d) (c : Config (d + 1)) :
    CubeSym (d + 1) where
  coordPerm := Equiv.swap j.castSucc ⟨d - 1, by omega⟩
  valPerm k :=
    if k = ⟨d - 1, by omega⟩ then firstTraversalPerm (c.row j.castSucc)
    else Equiv.refl (Fin 3)

/-- Swap coordinate `j.castSucc` with the penultimate coordinate `d - 1` and normalize the
resulting penultimate row via `firstTraversalPerm`, preserving the last coordinate. -/
def permutePenultAndNormalizeRow {d : ℕ} (hd : 0 < d) (j : Fin d) (c : Config (d + 1)) :
    Config (d + 1) :=
  (permutePenultSym hd j c).applyConfig c

private lemma permutePenultSym_coordPerm_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultSym hd j c).coordPerm (Fin.last d) = Fin.last d := by
  have h1 : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
  have h2 : (⟨d - 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  simp [permutePenultSym, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]

private lemma permutePenultSym_coordPerm_symm_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultSym hd j c).coordPerm.symm (Fin.last d) = Fin.last d :=
  (permutePenultSym hd j c).coordPerm.symm_apply_eq.mpr
    (permutePenultSym_coordPerm_last hd j c).symm

private lemma permutePenultSym_apply_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) (u : Fin (d + 1) → Fin 3) :
    (permutePenultSym hd j c).apply u (Fin.last d) = u (Fin.last d) := by
  have hne : Fin.last d ≠ (⟨d - 1, by omega⟩ : Fin (d + 1)) := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  rw [CubeSym.apply_coord, permutePenultSym_coordPerm_symm_last]
  simp [permutePenultSym, hne]

private lemma permutePenultSym_init_eq_iff {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) (u v : Fin (d + 1) → Fin 3) :
    Fin.init ((permutePenultSym hd j c).apply u) =
        Fin.init ((permutePenultSym hd j c).apply v) ↔
      Fin.init u = Fin.init v := by
  let g := permutePenultSym hd j c
  constructor
  · intro heq
    funext r
    have hrne : g.coordPerm r.castSucc ≠ Fin.last d := by
      intro h
      have h' := g.coordPerm.injective (h.trans (permutePenultSym_coordPerm_last hd j c).symm)
      exact Fin.castSucc_ne_last r h'
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hrne
    have hcon := congrFun heq k
    simp only [Fin.init, CubeSym.apply_coord] at hcon
    have hinv : g.coordPerm.symm k.castSucc = r.castSucc := by
      rw [hk, Equiv.symm_apply_apply]
    have hinj := (g.valPerm k.castSucc).injective hcon
    rwa [hinv] at hinj
  · intro heq
    funext k
    have hkne : g.coordPerm.symm k.castSucc ≠ Fin.last d := by
      intro h
      have h' := g.coordPerm.symm.injective
        (h.trans (permutePenultSym_coordPerm_symm_last hd j c).symm)
      exact Fin.castSucc_ne_last k h'
    obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hkne
    simp only [Fin.init, CubeSym.apply_coord]
    rw [← hr]
    exact congrArg (g.valPerm k.castSucc) (congrFun heq r)

/-- Symmetry equivalence between `c` and `permutePenultAndNormalizeRow hd j c`. -/
theorem symEquiv_permutePenultAndNormalizeRow {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) : SymEquiv c (permutePenultAndNormalizeRow hd j c) :=
  symEquiv_applyConfig (permutePenultSym hd j c) c

@[simp] theorem permutePenultAndNormalizeRow_a_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).a (Fin.last d) = c.a (Fin.last d) := by
  rw [permutePenultAndNormalizeRow, CubeSym.applyConfig_a]
  exact permutePenultSym_apply_last hd j c c.a

@[simp] theorem permutePenultAndNormalizeRow_b_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).b (Fin.last d) = c.b (Fin.last d) := by
  rw [permutePenultAndNormalizeRow, CubeSym.applyConfig_b]
  exact permutePenultSym_apply_last hd j c c.b

@[simp] theorem permutePenultAndNormalizeRow_x_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).x (Fin.last d) = c.x (Fin.last d) := by
  rw [permutePenultAndNormalizeRow, CubeSym.applyConfig_x]
  exact permutePenultSym_apply_last hd j c c.x

@[simp] theorem permutePenultAndNormalizeRow_y_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).y (Fin.last d) = c.y (Fin.last d) := by
  rw [permutePenultAndNormalizeRow, CubeSym.applyConfig_y]
  exact permutePenultSym_apply_last hd j c c.y

/-- `permutePenultAndNormalizeRow` preserves the last coordinate of all four vertices. -/
theorem permutePenultAndNormalizeRow_last {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).a (Fin.last d) = c.a (Fin.last d) ∧
      (permutePenultAndNormalizeRow hd j c).b (Fin.last d) = c.b (Fin.last d) ∧
      (permutePenultAndNormalizeRow hd j c).x (Fin.last d) = c.x (Fin.last d) ∧
      (permutePenultAndNormalizeRow hd j c).y (Fin.last d) = c.y (Fin.last d) :=
  ⟨permutePenultAndNormalizeRow_a_last hd j c, permutePenultAndNormalizeRow_b_last hd j c,
    permutePenultAndNormalizeRow_x_last hd j c, permutePenultAndNormalizeRow_y_last hd j c⟩

/-- The penultimate row of `permutePenultAndNormalizeRow hd j c` equals
`firstTraversalRow (c.row j.castSucc)`. -/
theorem permutePenultAndNormalizeRow_penult_eq {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    (permutePenultAndNormalizeRow hd j c).row ⟨d - 1, by omega⟩ =
      firstTraversalRow (c.row j.castSucc) := by
  funext t
  rw [permutePenultAndNormalizeRow, CubeSym.applyConfig_row, firstTraversalRow_def]
  simp [permutePenultSym, Equiv.swap_apply_right]

/-- The penultimate row of `permutePenultAndNormalizeRow hd j c` is fixed by
`firstTraversalRow`. -/
theorem permutePenultAndNormalizeRow_penult_firstTraversal {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) :
    firstTraversalRow ((permutePenultAndNormalizeRow hd j c).row ⟨d - 1, by omega⟩) =
      (permutePenultAndNormalizeRow hd j c).row ⟨d - 1, by omega⟩ := by
  rw [permutePenultAndNormalizeRow_penult_eq, firstTraversalRow_idem]

/-- Coordinate equality on the penultimate row of `permutePenultAndNormalizeRow hd j c` is
equivalent to coordinate equality on row `j.castSucc` of `c`. -/
theorem permutePenultAndNormalizeRow_penult_eq_iff {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) (s₁ s₂ : Fin 4) :
    (permutePenultAndNormalizeRow hd j c).row ⟨d - 1, by omega⟩ s₁ =
        (permutePenultAndNormalizeRow hd j c).row ⟨d - 1, by omega⟩ s₂ ↔
      c.row j.castSucc s₁ = c.row j.castSucc s₂ := by
  rw [permutePenultAndNormalizeRow_penult_eq, firstTraversalRow_def]
  exact (firstTraversalPerm (c.row j.castSucc)).injective.eq_iff

/-- `permutePenultAndNormalizeRow` preserves canonical configuration type `IsTypeCanon t` for
every `t : Fin 5` (in particular `t = 0, 1, 2`). -/
theorem isTypeCanon_permutePenultAndNormalizeRow {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : Config (d + 1)) (t : Fin 5) :
    IsTypeCanon t (permutePenultAndNormalizeRow hd j c) ↔ IsTypeCanon t c := by
  rw [isTypeCanon_iff, isTypeCanon_iff]
  simp only [Nat.succ_pos, exists_true_left, lastCoord_succ, initPrefix_succ,
    permutePenultAndNormalizeRow_a_last, permutePenultAndNormalizeRow_b_last,
    permutePenultAndNormalizeRow_x_last, permutePenultAndNormalizeRow_y_last,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases t <;>
    simp [permutePenultAndNormalizeRow, permutePenultSym_init_eq_iff]

/-- Every row `r : Fin 4 → Fin 3` fixed by `firstTraversalRow` is one of the 14 canonical
patterns `r₁..r₁₄` (`main.tex:549-555`). -/
theorem row_fourteen_cases (r : Fin 4 → Fin 3) (hr : firstTraversalRow r = r) :
    r = ![0, 0, 0, 0] ∨ r = ![0, 0, 0, 1] ∨ r = ![0, 0, 1, 0] ∨ r = ![0, 0, 1, 1] ∨
      r = ![0, 0, 1, 2] ∨ r = ![0, 1, 0, 0] ∨ r = ![0, 1, 0, 1] ∨ r = ![0, 1, 0, 2] ∨
      r = ![0, 1, 1, 0] ∨ r = ![0, 1, 1, 1] ∨ r = ![0, 1, 1, 2] ∨ r = ![0, 1, 2, 0] ∨
      r = ![0, 1, 2, 1] ∨ r = ![0, 1, 2, 2] := by
  have hle_swap0 : rowKey r ≤ rowKey (fun j ↦ Equiv.swap (r 0) 0 (r j)) := by
    simpa [hr] using firstTraversalRow_le r (Equiv.swap (r 0) 0)
  have hr0 : r 0 = 0 := by
    by_contra h0
    simp only [rowKey_def, Equiv.swap_apply_left] at hle_swap0
    have h0v : 1 ≤ (r 0).1 := by
      have : (r 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      omega
    have h1 := (Equiv.swap (r 0) 0 (r 1)).isLt
    have h2 := (Equiv.swap (r 0) 0 (r 2)).isLt
    have h3 := (Equiv.swap (r 0) 0 (r 3)).isLt
    omega
  have hle_swap12 : rowKey r ≤ rowKey (fun j ↦ Equiv.swap (1 : Fin 3) 2 (r j)) := by
    simpa [hr] using firstTraversalRow_le r (Equiv.swap (1 : Fin 3) 2)
  simp only [rowKey_def, hr0] at hle_swap12
  have hswap0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hswap1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hswap2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hvec : r = ![r 0, r 1, r 2, r 3] := by
    funext i
    fin_cases i <;> rfl
  rcases fin3_val_cases (r 1) with hr1 | hr1 | hr1
  · rcases fin3_val_cases (r 2) with hr2 | hr2 | hr2
    · rcases fin3_val_cases (r 3) with hr3 | hr3 | hr3
      · left; rw [hvec, hr0, hr1, hr2, hr3]
      · right; left; rw [hvec, hr0, hr1, hr2, hr3]
      · simp [hr1, hr2, hr3, hswap0, hswap2] at hle_swap12
    · rcases fin3_val_cases (r 3) with hr3 | hr3 | hr3
      · right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
    · simp [hr1, hr2, hswap0, hswap2] at hle_swap12
      have := (Equiv.swap (1 : Fin 3) 2 (r 3)).isLt
      omega
  · rcases fin3_val_cases (r 2) with hr2 | hr2 | hr2
    · rcases fin3_val_cases (r 3) with hr3 | hr3 | hr3
      · right; right; right; right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; right; left; rw [hvec, hr0, hr1, hr2, hr3]
    · rcases fin3_val_cases (r 3) with hr3 | hr3 | hr3
      · right; right; right; right; right; right; right; right; left
        rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; right; right; right; left
        rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; right; right; right; right; left
        rw [hvec, hr0, hr1, hr2, hr3]
    · rcases fin3_val_cases (r 3) with hr3 | hr3 | hr3
      · right; right; right; right; right; right; right; right; right; right; right; left
        rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; right; right; right; right; right; right; left
        rw [hvec, hr0, hr1, hr2, hr3]
      · right; right; right; right; right; right; right; right; right; right; right; right
        right; rw [hvec, hr0, hr1, hr2, hr3]
  · simp [hr1, hswap0, hswap2] at hle_swap12
    have h2 := (Equiv.swap (1 : Fin 3) 2 (r 2)).isLt
    have h3 := (Equiv.swap (1 : Fin 3) 2 (r 3)).isLt
    omega

/-- Under `condA d`, every configuration of restricted type `IsPhi p c` is covered. -/
theorem covered_of_isPhi {d : ℕ} (hA : condA d) {c : Config d} (p : Fin 4) (hp : IsPhi p c) :
    c.Covered :=
  (condA_iff_all_phis d).mp hA c ⟨p, hp⟩

/-- Under `condC d`, every configuration of type `IsType t c` is covered. -/
theorem covered_of_isType {d : ℕ} (hC : condC d) {c : Config d} (t : Fin 5) (ht : IsType t c) :
    c.Covered :=
  (condC_iff_all_types d).mp hC c ⟨t, ht⟩

/-- Lifting distinct auxiliary vertices `v', w' ∉ {a', b', x', y'}` to arbitrary layer coordinates
preserves distinctness and avoidance of all lifted configuration vertices. -/
theorem liftAuxPair_distinct {d' : ℕ} (a' b' x' y' v' w' : Fin d' → Fin 3)
    (hvw : v' ≠ w')
    (hv : v' ∉ ({a', b', x', y'} : Set (Fin d' → Fin 3)))
    (hw : w' ∉ ({a', b', x', y'} : Set (Fin d' → Fin 3)))
    (sa sb sx sy sv sw : Fin 3) :
    let v := layerVert v' sv
    let w := layerVert w' sw
    v ≠ w ∧
      v ∉ ({layerVert a' sa, layerVert b' sb, layerVert x' sx, layerVert y' sy} :
        Set (Fin (d' + 1) → Fin 3)) ∧
      w ∉ ({layerVert a' sa, layerVert b' sb, layerVert x' sx, layerVert y' sy} :
        Set (Fin (d' + 1) → Fin 3)) := by
  dsimp only
  refine ⟨fun h ↦ hvw (layerVert_inj.mp h).1, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, layerVert_inj, not_or] at hv ⊢
    exact ⟨fun h ↦ hv.1 h.1, fun h ↦ hv.2.1 h.1, fun h ↦ hv.2.2.1 h.1, fun h ↦ hv.2.2.2 h.1⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, layerVert_inj, not_or] at hw ⊢
    exact ⟨fun h ↦ hw.1 h.1, fun h ↦ hw.2.1 h.1, fun h ↦ hw.2.2.1 h.1, fun h ↦ hw.2.2.2 h.1⟩

/-- Variant of `liftAuxPair_distinct` for vertices `a, b, x, y : Fin (d' + 1) → Fin 3` whose
`Fin.init` prefixes avoid `v'` and `w'`. -/
theorem liftAuxPair_distinct_of_init {d' : ℕ} (a b x y : Fin (d' + 1) → Fin 3)
    (v' w' : Fin d' → Fin 3) (hvw : v' ≠ w')
    (hv : v' ∉ ({Fin.init a, Fin.init b, Fin.init x, Fin.init y} : Set (Fin d' → Fin 3)))
    (hw : w' ∉ ({Fin.init a, Fin.init b, Fin.init x, Fin.init y} : Set (Fin d' → Fin 3)))
    (sv sw : Fin 3) :
    let v := layerVert v' sv
    let w := layerVert w' sw
    v ≠ w ∧ v ∉ ({a, b, x, y} : Set (Fin (d' + 1) → Fin 3)) ∧
      w ∉ ({a, b, x, y} : Set (Fin (d' + 1) → Fin 3)) := by
  have ha : a = layerVert (Fin.init a) (a (Fin.last d')) :=
    ((layerSwitch_def a _).symm.trans (layerSwitch_self a)).symm
  have hb : b = layerVert (Fin.init b) (b (Fin.last d')) :=
    ((layerSwitch_def b _).symm.trans (layerSwitch_self b)).symm
  have hx : x = layerVert (Fin.init x) (x (Fin.last d')) :=
    ((layerSwitch_def x _).symm.trans (layerSwitch_self x)).symm
  have hy : y = layerVert (Fin.init y) (y (Fin.last d')) :=
    ((layerSwitch_def y _).symm.trans (layerSwitch_self y)).symm
  have h := liftAuxPair_distinct (Fin.init a) (Fin.init b) (Fin.init x) (Fin.init y)
    v' w' hvw hv hw (a (Fin.last d')) (b (Fin.last d')) (x (Fin.last d')) (y (Fin.last d')) sv sw
  simpa only [← ha, ← hb, ← hx, ← hy] using h

/-- Extract a `3`-uniform loose Hamilton path in `Q3 d` between any two distinct vertices `u ≠ v`
when `4 ≤ d` and `condA d` holds, via `prop_A_implies_lHc`. -/
theorem lhp_of_condA {d : ℕ} (hd : 4 ≤ d) (hA : condA d) {u v : Fin d → Fin 3} (huv : u ≠ v) :
    ∃ (ℓ : ℕ) (P : (Q3 d).LoosePath 3 ℓ),
      P.startVertex = u ∧ P.endVertex = v ∧ P.vertexSet = Set.univ := by
  have hlhc := (isLooseHamiltonConnected_iff.mp (prop_A_implies_lHc hd hA))
    u (mem_Q3_vertexSet d u) v (mem_Q3_vertexSet d v) huv
  rwa [cubeHypergraph_vertexSet] at hlhc

end PenultimateRowAndHelpers

end Papers.arxiv_2406_00401
