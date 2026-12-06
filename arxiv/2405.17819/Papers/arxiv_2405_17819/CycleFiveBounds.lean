module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.ClassC
public import Papers.arxiv_2405_17819.CycleFiveParts

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Chromatic and Clique Bounds Around an Induced `C₅`

Perfection, coloring, blowup, and forbidden-configuration lemmas around an induced `C₅` in a
`(P₂ + P₃, gem)`-free graph from Arnab Char and T. Karthick, *An optimal chromatic bound for
($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`, Section 3).

## Main declarations

- **Perfection and `2`-coloring lemmas**: `lem_per_L1`, `lem_per_L2`,
  `lem_per_L3`, `isCograph_induce_of_subset_neighborSet`, `isPerfect_induce_of_subset_neighborSet`.
- **Expanded cycle-clique parts and `|W| ∈ {4, 5}`**: `setR`, `isClique_setR`,
  `areComplete_setR_add_one`, `areAnticomplete_setR_add_two`, `areAnticomplete_setR_setT`,
  `inClassC_of_univ_eq_iUnion_setR_union_setT`, `lem_W45_five`, `lem_W45_four`, `lem_W45`.
- **`F₁`-free consequences**: `lem_F3claim_Y_empty`,
  `lem_F3claim_isIndepSet_setX`, `lem_F3claim_X_or_B_empty`, `lem_F3claim`.
- **`(F₁, F₂, F₃)`-free clique bound**:
  `isIndepSet_setZ_of_specialF2_free`, `claim_C5_F123_ZQ`, `claim_C5_F123_XQ`,
  `claim_C5caseAiXicol`, `cliqueNum_le_three_of_cycleFive_F123_free`.

## Source correspondence

- **Section 3, Lemma `\ref{lem:per}` (lines 332–352)**: `lem_per_L1`, `lem_per_L2`, `lem_per_L3`.
- **Section 3, Lemma `\ref{W45}` (lines 366–378)**: `lem_W45_five`, `lem_W45_four`, `lem_W45`.
- **Section 3, Lemma `\ref{F3claim}` (lines 382–397)**: `lem_F3claim_Y_empty`,
  `lem_F3claim_isIndepSet_setX`, `lem_F3claim_X_or_B_empty`, `lem_F3claim`.
- **Section 3, Lemma `\ref{thm:C5-F123-free}` (lines 400–438)**: `claim_C5_F123_ZQ`,
  `claim_C5_F123_XQ`, `claim_C5caseAiXicol`, `cliqueNum_le_three_of_cycleFive_F123_free`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Perfection and `2`-Coloring Lemmas -/

section LemmaPer

variable {V : Type*} {G : SimpleGraph V}

private lemma not_p2p3_b (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃) (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hp).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

private lemma not_gem_b (hG : IsP2P3GemFree G) (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

private lemma fin5_zero_add_b (i : Fin 5) : (0 : Fin 5) + i = i := zero_add i
private lemma fin5_one_add_b (i : Fin 5) : (1 : Fin 5) + i = i + 1 := add_comm 1 i
private lemma fin5_two_add_b (i : Fin 5) : (2 : Fin 5) + i = i + 2 := add_comm 2 i
private lemma fin5_three_add_b (i : Fin 5) : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
private lemma fin5_four_add_b (i : Fin 5) : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide
private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide
private lemma fin5_add_succ_ne {j k : Fin 5} (hj : j ≠ 4) : j + (k + 1) ≠ k := by decide +revert
private lemma fin5_ne_cases {j ℓ : Fin 5} (h : j ≠ ℓ) :
    ℓ = j + 1 ∨ j = ℓ + 1 ∨ ℓ = j + 2 ∨ j = ℓ + 2 := by decide +revert
private lemma indep_sub {S T : Set V} (h : G.IsIndepSet T) (hST : S ⊆ T) : G.IsIndepSet S :=
  fun _ hu _ hv ↦ h (hST hu) (hST hv)

/-- Any subset `S ⊆ G.neighborSet v` in a gem-free graph `G` induces a cograph (`P₄`-free). -/
theorem isCograph_induce_of_subset_neighborSet (hgem : G.IsInducedSubgraphFree gemGraph)
    {v : V} {S : Set V} (hS : S ⊆ G.neighborSet v) :
    (G.induce S).IsCograph := by
  let emb : G.induce S ↪g G.induce (G.neighborSet v) :=
    { toFun := fun x ↦ ⟨x.1, hS x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  rw [isCograph_iff_isInducedSubgraphFree]
  exact ((isCograph_iff_isInducedSubgraphFree _).mp
    (isCograph_induce_neighborSet_of_gem_free hgem v)).of_embedding emb

/-- Any subset `S ⊆ G.neighborSet v` in a gem-free graph `G` induces a perfect graph (in Lean with
standard axioms). -/
theorem isPerfect_induce_of_subset_neighborSet (hgem : G.IsInducedSubgraphFree gemGraph)
    {v : V} {S : Set V} (hS : S ⊆ G.neighborSet v) :
    (G.induce S).IsPerfect :=
  (isCograph_induce_of_subset_neighborSet hgem hS).isPerfect

/-- `(𝕃1)`: `G.induce (setX c i)` is `P₃`-free (hence a cograph and perfect). -/
theorem lem_per_L1 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (G.induce (setX c i)).IsInducedSubgraphFree (pathGraph 3) ∧
      (G.induce (setX c i)).IsPerfect := by
  have hp3 : (G.induce (setX c i)).IsInducedSubgraphFree (pathGraph 3) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    let p := (f 0).1; let q := (f 1).1; let r := (f 2).1
    have hpr : p ≠ r := fun h ↦ by
      have : (0 : Fin 3) = 2 := f.injective (Subtype.ext h); contradiction
    have hpq : G.Adj p q := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
    have hqr : G.Adj q r := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
    have hnpr : ¬ G.Adj p r :=
      mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
    have h_add2 : ∀ u ∈ setX c i, ¬ G.Adj (c (i + 2)) u := fun u hu h ↦
      absurd ((hu.2 (i + 2)).mp h.symm) (by fin_cases i <;> decide)
    have h_sub2 : ∀ u ∈ setX c i, ¬ G.Adj (c (i - 2)) u := fun u hu h ↦
      absurd ((hu.2 (i - 2)).mp h.symm) (by fin_cases i <;> decide)
    exact not_p2p3_b hG.1 (c (i + 2)) (c (i - 2)) p q r hpr
      (c.map_adj_iff.mpr (by fin_cases i <;> decide)) hpq hqr hnpr
      (h_add2 p (f 0).2) (h_add2 q (f 1).2) (h_add2 r (f 2).2)
      (h_sub2 p (f 0).2) (h_sub2 q (f 1).2) (h_sub2 r (f 2).2)
  exact ⟨hp3, isPerfect_of_pathGraph_three_free hp3⟩

/-- `bigVerts G (setX c i)` also induces a `P₃`-free (hence perfect) graph, and on finite graphs
satisfies `χ = ω`. -/
theorem chromaticNumber_induce_bigVerts_setX_eq_cliqueNum [Finite V]
    (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (G.induce (bigVerts G (setX c i))).chromaticNumber =
      (G.induce (bigVerts G (setX c i))).cliqueNum := by
  let emb : G.induce (bigVerts G (setX c i)) ↪g G.induce (setX c i) :=
    ⟨⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  exact chromaticNumber_eq_cliqueNum_of_pathGraph_three_free
    ((lem_per_L1 hG c i).1.of_embedding emb)

/-- Connected vertices inside `G.induce (setX c i)` are directly adjacent (`P₃`-freeness). -/
theorem adj_of_reachable_induce_setX (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    {u v : setX c i} (hreach : (G.induce (setX c i)).Reachable u v) (hne : u ≠ v) :
    (G.induce (setX c i)).Adj u v := by
  have hp3 := (isInducedSubgraphFree_iff _ _).mp (lem_per_L1 hG c i).1
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b w hadj q ih =>
    rcases eq_or_ne b w with rfl | hbw
    · exact hadj
    · have hbw_adj := ih hbw
      by_contra hnaw
      let g : Fin 3 → setX c i | 0 => a | 1 => b | 2 => w
      have hg_inj : Injective g := fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;> first
          | rfl
          | exact absurd hxy hadj.ne | exact absurd hxy hadj.ne.symm
          | exact absurd hxy hbw | exact absurd hxy hbw.symm
          | exact absurd hxy hne | exact absurd hxy hne.symm
      exact hp3.false ⟨⟨g, hg_inj⟩, fun {x y} ↦ by
        have hab' : G.Adj a.1 b.1 := hadj; have hba' := hab'.symm
        have hbw' : G.Adj b.1 w.1 := hbw_adj; have hwb' := hbw'.symm
        have hnaw' : ¬ G.Adj a.1 w.1 := hnaw
        have hnwa' : ¬ G.Adj w.1 a.1 := fun h ↦ hnaw' h.symm
        fin_cases x <;> fin_cases y <;>
          exact (by dsimp [g]; simp [pathGraph_adj, hab', hba', hbw', hwb', hnaw', hnwa'])⟩

/-- `(𝕃2)` (`Colorable` form): if `X_i` is a stable set, then
`G[A_i ∪ A_{i+1} ∪ A_{i-1} ∪ B_i ∪ B_{i-1} ∪ X_i ∪ {v_i, v_{i+2}, v_{i-2}}]` is `2`-colorable. -/
theorem colorable_two_lem_per_L2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (hXi : G.IsIndepSet (setX c i)) :
    (G.induce (setA c i ∪ setA c (i + 1) ∪ setA c (i - 1) ∪ setB c i ∪ setB c (i - 1) ∪
      setX c i ∪ {c i, c (i + 2), c (i - 2)})).Colorable 2 := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G, G.IsIndepSet (setX c' 0) →
      (G.induce (setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 4 ∪
        setX c' 0 ∪ {c' 0, c' 2, c' 3})).Colorable 2 by
    let cR := c.comp (cycleFiveRotate i).toEmbedding
    have hc' := h0 cR (by simpa [cR, fin5_zero_add_b] using hXi)
    have hset : setA cR 0 ∪ setA cR 1 ∪ setA cR 4 ∪ setB cR 0 ∪ setB cR 4 ∪
        setX cR 0 ∪ {cR 0, cR 2, cR 3} =
        setA c i ∪ setA c (i + 1) ∪ setA c (i - 1) ∪ setB c i ∪ setB c (i - 1) ∪
          setX c i ∪ {c i, c (i + 2), c (i - 2)} := by
      simp [cR, fin5_one_add_b, fin5_two_add_b, fin5_three_add_b, fin5_four_add_b]
    exact hset ▸ hc'
  intro c' hX0
  let X0' : Set V := {x ∈ setX c' 0 | ∃ r ∈ setA c' 1, G.Adj x r}
  have hanti_A4_X0' : AreAnticomplete G (setA c' 4) X0' := by
    rintro u hu w ⟨hw, r, hr, hwr⟩ huw
    have hru : G.Adj r u := ato_O2 hG c' 4 (.inl hr) (.inl (.inl (.inl hu)))
    exact not_gem_b hG w (c' 1) r u (c' 4)
      (fun h ↦ hu.1 ⟨1, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hr.1 ⟨4, h.symm⟩)
      ((hw.2 1).mpr (.inr rfl)) hwr huw.symm ((hw.2 4).mpr (.inl rfl))
      ((hr.2 1).mpr rfl).symm hru ((hu.2 4).mpr rfl)
      (fun h ↦ mt (hu.2 1).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (mt (hr.2 4).mp (by decide))
  have hind_A0B0B4 : G.IsIndepSet (setA c' 0 ∪ setB c' 0 ∪ setB c' 4) := by
    rcases ato_O4 hG c' 0 with hB0 | hrest
    · rw [hB0, Set.union_empty]
      exact indep_sub (ato_O3 hG c' 4) fun x hx ↦ by
        rcases hx with hx | hx; exacts [.inl (.inl (.inr hx)), .inl (.inr hx)]
    · have hB4 : setB c' 4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp hrest x (.inr hx)
      rw [hB4, Set.union_empty]
      exact indep_sub (ato_O3 hG c' 0) fun x hx ↦ by
        rcases hx with hx | hx; exacts [.inl (.inl (.inl hx)), .inl (.inr hx)]
  let C1 : Set V := (setA c' 0 ∪ setB c' 0 ∪ setB c' 4) ∪ (setA c' 4 ∪ X0') ∪ {c' 2}
  let C2 : Set V := (setA c' 1 ∪ (setX c' 0 \ X0')) ∪ {c' 0} ∪ {c' 3}
  have hind_C1 : G.IsIndepSet C1 := by
    have hA4X0' : G.IsIndepSet (setA c' 4 ∪ X0') :=
      isIndepSet_union_of_areAnticomplete
        (indep_sub (ato_O3 hG c' 4) fun _ h ↦ .inl (.inl (.inl h)))
        (indep_sub hX0 fun _ h ↦ h.1) hanti_A4_X0'
    have h12 : AreAnticomplete G (setA c' 0 ∪ setB c' 0 ∪ setB c' 4) (setA c' 4 ∪ X0') :=
      fun u hu v hv ↦ (ato_O1 hG c' 0).symm
        (by rcases hu with (h | h) | h
            exacts [.inl (.inl (.inl h)), .inl (.inl (.inr h)), .inl (.inr h)])
        (by rcases hv with h | h; exacts [.inl (.inr h), .inr h.1])
    have hc2 : AreAnticomplete G ((setA c' 0 ∪ setB c' 0 ∪ setB c' 4) ∪ (setA c' 4 ∪ X0'))
        {c' 2} := by
      rw [areAnticomplete_singleton_right]
      rintro u (((h | h) | h) | (h | hX))
      · exact mt (h.2 2).mp (by decide)
      · exact mt (h.2 2).mp (by decide)
      · exact mt (h.2 2).mp (by decide)
      · exact mt (h.2 2).mp (by decide)
      · exact mt (hX.1.2 2).mp (by decide)
    exact isIndepSet_union_of_areAnticomplete
      (isIndepSet_union_of_areAnticomplete hind_A0B0B4 hA4X0' h12)
      (isIndepSet_singleton (c' 2)) hc2
  have hind_C2 : G.IsIndepSet C2 := by
    have hA1X : G.IsIndepSet (setA c' 1 ∪ (setX c' 0 \ X0')) :=
      isIndepSet_union_of_areAnticomplete
        (indep_sub (ato_O3 hG c' 1) fun _ h ↦ .inl (.inl (.inl h)))
        (indep_sub hX0 fun _ h ↦ h.1)
        (fun u hu v hv hadj ↦ hv.2 ⟨hv.1, u, hu, hadj.symm⟩)
    have hc0 : AreAnticomplete G (setA c' 1 ∪ (setX c' 0 \ X0')) {c' 0} := by
      rw [areAnticomplete_singleton_right]
      rintro u (h | hX)
      · exact mt (h.2 0).mp (by decide)
      · exact mt (hX.1.2 0).mp (by decide)
    have hc3 : AreAnticomplete G ((setA c' 1 ∪ (setX c' 0 \ X0')) ∪ {c' 0}) {c' 3} := by
      rw [areAnticomplete_singleton_right]
      rintro u ((h | hX) | rfl)
      · exact mt (h.2 3).mp (by decide)
      · exact mt (hX.1.2 3).mp (by decide)
      · exact mt c'.map_adj_iff.mp (by decide)
    exact isIndepSet_union_of_areAnticomplete
      (isIndepSet_union_of_areAnticomplete hA1X (isIndepSet_singleton (c' 0)) hc0)
      (isIndepSet_singleton (c' 3)) hc3
  have hcov : setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 4 ∪ setX c' 0 ∪
      {c' 0, c' 2, c' 3} ⊆ C1 ∪ C2 := by
    rintro u ((((((h | h) | h) | h) | h) | h) | (rfl | rfl | rfl))
    · exact .inl (.inl (.inl (.inl (.inl h))))
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inr (.inl h)))
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inl (.inl (.inl (.inr h)))
    · by_cases hx : u ∈ X0'
      · exact .inl (.inl (.inr (.inr hx)))
      · exact .inr (.inl (.inl (.inr ⟨h, hx⟩)))
    · exact .inr (.inl (.inr rfl))
    · exact .inl (.inr rfl)
    · exact .inr (.inr rfl)
  exact (colorable_induce_union_add
    (colorable_one_of_isIndepSet hind_C1) (colorable_one_of_isIndepSet hind_C2)).of_hom
      ⟨fun x ↦ ⟨x.1, hcov x.2⟩, id⟩

/-- `(𝕃2)`: if `X_i` is a stable set, then
`χ(G[A_i ∪ A_{i+1} ∪ A_{i-1} ∪ B_i ∪ B_{i-1} ∪ X_i ∪ {v_i, v_{i+2}, v_{i-2}}]) ≤ 2`. -/
theorem lem_per_L2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (hXi : G.IsIndepSet (setX c i)) :
    (G.induce (setA c i ∪ setA c (i + 1) ∪ setA c (i - 1) ∪ setB c i ∪ setB c (i - 1) ∪
      setX c i ∪ {c i, c (i + 2), c (i - 2)})).chromaticNumber ≤ 2 := by
  simpa using (colorable_two_lem_per_L2 hG c i hXi).chromaticNumber_le

/-- `(𝕃3)`: `G.induce (setZ c i)` is perfect, and on finite graphs satisfies
`χ(G[Z_i]) = ω(G[Z_i]) ≤ ω(G) - 2` (with `ω(G[Z_i]) + 2 ≤ ω(G)`). -/
theorem lem_per_L3 [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (G.induce (setZ c i)).IsPerfect ∧
      (G.induce (setZ c i)).chromaticNumber = (G.induce (setZ c i)).cliqueNum ∧
      (G.induce (setZ c i)).cliqueNum + 2 ≤ G.cliqueNum ∧
      (G.induce (setZ c i)).cliqueNum ≤ G.cliqueNum - 2 := by
  have hsub : setZ c i ⊆ G.neighborSet (c i) :=
    fun _ hu ↦ ((hu.2 i).mpr (.inr (.inl rfl))).symm
  have hcog := isCograph_induce_of_subset_neighborSet hG.2 hsub
  have hcomp : AreComplete G (setZ c i) {c (i - 2), c (i + 2)} := by
    intro z hz v hv
    rcases hv with rfl | rfl
    · exact (hz.2 (i - 2)).mpr (.inl rfl)
    · exact (hz.2 (i + 2)).mpr (.inr (.inr rfl))
  have hcl2 : G.IsClique ({c (i - 2), c (i + 2)} : Set V) := by
    rintro u (rfl | rfl) v (rfl | rfl) hne
    · exact absurd rfl hne
    · exact c.map_adj_iff.mpr (by fin_cases i <;> decide)
    · exact c.map_adj_iff.mpr (by fin_cases i <;> decide)
    · exact absurd rfl hne
  have hcard2 : ({c (i - 2), c (i + 2)} : Set V).ncard = 2 :=
    Set.ncard_pair (c.injective.ne (by fin_cases i <;> decide))
  have hadd : (G.induce (setZ c i)).cliqueNum + 2 ≤ G.cliqueNum := by
    have h := cliqueNum_induce_add_le_cliqueNum hcomp
    rwa [cliqueNum_induce_eq_ncard_of_isClique hcl2, hcard2] at h
  exact ⟨hcog.isPerfect, hcog.chromaticNumber_eq_cliqueNum, hadd, by omega⟩

end LemmaPer

/-! ### 2. Expanded Cycle-Clique Parts `R_i` and Lemma `\ref{W45}` -/

section LemmaW45

variable {V : Type*} {G : SimpleGraph V}

/-- Expanded cycle-clique part `R_i := Y_i ∪ {v_i}` around an induced `C₅`. -/
def setR (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  setY c i ∪ {c i}

lemma setR_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setR c i = setY c i ∪ {c i} := rfl

@[simp, grind =] lemma mem_setR {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setR c i ↔ u ∈ setY c i ∨ u = c i := Set.mem_union _ _ _

lemma cycle_mem_setR (c : cycleGraph 5 ↪g G) (i : Fin 5) : c i ∈ setR c i := .inr rfl

lemma setR_nonempty (c : cycleGraph 5 ↪g G) (i : Fin 5) : (setR c i).Nonempty :=
  ⟨c i, .inr rfl⟩

@[simp] theorem setR_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setR (c.comp (cycleFiveRotate k).toEmbedding) i = setR c (i + k) := by
  simp [setR_def]

theorem disjoint_setR {c : cycleGraph 5 ↪g G} {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (setR c i) (setR c j) := by
  rw [Set.disjoint_left]
  rintro u (hu | rfl) (hv | hveq)
  · exact Set.disjoint_left.mp
      (pairwise_disjoint_cycleFivePartSet c (fun h ↦ hij (CycleFivePart.partY.inj h))) hu hv
  · exact hu.1 ⟨j, hveq.symm⟩
  · exact hv.1 ⟨i, rfl⟩
  · exact hij (c.injective hveq)

theorem disjoint_setR_setT (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    Disjoint (setR c i) (setT c) := by
  rw [Set.disjoint_left]
  rintro u (hu | rfl) ht
  · exact ht.2 i ((hu.2 i).mpr (.inr (.inl rfl)))
  · exact ht.1 ⟨i, rfl⟩

theorem isClique_setR (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsClique (setR c i) :=
  isClique_union_of_areComplete (isClique_setY hG c i) (isClique_singleton (c i))
    (areComplete_singleton_right.mpr fun _ hu ↦ (hu.2 i).mpr (.inr (.inl rfl)))

theorem areComplete_setR_add_one (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (setR c i) (setR c (i + 1)) := by
  rintro u (hu | rfl) v (hv | rfl)
  · exact (lem_YZ_M3 hG c i).2 hu (.inl (.inl (.inl (.inl (.inl hv)))))
  · exact (hu.2 (i + 1)).mpr (.inr (.inr rfl))
  · exact ((hv.2 i).mpr (.inl (by simp))).symm
  · exact cycleFive_adj_add_one c i

theorem areComplete_setR_sub_one (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (setR c i) (setR c (i - 1)) := by
  have h := (areComplete_setR_add_one hG c (i - 1)).symm
  rwa [sub_add_cancel] at h

theorem areAnticomplete_setR_add_two (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setR c i) (setR c (i + 2)) := by
  rintro u (hu | rfl) v (hv | rfl)
  · exact lem_YZ_M4 hG c i hu (.inl (.inl hv))
  · exact mt (hu.2 (i + 2)).mp (by fin_cases i <;> decide)
  · exact fun hadj ↦ absurd ((hv.2 i).mp hadj.symm) (by fin_cases i <;> decide)
  · exact not_cycleFive_adj_add_two c i

theorem areAnticomplete_setR_sub_two (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setR c i) (setR c (i - 2)) := by
  have h := (areAnticomplete_setR_add_two hG c (i - 2)).symm
  rwa [sub_add_cancel] at h

theorem areAnticomplete_setR_setT (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setR c i) (setT c) := by
  rintro u (hu | rfl) v hv
  · exact lem_YZ_M4 hG c i hu (.inr hv)
  · exact fun hadj ↦ hv.2 i hadj.symm

/-- Reusable class-`\mathcal{C}` recognition: whenever every vertex of a finite
`(P₂ + P₃, gem)`-free graph around `c : cycleGraph 5 ↪g G` lies in `(⋃ i, setR c i) ∪ setT c`
(i.e. `A ∪ B ∪ X ∪ Z = ∅`), `G` belongs to `InClassC`. -/
theorem inClassC_of_univ_eq_iUnion_setR_union_setT [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G)
    (hcov : (Set.univ : Set V) ⊆ (⋃ i : Fin 5, setR c i) ∪ setT c) :
    InClassC G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ℓ : ℕ := Fintype.card (setT c)
  let t : Fin 5 → ℕ := fun i ↦ Fintype.card (setR c i)
  have ht : ∀ i : Fin 5, 1 ≤ t i := fun i ↦
    Fintype.card_pos_iff.mpr ⟨⟨c i, cycle_mem_setR c i⟩⟩
  let eT : setT c ≃ Fin ℓ := Fintype.equivFin (setT c)
  let eR : ∀ i : Fin 5, setR c i ≃ Fin (t i) := fun i ↦ Fintype.equivFin (setR c i)
  let inv : Fin ℓ ⊕ (Σ i : Fin 5, Fin (t i)) → V
    | .inl a => (eT.symm a).1
    | .inr ⟨i, k⟩ => ((eR i).symm k).1
  have hinv_inj : Injective inv := by
    rintro (a | ⟨i, k⟩) (b | ⟨j, m⟩) heq <;> dsimp only [inv] at heq
    · exact congrArg Sum.inl (eT.symm.injective (Subtype.ext heq))
    · exact (Set.disjoint_left.mp (disjoint_setR_setT c j)
        (heq ▸ ((eR j).symm m).2) (eT.symm a).2).elim
    · exact (Set.disjoint_left.mp (disjoint_setR_setT c i)
        (((eR i).symm k).2) (heq ▸ (eT.symm b).2)).elim
    · rcases eq_or_ne i j with rfl | hij
      · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((eR i).symm.injective (Subtype.ext heq))))
      · exact (Set.disjoint_left.mp (disjoint_setR hij)
          (((eR i).symm k).2) (heq ▸ ((eR j).symm m).2)).elim
  have hinv_surj : Surjective inv := fun v ↦ by
    rcases hcov (Set.mem_univ v) with hR | hT
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hR
      exact ⟨.inr ⟨i, eR i ⟨v, hi⟩⟩, by simp [inv]⟩
    · exact ⟨.inl (eT ⟨v, hT⟩), by simp [inv]⟩
  let eqv : V ≃ (Fin ℓ ⊕ (Σ i : Fin 5, Fin (t i))) :=
    (Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).symm
  refine ⟨ℓ, t, ht, ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩⟩
  intro u v
  obtain ⟨x, rfl⟩ := eqv.symm.surjective u
  obtain ⟨y, rfl⟩ := eqv.symm.surjective v
  simp only [Equiv.apply_symm_apply]
  change ((⊥ : SimpleGraph (Fin ℓ)) ⊕g cliqueBlowup (cycleGraph 5) t).Adj x y ↔
    G.Adj (inv x) (inv y)
  rcases x with a | ⟨i, k⟩ <;> rcases y with b | ⟨j, m⟩
  · simp only [sum_adj_inl, bot_adj, false_iff, inv]
    exact fun hadj ↦ (ato_O3 hG c 0) (.inr (eT.symm a).2) (.inr (eT.symm b).2) hadj.ne hadj
  · exact iff_of_false (by simp [sum_adj]) fun hadj ↦
      areAnticomplete_setR_setT hG c j ((eR j).symm m).2 (eT.symm a).2 hadj.symm
  · exact iff_of_false (by simp [sum_adj]) fun hadj ↦
      areAnticomplete_setR_setT hG c i ((eR i).symm k).2 (eT.symm b).2 hadj
  · simp only [sum_adj_inr, inv]
    rcases eq_or_ne i j with rfl | hij
    · rw [cliqueBlowup_adj_mk_same]
      exact ⟨fun hkm ↦ isClique_setR hG c i ((eR i).symm k).2 ((eR i).symm m).2
          (fun h ↦ hkm ((eR i).symm.injective (Subtype.ext h))),
        fun hadj hkm ↦ hadj.ne (congrArg (fun z ↦ ((eR i).symm z).1) hkm)⟩
    · rw [cliqueBlowup_adj_mk_of_ne hij]
      have hcases : (cycleGraph 5).Adj i j ∧ (j = i + 1 ∨ j = i - 1) ∨
          ¬ (cycleGraph 5).Adj i j ∧ (j = i + 2 ∨ j = i - 2) := by
        decide +revert
      rcases hcases with ⟨hadjC, rfl | rfl⟩ | ⟨hnadjC, rfl | rfl⟩
      · exact iff_of_true hadjC
          (areComplete_setR_add_one hG c i ((eR i).symm k).2 ((eR (i + 1)).symm m).2)
      · exact iff_of_true hadjC
          (areComplete_setR_sub_one hG c i ((eR i).symm k).2 ((eR (i - 1)).symm m).2)
      · exact iff_of_false hnadjC
          (areAnticomplete_setR_add_two hG c i ((eR i).symm k).2 ((eR (i + 2)).symm m).2)
      · exact iff_of_false hnadjC
          (areAnticomplete_setR_sub_two hG c i ((eR i).symm k).2 ((eR (i - 2)).symm m).2)

/-- Induced subgraph on `setR c 0 ∪ setR c 1 ∪ setR c 2 ∪ setR c 3` is isomorphic to a `pathGraph 4`
clique blowup, so `χ = ω`. -/
theorem chromaticNumber_induce_four_setR_eq_cliqueNum [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    (G.induce (setR c 0 ∪ setR c 1 ∪ setR c 2 ∪ setR c 3)).chromaticNumber =
      (G.induce (setR c 0 ∪ setR c 1 ∪ setR c 2 ∪ setR c 3)).cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let emb4 : Fin 4 → Fin 5 := fun j ↦ ⟨j.val, by omega⟩
  have hemb4_inj : Injective emb4 := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let t : Fin 4 → ℕ := fun j ↦ Fintype.card (setR c (emb4 j))
  let eR : ∀ j : Fin 4, setR c (emb4 j) ≃ Fin (t j) := fun j ↦ Fintype.equivFin _
  let P : Set V := setR c 0 ∪ setR c 1 ∪ setR c 2 ∪ setR c 3
  have hmemP : ∀ j : Fin 4, setR c (emb4 j) ⊆ P := fun j x hx ↦ by
    fin_cases j
    exacts [.inl (.inl (.inl hx)), .inl (.inl (.inr hx)), .inl (.inr hx), .inr hx]
  let inv : (Σ j : Fin 4, Fin (t j)) → P := fun ⟨j, k⟩ ↦
    ⟨((eR j).symm k).1, hmemP j ((eR j).symm k).2⟩
  have hinv_inj : Injective inv := by
    rintro ⟨i, k⟩ ⟨j, m⟩ heq
    have hv : ((eR i).symm k).1 = ((eR j).symm m).1 := Subtype.mk.inj heq
    rcases eq_or_ne i j with rfl | hij
    · exact Sigma.ext rfl (heq_of_eq ((eR i).symm.injective (Subtype.ext hv)))
    · exact (Set.disjoint_left.mp (disjoint_setR (hemb4_inj.ne hij))
        ((eR i).symm k).2 (hv ▸ ((eR j).symm m).2)).elim
  have hinv_surj : Surjective inv := by
    rintro ⟨v, ((hv | hv) | hv) | hv⟩
    · exact ⟨⟨0, eR 0 ⟨v, hv⟩⟩, Subtype.ext (by simp [inv, emb4])⟩
    · exact ⟨⟨1, eR 1 ⟨v, hv⟩⟩, Subtype.ext (by simp [inv, emb4])⟩
    · exact ⟨⟨2, eR 2 ⟨v, hv⟩⟩, Subtype.ext (by simp [inv, emb4])⟩
    · exact ⟨⟨3, eR 3 ⟨v, hv⟩⟩, Subtype.ext (by simp [inv, emb4])⟩
  let iso : G.induce P ≃g cliqueBlowup (pathGraph 4) t :=
    { toEquiv := (Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).symm
      map_rel_iff' := by
        intro u v
        obtain ⟨⟨i, k⟩, rfl⟩ := (Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).surjective u
        obtain ⟨⟨j, m⟩, rfl⟩ := (Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).surjective v
        simp only [Equiv.symm_apply_apply]
        change (cliqueBlowup (pathGraph 4) t).Adj ⟨i, k⟩ ⟨j, m⟩ ↔
          G.Adj ((eR i).symm k).1 ((eR j).symm m).1
        rcases eq_or_ne i j with rfl | hij
        · rw [cliqueBlowup_adj_mk_same]
          exact ⟨fun hkm ↦ isClique_setR hG c (emb4 i) ((eR i).symm k).2 ((eR i).symm m).2
              (fun h ↦ hkm ((eR i).symm.injective (Subtype.ext h))),
            fun hadj hkm ↦ hadj.ne (congrArg (fun z ↦ ((eR i).symm z).1) hkm)⟩
        · rw [cliqueBlowup_adj_mk_of_ne hij]
          have hu := ((eR i).symm k).2; have hv := ((eR j).symm m).2
          fin_cases i <;> fin_cases j <;> simp at hij
          · exact iff_of_true (by decide) (areComplete_setR_add_one hG c 0 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_add_two hG c 0 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_sub_two hG c 0 hu hv)
          · exact iff_of_true (by decide) (areComplete_setR_sub_one hG c 1 hu hv)
          · exact iff_of_true (by decide) (areComplete_setR_add_one hG c 1 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_add_two hG c 1 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_sub_two hG c 2 hu hv)
          · exact iff_of_true (by decide) (areComplete_setR_sub_one hG c 2 hu hv)
          · exact iff_of_true (by decide) (areComplete_setR_add_one hG c 2 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_add_two hG c 3 hu hv)
          · exact iff_of_false (by decide) (areAnticomplete_setR_sub_two hG c 3 hu hv)
          · exact iff_of_true (by decide) (areComplete_setR_sub_one hG c 3 hu hv) }
  rw [chromaticNumber_congr iso, cliqueNum_congr iso,
    chromaticNumber_cliqueBlowup_pathFour_eq_cliqueNum]

/-- If all five `Y_j` around `c` are nonempty (`|{j | (setY c j).Nonempty}| = 5`), then
`G ∈ \mathcal{C}` and `χ(G) ≤ ⌈(5 ω(G) - 1) / 4⌉`. -/
theorem lem_W45_five [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hW : {j : Fin 5 | (setY c j).Nonempty}.ncard = 5) :
    InClassC G ∧ G.chromaticNumber ≤ (⌈((5 : ℚ) * G.cliqueNum - 1) / 4⌉₊ : ℕ∞) := by
  have hunivW : {j : Fin 5 | (setY c j).Nonempty} = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hW])
  have hY : ∀ j : Fin 5, (setY c j).Nonempty := fun j ↦
    Set.ext_iff.mp hunivW j |>.mpr (Set.mem_univ j)
  have hA : ∀ i : Fin 5, setA c i = ∅ := fun i ↦ by
    have h := lem_YZ_M5 hG c (i + 2) (hY (i + 2))
      (by rw [show i + 2 + 1 = i + 3 by fin_cases i <;> decide]; exact hY (i + 3))
    rwa [add_sub_cancel_right] at h
  have hBX : ∀ i : Fin 5, setB c i = ∅ ∧ setX c i = ∅ := fun i ↦ by
    have hB := (lem_YZ_M1 hG c (i - 1)).resolve_left (hY (i - 1)).ne_empty
    have hX := (lem_YZ_M1 hG c (i - 2)).resolve_left (hY (i - 2)).ne_empty
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp hB x (.inl (.inl (.inl (by rwa [sub_add_cancel])))),
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp hX x (.inl (.inr (by rwa [sub_add_cancel])))⟩
  have hZ : ∀ i : Fin 5, setZ c i = ∅ := fun i ↦
    (lem_YZ_M2 hG c i).resolve_right fun h ↦
      (hY (i + 1)).ne_empty (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp h x (.inl (.inr hx)))
  have hcov : (Set.univ : Set V) ⊆ (⋃ i : Fin 5, setR c i) ∪ setT c := by
    intro u _
    rcases mem_cycleFive_partition hG c u with
        ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
    · exact .inl (Set.mem_iUnion.mpr ⟨i, .inr rfl⟩)
    · obtain ⟨i, hi⟩ := mem_unionA.mp hAu; rw [hA i] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionB.mp hBu; rw [(hBX i).1] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionX.mp hXu; rw [(hBX i).2] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionY.mp hYu; exact .inl (Set.mem_iUnion.mpr ⟨i, .inl hi⟩)
    · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu; rw [hZ i] at hi; exact hi.elim
    · exact .inr hTu
  have hC := inClassC_of_univ_eq_iUnion_setR_union_setT hG c hcov
  exact ⟨hC, hC.chromaticNumber_le⟩

/-- If exactly four `Y_j` around `c` are nonempty (`|{j | (setY c j).Nonempty}| = 4`), then
`χ(G) ≤ ω(G) + 1`. -/
theorem lem_W45_four [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hW : {j : Fin 5 | (setY c j).Nonempty}.ncard = 4) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  classical
  let Wf : Finset (Fin 5) := {j : Fin 5 | (setY c j).Nonempty}.toFinset
  have hWf_card : Wf.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card' {j : Fin 5 | (setY c j).Nonempty}]; exact hW
  have hc_card : Wfᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hWf_card]
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hc_card
  have hk_emp : setY c k = ∅ := by
    have hk_mem : k ∈ Wfᶜ := hk_eq ▸ Finset.mem_singleton_self k
    rw [Finset.mem_compl, Set.mem_toFinset] at hk_mem
    exact Set.not_nonempty_iff_eq_empty.mp hk_mem
  have hW_mem : ∀ j : Fin 5, j ≠ k → (setY c j).Nonempty := fun j hjk ↦ by
    by_contra hnot
    have hj_mem : j ∈ Wfᶜ := Finset.mem_compl.mpr (mt Set.mem_toFinset.mp hnot)
    exact hjk (Finset.mem_singleton.mp (hk_eq ▸ hj_mem))
  let c' := c.comp (cycleFiveRotate (k + 1)).toEmbedding
  have hY4 : setY c' 4 = ∅ := by
    rw [setY_comp_cycleFiveRotate, show (4 : Fin 5) + (k + 1) = k by fin_cases k <;> decide]
    exact hk_emp
  have hY0123 : ∀ j : Fin 5, j ≠ 4 → (setY c' j).Nonempty := fun j hj4 ↦ by
    rw [setY_comp_cycleFiveRotate]
    exact hW_mem (j + (k + 1)) (fin5_add_succ_ne hj4)
  have hY0 := hY0123 0 (by decide); have hY1 := hY0123 1 (by decide)
  have hY2 := hY0123 2 (by decide); have hY3 := hY0123 3 (by decide)
  have hA3 : setA c' 3 = ∅ := lem_YZ_M5 hG c' 0 hY0 hY1
  have hA4 : setA c' 4 = ∅ := lem_YZ_M5 hG c' 1 hY1 hY2
  have hA0 : setA c' 0 = ∅ := lem_YZ_M5 hG c' 2 hY2 hY3
  have hM0 := (lem_YZ_M1 hG c' 0).resolve_left hY0.ne_empty
  have hM1 := (lem_YZ_M1 hG c' 1).resolve_left hY1.ne_empty
  have hM2 := (lem_YZ_M1 hG c' 2).resolve_left hY2.ne_empty
  have hM3 := (lem_YZ_M1 hG c' 3).resolve_left hY3.ne_empty
  have hB : ∀ i : Fin 5, setB c' i = ∅ := fun i ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx; fin_cases i
    · exact Set.eq_empty_iff_forall_notMem.mp hM2 x (.inl (.inl (.inr hx)))
    · exact Set.eq_empty_iff_forall_notMem.mp hM0 x (.inl (.inl (.inl hx)))
    · exact Set.eq_empty_iff_forall_notMem.mp hM1 x (.inl (.inl (.inl hx)))
    · exact Set.eq_empty_iff_forall_notMem.mp hM0 x (.inl (.inl (.inr hx)))
    · exact Set.eq_empty_iff_forall_notMem.mp hM1 x (.inl (.inl (.inr hx)))
  have hX : ∀ i : Fin 5, setX c' i = ∅ := fun i ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx; fin_cases i
    · exact Set.eq_empty_iff_forall_notMem.mp hM2 x (.inr hx)
    · exact Set.eq_empty_iff_forall_notMem.mp hM3 x (.inr hx)
    · exact Set.eq_empty_iff_forall_notMem.mp hM0 x (.inl (.inr hx))
    · exact Set.eq_empty_iff_forall_notMem.mp hM0 x (.inr hx)
    · exact Set.eq_empty_iff_forall_notMem.mp hM1 x (.inr hx)
  have hZ : ∀ i : Fin 5, setZ c' i = ∅ := fun i ↦ by
    refine (lem_YZ_M2 hG c' i).resolve_right fun h ↦ ?_; fin_cases i
    · exact hY1.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
    · exact hY2.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
    · exact hY3.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
    · exact hY2.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
    · exact hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
  let P : Set V := setR c' 0 ∪ setR c' 1 ∪ setR c' 2 ∪ setR c' 3
  let S : Set V := setA c' 1 ∪ setA c' 2 ∪ setT c' ∪ {c' 4}
  have hcov : (Set.univ : Set V) ⊆ P ∪ S := by
    intro u _
    rcases mem_cycleFive_partition hG c' u with
        ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
    · rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inr rfl))))
      · exact .inl (.inl (.inl (.inr (.inr rfl))))
      · exact .inl (.inl (.inr (.inr rfl)))
      · exact .inl (.inr (.inr rfl))
      · exact .inr (.inr rfl)
    · obtain ⟨i, hi⟩ := mem_unionA.mp hAu
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · rw [hA0] at hi; exact hi.elim
      · exact .inr (.inl (.inl (.inl hi)))
      · exact .inr (.inl (.inl (.inr hi)))
      · rw [hA3] at hi; exact hi.elim
      · rw [hA4] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionB.mp hBu; rw [hB i] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionX.mp hXu; rw [hX i] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionY.mp hYu
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inl hi))))
      · exact .inl (.inl (.inl (.inr (.inl hi))))
      · exact .inl (.inl (.inr (.inl hi)))
      · exact .inl (.inr (.inl hi))
      · rw [hY4] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu; rw [hZ i] at hi; exact hi.elim
    · exact .inr (.inl (.inr hTu))
  have hindS : G.IsIndepSet S := by
    have h12T : G.IsIndepSet (setA c' 1 ∪ setA c' 2 ∪ setT c') :=
      indep_sub (ato_O3 hG c' 1) fun x hx ↦ by
        rcases hx with (hx | hx) | hx
        exacts [.inl (.inl (.inl hx)), .inl (.inl (.inr hx)), .inr hx]
    refine isIndepSet_union_of_areAnticomplete h12T (isIndepSet_singleton (c' 4)) ?_
    rw [areAnticomplete_singleton_right]
    rintro u ((hu | hu) | hu)
    · exact mt (hu.2 4).mp (by decide)
    · exact mt (hu.2 4).mp (by decide)
    · exact hu.2 4
  calc G.chromaticNumber ≤ (G.induce P).chromaticNumber + (G.induce S).chromaticNumber :=
        chromaticNumber_le_add_of_univ_subset hcov
    _ = ((G.induce P).cliqueNum : ℕ∞) + (G.induce S).chromaticNumber := by
        rw [chromaticNumber_induce_four_setR_eq_cliqueNum hG c']
    _ ≤ (G.cliqueNum : ℕ∞) + 1 :=
        add_le_add (Nat.cast_le.mpr (G.cliqueNum_induce_le P))
          (chromaticNumber_le_one_of_isIndepSet hindS)

/-- Combined chromatic and class-`\mathcal{C}` bounds when four or five `Y_j` are nonempty. -/
theorem lem_W45 [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    ({j : Fin 5 | (setY c j).Nonempty}.ncard = 5 →
      InClassC G ∧ G.chromaticNumber ≤ (⌈((5 : ℚ) * G.cliqueNum - 1) / 4⌉₊ : ℕ∞)) ∧
    ({j : Fin 5 | (setY c j).Nonempty}.ncard = 4 →
      G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞)) :=
  ⟨lem_W45_five hG c, lem_W45_four hG c⟩

end LemmaW45

/-! ### 3. `F₁`-Free Structural Consequences -/

section LemmaF3Claim

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` is `F₁`-free, then `unionY c = ∅`. -/
theorem lem_F3claim_Y_empty (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) :
    unionY c = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨i, hyi⟩ := mem_unionY.mp hy
  let c' := c.comp (cycleFiveRotate i).toEmbedding
  have hy0 : y ∈ setY c' 0 := by rw [setY_comp_cycleFiveRotate, zero_add]; exact hyi
  exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
    (specialF1Embedding c' y
      ((hy0.2 4).mpr (.inl rfl)) ((hy0.2 0).mpr (.inr (.inl rfl)))
      ((hy0.2 1).mpr (.inr (.inr rfl)))
      (mt (hy0.2 2).mp (by decide)) (mt (hy0.2 3).mp (by decide)))

theorem setY_eq_empty_of_specialF1_free (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setY c i = ∅ :=
  Set.subset_empty_iff.mp (lem_F3claim_Y_empty hF1 c ▸ subset_unionY c i)

/-- If `G` is `F₁`-free, then `setX c i` is a stable set for every `i : Fin 5`. -/
theorem lem_F3claim_isIndepSet_setX (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsIndepSet (setX c i) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G, G.IsIndepSet (setX c' 0) by
    simpa only [setX_comp_cycleFiveRotate, zero_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c' x hx x' hx' _ hadj
  let c'' : cycleGraph 5 ↪g G :=
    cycleFiveEmbeddingOfVertices x (c' 1) (c' 2) (c' 3) (c' 4)
      ((hx.2 1).mpr (.inr rfl))
      (c'.map_adj_iff.mpr (by decide)) (c'.map_adj_iff.mpr (by decide))
      (c'.map_adj_iff.mpr (by decide)) ((hx.2 4).mpr (.inl rfl)).symm
      (mt (hx.2 2).mp (by decide)) (mt (hx.2 3).mp (by decide))
      (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
      (mt c'.map_adj_iff.mp (by decide))
  exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
    (specialF1Embedding c'' x'
      ((hx'.2 4).mpr (.inl rfl)) hadj.symm ((hx'.2 1).mpr (.inr rfl))
      (mt (hx'.2 2).mp (by decide)) (mt (hx'.2 3).mp (by decide)))

/-- If `G` is `(P₂ + P₃, gem, F₁)`-free, then at least one of `setX c i` and
`setB c (i - 2) ∪ setB c (i + 1)` is empty. -/
theorem lem_F3claim_X_or_B_empty (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setX c i = ∅ ∨ (setB c (i - 2) ∪ setB c (i + 1)) = ∅ := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G, setX c' 0 = ∅ ∨ (setB c' 3 ∪ setB c' 1) = ∅ by
    simpa only [setX_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      fin5_zero_add_b, fin5_one_add_b, fin5_three_add_b]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ x ∈ setX c' 0, ∀ b ∈ setB c' 1, False := by
    intro c' x hx b hb
    have hxb : G.Adj x b := by
      by_contra hnxb
      exact not_p2p3_b hG.1 b (c' 2) x (c' 4) (c' 0)
        (fun h ↦ hx.1 ⟨0, h.symm⟩) ((hb.2 2).mpr (.inr rfl))
        ((hx.2 4).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide)) (mt (hx.2 0).mp (by decide))
        (fun h ↦ hnxb h.symm) (mt (hb.2 4).mp (by decide)) (mt (hb.2 0).mp (by decide))
        (fun h ↦ mt (hx.2 2).mp (by decide) h.symm)
        (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
    let c'' : cycleGraph 5 ↪g G :=
      cycleFiveEmbeddingOfVertices (c' 1) (c' 2) (c' 3) (c' 4) x
        (c'.map_adj_iff.mpr (by decide)) (c'.map_adj_iff.mpr (by decide))
        (c'.map_adj_iff.mpr (by decide)) ((hx.2 4).mpr (.inl rfl)).symm
        ((hx.2 1).mpr (.inr rfl))
        (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
        (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ mt (hx.2 2).mp (by decide) h.symm)
        (fun h ↦ mt (hx.2 3).mp (by decide) h.symm)
    exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
      (specialF1Embedding c'' b
        hxb.symm ((hb.2 1).mpr (.inl rfl)) ((hb.2 2).mpr (.inr rfl))
        (mt (hb.2 3).mp (by decide)) (mt (hb.2 4).mp (by decide)))
  intro c'; by_contra hne; push Not at hne
  obtain ⟨⟨x, hx⟩, ⟨b, hb | hb⟩⟩ := hne
  · exact half (c'.comp cycleFiveReflect.toEmbedding) x
      (by rw [setX_comp_cycleFiveReflect]; exact hx) b
      (by rw [setB_comp_cycleFiveReflect]; exact hb)
  · exact half c' x hx b hb

/-- Combined `F₁`-free structural consequences around `c`. -/
theorem lem_F3claim (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    unionY c = ∅ ∧ G.IsIndepSet (setX c i) ∧
      (setX c i = ∅ ∨ (setB c (i - 2) ∪ setB c (i + 1)) = ∅) :=
  ⟨lem_F3claim_Y_empty hF1 c, lem_F3claim_isIndepSet_setX hF1 c i,
    lem_F3claim_X_or_B_empty hG hF1 c i⟩

end LemmaF3Claim

/-! ### 4. `(F₁, F₂, F₃)`-Free Clique Bound -/

section LemmaC5F123Free

variable {V : Type*} {G : SimpleGraph V}

/-- In any `F₂`-free graph, each `Z_i` around an induced `C₅` is a stable set. -/
theorem isIndepSet_setZ_of_specialF2_free (hF2 : G.IsInducedSubgraphFree specialF2)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsIndepSet (setZ c i) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G, G.IsIndepSet (setZ c' 0) by
    simpa only [setZ_comp_cycleFiveRotate, zero_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c' z₁ hz₁ z₂ hz₂ _ hadj
  exact ((isInducedSubgraphFree_iff G specialF2).mp hF2).false
    (specialF2Embedding c' z₁ z₂
      ((hz₁.2 0).mpr (.inr (.inl rfl))) (mt (hz₁.2 1).mp (by decide))
      ((hz₁.2 2).mpr (.inr (.inr rfl))) ((hz₁.2 3).mpr (.inl rfl))
      (mt (hz₁.2 4).mp (by decide))
      ((hz₂.2 0).mpr (.inr (.inl rfl))) (mt (hz₂.2 1).mp (by decide))
      ((hz₂.2 2).mpr (.inr (.inr rfl))) ((hz₂.2 3).mpr (.inl rfl))
      (mt (hz₂.2 4).mp (by decide)) hadj)

private lemma card_clique_le_of_colorable {Q : Finset V} {S : Set V} {k : ℕ}
    (hQ : G.IsClique (Q : Set V)) (hsub : (Q : Set V) ⊆ S) (hcol : (G.induce S).Colorable k) :
    Q.card ≤ k := by
  classical
  obtain ⟨col⟩ := hcol
  let f : Q → Fin k := fun x ↦ col ⟨x.1, hsub x.2⟩
  have hf_inj : Injective f := fun a b hab ↦ by
    by_contra hne
    exact col.valid (show (G.induce S).Adj ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ from
      hQ a.2 b.2 (Subtype.coe_ne_coe.mpr hne)) hab
  simpa using Fintype.card_le_of_injective f hf_inj

/-- For any clique `Q` of size `≥ 4` in a `(P₂ + P₃, gem, F₁, F₂, F₃)`-free graph containing
`c : cycleGraph 5 ↪g G`, `(Q : Set V) ∩ unionZ c = ∅`. -/
theorem claim_C5_F123_ZQ (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2)
    (hF3 : G.IsInducedSubgraphFree specialF3)
    (c : cycleGraph 5 ↪g G) {Q : Finset V} (hQ : G.IsClique (Q : Set V)) (hQ4 : 4 ≤ Q.card) :
    (Q : Set V) ∩ unionZ c = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzQ, hZu⟩
  obtain ⟨i, hzi⟩ := mem_unionZ.mp hZu
  let c' := c.comp (cycleFiveRotate i).toEmbedding
  have hz : z ∈ setZ c' 0 := by rw [setZ_comp_cycleFiveRotate, zero_add]; exact hzi
  let Q' : Finset V := Q.erase z
  have hQ'_card : 3 ≤ Q'.card := by
    have := Finset.card_erase_add_one hzQ; dsimp [Q']; omega
  have hQ'_clq : G.IsClique (Q' : Set V) :=
    hQ.subset (Finset.coe_subset.mpr (Finset.erase_subset z Q))
  have hQ'_adj_z : ∀ u ∈ Q', G.Adj z u := fun u hu ↦
    hQ hzQ (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm
  have hY_emp : unionY c' = ∅ := lem_F3claim_Y_empty hF1 c'
  have hB13_emp : setB c' 1 = ∅ ∧ setB c' 3 = ∅ := by
    have hM2 := (lem_YZ_M2 hG c' 0).resolve_left (Set.Nonempty.ne_empty ⟨z, hz⟩)
    exact ⟨Set.subset_empty_iff.mp (hM2 ▸ Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_left _) _),
      Set.subset_empty_iff.mp (hM2 ▸ Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_right _) _)⟩
  have hnot_ZX14 : ∀ u ∈ Q', u ∉ unionZ c' ∧ u ∉ setX c' 1 ∧ u ∉ setX c' 4 := fun u hu ↦ by
    have hzu := hQ'_adj_z u hu
    refine ⟨fun huZ ↦ ?_, fun huX1 ↦ lem_YZ_M6_anticomplete hG c' 0 hz (.inl (.inr huX1)) hzu,
      fun huX4 ↦ lem_YZ_M6_anticomplete hG c' 0 hz (.inr huX4) hzu⟩
    by_cases hu0 : u ∈ setZ c' 0
    · exact isIndepSet_setZ_of_specialF2_free hF2 c' 0 hz hu0 (Finset.ne_of_mem_erase hu).symm hzu
    · exact lem_YZ_M6_anticomplete hG c' 0 hz (.inl (.inl ⟨huZ, hu0⟩)) hzu
  have hnot_B2 : ∀ u ∈ Q', u ∉ setB c' 2 := fun u hu huB2 ↦
    ((isInducedSubgraphFree_iff G specialF3).mp hF3).false
      (specialF3Embedding c' z u
        ((hz.2 0).mpr (.inr (.inl rfl))) (mt (hz.2 1).mp (by decide))
        ((hz.2 2).mpr (.inr (.inr rfl))) ((hz.2 3).mpr (.inl rfl))
        (mt (hz.2 4).mp (by decide))
        (mt (huB2.2 0).mp (by decide)) (mt (huB2.2 1).mp (by decide))
        ((huB2.2 2).mpr (.inl rfl)) ((huB2.2 3).mpr (.inr rfl))
        (mt (huB2.2 4).mp (by decide)) (hQ'_adj_z u hu))
  have hmem_Q' : ∀ u ∈ Q', u ∈ setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 4 ∪
      setX c' 0 ∪ {c' 0, c' 2, c' 3} ∨
      u ∈ setA c' 2 ∪ setA c' 3 ∪ setX c' 2 ∪ setX c' 3 ∨ u ∈ setT c' := fun u hu ↦ by
    have hzu := hQ'_adj_z u hu
    rcases mem_cycleFive_partition hG c' u with
        ⟨j, rfl⟩ | hAu | hBu | hXu | hYu | hZu' | hTu
    · rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (.inr (.inl rfl)), absurd hzu (mt (hz.2 1).mp (by decide)),
        .inl (.inr (.inr (.inl rfl))), .inl (.inr (.inr (.inr rfl))),
        absurd hzu (mt (hz.2 4).mp (by decide))]
    · obtain ⟨j, hj⟩ := mem_unionA.mp hAu
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (.inl (.inl (.inl (.inl (.inl (.inl hj)))))),
        .inl (.inl (.inl (.inl (.inl (.inl (.inr hj)))))),
        .inr (.inl (.inl (.inl (.inl hj)))),
        .inr (.inl (.inl (.inl (.inr hj)))),
        .inl (.inl (.inl (.inl (.inl (.inr hj)))))]
    · obtain ⟨j, hj⟩ := mem_unionB.mp hBu
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inr hj))))
      · rw [hB13_emp.1] at hj; exact hj.elim
      · exact absurd hj (hnot_B2 u hu)
      · rw [hB13_emp.2] at hj; exact hj.elim
      · exact .inl (.inl (.inl (.inr hj)))
    · obtain ⟨j, hj⟩ := mem_unionX.mp hXu
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (.inl (.inr hj)), absurd hj (hnot_ZX14 u hu).2.1,
        .inr (.inl (.inl (.inr hj))), .inr (.inl (.inr hj)),
        absurd hj (hnot_ZX14 u hu).2.2]
    · rw [hY_emp] at hYu; exact hYu.elim
    · exact absurd hZu' (hnot_ZX14 u hu).1
    · exact .inr (.inr hTu)
  have hstep2 : ∃ u ∈ Q', u ∈ (setA c' 2 ∪ setA c' 3 ∪ setX c' 2 ∪ setX c' 3) ∪ setT c' := by
    by_contra hall; push Not at hall
    have hsub : (Q' : Set V) ⊆ setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 4 ∪
        setX c' 0 ∪ {c' 0, c' 2, c' 3} := fun u hu ↦
      (hmem_Q' u hu).resolve_right fun h ↦ hall u hu (by
        rcases h with h | h; exacts [.inl h, .inr h])
    have hle := card_clique_le_of_colorable hQ'_clq hsub
      (colorable_two_lem_per_L2 hG c' 0 (lem_F3claim_isIndepSet_setX hF1 c' 0))
    omega
  have hstep3 : ∃ a ∈ Q', a ∈ setA c' 2 ∪ setA c' 3 ∪ setX c' 2 ∪ setX c' 3 := by
    by_contra hall; push Not at hall
    obtain ⟨t, htQ', ht_or⟩ := hstep2
    have htT : t ∈ setT c' := ht_or.resolve_left (hall t htQ')
    have hsub : (Q' : Set V) ⊆ setX c' 0 ∪ setT c' := by
      intro u hu
      rcases eq_or_ne u t with rfl | hut
      · exact .inr htT
      · have htu : G.Adj t u := hQ'_clq htQ' hu hut.symm
        rcases hmem_Q' u hu with hleft | hmid | hTu
        · rcases hleft with ((((((ha0 | ha1) | ha4) | hb0) | hb4) | hx0) | (rfl | rfl | rfl))
          · exact absurd htu ((ato_O3 hG c' 0) (.inr htT) (.inl (.inl (.inl ha0))) hut.symm)
          · exact absurd htu ((ato_O3 hG c' 0) (.inr htT) (.inl (.inl (.inr ha1))) hut.symm)
          · exact absurd htu ((ato_O3 hG c' 4) (.inr htT) (.inl (.inl (.inl ha4))) hut.symm)
          · exact absurd htu ((ato_O3 hG c' 0) (.inr htT) (.inl (.inr hb0)) hut.symm)
          · exact absurd htu ((ato_O3 hG c' 4) (.inr htT) (.inl (.inr hb4)) hut.symm)
          · exact .inl hx0
          · exact absurd htu (htT.2 0)
          · exact absurd htu (htT.2 2)
          · exact absurd htu (htT.2 3)
        · exact absurd hmid (hall u hu)
        · exact .inr hTu
    have hcol2 := colorable_induce_union_add
      (colorable_one_of_isIndepSet (lem_F3claim_isIndepSet_setX hF1 c' 0))
      (colorable_one_of_isIndepSet (indep_sub (ato_O3 hG c' 0) fun _ h ↦ .inr h))
    have hle := card_clique_le_of_colorable hQ'_clq hsub hcol2
    omega
  obtain ⟨a, haQ', ha_mem⟩ := hstep3
  have ha_xor : (G.Adj a (c' 2) ∧ ¬ G.Adj a (c' 3)) ∨ (G.Adj a (c' 3) ∧ ¬ G.Adj a (c' 2)) := by
    rcases ha_mem with ((h | h) | h) | h
    · exact .inl ⟨(h.2 2).mpr rfl, mt (h.2 3).mp (by decide)⟩
    · exact .inr ⟨(h.2 3).mpr rfl, mt (h.2 2).mp (by decide)⟩
    · exact .inr ⟨(h.2 3).mpr (.inr rfl), mt (h.2 2).mp (by decide)⟩
    · exact .inl ⟨(h.2 2).mpr (.inl rfl), mt (h.2 3).mp (by decide)⟩
  have ha_out : a ∉ Set.range c' := by rcases ha_mem with ((h | h) | h) | h <;> exact h.1
  have hb_adj23 : ∀ b ∈ Q', G.Adj b (c' 2) ∨ G.Adj b (c' 3) := fun b hbQ' ↦ by
    rcases eq_or_ne b a with rfl | hba
    · exact ha_xor.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)
    · by_contra hnb; push Not at hnb
      have hab : G.Adj b a := hQ'_clq hbQ' haQ' hba
      have hb2_ne : b ≠ c' 2 := fun h ↦ hnb.2 (h ▸ c'.map_adj_iff.mpr (by decide))
      have hb3_ne : b ≠ c' 3 := fun h ↦ hnb.1 (h ▸ c'.map_adj_iff.mpr (by decide))
      rcases ha_xor with ⟨ha2, hna3⟩ | ⟨ha3, hna2⟩
      · exact not_gem_b hG z b a (c' 2) (c' 3)
          hb2_ne hb3_ne (fun h ↦ ha_out ⟨3, h.symm⟩)
          (hQ'_adj_z b hbQ') (hQ'_adj_z a haQ')
          ((hz.2 2).mpr (.inr (.inr rfl))) ((hz.2 3).mpr (.inl rfl))
          hab ha2 (c'.map_adj_iff.mpr (by decide)) hnb.1 hnb.2 hna3
      · exact not_gem_b hG z b a (c' 3) (c' 2)
          hb3_ne hb2_ne (fun h ↦ ha_out ⟨2, h.symm⟩)
          (hQ'_adj_z b hbQ') (hQ'_adj_z a haQ')
          ((hz.2 3).mpr (.inl rfl)) ((hz.2 2).mpr (.inr (.inr rfl)))
          hab ha3 (c'.map_adj_iff.mpr (by decide)) hnb.2 hnb.1 hna2
  let L1 : Set V := (Q' : Set V) ∩ (setA c' 2 ∪ setX c' 3 ∪ {c' 3})
  let L2 : Set V := (Q' : Set V) ∩ (setA c' 3 ∪ setX c' 2 ∪ {c' 2})
  have hQ'_sub : (Q' : Set V) ⊆ L1 ∪ L2 := fun b hbQ' ↦ by
    have hb23 := hb_adj23 b hbQ'
    rcases hmem_Q' b hbQ' with hleft | hmid | hTb
    · rcases hleft with ((((((h | h) | h) | h) | h) | h) | (rfl | rfl | rfl))
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt (h.2 2).mp (by decide)) (mt (h.2 3).mp (by decide))).elim
      · exact (hb23.elim (mt c'.map_adj_iff.mp (by decide))
          (mt c'.map_adj_iff.mp (by decide))).elim
      · exact .inr ⟨hbQ', .inr rfl⟩
      · exact .inl ⟨hbQ', .inr rfl⟩
    · rcases hmid with ((h | h) | h) | h
      exacts [.inl ⟨hbQ', .inl (.inl h)⟩, .inr ⟨hbQ', .inl (.inl h)⟩,
        .inr ⟨hbQ', .inl (.inr h)⟩, .inl ⟨hbQ', .inl (.inr h)⟩]
    · exact (hb23.elim (hTb.2 2) (hTb.2 3)).elim
  have hanti_A2_X3 : ∀ u ∈ Q', u ∈ setA c' 2 → ∀ w ∈ Q', w ∈ setX c' 3 → ¬ G.Adj u w :=
    fun u huQ' huA w hwQ' hwX hadj ↦ by
      let c'' : cycleGraph 5 ↪g G :=
        cycleFiveEmbeddingOfVertices (c' 0) (c' 4) w (c' 2) (c' 1)
          (c'.map_adj_iff.mpr (by decide)) ((hwX.2 4).mpr (.inr rfl)).symm
          ((hwX.2 2).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide))
          (c'.map_adj_iff.mpr (by decide))
          (fun h ↦ mt (hwX.2 0).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
          (mt (hwX.2 1).mp (by decide))
      exact ((isInducedSubgraphFree_iff G specialF3).mp hF3).false
        (specialF3Embedding c'' z u
          ((hz.2 0).mpr (.inr (.inl rfl))) (mt (hz.2 4).mp (by decide))
          (hQ'_adj_z w hwQ') ((hz.2 2).mpr (.inr (.inr rfl))) (mt (hz.2 1).mp (by decide))
          (mt (huA.2 0).mp (by decide)) (mt (huA.2 4).mp (by decide))
          hadj ((huA.2 2).mpr rfl) (mt (huA.2 1).mp (by decide)) (hQ'_adj_z u huQ'))
  have hanti_A3_X2 : ∀ u ∈ Q', u ∈ setA c' 3 → ∀ w ∈ Q', w ∈ setX c' 2 → ¬ G.Adj u w :=
    fun u huQ' huA w hwQ' hwX hadj ↦ by
      let c'' : cycleGraph 5 ↪g G :=
        cycleFiveEmbeddingOfVertices (c' 0) (c' 1) w (c' 3) (c' 4)
          (c'.map_adj_iff.mpr (by decide)) ((hwX.2 1).mpr (.inl rfl)).symm
          ((hwX.2 3).mpr (.inr rfl)) (c'.map_adj_iff.mpr (by decide))
          (c'.map_adj_iff.mpr (by decide))
          (fun h ↦ mt (hwX.2 0).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
          (mt (hwX.2 4).mp (by decide))
      exact ((isInducedSubgraphFree_iff G specialF3).mp hF3).false
        (specialF3Embedding c'' z u
          ((hz.2 0).mpr (.inr (.inl rfl))) (mt (hz.2 1).mp (by decide))
          (hQ'_adj_z w hwQ') ((hz.2 3).mpr (.inl rfl)) (mt (hz.2 4).mp (by decide))
          (mt (huA.2 0).mp (by decide)) (mt (huA.2 1).mp (by decide))
          hadj ((huA.2 3).mpr rfl) (mt (huA.2 4).mp (by decide)) (hQ'_adj_z u huQ'))
  have hind_L1 : G.IsIndepSet L1 := by
    rintro u ⟨huQ', (hu | hu) | rfl⟩ v ⟨hvQ', (hv | hv) | rfl⟩ hne
    exacts [(ato_O3 hG c' 2) (.inl (.inl (.inl hu))) (.inl (.inl (.inl hv))) hne,
      hanti_A2_X3 u huQ' hu v hvQ' hv, mt (hu.2 3).mp (by decide),
      fun h ↦ hanti_A2_X3 v hvQ' hv u huQ' hu h.symm,
      lem_F3claim_isIndepSet_setX hF1 c' 3 hu hv hne, mt (hu.2 3).mp (by decide),
      fun h ↦ mt (hv.2 3).mp (by decide) h.symm,
      fun h ↦ mt (hv.2 3).mp (by decide) h.symm, absurd rfl hne]
  have hind_L2 : G.IsIndepSet L2 := by
    rintro u ⟨huQ', (hu | hu) | rfl⟩ v ⟨hvQ', (hv | hv) | rfl⟩ hne
    exacts [(ato_O3 hG c' 3) (.inl (.inl (.inl hu))) (.inl (.inl (.inl hv))) hne,
      hanti_A3_X2 u huQ' hu v hvQ' hv, mt (hu.2 2).mp (by decide),
      fun h ↦ hanti_A3_X2 v hvQ' hv u huQ' hu h.symm,
      lem_F3claim_isIndepSet_setX hF1 c' 2 hu hv hne, mt (hu.2 2).mp (by decide),
      fun h ↦ mt (hv.2 2).mp (by decide) h.symm,
      fun h ↦ mt (hv.2 2).mp (by decide) h.symm, absurd rfl hne]
  have hle := card_clique_le_of_colorable hQ'_clq hQ'_sub
    (colorable_induce_union_add (colorable_one_of_isIndepSet hind_L1)
      (colorable_one_of_isIndepSet hind_L2))
  omega

/-- For any clique `Q` of size `≥ 4` in a `(P₂ + P₃, gem, F₁, F₂, F₃)`-free graph and any
`i : Fin 5`, at least one of `(Q : Set V) ∩ setX c (i + 1)` and `(Q : Set V) ∩ setX c (i - 1)` is
empty. -/
theorem claim_C5_F123_XQ (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2)
    (hF3 : G.IsInducedSubgraphFree specialF3)
    (c : cycleGraph 5 ↪g G) {Q : Finset V} (hQ : G.IsClique (Q : Set V)) (hQ4 : 4 ≤ Q.card)
    (i : Fin 5) :
    (Q : Set V) ∩ setX c (i + 1) = ∅ ∨ (Q : Set V) ∩ setX c (i - 1) = ∅ := by
  classical
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      (Q : Set V) ∩ setX c' 1 = ∅ ∨ (Q : Set V) ∩ setX c' 4 = ∅ by
    simpa only [setX_comp_cycleFiveRotate, fin5_one_add_b, fin5_four_add_b]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c'; by_contra hne; push Not at hne
  obtain ⟨⟨a, haQ, haX1⟩, ⟨b, hbQ, hbX4⟩⟩ := hne
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp
    (pairwise_disjoint_cycleFivePartSet c' (by decide : CycleFivePart.partX 1 ≠ .partX 4))
    haX1 (h ▸ hbX4)
  have hab : G.Adj a b := hQ haQ hbQ hab_ne
  have hQZ := claim_C5_F123_ZQ hG hF1 hF2 hF3 c' hQ hQ4
  have hY_emp := lem_F3claim_Y_empty hF1 c'
  have hXB1 := (lem_F3claim_X_or_B_empty hG hF1 c' 1).resolve_left (Set.Nonempty.ne_empty ⟨a, haX1⟩)
  have hXB4 := (lem_F3claim_X_or_B_empty hG hF1 c' 4).resolve_left (Set.Nonempty.ne_empty ⟨b, hbX4⟩)
  let Q'' : Finset V := (Q.erase a).erase b
  have hQ''_card : 2 ≤ Q''.card := by
    have hb_er : b ∈ Q.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbQ⟩
    have h1 := Finset.card_erase_add_one hb_er
    have h2 := Finset.card_erase_add_one haQ
    dsimp [Q'']; omega
  have hQ''_mem : ∀ d ∈ Q'', d = c' 0 ∨ d ∈ setX c' 0 ∨ d ∈ setT c' := fun d hd ↦ by
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdQ : d ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
    have had : G.Adj a d := hQ haQ hdQ hda.symm
    have hbd : G.Adj b d := hQ hbQ hdQ hdb.symm
    rcases mem_cycleFive_partition hG c' d with
        ⟨j, rfl⟩ | hAd | hBd | hXd | hYd | hZd | hTd
    · fin_cases j
      exacts [.inl rfl, absurd had (mt (haX1.2 1).mp (by decide)),
        absurd hbd (mt (hbX4.2 2).mp (by decide)),
        absurd had (mt (haX1.2 3).mp (by decide)),
        absurd had (mt (haX1.2 4).mp (by decide))]
    · obtain ⟨j, hj⟩ := mem_unionA.mp hAd; fin_cases j <;> dsimp only at hj
      · exfalso
        let c'' : cycleGraph 5 ↪g G :=
          cycleFiveEmbeddingOfVertices (c' 2) (c' 1) (c' 0) b (c' 3)
            (c'.map_adj_iff.mpr (by decide)) (c'.map_adj_iff.mpr (by decide))
            ((hbX4.2 0).mpr (.inr rfl)).symm ((hbX4.2 3).mpr (.inl rfl))
            (c'.map_adj_iff.mpr (by decide))
            (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ mt (hbX4.2 2).mp (by decide) h.symm)
            (fun h ↦ mt (hbX4.2 1).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
            (mt c'.map_adj_iff.mp (by decide))
        exact ((isInducedSubgraphFree_iff G specialF3).mp hF3).false
          (specialF3Embedding c'' a d
            ((haX1.2 2).mpr (.inr rfl)) (mt (haX1.2 1).mp (by decide))
            ((haX1.2 0).mpr (.inl rfl)) hab (mt (haX1.2 3).mp (by decide))
            (mt (hj.2 2).mp (by decide)) (mt (hj.2 1).mp (by decide))
            ((hj.2 0).mpr rfl) hbd.symm (mt (hj.2 3).mp (by decide)) had)
      · exact absurd had (ato_O1 hG c' 1 (.inr haX1) (.inl (.inl (.inl hj))))
      · exact (not_gem_b hG a (c' 0) b d (c' 2)
          (fun h ↦ hj.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hbX4.1 ⟨2, h.symm⟩)
          ((haX1.2 0).mpr (.inl rfl)) hab had ((haX1.2 2).mpr (.inr rfl))
          ((hbX4.2 0).mpr (.inr rfl)).symm hbd ((hj.2 2).mpr rfl)
          (fun h ↦ mt (hj.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt (hbX4.2 2).mp (by decide))).elim
      · exact (not_gem_b hG b (c' 0) a d (c' 3)
          (fun h ↦ hj.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ haX1.1 ⟨3, h.symm⟩)
          ((hbX4.2 0).mpr (.inr rfl)) hab.symm hbd ((hbX4.2 3).mpr (.inl rfl))
          ((haX1.2 0).mpr (.inl rfl)).symm had ((hj.2 3).mpr rfl)
          (fun h ↦ mt (hj.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt (haX1.2 3).mp (by decide))).elim
      · exact absurd hbd (ato_O1 hG c' 4 (.inr hbX4) (.inl (.inl (.inl hj))))
    · obtain ⟨j, hj⟩ := mem_unionB.mp hBd
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      exacts [(Set.eq_empty_iff_forall_notMem.mp hXB4 d (.inr hj)).elim,
        absurd had (ato_O1 hG c' 1 (.inr haX1) (.inl (.inl (.inr hj)))),
        (Set.eq_empty_iff_forall_notMem.mp hXB1 d (.inr hj)).elim,
        absurd hbd (ato_O1 hG c' 4 (.inr hbX4) (.inl (.inr hj))),
        (Set.eq_empty_iff_forall_notMem.mp hXB1 d (.inl hj)).elim]
    · obtain ⟨j, hj⟩ := mem_unionX.mp hXd
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl hj)
      · exact absurd had (lem_F3claim_isIndepSet_setX hF1 c' 1 haX1 hj hda.symm)
      · exact (not_gem_b hG b (c' 0) a d (c' 3)
          (fun h ↦ hj.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ haX1.1 ⟨3, h.symm⟩)
          ((hbX4.2 0).mpr (.inr rfl)) hab.symm hbd ((hbX4.2 3).mpr (.inl rfl))
          ((haX1.2 0).mpr (.inl rfl)).symm had ((hj.2 3).mpr (.inr rfl))
          (fun h ↦ mt (hj.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt (haX1.2 3).mp (by decide))).elim
      · exact (not_gem_b hG a (c' 0) b d (c' 2)
          (fun h ↦ hj.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hbX4.1 ⟨2, h.symm⟩)
          ((haX1.2 0).mpr (.inl rfl)) hab had ((haX1.2 2).mpr (.inr rfl))
          ((hbX4.2 0).mpr (.inr rfl)).symm hbd ((hj.2 2).mpr (.inl rfl))
          (fun h ↦ mt (hj.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt (hbX4.2 2).mp (by decide))).elim
      · exact absurd hbd (lem_F3claim_isIndepSet_setX hF1 c' 4 hbX4 hj hdb.symm)
    · rw [hY_emp] at hYd; exact hYd.elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hQZ d ⟨hdQ, hZd⟩).elim
    · exact .inr (.inr hTd)
  have hQ''_clq : G.IsClique (Q'' : Set V) :=
    hQ.subset fun _ h ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < Q''.card)
  have hadj_uv : G.Adj u v := hQ''_clq hu hv huv
  have hnot_c0 : ∀ x ∈ Q'', ∀ y ∈ Q'', x ≠ y → x ≠ c' 0 := by
    intro x hx y hy hxy rfl
    have hcy : G.Adj (c' 0) y := hQ''_clq hx hy hxy
    rcases hQ''_mem y hy with rfl | hyX0 | hyT
    exacts [hxy rfl, mt (hyX0.2 0).mp (by decide) hcy.symm, hyT.2 0 hcy.symm]
  have hu_mem := (hQ''_mem u hu).resolve_left (hnot_c0 u hu v hv huv)
  have hv_mem := (hQ''_mem v hv).resolve_left (hnot_c0 v hv u hu huv.symm)
  have hexists_XT : (∃ x ∈ Q'', x ∈ setX c' 0) ∧ (∃ w ∈ Q'', w ∈ setT c') := by
    rcases hu_mem with huX | huT <;> rcases hv_mem with hvX | hvT
    · exact absurd hadj_uv (lem_F3claim_isIndepSet_setX hF1 c' 0 huX hvX huv)
    · exact ⟨⟨u, hu, huX⟩, ⟨v, hv, hvT⟩⟩
    · exact ⟨⟨v, hv, hvX⟩, ⟨u, hu, huT⟩⟩
    · exact absurd hadj_uv ((ato_O3 hG c' 0) (.inr huT) (.inr hvT) huv)
  obtain ⟨⟨x, hxQ'', hxX0⟩, ⟨w, hwQ'', hwT⟩⟩ := hexists_XT
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxQ'')
  have hwQ : w ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwQ'')
  have hxw_ne : x ≠ w := fun h ↦ Set.disjoint_left.mp
    (pairwise_disjoint_cycleFivePartSet c' (by decide : CycleFivePart.partX 0 ≠ .partT))
    hxX0 (h ▸ hwT)
  have hax : G.Adj a x := hQ haQ hxQ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxQ'')).symm
  have hbx : G.Adj b x := hQ hbQ hxQ (Finset.ne_of_mem_erase hxQ'').symm
  have haw : G.Adj a w := hQ haQ hwQ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwQ'')).symm
  have hbw : G.Adj b w := hQ hbQ hwQ (Finset.ne_of_mem_erase hwQ'').symm
  have hxw : G.Adj x w := hQ hxQ hwQ hxw_ne
  let c'' : cycleGraph 5 ↪g G :=
    cycleFiveEmbeddingOfVertices (c' 2) (c' 1) x b (c' 3)
      (c'.map_adj_iff.mpr (by decide)) ((hxX0.2 1).mpr (.inr rfl)).symm
      hbx.symm ((hbX4.2 3).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide))
      (fun h ↦ mt (hxX0.2 2).mp (by decide) h.symm) (fun h ↦ mt (hbX4.2 2).mp (by decide) h.symm)
      (fun h ↦ mt (hbX4.2 1).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
      (mt (hxX0.2 3).mp (by decide))
  exact ((isInducedSubgraphFree_iff G specialF3).mp hF3).false
    (specialF3Embedding c'' a w
      ((haX1.2 2).mpr (.inr rfl)) (mt (haX1.2 1).mp (by decide))
      hax hab (mt (haX1.2 3).mp (by decide))
      (hwT.2 2) (hwT.2 1) hxw.symm hbw.symm (hwT.2 3) haw)

/-- In a `(P₂ + P₃, gem, F₁)`-free graph, for each `i : Fin 5`,
`G.induce (unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c i)` is `3`-colorable. -/
theorem colorable_three_claim_C5caseAiXicol (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (G.induce (unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c i)).Colorable 3 := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      (G.induce (unionA c' ∪ unionB c' ∪ Set.range c' ∪ setT c' ∪ setX c' 0)).Colorable 3 by
    let cR := c.comp (cycleFiveRotate i).toEmbedding
    have hset : unionA cR ∪ unionB cR ∪ Set.range cR ∪ setT cR ∪ setX cR 0 =
        unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c i := by
      simp [cR]
    exact hset ▸ h0 cR
  have hcol2_of_B1 : ∀ c' : cycleGraph 5 ↪g G, (setB c' 1).Nonempty →
      (G.induce (setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 1 ∪
        setB c' 3 ∪ setB c' 4 ∪ setX c' 0 ∪ {c' 0, c' 2, c' 3})).Colorable 2 := by
    intro c' ⟨b1, hb1⟩
    have hO4 := (ato_O4 hG c' 1).resolve_left (Set.Nonempty.ne_empty ⟨b1, hb1⟩)
    have hA0 : setA c' 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨0, hx⟩,
        Set.disjoint_left.mp (disjoint_setA (by decide : (0 : Fin 5) ≠ 4)) hx⟩))
    have hA1 : setA c' 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨1, hx⟩,
        Set.disjoint_left.mp (disjoint_setA (by decide : (1 : Fin 5) ≠ 4)) hx⟩))
    have hB0 : setB c' 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hO4 x (.inr hx)
    have hX0 : setX c' 0 = ∅ := (lem_F3claim_X_or_B_empty hG hF1 c' 0).resolve_right fun h ↦
      Set.eq_empty_iff_forall_notMem.mp h b1 (.inr hb1)
    let D1 : Set V := setA c' 4 ∪ setB c' 3 ∪ setB c' 4 ∪ {c' 2}
    let D2 : Set V := setB c' 1 ∪ {c' 0, c' 3}
    have hind_D1 : G.IsIndepSet D1 := by
      have hAB : G.IsIndepSet (setA c' 4 ∪ setB c' 3 ∪ setB c' 4) := by
        rcases ato_O4 hG c' 3 with hB3 | hrest
        · rw [hB3, Set.union_empty]
          exact indep_sub (ato_O3 hG c' 4) fun x hx ↦ by
            rcases hx with hx | hx; exacts [.inl (.inl (.inl hx)), .inl (.inr hx)]
        · have hB4 : setB c' 4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
            Set.eq_empty_iff_forall_notMem.mp hrest x (.inl (.inr hx))
          rw [hB4, Set.union_empty]
          exact indep_sub (ato_O3 hG c' 3) fun x hx ↦ by
            rcases hx with hx | hx; exacts [.inl (.inl (.inr hx)), .inl (.inr hx)]
      refine isIndepSet_union_of_areAnticomplete hAB (isIndepSet_singleton (c' 2)) ?_
      rw [areAnticomplete_singleton_right]
      rintro u ((h | h) | h) <;> exact mt (h.2 2).mp (by decide)
    have hind_D2 : G.IsIndepSet D2 := by
      have hc03 : G.IsIndepSet ({c' 0, c' 3} : Set V) := by
        rintro u (rfl | rfl) v (rfl | rfl) hne
        exacts [absurd rfl hne, mt c'.map_adj_iff.mp (by decide),
          mt c'.map_adj_iff.mp (by decide), absurd rfl hne]
      refine isIndepSet_union_of_areAnticomplete
        (indep_sub (ato_O3 hG c' 1) fun _ h ↦ .inl (.inr h)) hc03 ?_
      rintro u hu v (rfl | rfl)
      exacts [mt (hu.2 0).mp (by decide), mt (hu.2 3).mp (by decide)]
    have hcov : setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 1 ∪
        setB c' 3 ∪ setB c' 4 ∪ setX c' 0 ∪ {c' 0, c' 2, c' 3} ⊆ D1 ∪ D2 := by
      rw [hA0, hA1, hB0, hX0]
      rintro u ((((((((h | h) | h) | h) | h) | h) | h) | h) | (rfl | rfl | rfl))
      exacts [h.elim, h.elim, .inl (.inl (.inl (.inl h))), h.elim, .inr (.inl h),
        .inl (.inl (.inl (.inr h))), .inl (.inl (.inr h)), h.elim,
        .inr (.inr (.inl rfl)), .inl (.inr rfl), .inr (.inr (.inr rfl))]
    exact (colorable_induce_union_add (colorable_one_of_isIndepSet hind_D1)
      (colorable_one_of_isIndepSet hind_D2)).of_hom ⟨fun x ↦ ⟨x.1, hcov x.2⟩, id⟩
  intro c'
  let S1 : Set V := setA c' 2 ∪ setA c' 3 ∪ setB c' 2 ∪ setT c' ∪ {c' 1, c' 4}
  let S23 : Set V := setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 1 ∪
    setB c' 3 ∪ setB c' 4 ∪ setX c' 0 ∪ {c' 0, c' 2, c' 3}
  have hind_S1 : G.IsIndepSet S1 := by
    have hc14 : G.IsIndepSet ({c' 1, c' 4} : Set V) := by
      rintro u (rfl | rfl) v (rfl | rfl) hne
      exacts [absurd rfl hne, mt c'.map_adj_iff.mp (by decide),
        mt c'.map_adj_iff.mp (by decide), absurd rfl hne]
    refine isIndepSet_union_of_areAnticomplete (ato_O3 hG c' 2) hc14 ?_
    rintro u (((h | h) | h) | h) v (rfl | rfl)
    exacts [mt (h.2 1).mp (by decide), mt (h.2 4).mp (by decide),
      mt (h.2 1).mp (by decide), mt (h.2 4).mp (by decide),
      mt (h.2 1).mp (by decide), mt (h.2 4).mp (by decide), h.2 1, h.2 4]
  have hcol_S23 : (G.induce S23).Colorable 2 := by
    by_cases hB1 : (setB c' 1).Nonempty
    · exact hcol2_of_B1 c' hB1
    · by_cases hB3 : (setB c' 3).Nonempty
      · let cR := c'.comp cycleFiveReflect.toEmbedding
        have hB1R : (setB cR 1).Nonempty := by rw [setB_comp_cycleFiveReflect]; exact hB3
        have hsub : S23 ⊆ setA cR 0 ∪ setA cR 1 ∪ setA cR 4 ∪ setB cR 0 ∪ setB cR 1 ∪
            setB cR 3 ∪ setB cR 4 ∪ setX cR 0 ∪ {cR 0, cR 2, cR 3} := by
          simp only [cR, setA_comp_cycleFiveReflect, setB_comp_cycleFiveReflect,
            setX_comp_cycleFiveReflect]
          rintro u ((((((((h | h) | h) | h) | h) | h) | h) | h) | (rfl | rfl | rfl))
          exacts [.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h))))))),
            .inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))),
            .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))),
            .inl (.inl (.inr h)), .inl (.inl (.inl (.inr h))),
            .inl (.inl (.inl (.inl (.inr h)))), .inl (.inl (.inl (.inl (.inl (.inr h))))),
            .inl (.inr h), .inr (.inl rfl), .inr (.inr (.inr rfl)), .inr (.inr (.inl rfl))]
        exact (hcol2_of_B1 cR hB1R).of_hom ⟨fun x ↦ ⟨x.1, hsub x.2⟩, id⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hB1 hB3
        have hsub : S23 ⊆ setA c' 0 ∪ setA c' 1 ∪ setA c' 4 ∪ setB c' 0 ∪ setB c' 4 ∪
            setX c' 0 ∪ {c' 0, c' 2, c' 3} := by
          dsimp [S23]; rw [hB1, hB3]
          rintro u ((((((((h | h) | h) | h) | h) | h) | h) | h) | hc)
          exacts [.inl (.inl (.inl (.inl (.inl (.inl h))))),
            .inl (.inl (.inl (.inl (.inl (.inr h))))),
            .inl (.inl (.inl (.inl (.inr h)))),
            .inl (.inl (.inl (.inr h))), h.elim, h.elim,
            .inl (.inl (.inr h)), .inl (.inr h), .inr hc]
        exact (colorable_two_lem_per_L2 hG c' 0 (lem_F3claim_isIndepSet_setX hF1 c' 0)).of_hom
          ⟨fun x ↦ ⟨x.1, hsub x.2⟩, id⟩
  have hcov : unionA c' ∪ unionB c' ∪ Set.range c' ∪ setT c' ∪ setX c' 0 ⊆ S1 ∪ S23 := by
    rintro u ((((hAu | hBu) | ⟨j, rfl⟩) | hTu) | hX0)
    · obtain ⟨j, hj⟩ := mem_unionA.mp hAu; fin_cases j <;> dsimp only at hj
      exacts [.inr (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hj)))))))),
        .inr (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hj)))))))),
        .inl (.inl (.inl (.inl (.inl hj)))), .inl (.inl (.inl (.inl (.inr hj)))),
        .inr (.inl (.inl (.inl (.inl (.inl (.inl (.inr hj)))))))]
    · obtain ⟨j, hj⟩ := mem_unionB.mp hBu; fin_cases j <;> dsimp only at hj
      exacts [.inr (.inl (.inl (.inl (.inl (.inl (.inr hj)))))),
        .inr (.inl (.inl (.inl (.inl (.inr hj))))),
        .inl (.inl (.inl (.inr hj))), .inr (.inl (.inl (.inl (.inr hj)))),
        .inr (.inl (.inl (.inr hj)))]
    · fin_cases j
      exacts [.inr (.inr (.inl rfl)), .inl (.inr (.inl rfl)), .inr (.inr (.inr (.inl rfl))),
        .inr (.inr (.inr (.inr rfl))), .inl (.inr (.inr rfl))]
    · exact .inl (.inl (.inr hTu))
    · exact .inr (.inl (.inr hX0))
  exact (colorable_induce_union_add (colorable_one_of_isIndepSet hind_S1) hcol_S23).of_hom
    ⟨fun x ↦ ⟨x.1, hcov x.2⟩, id⟩

/-- In a `(P₂ + P₃, gem, F₁)`-free graph, for each `i : Fin 5`,
`χ(G[A ∪ B ∪ C ∪ T ∪ X_i]) ≤ 3`. -/
theorem claim_C5caseAiXicol (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (G.induce (unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c i)).chromaticNumber ≤ 3 := by
  simpa using (colorable_three_claim_C5caseAiXicol hG hF1 c i).chromaticNumber_le

/-- If a `(P₂ + P₃, gem)`-free graph `G` contains an induced `C₅` and is `(F₁, F₂, F₃)`-free,
then `G` is `K₄`-free (`G.CliqueFree 4`). -/
theorem cliqueFree_four_of_cycleFive_F123_free (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G)
    (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2)
    (hF3 : G.IsInducedSubgraphFree specialF3) :
    G.CliqueFree 4 := by
  classical
  intro Q hQ_nclq
  have hQ : G.IsClique (Q : Set V) := hQ_nclq.isClique
  have hQ4 : 4 ≤ Q.card := hQ_nclq.card_eq.ge
  have hQZ := claim_C5_F123_ZQ hG hF1 hF2 hF3 c hQ hQ4
  have hY_emp := lem_F3claim_Y_empty hF1 c
  have hex2 : ∃ j ℓ : Fin 5, j ≠ ℓ ∧
      ((Q : Set V) ∩ setX c j).Nonempty ∧ ((Q : Set V) ∩ setX c ℓ).Nonempty := by
    by_contra hnot2; push Not at hnot2
    by_cases hex1 : ∃ i : Fin 5, ((Q : Set V) ∩ setX c i).Nonempty
    · obtain ⟨i, hi⟩ := hex1
      have hsub : (Q : Set V) ⊆ unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c i := by
        intro u hu
        rcases mem_cycleFive_partition hG c u with
            hC | hAu | hBu | hXu | hYu | hZu | hTu
        · exact .inl (.inl (.inr hC))
        · exact .inl (.inl (.inl (.inl hAu)))
        · exact .inl (.inl (.inl (.inr hBu)))
        · obtain ⟨ℓ, hℓ⟩ := mem_unionX.mp hXu
          rcases eq_or_ne i ℓ with rfl | hne
          · exact .inr hℓ
          · exact (Set.eq_empty_iff_forall_notMem.mp (hnot2 i ℓ hne hi) u ⟨hu, hℓ⟩).elim
        · rw [hY_emp] at hYu; exact hYu.elim
        · exact (Set.eq_empty_iff_forall_notMem.mp hQZ u ⟨hu, hZu⟩).elim
        · exact .inl (.inr hTu)
      have hle := card_clique_le_of_colorable hQ hsub
        (colorable_three_claim_C5caseAiXicol hG hF1 c i)
      omega
    · push Not at hex1
      have hsub : (Q : Set V) ⊆ unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c 0 := by
        intro u hu
        rcases mem_cycleFive_partition hG c u with
            hC | hAu | hBu | hXu | hYu | hZu | hTu
        · exact .inl (.inl (.inr hC))
        · exact .inl (.inl (.inl (.inl hAu)))
        · exact .inl (.inl (.inl (.inr hBu)))
        · obtain ⟨ℓ, hℓ⟩ := mem_unionX.mp hXu
          exact (Set.eq_empty_iff_forall_notMem.mp (hex1 ℓ) u ⟨hu, hℓ⟩).elim
        · rw [hY_emp] at hYu; exact hYu.elim
        · exact (Set.eq_empty_iff_forall_notMem.mp hQZ u ⟨hu, hZu⟩).elim
        · exact .inl (.inr hTu)
      have hle := card_clique_le_of_colorable hQ hsub
        (colorable_three_claim_C5caseAiXicol hG hF1 c 0)
      omega
  obtain ⟨j, ℓ, hjℓ, hj_ne, hℓ_ne⟩ := hex2
  have hconsec : ℓ = j + 1 ∨ j = ℓ + 1 := by
    rcases fin5_ne_cases hjℓ with h | h | rfl | rfl
    · exact .inl h
    · exact .inr h
    · exfalso
      rcases claim_C5_F123_XQ hG hF1 hF2 hF3 c hQ hQ4 (j + 1) with h1 | h2
      · rw [show j + 1 + 1 = j + 2 by fin_cases j <;> decide] at h1; exact hℓ_ne.ne_empty h1
      · rw [add_sub_cancel_right] at h2; exact hj_ne.ne_empty h2
    · exfalso
      rcases claim_C5_F123_XQ hG hF1 hF2 hF3 c hQ hQ4 (ℓ + 1) with h1 | h2
      · rw [show ℓ + 1 + 1 = ℓ + 2 by fin_cases ℓ <;> decide] at h1; exact hj_ne.ne_empty h1
      · rw [add_sub_cancel_right] at h2; exact hℓ_ne.ne_empty h2
  obtain ⟨k, hk0, hk1⟩ : ∃ k : Fin 5,
      ((Q : Set V) ∩ setX (c.comp (cycleFiveRotate k).toEmbedding) 0).Nonempty ∧
      ((Q : Set V) ∩ setX (c.comp (cycleFiveRotate k).toEmbedding) 1).Nonempty := by
    rcases hconsec with rfl | rfl
    · exact ⟨j, by simpa [fin5_zero_add_b] using hj_ne, by simpa [fin5_one_add_b] using hℓ_ne⟩
    · exact ⟨ℓ, by simpa [fin5_zero_add_b] using hℓ_ne, by simpa [fin5_one_add_b] using hj_ne⟩
  let c' := c.comp (cycleFiveRotate k).toEmbedding
  obtain ⟨a, haQ, haX0⟩ := hk0
  obtain ⟨b, hbQ, hbX1⟩ := hk1
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp
    (pairwise_disjoint_cycleFivePartSet c' (by decide : CycleFivePart.partX 0 ≠ .partX 1))
    haX0 (h ▸ hbX1)
  have hab : G.Adj a b := hQ haQ hbQ hab_ne
  have hQZ' := claim_C5_F123_ZQ hG hF1 hF2 hF3 c' hQ hQ4
  have hY_emp' := lem_F3claim_Y_empty hF1 c'
  have hXB0 := (lem_F3claim_X_or_B_empty hG hF1 c' 0).resolve_left (Set.Nonempty.ne_empty ⟨a, haX0⟩)
  have hXB1 := (lem_F3claim_X_or_B_empty hG hF1 c' 1).resolve_left (Set.Nonempty.ne_empty ⟨b, hbX1⟩)
  have hno_X2 : (Q : Set V) ∩ setX c' 2 = ∅ :=
    (claim_C5_F123_XQ hG hF1 hF2 hF3 c' hQ hQ4 1).resolve_right
      (Set.nonempty_iff_ne_empty.mp ⟨a, haQ, haX0⟩)
  have hno_X3 : (Q : Set V) ∩ setX c' 3 = ∅ :=
    (claim_C5_F123_XQ hG hF1 hF2 hF3 c' hQ hQ4 2).resolve_right
      (Set.nonempty_iff_ne_empty.mp ⟨b, hbQ, hbX1⟩)
  have hno_X4 : (Q : Set V) ∩ setX c' 4 = ∅ :=
    (claim_C5_F123_XQ hG hF1 hF2 hF3 c' hQ hQ4 0).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨b, hbQ, hbX1⟩)
  let Q'' : Finset V := (Q.erase a).erase b
  have hQ''_card : 2 ≤ Q''.card := by
    have hb_er : b ∈ Q.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbQ⟩
    have h1 := Finset.card_erase_add_one hb_er
    have h2 := Finset.card_erase_add_one haQ
    dsimp [Q'']; omega
  have hQ''_clq : G.IsClique (Q'' : Set V) :=
    hQ.subset fun _ h ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have hQ''_sub : (Q'' : Set V) ⊆ setA c' 3 ∪ setT c' := by
    intro u hu
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huQ : u ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
    have hau : G.Adj a u := hQ haQ huQ hua.symm
    have hbu : G.Adj b u := hQ hbQ huQ hub.symm
    rcases mem_cycleFive_partition hG c' u with
        ⟨m, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
    · fin_cases m
      exacts [absurd hau (mt (haX0.2 0).mp (by decide)),
        absurd hbu (mt (hbX1.2 1).mp (by decide)),
        absurd hau (mt (haX0.2 2).mp (by decide)),
        absurd hau (mt (haX0.2 3).mp (by decide)),
        absurd hbu (mt (hbX1.2 4).mp (by decide))]
    · obtain ⟨m, hm⟩ := mem_unionA.mp hAu
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact absurd hau (ato_O1 hG c' 0 (.inr haX0) (.inl (.inl (.inl hm))))
      · exact absurd hbu (ato_O1 hG c' 1 (.inr hbX1) (.inl (.inl (.inl hm))))
      · exfalso
        let c'' : cycleGraph 5 ↪g G :=
          cycleFiveEmbeddingOfVertices b (c' 2) (c' 3) (c' 4) a
            ((hbX1.2 2).mpr (.inr rfl)) (c'.map_adj_iff.mpr (by decide))
            (c'.map_adj_iff.mpr (by decide)) ((haX0.2 4).mpr (.inl rfl)).symm hab
            (mt (hbX1.2 3).mp (by decide)) (mt (hbX1.2 4).mp (by decide))
            (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ mt (haX0.2 2).mp (by decide) h.symm)
            (fun h ↦ mt (haX0.2 3).mp (by decide) h.symm)
        exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
          (specialF1Embedding c'' u hau.symm hbu.symm ((hm.2 2).mpr rfl)
            (mt (hm.2 3).mp (by decide)) (mt (hm.2 4).mp (by decide)))
      · exact .inl hm
      · exfalso
        let c'' : cycleGraph 5 ↪g G :=
          cycleFiveEmbeddingOfVertices a (c' 4) (c' 3) (c' 2) b
            ((haX0.2 4).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide))
            (c'.map_adj_iff.mpr (by decide)) ((hbX1.2 2).mpr (.inr rfl)).symm hab.symm
            (mt (haX0.2 3).mp (by decide)) (mt (haX0.2 2).mp (by decide))
            (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ mt (hbX1.2 4).mp (by decide) h.symm)
            (fun h ↦ mt (hbX1.2 3).mp (by decide) h.symm)
        exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
          (specialF1Embedding c'' u hbu.symm hau.symm ((hm.2 4).mpr rfl)
            (mt (hm.2 3).mp (by decide)) (mt (hm.2 2).mp (by decide)))
    · obtain ⟨m, hm⟩ := mem_unionB.mp hBu
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hau (ato_O1 hG c' 0 (.inr haX0) (.inl (.inl (.inr hm)))),
        (Set.eq_empty_iff_forall_notMem.mp hXB0 u (.inr hm)).elim,
        (Set.eq_empty_iff_forall_notMem.mp hXB1 u (.inr hm)).elim,
        (Set.eq_empty_iff_forall_notMem.mp hXB0 u (.inl hm)).elim,
        (Set.eq_empty_iff_forall_notMem.mp hXB1 u (.inl hm)).elim]
    · obtain ⟨m, hm⟩ := mem_unionX.mp hXu
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hau (lem_F3claim_isIndepSet_setX hF1 c' 0 haX0 hm hua.symm),
        absurd hbu (lem_F3claim_isIndepSet_setX hF1 c' 1 hbX1 hm hub.symm),
        (Set.eq_empty_iff_forall_notMem.mp hno_X2 u ⟨huQ, hm⟩).elim,
        (Set.eq_empty_iff_forall_notMem.mp hno_X3 u ⟨huQ, hm⟩).elim,
        (Set.eq_empty_iff_forall_notMem.mp hno_X4 u ⟨huQ, hm⟩).elim]
    · rw [hY_emp'] at hYu; exact hYu.elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hQZ' u ⟨huQ, hZu⟩).elim
    · exact .inr hTu
  have hind_A3T : G.IsIndepSet (setA c' 3 ∪ setT c') :=
    indep_sub (ato_O3 hG c' 3) fun x hx ↦ by
      rcases hx with hx | hx; exacts [.inl (.inl (.inl hx)), .inr hx]
  have hle := card_clique_le_of_colorable hQ''_clq hQ''_sub (colorable_one_of_isIndepSet hind_A3T)
  omega

/-- If a `(P₂ + P₃, gem)`-free graph `G` contains an induced `C₅` and is `(F₁, F₂, F₃)`-free,
then `ω(G) ≤ 3`. -/
theorem cliqueNum_le_three_of_cycleFive_F123_free (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G)
    (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2)
    (hF3 : G.IsInducedSubgraphFree specialF3) :
    G.cliqueNum ≤ 3 := by
  by_contra! hgt
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  exact (cliqueFree_four_of_cycleFive_F123_free hG c hF1 hF2 hF3).mono hgt Q hQ

end LemmaC5F123Free

end Papers.arxiv_2405_17819
