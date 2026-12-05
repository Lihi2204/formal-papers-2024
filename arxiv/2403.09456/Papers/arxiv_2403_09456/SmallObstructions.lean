module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.CographApex

/-!
# Edge-Apex Cographs: Bitmask Engine, Algorithm 1, and 5-, 6-, and 7-Vertex Obstructions

Formalization of Algorithm 1 (`\label{pseudocode2}`, `main.tex:333-374`) and the 29 minimal
forbidden induced subgraphs on 5, 6, and 7 vertices (Figures `\ref{cograph_5}`, `\ref{cograph_6}`,
`\ref{cograph_7}`, `main.tex:380-528`) from Singh–Sivaraman (`arXiv:2403.09456`), under standard
Lean axioms.

## Main declarations

- **Bitmask engine**: `pairIdx`, `pairBit`, `edgePairs`, `graphToMask`, `maskAdj`, `maskToGraph`,
  `maskToGraph_adj`, `maskToGraph_graphToMask`.
- **`P₄` checker & Algorithm 1**: `quads`, `isP4Bits`, `isP4Quad`, `hasP4Mask`,
  `hasP4Mask_eq_false_iff_maskToGraph`, `hasP4Mask_eq_false_iff_isCograph`, `hasP4MaskAvoiding`,
  `isEdgeApexMask`, `isEdgeApexMask_eq_true_iff_maskToGraph`, `isEdgeApexMask_eq_true_iff`,
  `isEdgeApexMinusVertexMask`, `isMinForbiddenMask`, `isMinForbiddenMask_eq_true_iff_maskToGraph`,
  `isMinForbiddenMask_eq_true_iff`, `isAlgOneObstructionMask`, `findEdgeApexCographObstructions`,
  `findEdgeApexCographObstructions_spec`.
- **Catalog graphs**: `graphOfEdges`, `figFive1`–`figSeven9`, `IsCatalog567Graph`,
  `figFive1_iso_cycleGraph_five`–`figSeven8_iso_cycleGraph_seven`,
  `isForbiddenInducedSubgraph_figFive1`–`figSeven9`, `IsCatalog567Graph.isForbiddenInducedSubgraph`,
  pairwise non-isomorphism theorems, and `findEdgeApexCographObstructions_catalog_eq`.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Bitmask Representation of Finite Simple Graphs -/

section BitmaskGraph

/-- Symmetric bit-position index for an unordered pair `{i, j}` on `n` vertices. -/
@[expose] def pairIdx (n i j : ℕ) : ℕ := min i j * n + max i j
lemma pairIdx_def (n i j : ℕ) : pairIdx n i j = min i j * n + max i j := rfl

/-- Single-bit mask for an unordered pair `{i, j}` (`0` on the diagonal `i = j`). -/
@[expose] def pairBit (n i j : ℕ) : ℕ := if i = j then 0 else 1 <<< pairIdx n i j
lemma pairBit_def (n i j : ℕ) : pairBit n i j = if i = j then 0 else 1 <<< pairIdx n i j := rfl

private lemma pairIdx_comm (n i j : ℕ) : pairIdx n i j = pairIdx n j i := by
  simp only [pairIdx, min_comm, max_comm]

private lemma sym2_min_max {n : ℕ} (i j : Fin n) :
    s(⟨min i.1 j.1, min_lt_of_left_lt i.2⟩, ⟨max i.1 j.1, max_lt i.2 j.2⟩) = s(i, j) := by
  rcases le_total i.1 j.1 with h | h <;> simp [h, Sym2.eq_swap]

private lemma pairIdx_eq_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} :
    pairIdx n i₁.1 j₁.1 = pairIdx n i₂.1 j₂.1 ↔ s(i₁, j₁) = s(i₂, j₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl)
    (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact pairIdx_comm _ _ _)⟩
  have hb₁ := max_lt i₁.2 j₁.2; have hb₂ := max_lt i₂.2 j₂.2; have hn := Nat.zero_lt_of_lt hb₁
  have ha := congrArg (· / n) h; have hb := congrArg (· % n) h; dsimp only [pairIdx] at ha hb
  rw [mul_comm _ n, mul_comm (min i₂.1 j₂.1) n, Nat.mul_add_div hn, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, add_zero, add_zero] at ha
  simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hb₁,
    Nat.mod_eq_of_lt hb₂] at hb
  rw [← sym2_min_max i₁ j₁, ← sym2_min_max i₂ j₂]
  exact congrArg₂ (fun x y : Fin n ↦ s(x, y)) (Fin.ext ha) (Fin.ext hb)

/-- Canonical list of ordered pairs `(i, j)` with `i < j` on `Fin n`. -/
@[expose] def edgePairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦ ((List.finRange n).filter (i < ·)).map (i, ·)

private lemma mem_edgePairs_iff {n : ℕ} {p : Fin n × Fin n} : p ∈ edgePairs n ↔ p.1 < p.2 := by
  simp only [edgePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, hab, heq⟩ ↦ heq ▸ hab, fun h ↦ ⟨p.1, p.2, h, rfl⟩⟩

/-- Encode a decidable simple graph on `Fin n` as a `ℕ` bitmask over `edgePairs n`. -/
@[expose] def graphToMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (edgePairs n).foldl
    (fun acc p ↦ if G.Adj p.1 p.2 then acc ||| pairBit n p.1.1 p.2.1 else acc) 0

lemma graphToMask_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphToMask G = (edgePairs n).foldl
      (fun acc p ↦ if G.Adj p.1 p.2 then acc ||| pairBit n p.1.1 p.2.1 else acc) 0 := rfl

private lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (m = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]

private lemma testBit_foldl_pairBit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 < p.2) (init k : ℕ) :
    (L.foldl (fun acc p ↦ if G.Adj p.1 p.2 then acc ||| pairBit n p.1.1 p.2.1 else acc)
      init).testBit k =
      (init.testBit k || L.any fun p ↦ decide (G.Adj p.1 p.2 ∧ pairIdx n p.1.1 p.2.1 = k)) := by
  induction L generalizing init with
  | nil => simp
  | cons p t ih =>
    have hpb : pairBit n p.1.1 p.2.1 = 1 <<< pairIdx n p.1.1 p.2.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) (hL p (by simp)).ne
    rw [List.foldl_cons, ih (fun q hq ↦ hL q (by simp [hq])), List.any_cons]
    by_cases hadj : G.Adj p.1 p.2
    · simp [hadj, hpb, Nat.testBit_or, -Nat.testBit_shiftLeft, testBit_one_shiftLeft, Bool.or_assoc]
    · simp [hadj]

private lemma testBit_graphToMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hne : i ≠ j) :
    (graphToMask G).testBit (pairIdx n i.1 j.1) = true ↔ G.Adj i j := by
  dsimp only [graphToMask]; rw [testBit_foldl_pairBit G _ (fun _ ↦ mem_edgePairs_iff.mp)]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, decide_eq_true_eq,
    mem_edgePairs_iff, pairIdx_eq_iff]
  refine ⟨fun ⟨p, _, hadj, hsym⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2; exacts [hadj, hadj.symm]
  · rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨(i, j), h, hadj, rfl⟩, ⟨(j, i), h, hadj.symm, Sym2.eq_swap⟩]

/-- Boolean adjacency predicate induced by bitmask `m` on `Fin n`. -/
@[expose] def maskAdj (n m : ℕ) (i j : Fin n) : Bool :=
  i != j && m.testBit (pairIdx n i.1 j.1)

/-- Simple graph on `Fin n` decoded from bitmask `m`. -/
@[expose] def maskToGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := maskAdj n m i j = true
  symm := ⟨fun _ _ h ↦ by
    simp only [maskAdj, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
    exact ⟨Ne.symm h.1, by simpa only [pairIdx_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ by simp [maskAdj] at h⟩

/-- Computable decidability of `(maskToGraph n m).Adj`. -/
instance instDecidableRelMaskToGraphAdj (n m : ℕ) : DecidableRel (maskToGraph n m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (maskAdj n m i j = true))

@[simp] theorem maskToGraph_adj (n m : ℕ) (i j : Fin n) :
    (maskToGraph n m).Adj i j ↔ i ≠ j ∧ m.testBit (pairIdx n i.1 j.1) = true := by
  change maskAdj n m i j = true ↔ _; simp [maskAdj]

@[simp] theorem maskToGraph_graphToMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maskToGraph n (graphToMask G) = G := by
  ext i j; simp only [maskToGraph_adj]
  exact ⟨fun ⟨hne, ht⟩ ↦ (testBit_graphToMask G hne).mp ht,
    fun h ↦ ⟨h.ne, (testBit_graphToMask G h.ne).mpr h⟩⟩

private lemma maskToGraph_xor_pairBit {n m : ℕ} {u v : Fin n} (huv : u < v)
    (hm : m.testBit (pairIdx n u.1 v.1) = true) :
    maskToGraph n (m ^^^ pairBit n u.1 v.1) = (maskToGraph n m).deleteEdges {s(u, v)} := by
  ext i j; simp only [maskToGraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
  have hpb : pairBit n u.1 v.1 = 1 <<< pairIdx n u.1 v.1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) huv.ne
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_and, Nat.testBit_xor, hpb, testBit_one_shiftLeft]
    by_cases heq : s(i, j) = s(u, v)
    · have pidx := (pairIdx_eq_iff.mpr heq).symm; simp [heq, ← pidx, hm]
    · have pidx : pairIdx n u.1 v.1 ≠ pairIdx n i.1 j.1 := fun h ↦ heq (pairIdx_eq_iff.mp h.symm)
      simp [heq, pidx]

end BitmaskGraph

/-! ### 2. Sorted 4-Tuples and Fast `P₄`-Free Cograph Checker -/

section FastP4Checker

/-- Canonical list of sorted 4-tuples `(a, b, c, d)` with `a < b < c < d` in `Fin n`. -/
@[expose] def quads (n : ℕ) : List (Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦ ((List.finRange n).filter (a < ·)).flatMap fun b ↦
    ((List.finRange n).filter (b < ·)).flatMap fun c ↦
      ((List.finRange n).filter (c < ·)).map fun d ↦ (a, b, c, d)

private lemma mem_quads_iff {n : ℕ} {q : Fin n × Fin n × Fin n × Fin n} :
    q ∈ quads n ↔ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  simp only [quads, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, hab, _, hbc, _, hcd, heq⟩ ↦ heq ▸ ⟨hab, hbc, hcd⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨q.1, q.2.1, h1, q.2.2.1, h2, q.2.2.2, h3, rfl⟩⟩

/-- Fast degree/edge-count characterization of an induced `P₄` on 4 vertices from 6 edge bits:
a 4-vertex simple graph is isomorphic to `P₄` iff it has 3 edges and all vertex degrees lie in
`{1, 2}`. -/
@[expose] def isP4Bits (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let ec := e01.toNat + e02.toNat + e03.toNat + e12.toNat + e13.toNat + e23.toNat
  let d0 := e01.toNat + e02.toNat + e03.toNat; let d1 := e01.toNat + e12.toNat + e13.toNat
  let d2 := e02.toNat + e12.toNat + e23.toNat; let d3 := e03.toNat + e13.toNat + e23.toNat
  ec == 3 && (d0 == 1 || d0 == 2) && (d1 == 1 || d1 == 2) &&
    (d2 == 1 || d2 == 2) && (d3 == 1 || d3 == 2)

/-- Check whether a sorted 4-tuple `q = (a, b, c, d)` induces a `P₄` in bitmask `m`. -/
@[expose] def isP4Quad (n m : ℕ) (q : Fin n × Fin n × Fin n × Fin n) : Bool :=
  isP4Bits
    (m.testBit (pairIdx n q.1.1 q.2.1.1)) (m.testBit (pairIdx n q.1.1 q.2.2.1.1))
    (m.testBit (pairIdx n q.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.1.1 q.2.2.1.1))
    (m.testBit (pairIdx n q.2.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.2.1.1 q.2.2.2.1))

/-- Fast bitmask `P₄`-detection predicate over sorted 4-tuples `quads n`. -/
@[expose] def hasP4Mask (n m : ℕ) : Bool := (quads n).any (isP4Quad n m)

private def adj4 (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  if i == j then false else
    let a := min i j; let b := max i j
    if a == 0 && b == 1 then e01 else if a == 0 && b == 2 then e02
    else if a == 0 && b == 3 then e03 else if a == 1 && b == 2 then e12
    else if a == 1 && b == 3 then e13 else e23

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,3,0,2), (2,0,1,3), (2,1,0,3)]

private def isP4Order4 (e01 e02 e03 e12 e13 e23 : Bool)
    (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let f := adj4 e01 e02 e03 e12 e13 e23
  f q.1 q.2.1 && f q.2.1 q.2.2.1 && f q.2.2.1 q.2.2.2 &&
    !f q.1 q.2.2.1 && !f q.1 q.2.2.2 && !f q.2.1 q.2.2.2

private lemma isP4Bits_eq_any_perms4 (e01 e02 e03 e12 e13 e23 : Bool) :
    isP4Bits e01 e02 e03 e12 e13 e23 = perms4.any (isP4Order4 e01 e02 e03 e12 e13 e23) := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> rfl

private lemma mem_perms4_of_distinct_of_lt {i j k l : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjl : j ≠ l)
    (hlt : i < l) : (i, j, k, l) ∈ perms4 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases k <;> try exact absurd rfl hjk
  all_goals try exact absurd rfl hik
  all_goals fin_cases l <;> try exact absurd rfl hkl
  all_goals try exact absurd rfl hil
  all_goals try exact absurd rfl hjl
  all_goals first | exact absurd hlt (by decide) | decide

private def quadVerts {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) : Fin 4 → Fin n
  | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2.1 | 3 => q.2.2.2

private lemma quad_adj_eq_adj4 {n m : ℕ} {q : Fin n × Fin n × Fin n × Fin n}
    (hq : q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) (i j : Fin 4) :
    maskAdj n m (quadVerts q i) (quadVerts q j) = adj4
      (m.testBit (pairIdx n q.1.1 q.2.1.1)) (m.testBit (pairIdx n q.1.1 q.2.2.1.1))
      (m.testBit (pairIdx n q.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.1.1 q.2.2.1.1))
      (m.testBit (pairIdx n q.2.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.2.1.1 q.2.2.2.1))
      i j := by
  have h01 := hq.1.ne; have h02 := (hq.1.trans hq.2.1).ne
  have h03 := (hq.1.trans (hq.2.1.trans hq.2.2)).ne
  have h12 := hq.2.1.ne; have h13 := (hq.2.1.trans hq.2.2).ne; have h23 := hq.2.2.ne
  fin_cases i <;> fin_cases j <;> simp [quadVerts, maskAdj, adj4, h01, h02, h03, h12, h13, h23,
    h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, pairIdx_comm]

private abbrev IsP4Tuple {V : Type*} (G : SimpleGraph V) (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

private lemma isP4Quad_eq_true_iff {n m : ℕ} {q : Fin n × Fin n × Fin n × Fin n}
    (hq : q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) :
    isP4Quad n m q = true ↔ ∃ a b c d : Fin 4, IsP4Tuple (maskToGraph n m)
      (quadVerts q a) (quadVerts q b) (quadVerts q c) (quadVerts q d) := by
  have hadj (x y : Fin 4) : (maskToGraph n m).Adj (quadVerts q x) (quadVerts q y) ↔
      adj4 (m.testBit (pairIdx n q.1.1 q.2.1.1)) (m.testBit (pairIdx n q.1.1 q.2.2.1.1))
        (m.testBit (pairIdx n q.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.1.1 q.2.2.1.1))
        (m.testBit (pairIdx n q.2.1.1 q.2.2.2.1)) (m.testBit (pairIdx n q.2.2.1.1 q.2.2.2.1))
        x y = true := by rw [← quad_adj_eq_adj4 hq x y]; rfl
  dsimp only [isP4Quad, IsP4Tuple]; rw [isP4Bits_eq_any_perms4, List.any_eq_true]
  refine ⟨fun ⟨p, _, hp⟩ ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, ?_⟩,
    fun ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩ ↦ ?_⟩
  · simp only [isP4Order4, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      ← hadj] at hp
    rcases hp with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have had : a ≠ d := fun h ↦ by cases h; exact hnac hcd.symm
    rcases lt_or_gt_of_ne had with hlt | hlt
    · refine ⟨(a, b, c, d), mem_perms4_of_distinct_of_lt (fun h ↦ hab.ne (congrArg _ h))
        (fun h ↦ hbc.ne (congrArg _ h)) (fun h ↦ hcd.ne (congrArg _ h))
        (fun h ↦ by cases h; exact hnad hcd) had (fun h ↦ by cases h; exact hnad hab) hlt, ?_⟩
      simpa only [isP4Order4, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        ← hadj] using ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hnac⟩, hnad⟩, hnbd⟩
    · refine ⟨(d, c, b, a), mem_perms4_of_distinct_of_lt (fun h ↦ hcd.symm.ne (congrArg _ h))
        (fun h ↦ hbc.symm.ne (congrArg _ h)) (fun h ↦ hab.symm.ne (congrArg _ h))
        (fun h ↦ by cases h; exact hnad hab) had.symm (fun h ↦ by cases h; exact hnad hcd) hlt, ?_⟩
      simpa only [isP4Order4, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        ← hadj] using ⟨⟨⟨⟨⟨hcd.symm, hbc.symm⟩, hab.symm⟩, mt Adj.symm hnbd⟩,
          mt Adj.symm hnad⟩, mt Adj.symm hnac⟩

private lemma exists_quad_of_four_p4 {n m : ℕ} {a b c d : Fin n}
    (hp4 : IsP4Tuple (maskToGraph n m) a b c d) :
    ∃ q ∈ quads n, isP4Quad n m q = true ∧
      q.1 ∈ ({a, b, c, d} : Set (Fin n)) ∧ q.2.1 ∈ ({a, b, c, d} : Set (Fin n)) ∧
      q.2.2.1 ∈ ({a, b, c, d} : Set (Fin n)) ∧ q.2.2.2 ∈ ({a, b, c, d} : Set (Fin n)) := by
  rcases hp4 with ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
  have had : a ≠ d := fun h ↦ hnac (h ▸ hcd.symm); have hbd : b ≠ d := fun h ↦ hnad (h ▸ hab)
  let S : Finset (Fin n) := {a, b, c, d}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd.ne]), Finset.card_singleton]
  let f := S.orderEmbOfFin hcard; let q : Fin n × Fin n × Fin n × Fin n := (f 0, f 1, f 2, f 3)
  have hqlt : q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 :=
    ⟨f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide)⟩
  have hmem (x : Fin n) (hx : x ∈ (S : Set (Fin n))) : ∃ i : Fin 4, quadVerts q i = x := by
    rw [← Finset.range_orderEmbOfFin S hcard] at hx
    obtain ⟨i, rfl⟩ := hx; exact ⟨i, by fin_cases i <;> rfl⟩
  have hq (i : Fin 4) : f i ∈ ({a, b, c, d} : Set (Fin n)) := by
    simpa [S] using Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem S hcard i)
  obtain ⟨ia, hia⟩ := hmem a (by simp [S]); obtain ⟨ib, hib⟩ := hmem b (by simp [S])
  obtain ⟨ic, hic⟩ := hmem c (by simp [S]); obtain ⟨id', hid⟩ := hmem d (by simp [S])
  refine ⟨q, mem_quads_iff.mpr hqlt, (isP4Quad_eq_true_iff hqlt).mpr ⟨ia, ib, ic, id', ?_⟩,
    hq 0, hq 1, hq 2, hq 3⟩
  simpa only [IsP4Tuple, hia, hib, hic, hid] using ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩

private lemma hasP4Mask_eq_true_iff_exists_four (n m : ℕ) :
    hasP4Mask n m = true ↔ ∃ a b c d : Fin n, IsP4Tuple (maskToGraph n m) a b c d := by
  dsimp only [hasP4Mask]; rw [List.any_eq_true]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ let ⟨_, _, _, _, h⟩ :=
      (isP4Quad_eq_true_iff (mem_quads_iff.mp hq)).mp hqp; ⟨_, _, _, _, h⟩,
    fun ⟨_, _, _, _, h⟩ ↦ let ⟨q, hq, hqp, _⟩ := exists_quad_of_four_p4 h; ⟨q, hq, hqp⟩⟩

/-- `hasP4Mask n m = false` if and only if `maskToGraph n m` is a cograph. -/
theorem hasP4Mask_eq_false_iff_maskToGraph (n m : ℕ) :
    hasP4Mask n m = false ↔ (maskToGraph n m).IsCograph := by
  rw [Bool.eq_false_iff, ne_eq, hasP4Mask_eq_true_iff_exists_four, isCograph_iff_forall_four]
  dsimp only [IsP4Tuple]; push Not; rfl

/-- `hasP4Mask n (graphToMask G) = false` if and only if `G` is a cograph. -/
theorem hasP4Mask_eq_false_iff_isCograph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    hasP4Mask n (graphToMask G) = false ↔ G.IsCograph := by
  rw [hasP4Mask_eq_false_iff_maskToGraph, maskToGraph_graphToMask]

end FastP4Checker

/-! ### 3. Edge-Apex, Vertex Deletion, Minimality, and Algorithm 1 -/

section EdgeApexAndAlgorithmOne

/-- Fast bitmask check for `P₄`-containment avoiding vertex `v` (`G.induce {v}ᶜ`). -/
@[expose] def hasP4MaskAvoiding (n m : ℕ) (v : Fin n) : Bool :=
  (quads n).any fun q ↦ q.1 != v && q.2.1 != v && q.2.2.1 != v && q.2.2.2 != v && isP4Quad n m q

/-- Fast bitmask check for `IsEdgeApexCograph (maskToGraph n m)`. -/
@[expose] def isEdgeApexMask (n m : ℕ) : Bool :=
  !hasP4Mask n m || (edgePairs n).any fun p ↦
    m.testBit (pairIdx n p.1.1 p.2.1) && !hasP4Mask n (m ^^^ pairBit n p.1.1 p.2.1)

/-- Fast bitmask check for `IsEdgeApexCograph ((maskToGraph n m).induce {v}ᶜ)`. -/
@[expose] def isEdgeApexMinusVertexMask (n m : ℕ) (v : Fin n) : Bool :=
  !hasP4MaskAvoiding n m v || (edgePairs n).any fun p ↦
    p.1 != v && p.2 != v && m.testBit (pairIdx n p.1.1 p.2.1) &&
      !hasP4MaskAvoiding n (m ^^^ pairBit n p.1.1 p.2.1) v

/-- Fast bitmask check for `IsForbiddenInducedSubgraph (EdgeApexClass CographClass)`. -/
@[expose] def isMinForbiddenMask (n m : ℕ) : Bool :=
  !isEdgeApexMask n m && (List.finRange n).all (isEdgeApexMinusVertexMask n m)

private lemma hasP4MaskAvoiding_eq_true_iff_exists_four (n m : ℕ) (v : Fin n) :
    hasP4MaskAvoiding n m v = true ↔
      ∃ a b c d : ({v}ᶜ : Set (Fin n)), IsP4Tuple ((maskToGraph n m).induce {v}ᶜ) a b c d := by
  dsimp only [hasP4MaskAvoiding]; rw [List.any_eq_true]
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩ ↦ ?_⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hqp
    rcases hqp with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hquad⟩
    obtain ⟨i, j, k, l, h⟩ := (isP4Quad_eq_true_iff (mem_quads_iff.mp hq)).mp hquad
    let g : Fin 4 → ({v}ᶜ : Set (Fin n)) := fun
      | 0 => ⟨q.1, h1⟩ | 1 => ⟨q.2.1, h2⟩ | 2 => ⟨q.2.2.1, h3⟩ | 3 => ⟨q.2.2.2, h4⟩
    have hg (r : Fin 4) : (g r).1 = quadVerts q r := by fin_cases r <;> rfl
    refine ⟨g i, g j, g k, g l, ?_⟩; simpa only [IsP4Tuple, induce_adj, hg] using h
  · obtain ⟨q, hq, hqp, h1, h2, h3, h4⟩ := exists_quad_of_four_p4 (a := a.1) (b := b.1)
      (c := c.1) (d := d.1) ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    have hnv {x : Fin n} (hx : x ∈ ({a.1, b.1, c.1, d.1} : Set (Fin n))) : x ≠ v := by
      rcases hx with rfl | rfl | rfl | rfl; exacts [a.2, b.2, c.2, d.2]
    refine ⟨q, hq, ?_⟩; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨hnv h1, hnv h2⟩, hnv h3⟩, hnv h4⟩, hqp⟩

private lemma hasP4MaskAvoiding_eq_false_iff (n m : ℕ) (v : Fin n) :
    hasP4MaskAvoiding n m v = false ↔ ((maskToGraph n m).induce {v}ᶜ).IsCograph := by
  rw [Bool.eq_false_iff, ne_eq, hasP4MaskAvoiding_eq_true_iff_exists_four,
    isCograph_iff_forall_four]
  dsimp only [IsP4Tuple]; push Not; rfl

private lemma edgePair_of_adj {n m : ℕ} {u v : Fin n} (hadj : (maskToGraph n m).Adj u v) :
    ∃ p ∈ edgePairs n, p.1 < p.2 ∧ m.testBit (pairIdx n p.1.1 p.2.1) = true ∧
      (p.1 = u ∧ p.2 = v ∨ p.1 = v ∧ p.2 = u) ∧ s(p.1, p.2) = s(u, v) := by
  rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
  · exact ⟨(u, v), mem_edgePairs_iff.mpr hlt, hlt,
      ((maskToGraph_adj n m u v).mp hadj).2, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(v, u), mem_edgePairs_iff.mpr hlt, hlt,
      ((maskToGraph_adj n m v u).mp hadj.symm).2, Or.inr ⟨rfl, rfl⟩, Sym2.eq_swap⟩

/-- `isEdgeApexMask n m = true` iff `maskToGraph n m` is an edge-apex cograph. -/
theorem isEdgeApexMask_eq_true_iff_maskToGraph (n m : ℕ) :
    isEdgeApexMask n m = true ↔ IsEdgeApexCograph (maskToGraph n m) := by
  rw [isEdgeApexCograph_iff_or_exists_adj]; dsimp only [isEdgeApexMask]
  rw [Bool.or_eq_true, Bool.not_eq_true', hasP4Mask_eq_false_iff_maskToGraph, List.any_eq_true]
  refine or_congr_right ⟨fun ⟨p, hp, hbp⟩ ↦ ?_, fun ⟨_, _, hadj, hdel⟩ ↦ ?_⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbp; have hlt := mem_edgePairs_iff.mp hp
    refine ⟨p.1, p.2, (maskToGraph_adj n m p.1 p.2).mpr ⟨hlt.ne, hbp.1⟩, ?_⟩
    rw [← maskToGraph_xor_pairBit hlt hbp.1]
    exact (hasP4Mask_eq_false_iff_maskToGraph n _).mp hbp.2
  · obtain ⟨p, hp, hlt, hm, _, hsym⟩ := edgePair_of_adj hadj
    refine ⟨p, hp, ?_⟩; simp only [Bool.and_eq_true, Bool.not_eq_true']; refine ⟨hm, ?_⟩
    rwa [hasP4Mask_eq_false_iff_maskToGraph, maskToGraph_xor_pairBit hlt hm, hsym]

/-- `isEdgeApexMask n (graphToMask G) = true` iff `G` is an edge-apex cograph. -/
theorem isEdgeApexMask_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    isEdgeApexMask n (graphToMask G) = true ↔ IsEdgeApexCograph G := by
  rw [isEdgeApexMask_eq_true_iff_maskToGraph, maskToGraph_graphToMask]

/-- `isEdgeApexMinusVertexMask n m v = true` iff `(maskToGraph n m).induce {v}ᶜ` is edge-apex. -/
theorem isEdgeApexMinusVertexMask_eq_true_iff (n m : ℕ) (v : Fin n) :
    isEdgeApexMinusVertexMask n m v = true ↔
      IsEdgeApexCograph ((maskToGraph n m).induce {v}ᶜ) := by
  rw [isEdgeApexCograph_iff_or_exists_adj]; dsimp only [isEdgeApexMinusVertexMask]
  rw [Bool.or_eq_true, Bool.not_eq_true', hasP4MaskAvoiding_eq_false_iff, List.any_eq_true]
  refine or_congr_right ⟨fun ⟨p, hp, hbp⟩ ↦ ?_, fun ⟨x, y, hadj, hdel⟩ ↦ ?_⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hbp
    rcases hbp with ⟨⟨⟨h1, h2⟩, hm⟩, hnp4⟩; have hlt := mem_edgePairs_iff.mp hp
    refine ⟨⟨p.1, h1⟩, ⟨p.2, h2⟩, (maskToGraph_adj n m p.1 p.2).mpr ⟨hlt.ne, hm⟩, ?_⟩
    rw [← (maskToGraph n m).induce_deleteEdges_singleton_of_mem h1 h2,
      ← maskToGraph_xor_pairBit hlt hm]
    exact (hasP4MaskAvoiding_eq_false_iff n _ v).mp hnp4
  · obtain ⟨p, hp, hlt, hm, hxy, hsym⟩ := edgePair_of_adj (u := x.1) (v := y.1) hadj
    have hpv : p.1 ≠ v ∧ p.2 ≠ v := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [⟨h1 ▸ x.2, h2 ▸ y.2⟩, ⟨h1 ▸ y.2, h2 ▸ x.2⟩]
    refine ⟨p, hp, ?_⟩; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    refine ⟨⟨⟨hpv.1, hpv.2⟩, hm⟩, ?_⟩
    rwa [hasP4MaskAvoiding_eq_false_iff, maskToGraph_xor_pairBit hlt hm, hsym,
      (maskToGraph n m).induce_deleteEdges_singleton_of_mem x.2 y.2]

/-- `isMinForbiddenMask n m = true` iff `maskToGraph n m` is a minimal forbidden induced subgraph
for `EdgeApexClass CographClass`. -/
theorem isMinForbiddenMask_eq_true_iff_maskToGraph (n m : ℕ) :
    isMinForbiddenMask n m = true ↔
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph n m) := by
  rw [isForbiddenInducedSubgraph_iff_induce_compl_singleton
    isHereditaryGraphClass_edgeApexClass_cographClass, isMinForbiddenMask]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies,
    edgeApexClass_cographClass_iff]
  rw [← isEdgeApexMask_eq_true_iff_maskToGraph]
  exact and_congr (by simp) (forall_congr' fun v ↦ isEdgeApexMinusVertexMask_eq_true_iff n m v)

/-- `isMinForbiddenMask n (graphToMask G) = true` iff `G` is a minimal forbidden induced subgraph
for `EdgeApexClass CographClass`. -/
theorem isMinForbiddenMask_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    isMinForbiddenMask n (graphToMask G) = true ↔
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G := by
  rw [isMinForbiddenMask_eq_true_iff_maskToGraph, maskToGraph_graphToMask]

/-- Algorithm 1 (`\label{pseudocode2}`, lines 333–374) acceptance test on bitmask `m` of order `n`:
`m` is not a cograph, every single-edge deletion `m - e` is not a cograph, and every
single-vertex deletion `m - v` is an edge-apex cograph. -/
@[expose] def isAlgOneObstructionMask (n m : ℕ) : Bool :=
  hasP4Mask n m &&
    ((edgePairs n).filter fun p ↦ m.testBit (pairIdx n p.1.1 p.2.1)).all
      (fun p ↦ hasP4Mask n (m ^^^ pairBit n p.1.1 p.2.1)) &&
    (List.finRange n).all (isEdgeApexMinusVertexMask n m)

private lemma isAlgOneObstructionMask_eq_isMinForbiddenMask (n m : ℕ) :
    isAlgOneObstructionMask n m = isMinForbiddenMask n m := by
  apply Bool.eq_iff_iff.mpr
  simp only [isAlgOneObstructionMask, isMinForbiddenMask, isEdgeApexMask, Bool.and_eq_true,
    Bool.not_or, Bool.not_not, Bool.not_eq_true', List.all_eq_true, List.mem_filter,
    List.mem_finRange, true_implies, List.any_eq_true, not_exists, not_and, Bool.eq_false_iff,
    ne_eq]
  cases hasP4Mask n m <;> simp

/-- Algorithm 1 (`\label{pseudocode2}`, lines 333–374): filters a list `L` of `n`-vertex graph
bitmasks to all minimal forbidden induced subgraphs for `EdgeApexClass CographClass`. -/
@[expose] def findEdgeApexCographObstructions (n : ℕ) (L : List ℕ) : List ℕ :=
  L.filter (isAlgOneObstructionMask n)

/-- Correctness specification of Algorithm 1 (`findEdgeApexCographObstructions`). -/
theorem findEdgeApexCographObstructions_spec (n : ℕ) (L : List ℕ) (m : ℕ) :
    m ∈ findEdgeApexCographObstructions n L ↔
      m ∈ L ∧ IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph n m) := by
  simp only [findEdgeApexCographObstructions, List.mem_filter,
    isAlgOneObstructionMask_eq_isMinForbiddenMask, isMinForbiddenMask_eq_true_iff_maskToGraph]

end EdgeApexAndAlgorithmOne

/-! ### 4. The 29 Explicit Minimal Obstructions of Figures 1–3 (`n = 5, 6, 7`) -/

section CatalogGraphs

/-- Construct a simple graph on `Fin n` from a list of edge endpoints `es`. -/
@[expose] def graphOfEdges (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of `(graphOfEdges n es).Adj`. -/
instance instDecidableRelGraphOfEdgesAdj (n : ℕ) (es : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges n es).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)))

@[simp] theorem graphOfEdges_adj (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) :
    (graphOfEdges n es).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := Iff.rfl

/-- Figure `\ref{cograph_5}` (1/2): the 5-cycle $C_5$. -/
abbrev figFive1 : SimpleGraph (Fin 5) := graphOfEdges 5 [(0,1),(1,2),(2,3),(3,4),(4,0)]
/-- Figure `\ref{cograph_5}` (2/2): $C_5 + e$ (a 5-cycle with one chord). -/
abbrev figFive2 : SimpleGraph (Fin 5) := graphOfEdges 5 [(0,1),(1,2),(2,3),(3,4),(4,0),(1,4)]
/-- Figure `\ref{cograph_6}` (1/18): $C_4$ with two leaves at the same vertex. -/
abbrev figSix1 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,4),(1,2),(2,3),(2,4),(2,5)]
/-- Figure `\ref{cograph_6}` (2/18): $C_4$ with two leaves at opposite vertices. -/
abbrev figSix2 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(2,3),(2,4)]
/-- Figure `\ref{cograph_6}` (3/18): spider $S_{2,2,1}$ (5 edges, `[1,1,1,2,2,3]`). -/
abbrev figSix3 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(2,3)]
/-- Figure `\ref{cograph_6}` (4/18): $C_4$ with two leaves at adjacent vertices. -/
abbrev figSix4 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,4),(1,2),(1,5),(2,3),(2,4)]
/-- Figure `\ref{cograph_6}` (5/18): net graph ($K_3 \circ K_2$, triangle with 3 leaves). -/
abbrev figSix5 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(1,2),(1,4),(2,3),(2,4),(4,5)]
/-- Figure `\ref{cograph_6}` (6/18): $C_4$ and $K_3$ sharing one vertex. -/
abbrev figSix6 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(1,5),(2,3),(3,4)]
/-- Figure `\ref{cograph_6}` (7/18): diamond with two leaves at one degree-2 vertex. -/
abbrev figSix7 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,4),(1,2),(1,4),(2,3),(2,4),(2,5)]
/-- Figure `\ref{cograph_6}` (8/18): 8-edge obstruction (`[1,2,2,3,4,4]`). -/
abbrev figSix8 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5)]
/-- Figure `\ref{cograph_6}` (9/18): the 6-cycle $C_6$. -/
abbrev figSix9 : SimpleGraph (Fin 6) := graphOfEdges 6 [(0,1),(0,5),(1,2),(2,3),(3,4),(4,5)]
/-- Figure `\ref{cograph_6}` (10/18): domino (two $C_4$'s sharing an edge). -/
abbrev figSix10 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(2,3),(2,5),(3,4)]
/-- Figure `\ref{cograph_6}` (11/18): diamond with one leaf at each of its two non-adjacent
vertices. -/
abbrev figSix11 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(1,4),(2,3),(2,4)]
/-- Figure `\ref{cograph_6}` (12/18): 8-edge obstruction (`[1,2,3,3,3,4]`). -/
abbrev figSix12 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(1,4),(1,5),(2,3),(2,4)]
/-- Figure `\ref{cograph_6}` (13/18): 9-edge obstruction (`[2,2,3,3,4,4]`, 3 triangles). -/
abbrev figSix13 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(4,5)]
/-- Figure `\ref{cograph_6}` (14/18): 9-edge obstruction (`[2,2,2,4,4,4]`, 4 triangles). -/
abbrev figSix14 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4)]
/-- Figure `\ref{cograph_6}` (15/18): diamond and $K_3$ sharing one vertex. -/
abbrev figSix15 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4)]
/-- Figure `\ref{cograph_6}` (16/18): 9-edge obstruction (`[2,2,3,3,4,4]`, 4 triangles). -/
abbrev figSix16 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4)]
/-- Figure `\ref{cograph_6}` (17/18): $K_4$ with two degree-2 ears. -/
abbrev figSix17 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]
/-- Figure `\ref{cograph_6}` (18/18): $K_{3,3} - e$ (8 edges, `[2,2,3,3,3,3]`). -/
abbrev figSix18 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,5),(1,2),(1,4),(2,3),(2,5),(3,4),(4,5)]
/-- Figure `\ref{cograph_7}` (1/9): 7-edge obstruction (`[1,1,1,1,2,4,4]`). -/
abbrev figSeven1 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(1,2),(1,4),(1,6),(2,3),(2,4),(2,5)]
/-- Figure `\ref{cograph_7}` (2/9): 8-edge obstruction (`[1,1,2,2,2,4,4]`). -/
abbrev figSeven2 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(2,5)]
/-- Figure `\ref{cograph_7}` (3/9): 8-edge obstruction (`[1,1,2,2,3,3,4]`). -/
abbrev figSeven3 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,5),(0,6),(1,2),(1,4),(1,5),(2,3),(2,4)]
/-- Figure `\ref{cograph_7}` (4/9): the 7-vertex path $P_7$. -/
abbrev figSeven4 : SimpleGraph (Fin 7) := graphOfEdges 7 [(0,1),(0,6),(1,2),(2,3),(3,4),(4,5)]
/-- Figure `\ref{cograph_7}` (5/9): 7-edge obstruction (`[1,1,2,2,2,3,3]`). -/
abbrev figSeven5 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,6),(1,2),(1,5),(2,3),(2,5),(3,4)]
/-- Figure `\ref{cograph_7}` (6/9): 9-edge obstruction (`[1,2,2,2,3,3,5]`). -/
abbrev figSeven6 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,4),(0,6),(1,2),(1,4),(1,5),(1,6),(2,3),(4,5)]
/-- Figure `\ref{cograph_7}` (7/9): 9-edge obstruction (`[2,2,2,2,2,4,4]`). -/
abbrev figSeven7 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,6),(1,2),(1,5),(1,6),(2,3),(2,4),(2,5),(3,4)]
/-- Figure `\ref{cograph_7}` (8/9): the 7-cycle $C_7$. -/
abbrev figSeven8 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,6),(1,2),(2,3),(3,5),(4,5),(4,6)]
/-- Figure `\ref{cograph_7}` (9/9): 12-edge obstruction (`[1,3,3,4,4,4,5]`). -/
abbrev figSeven9 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(2,5),(2,6),(4,5)]

/-- Ordered list of the two 5-vertex catalog graphs (Figure `\ref{cograph_5}`). -/
@[expose] def catalog5Graphs : List (SimpleGraph (Fin 5)) := [figFive1, figFive2]

/-- Ordered list of the eighteen 6-vertex catalog graphs (Figure `\ref{cograph_6}`). -/
@[expose] def catalog6Graphs : List (SimpleGraph (Fin 6)) :=
  [figSix1, figSix2, figSix3, figSix4, figSix5, figSix6, figSix7, figSix8, figSix9,
   figSix10, figSix11, figSix12, figSix13, figSix14, figSix15, figSix16, figSix17, figSix18]

/-- Ordered list of the nine 7-vertex catalog graphs (Figure `\ref{cograph_7}`). -/
@[expose] def catalog7Graphs : List (SimpleGraph (Fin 7)) :=
  [figSeven1, figSeven2, figSeven3, figSeven4, figSeven5,
   figSeven6, figSeven7, figSeven8, figSeven9]

/-- Disjunction identifying any simple graph `G` isomorphic to one of the 29 catalog graphs in
Figures `\ref{cograph_5}`, `\ref{cograph_6}`, and `\ref{cograph_7}`. -/
def IsCatalog567Graph {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g figFive1) ∨ Nonempty (G ≃g figFive2) ∨ Nonempty (G ≃g figSix1) ∨
  Nonempty (G ≃g figSix2) ∨ Nonempty (G ≃g figSix3) ∨ Nonempty (G ≃g figSix4) ∨
  Nonempty (G ≃g figSix5) ∨ Nonempty (G ≃g figSix6) ∨ Nonempty (G ≃g figSix7) ∨
  Nonempty (G ≃g figSix8) ∨ Nonempty (G ≃g figSix9) ∨ Nonempty (G ≃g figSix10) ∨
  Nonempty (G ≃g figSix11) ∨ Nonempty (G ≃g figSix12) ∨ Nonempty (G ≃g figSix13) ∨
  Nonempty (G ≃g figSix14) ∨ Nonempty (G ≃g figSix15) ∨ Nonempty (G ≃g figSix16) ∨
  Nonempty (G ≃g figSix17) ∨ Nonempty (G ≃g figSix18) ∨ Nonempty (G ≃g figSeven1) ∨
  Nonempty (G ≃g figSeven2) ∨ Nonempty (G ≃g figSeven3) ∨ Nonempty (G ≃g figSeven4) ∨
  Nonempty (G ≃g figSeven5) ∨ Nonempty (G ≃g figSeven6) ∨ Nonempty (G ≃g figSeven7) ∨
  Nonempty (G ≃g figSeven8) ∨ Nonempty (G ≃g figSeven9)

lemma isCatalog567Graph_def {V : Type} (G : SimpleGraph V) :
    IsCatalog567Graph G ↔
      Nonempty (G ≃g figFive1) ∨ Nonempty (G ≃g figFive2) ∨ Nonempty (G ≃g figSix1) ∨
      Nonempty (G ≃g figSix2) ∨ Nonempty (G ≃g figSix3) ∨ Nonempty (G ≃g figSix4) ∨
      Nonempty (G ≃g figSix5) ∨ Nonempty (G ≃g figSix6) ∨ Nonempty (G ≃g figSix7) ∨
      Nonempty (G ≃g figSix8) ∨ Nonempty (G ≃g figSix9) ∨ Nonempty (G ≃g figSix10) ∨
      Nonempty (G ≃g figSix11) ∨ Nonempty (G ≃g figSix12) ∨ Nonempty (G ≃g figSix13) ∨
      Nonempty (G ≃g figSix14) ∨ Nonempty (G ≃g figSix15) ∨ Nonempty (G ≃g figSix16) ∨
      Nonempty (G ≃g figSix17) ∨ Nonempty (G ≃g figSix18) ∨ Nonempty (G ≃g figSeven1) ∨
      Nonempty (G ≃g figSeven2) ∨ Nonempty (G ≃g figSeven3) ∨ Nonempty (G ≃g figSeven4) ∨
      Nonempty (G ≃g figSeven5) ∨ Nonempty (G ≃g figSeven6) ∨ Nonempty (G ≃g figSeven7) ∨
      Nonempty (G ≃g figSeven8) ∨ Nonempty (G ≃g figSeven9) := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsCatalog567Graph`. -/
theorem isCatalog567Graph_iso_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCatalog567Graph G ↔ IsCatalog567Graph H := by
  have h {n : ℕ} (K : SimpleGraph (Fin n)) : Nonempty (G ≃g K) ↔ Nonempty (H ≃g K) :=
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  simp only [isCatalog567Graph_def, h]

/-- `figFive1` is isomorphic to `cycleGraph 5`. -/
theorem figFive1_iso_cycleGraph_five : Nonempty (figFive1 ≃g cycleGraph 5) :=
  ⟨⟨Equiv.refl (Fin 5), fun {u v} ↦ by revert u v; decide⟩⟩
/-- `figSix9` is isomorphic to `cycleGraph 6`. -/
theorem figSix9_iso_cycleGraph_six : Nonempty (figSix9 ≃g cycleGraph 6) :=
  ⟨⟨Equiv.refl (Fin 6), fun {u v} ↦ by revert u v; decide⟩⟩
/-- `figSeven4` is isomorphic to `pathGraph 7`. -/
theorem figSeven4_iso_pathGraph_seven : Nonempty (figSeven4 ≃g pathGraph 7) :=
  ⟨⟨Equiv.addRight (1 : Fin 7), fun {u v} ↦ by revert u v; decide⟩⟩
/-- `figSeven8` is isomorphic to `cycleGraph 7`. -/
theorem figSeven8_iso_cycleGraph_seven : Nonempty (figSeven8 ≃g cycleGraph 7) :=
  ⟨⟨Equiv.swap (4 : Fin 7) 5, fun {u v} ↦ by revert u v; decide⟩⟩

end CatalogGraphs

/-! ### 5. Minimal-Obstruction Verification and Pairwise Non-Isomorphism -/

section VerificationAndDistinction

theorem isForbiddenInducedSubgraph_figFive1 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figFive1 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figFive2 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figFive2 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix1 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix1 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix2 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix2 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix3 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix3 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix4 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix4 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix5 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix5 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix6 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix6 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix7 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix7 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix8 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix8 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix9 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix9 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix10 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix10 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix11 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix11 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix12 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix12 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix13 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix13 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix14 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix14 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix15 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix15 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix16 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix16 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix17 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix17 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSix18 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSix18 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven1 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven1 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven2 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven2 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven3 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven3 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven4 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven4 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven5 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven5 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven6 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven6 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven7 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven7 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven8 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven8 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)
theorem isForbiddenInducedSubgraph_figSeven9 : IsForbiddenInducedSubgraph
    (EdgeApexClass CographClass) figSeven9 := (isMinForbiddenMask_eq_true_iff _).mp (by decide)

/-- Every graph satisfying `IsCatalog567Graph` is a minimal forbidden induced subgraph for
`EdgeApexClass CographClass`. -/
theorem IsCatalog567Graph.isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsCatalog567Graph G) : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G := by
  have tr {n : ℕ} {H : SimpleGraph (Fin n)}
      (hH : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) H) (h : Nonempty (G ≃g H)) :
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G :=
    let ⟨e⟩ := h
    (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass
      |>.isForbiddenInducedSubgraph_iff e).mpr hH
  rcases hG with h51 | h52 | h61 | h62 | h63 | h64 | h65 | h66 | h67 | h68 | h69 | h610 | h611 |
      h612 | h613 | h614 | h615 | h616 | h617 | h618 | h71 | h72 | h73 | h74 | h75 | h76 | h77 |
      h78 | h79
  exacts [
    tr isForbiddenInducedSubgraph_figFive1 h51, tr isForbiddenInducedSubgraph_figFive2 h52,
    tr isForbiddenInducedSubgraph_figSix1 h61, tr isForbiddenInducedSubgraph_figSix2 h62,
    tr isForbiddenInducedSubgraph_figSix3 h63, tr isForbiddenInducedSubgraph_figSix4 h64,
    tr isForbiddenInducedSubgraph_figSix5 h65, tr isForbiddenInducedSubgraph_figSix6 h66,
    tr isForbiddenInducedSubgraph_figSix7 h67, tr isForbiddenInducedSubgraph_figSix8 h68,
    tr isForbiddenInducedSubgraph_figSix9 h69, tr isForbiddenInducedSubgraph_figSix10 h610,
    tr isForbiddenInducedSubgraph_figSix11 h611, tr isForbiddenInducedSubgraph_figSix12 h612,
    tr isForbiddenInducedSubgraph_figSix13 h613, tr isForbiddenInducedSubgraph_figSix14 h614,
    tr isForbiddenInducedSubgraph_figSix15 h615, tr isForbiddenInducedSubgraph_figSix16 h616,
    tr isForbiddenInducedSubgraph_figSix17 h617, tr isForbiddenInducedSubgraph_figSix18 h618,
    tr isForbiddenInducedSubgraph_figSeven1 h71, tr isForbiddenInducedSubgraph_figSeven2 h72,
    tr isForbiddenInducedSubgraph_figSeven3 h73, tr isForbiddenInducedSubgraph_figSeven4 h74,
    tr isForbiddenInducedSubgraph_figSeven5 h75, tr isForbiddenInducedSubgraph_figSeven6 h76,
    tr isForbiddenInducedSubgraph_figSeven7 h77, tr isForbiddenInducedSubgraph_figSeven8 h78,
    tr isForbiddenInducedSubgraph_figSeven9 h79]

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys
private def sortNat : List ℕ → List ℕ | [] => [] | x :: xs => insNat x (sortNat xs)

private lemma insNat_perm (x : ℕ) (l : List ℕ) : (insNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    dsimp [insNat]; split_ifs
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with | nil => exact .refl _ | cons x _ ih => exact (insNat_perm x _).trans (ih.cons x)

private lemma insNat_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insNat x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insNat]
  | cons y ys ih =>
    dsimp [insNat]; split_ifs with h
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ h)
        (fun hz' ↦ h.trans ((List.pairwise_cons.mp hl).1 z hz')), hl⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rcases List.mem_cons.mp ((insNat_perm x ys).mem_iff.mp hz) with rfl | hmem
      · exact Nat.le_of_not_ge h
      · exact (List.pairwise_cons.mp hl).1 z hmem

private lemma sortNat_pairwise (l : List ℕ) : (sortNat l).Pairwise (· ≤ ·) := by
  induction l with | nil => simp [sortNat] | cons x _ ih => exact insNat_pairwise x ih

private def sumFin {n : ℕ} (f : Fin n → ℕ) : ℕ := ((List.finRange n).map f).sum

private lemma perm_map_finRange {n : ℕ} (e : Fin n ≃ Fin n) :
    ((List.finRange n).map e).Perm (List.finRange n) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective) (List.nodup_finRange n)]
  intro a; simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm a, e.apply_symm_apply a⟩⟩

private lemma sumFin_equiv {n : ℕ} (e : Fin n ≃ Fin n) (f : Fin n → ℕ) :
    sumFin (fun i ↦ f (e i)) = sumFin f := by
  simpa only [sumFin, List.map_map, Function.comp_def] using ((perm_map_finRange e).map f).sum_eq

private def maskDeg (n m : ℕ) (i : Fin n) : ℕ :=
  sumFin fun j ↦ if maskAdj n m i j then 1 else 0

private def maskVertexCode (n m : ℕ) (i : Fin n) : ℕ :=
  maskDeg n m i * 10000 +
    (sumFin fun j ↦ if maskAdj n m i j then maskDeg n m j else 0) * 100 +
    sumFin fun j ↦ sumFin fun k ↦
      if maskAdj n m i j && maskAdj n m i k && maskAdj n m j k then 1 else 0

private def maskSignature (n m : ℕ) : List ℕ :=
  sortNat ((List.finRange n).map (maskVertexCode n m))

private lemma maskAdj_iso_eq {n m₁ m₂ : ℕ} (e : maskToGraph n m₁ ≃g maskToGraph n m₂)
    (i j : Fin n) : maskAdj n m₂ (e.toEquiv i) (e.toEquiv j) = maskAdj n m₁ i j :=
  Bool.eq_iff_iff.mpr (e.map_rel_iff : (maskToGraph n m₂).Adj (e i) (e j) ↔ _)

private lemma maskDeg_iso {n m₁ m₂ : ℕ} (e : maskToGraph n m₁ ≃g maskToGraph n m₂) (i : Fin n) :
    maskDeg n m₂ (e.toEquiv i) = maskDeg n m₁ i := by
  rw [maskDeg, ← sumFin_equiv e.toEquiv]; dsimp only [maskDeg]
  exact congrArg sumFin (funext fun j ↦ by simp only [maskAdj_iso_eq e])

private lemma maskVertexCode_iso {n m₁ m₂ : ℕ} (e : maskToGraph n m₁ ≃g maskToGraph n m₂)
    (i : Fin n) : maskVertexCode n m₂ (e.toEquiv i) = maskVertexCode n m₁ i := by
  dsimp only [maskVertexCode]; rw [maskDeg_iso e i]
  have h1 : (sumFin fun j ↦ if maskAdj n m₂ (e.toEquiv i) j then maskDeg n m₂ j else 0) =
      sumFin fun j ↦ if maskAdj n m₁ i j then maskDeg n m₁ j else 0 := by
    rw [← sumFin_equiv e.toEquiv]
    exact congrArg sumFin (funext fun j ↦ by simp only [maskAdj_iso_eq e, maskDeg_iso e])
  have h2 : (sumFin fun j ↦ sumFin fun k ↦
      if maskAdj n m₂ (e.toEquiv i) j && maskAdj n m₂ (e.toEquiv i) k && maskAdj n m₂ j k
      then 1 else 0) =
      sumFin fun j ↦ sumFin fun k ↦
        if maskAdj n m₁ i j && maskAdj n m₁ i k && maskAdj n m₁ j k then 1 else 0 := by
    rw [← sumFin_equiv e.toEquiv]; refine congrArg sumFin (funext fun j ↦ ?_)
    rw [← sumFin_equiv e.toEquiv]
    exact congrArg sumFin (funext fun k ↦ by simp only [maskAdj_iso_eq e])
  rw [h1, h2]

private lemma maskSignature_eq_of_iso {n m₁ m₂ : ℕ} (e : maskToGraph n m₁ ≃g maskToGraph n m₂) :
    maskSignature n m₁ = maskSignature n m₂ := by
  dsimp only [maskSignature]
  have hvc : maskVertexCode n m₁ = fun i ↦ maskVertexCode n m₂ (e.toEquiv i) :=
    funext fun i ↦ (maskVertexCode_iso e i).symm
  have hperm : ((List.finRange n).map (maskVertexCode n m₁)).Perm
      ((List.finRange n).map (maskVertexCode n m₂)) := by
    rw [hvc]; simpa only [List.map_map, Function.comp_def] using
      (perm_map_finRange e.toEquiv).map (maskVertexCode n m₂)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
    (sortNat_pairwise _) (sortNat_pairwise _)
    ((sortNat_perm _).trans (hperm.trans (sortNat_perm _).symm))

private lemma pairwise_not_iso_of_masks {n : ℕ} {L : List (SimpleGraph (Fin n))} {M : List ℕ}
    (hLM : L = M.map (maskToGraph n)) (hnod : (M.map (maskSignature n)).Nodup) :
    L.Pairwise (fun G H ↦ IsEmpty (G ≃g H)) := by
  subst hLM
  have hp := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnod)
  rw [List.pairwise_map]; exact hp.imp fun hne ↦ ⟨fun e ↦ hne (maskSignature_eq_of_iso e)⟩

/-- Bitmasks of the two 5-vertex catalog obstructions (`figFive1`, `figFive2`). -/
@[expose] def catalog5Masks : List ℕ := [graphToMask figFive1, graphToMask figFive2]
/-- Bitmasks of the eighteen 6-vertex catalog obstructions (`figSix1`–`figSix18`). -/
@[expose] def catalog6Masks : List ℕ :=
  [graphToMask figSix1, graphToMask figSix2, graphToMask figSix3, graphToMask figSix4,
   graphToMask figSix5, graphToMask figSix6, graphToMask figSix7, graphToMask figSix8,
   graphToMask figSix9, graphToMask figSix10, graphToMask figSix11, graphToMask figSix12,
   graphToMask figSix13, graphToMask figSix14, graphToMask figSix15, graphToMask figSix16,
   graphToMask figSix17, graphToMask figSix18]
/-- Bitmasks of the nine 7-vertex catalog obstructions (`figSeven1`–`figSeven9`). -/
@[expose] def catalog7Masks : List ℕ :=
  [graphToMask figSeven1, graphToMask figSeven2, graphToMask figSeven3, graphToMask figSeven4,
   graphToMask figSeven5, graphToMask figSeven6, graphToMask figSeven7, graphToMask figSeven8,
   graphToMask figSeven9]

/-- The two 5-vertex graphs of Figure `\ref{cograph_5}` are pairwise non-isomorphic. -/
theorem catalog5Graphs_pairwise_not_iso :
    catalog5Graphs.Pairwise (fun G H ↦ IsEmpty (G ≃g H)) :=
  pairwise_not_iso_of_masks (M := catalog5Masks) (by simp [catalog5Graphs, catalog5Masks])
    (by decide)

/-- The eighteen 6-vertex graphs of Figure `\ref{cograph_6}` are pairwise non-isomorphic. -/
theorem catalog6Graphs_pairwise_not_iso :
    catalog6Graphs.Pairwise (fun G H ↦ IsEmpty (G ≃g H)) :=
  pairwise_not_iso_of_masks (M := catalog6Masks) (by simp [catalog6Graphs, catalog6Masks])
    (by decide)

/-- The nine 7-vertex graphs of Figure `\ref{cograph_7}` are pairwise non-isomorphic. -/
theorem catalog7Graphs_pairwise_not_iso :
    catalog7Graphs.Pairwise (fun G H ↦ IsEmpty (G ≃g H)) :=
  pairwise_not_iso_of_masks (M := catalog7Masks) (by simp [catalog7Graphs, catalog7Masks])
    (by decide)

/-- Algorithm 1 recovers all 29 catalog graphs across orders 5, 6, and 7. -/
theorem findEdgeApexCographObstructions_catalog_eq :
    findEdgeApexCographObstructions 5 catalog5Masks = catalog5Masks ∧
      findEdgeApexCographObstructions 6 catalog6Masks = catalog6Masks ∧
      findEdgeApexCographObstructions 7 catalog7Masks = catalog7Masks := by
  refine ⟨by decide, by decide, by decide⟩

end VerificationAndDistinction

end Papers.arxiv_2403_09456
