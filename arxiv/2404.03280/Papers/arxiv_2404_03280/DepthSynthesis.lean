module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2404_03280.CountSynthesis

/-!
# DepthSynthesis (Algorithm 2): Low Entangling-Depth Pauli Network Synthesis

This module formalizes Section 4 (`DepthSynthesis`, Algorithm 2, `main.tex:394-438`) of
Timothée Goubault de Brugière and Simon Martiel, *Faster and shorter synthesis of Hamiltonian
simulation circuits* (`arXiv:2404.03280`).

## Main definitions

* `Papers.arxiv_2404_03280.scoreGraphMatrix`: symmetric `n × n` weighted adjacency matrix
  `A[i, j] = max_{D ∈ 𝒟} Score(M, D, i, j)` (`main.tex:421-425`).
* `Papers.arxiv_2404_03280.IsStepMatching`, `IsValidMatching`, `matchingWeight`,
  `IsMaxWeightMatching`: disjoint positive-score chunk layers and maximum-weight matchings.
* `Papers.arxiv_2404_03280.matchingSubgraph`: bridge to Mathlib's
  `SimpleGraph.Subgraph.IsMatching` on `(⊤ : SimpleGraph (Fin n))`.
* `Papers.arxiv_2404_03280.solveMaxWeightMatching`: computable exact maximum-weight matching
  solver for positive-score chunk pairs.
* `Papers.arxiv_2404_03280.depthSynthesisLayersWith` / `depthSynthesisLayers`: Algorithm 2
  producing a sequence of depth-1 parallel entangling layers, parameterized by any positive-weight
  matching solver and concretely instantiated with `solveMaxWeightMatching`.
* `Papers.arxiv_2404_03280.depthSynthesis` / `depthSynthesisNoS`: emitted Clifford circuits.

## Main results

* `Papers.arxiv_2404_03280.matchingSubgraph_isMatching`: every `IsStepMatching` defines a
  genuine `SimpleGraph.Subgraph.IsMatching` on the complete graph `K_n`.
* `Papers.arxiv_2404_03280.solveMaxWeightMatching_isMaxWeight`: exact optimality and
  non-emptiness whenever any operator has support size `≥ 2`.
* `Papers.arxiv_2404_03280.disjoint_chunkSteps_applyVec_comm`: disjoint chunks in a matching
  layer commute symplectically (genuine depth-1 parallel layer).
* `Papers.arxiv_2404_03280.order_statistic_lex_lt`: pure order-statistic lexicographic decrease
  theorem establishing unconditional termination of Algorithm 2 for ANY positive-weight matching
  solver.
* `Papers.arxiv_2404_03280.depthSynthesisNoS_isPauliNetwork` and
  `Papers.arxiv_2404_03280.depthSynthesisNoS_isElementaryCircuit`: soundness on `{CNOT, H, √X}`.
* `Papers.arxiv_2404_03280.graphBuildWork_le`: `O(n² m)` per-iteration graph construction cost
  (`main.tex:437`).
* `Papers.arxiv_2404_03280.depthSynthesis_witness_n4`: concrete `n = 4` witness exhibiting a
  genuine 2-edge parallel matching layer.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum

/-! ### Disjoint chunk layers (matchings) and bridge to `SimpleGraph.Subgraph.IsMatching` -/

/-- Two chunk steps act on disjoint qubit pairs. -/
@[expose] def ChunkStep.Disjoint {n : ℕ} (s₁ s₂ : ChunkStep n) : Prop :=
  s₁.ctrl ≠ s₂.ctrl ∧ s₁.ctrl ≠ s₂.targ ∧ s₁.targ ≠ s₂.ctrl ∧ s₁.targ ≠ s₂.targ

instance {n : ℕ} (s₁ s₂ : ChunkStep n) : Decidable (s₁.Disjoint s₂) := by
  unfold ChunkStep.Disjoint
  infer_instance

theorem ChunkStep.Disjoint.symm {n : ℕ} {s₁ s₂ : ChunkStep n} (h : s₁.Disjoint s₂) :
    s₂.Disjoint s₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- A list of chunk steps is a **matching** (depth-1 entangling layer) if all pairs of distinct
steps act on pairwise disjoint qubit pairs (`main.tex:397, 404`). -/
def IsStepMatching {n : ℕ} (L : List (ChunkStep n)) : Prop :=
  L.Pairwise ChunkStep.Disjoint

theorem isStepMatching_nil (n : ℕ) : IsStepMatching ([] : List (ChunkStep n)) :=
  List.Pairwise.nil

theorem isStepMatching_cons {n : ℕ} {s : ChunkStep n} {L : List (ChunkStep n)} :
    IsStepMatching (s :: L) ↔ (∀ t ∈ L, s.Disjoint t) ∧ IsStepMatching L :=
  List.pairwise_cons

/-- A **valid positive-weight matching** on table `M`: pairwise disjoint chunk steps, each with
strictly positive `score`. -/
def IsValidMatching {n : ℕ} (M : List (PauliVec n)) (L : List (ChunkStep n)) : Prop :=
  IsStepMatching L ∧ ∀ s ∈ L, 0 < s.scoreOn M

/-- Total positive weight of a matching layer on table `M`. -/
@[expose] def matchingWeight {n : ℕ} (M : List (PauliVec n)) (L : List (ChunkStep n)) : ℕ :=
  (L.map fun s => (s.scoreOn M).toNat).sum

@[simp]
theorem matchingWeight_nil {n : ℕ} (M : List (PauliVec n)) : matchingWeight M [] = 0 := by rfl

@[simp]
theorem matchingWeight_cons {n : ℕ} (M : List (PauliVec n)) (s : ChunkStep n)
    (L : List (ChunkStep n)) :
    matchingWeight M (s :: L) = (s.scoreOn M).toNat + matchingWeight M L := by rfl

/-- A matching `L` is a **maximum-weight matching** on `M` if it is valid and maximizes
`matchingWeight M` among all valid matchings. -/
def IsMaxWeightMatching {n : ℕ} (M : List (PauliVec n)) (L : List (ChunkStep n)) : Prop :=
  IsValidMatching M L ∧ ∀ L' : List (ChunkStep n), IsValidMatching M L' →
    matchingWeight M L' ≤ matchingWeight M L

theorem IsMaxWeightMatching.isValid {n : ℕ} {M : List (PauliVec n)} {L : List (ChunkStep n)}
    (h : IsMaxWeightMatching M L) : IsValidMatching M L := h.1

/-- Subgraph of the complete graph `(⊤ : SimpleGraph (Fin n))` spanned by a step matching `L`. -/
def matchingSubgraph {n : ℕ} (L : List (ChunkStep n)) : (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := { q : Fin n | ∃ s ∈ L, q = s.ctrl ∨ q = s.targ }
  Adj u v := ∃ s ∈ L, (u = s.ctrl ∧ v = s.targ) ∨ (u = s.targ ∧ v = s.ctrl)
  adj_sub {u v} h := by
    obtain ⟨s, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact s.ne
    · exact s.ne.symm
  edge_vert {u v} h := by
    obtain ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  symm := ⟨fun {u v} h => by
    obtain ⟨s, hs, h1 | h2⟩ := h
    · exact ⟨s, hs, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨s, hs, Or.inl ⟨h2.2, h2.1⟩⟩⟩

/-- **Bridge to Mathlib `SimpleGraph.Subgraph.IsMatching`**: every `IsStepMatching L` induces a
genuine graph-theoretic matching on `(⊤ : SimpleGraph (Fin n))`. -/
theorem matchingSubgraph_isMatching {n : ℕ} {L : List (ChunkStep n)} (hL : IsStepMatching L) :
    (matchingSubgraph L).IsMatching := by
  have huniq : ∀ s₁ ∈ L, ∀ s₂ ∈ L,
      (s₁.ctrl = s₂.ctrl ∨ s₁.ctrl = s₂.targ ∨ s₁.targ = s₂.ctrl ∨ s₁.targ = s₂.targ) →
      s₁ = s₂ := by
    induction L with
    | nil => intro s₁ hs₁; simp at hs₁
    | cons a rest ih =>
      rw [isStepMatching_cons] at hL
      intro s₁ hs₁ s₂ hs₂ hshare
      rcases List.mem_cons.mp hs₁ with rfl | hs₁' <;> rcases List.mem_cons.mp hs₂ with rfl | hs₂'
      · rfl
      · exfalso
        have hd := hL.1 s₂ hs₂'
        rcases hshare with h | h | h | h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
      · exfalso
        have hd := (hL.1 s₁ hs₁').symm
        rcases hshare with h | h | h | h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
      · exact ih hL.2 s₁ hs₁' s₂ hs₂' hshare
  intro v hv
  obtain ⟨s, hs, rfl | rfl⟩ := hv
  · refine ⟨s.targ, ⟨s, hs, Or.inl ⟨rfl, rfl⟩⟩, fun w hw => ?_⟩
    obtain ⟨t, ht, ⟨hc, rfl⟩ | ⟨htg, rfl⟩⟩ := hw
    · have hst := huniq s hs t ht (Or.inl hc)
      subst hst; rfl
    · have hst := huniq s hs t ht (Or.inr (Or.inl htg))
      subst hst; exact absurd htg s.ne
  · refine ⟨s.ctrl, ⟨s, hs, Or.inr ⟨rfl, rfl⟩⟩, fun w hw => ?_⟩
    obtain ⟨t, ht, ⟨hc, rfl⟩ | ⟨htg, rfl⟩⟩ := hw
    · have hst := huniq s hs t ht (Or.inr (Or.inr (Or.inl hc)))
      subst hst; exact absurd hc s.ne.symm
    · have hst := huniq s hs t ht (Or.inr (Or.inr (Or.inr htg)))
      subst hst; rfl

/-- Disjoint chunk steps commute symplectically (depth-1 parallel layer property). -/
theorem disjoint_chunkSteps_applyVec_comm {n : ℕ} {s₁ s₂ : ChunkStep n} (h : s₁.Disjoint s₂)
    (v : PauliVec n) :
    s₁.applyVec (s₂.applyVec v) = s₂.applyVec (s₁.applyVec v) := by
  have h1_pres_2 := s₁.applyVec_local_congr
    (s₂.applyVec_ne h.1 h.2.1 v).1 (s₂.applyVec_ne h.1 h.2.1 v).2
    (s₂.applyVec_ne h.2.2.1 h.2.2.2 v).1 (s₂.applyVec_ne h.2.2.1 h.2.2.2 v).2
  have h2_pres_1 := s₂.applyVec_local_congr
    (s₁.applyVec_ne h.1.symm h.2.2.1.symm v).1 (s₁.applyVec_ne h.1.symm h.2.2.1.symm v).2
    (s₁.applyVec_ne h.2.1.symm h.2.2.2.symm v).1 (s₁.applyVec_ne h.2.1.symm h.2.2.2.symm v).2
  ext k
  · by_cases hk1c : k = s₁.ctrl
    · subst hk1c
      rw [h1_pres_2.1, (s₂.applyVec_ne h.1 h.2.1 (s₁.applyVec v)).1]
    · by_cases hk1t : k = s₁.targ
      · subst hk1t
        rw [h1_pres_2.2.2.1, (s₂.applyVec_ne h.2.2.1 h.2.2.2 (s₁.applyVec v)).1]
      · by_cases hk2c : k = s₂.ctrl
        · subst hk2c
          rw [(s₁.applyVec_ne hk1c hk1t (s₂.applyVec v)).1, h2_pres_1.1]
        · by_cases hk2t : k = s₂.targ
          · subst hk2t
            rw [(s₁.applyVec_ne hk1c hk1t (s₂.applyVec v)).1, h2_pres_1.2.2.1]
          · rw [(s₁.applyVec_ne hk1c hk1t _).1, (s₂.applyVec_ne hk2c hk2t _).1,
              (s₂.applyVec_ne hk2c hk2t _).1, (s₁.applyVec_ne hk1c hk1t _).1]
  · by_cases hk1c : k = s₁.ctrl
    · subst hk1c
      rw [h1_pres_2.2.1, (s₂.applyVec_ne h.1 h.2.1 (s₁.applyVec v)).2]
    · by_cases hk1t : k = s₁.targ
      · subst hk1t
        rw [h1_pres_2.2.2.2, (s₂.applyVec_ne h.2.2.1 h.2.2.2 (s₁.applyVec v)).2]
      · by_cases hk2c : k = s₂.ctrl
        · subst hk2c
          rw [(s₁.applyVec_ne hk1c hk1t (s₂.applyVec v)).2, h2_pres_1.2.1]
        · by_cases hk2t : k = s₂.targ
          · subst hk2t
            rw [(s₁.applyVec_ne hk1c hk1t (s₂.applyVec v)).2, h2_pres_1.2.2.2]
          · rw [(s₁.applyVec_ne hk1c hk1t _).2, (s₂.applyVec_ne hk2c hk2t _).2,
              (s₂.applyVec_ne hk2c hk2t _).2, (s₁.applyVec_ne hk1c hk1t _).2]

/-! ### Weighted complete graph `A[i, j]` and exact maximum-weight matching solver -/

/-- All 18 oriented chunk steps on an unordered pair `{i, j}` (`i ≠ j`): both directions `(i, j)`
and `(j, i)` over `𝒟` (`main.tex:399`). -/
@[expose] def pairCandidates {n : ℕ} (i j : Fin n) (hij : i ≠ j) : List (ChunkStep n) :=
  (Chunk.all.map fun d => ChunkStep.mk d i j hij) ++
    (Chunk.all.map fun d => ChunkStep.mk d j i hij.symm)

/-- Best chunk step (and direction) on an unordered pair `{i, j}` (`main.tex:399, 423`). -/
@[expose] def bestPairStep {n : ℕ} (M : List (PauliVec n)) (i j : Fin n) (hij : i ≠ j) :
    ChunkStep n :=
  argmaxStep M ⟨⟨.id, .id⟩, i, j, hij⟩ (pairCandidates i j hij)

private theorem argmaxStep_of_all {n : ℕ} (M : List (PauliVec n)) (P : ChunkStep n → Prop)
    (best : ChunkStep n) (rest : List (ChunkStep n)) (hb : P best) (hr : ∀ s ∈ rest, P s) :
    P (argmaxStep M best rest) := by
  rcases (argmaxStep_mem_and_ge M best rest).1 with heq | hmem
  · rw [heq]; exact hb
  · exact hr _ hmem

theorem bestPairStep_spec {n : ℕ} (M : List (PauliVec n)) (i j : Fin n) (hij : i ≠ j) :
    let s := bestPairStep M i j hij
    ((s.ctrl = i ∧ s.targ = j) ∨ (s.ctrl = j ∧ s.targ = i)) ∧
      ∀ (d : Chunk),
        score M d i j hij ≤ s.scoreOn M ∧ score M d j i hij.symm ≤ s.scoreOn M := by
  dsimp only [bestPairStep]
  generalize hcands : pairCandidates i j hij = cands
  have harg := argmaxStep_mem_and_ge M ⟨⟨.id, .id⟩, i, j, hij⟩ cands
  constructor
  · refine argmaxStep_of_all M
      (fun t => (t.ctrl = i ∧ t.targ = j) ∨ (t.ctrl = j ∧ t.targ = i))
      ⟨⟨.id, .id⟩, i, j, hij⟩ cands (Or.inl ⟨rfl, rfl⟩) fun t ht => ?_
    rw [← hcands, pairCandidates, List.mem_append] at ht
    rcases ht with h1 | h2
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h1
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h2
      exact Or.inr ⟨rfl, rfl⟩
  · intro d
    have h1 : ChunkStep.mk d i j hij ∈ cands :=
      hcands ▸ List.mem_append_left _ (List.mem_map.mpr ⟨d, Chunk.mem_all d, rfl⟩)
    have h2 : ChunkStep.mk d j i hij.symm ∈ cands :=
      hcands ▸ List.mem_append_right _ (List.mem_map.mpr ⟨d, Chunk.mem_all d, rfl⟩)
    exact ⟨harg.2.2 ⟨d, i, j, hij⟩ h1, harg.2.2 ⟨d, j, i, hij.symm⟩ h2⟩

/-- Symmetric `n × n` weighted adjacency matrix `A` of the complete graph (`main.tex:421-425`). -/
@[expose] def scoreGraphMatrix {n : ℕ} (M : List (PauliVec n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j =>
    if hlt : i < j then
      ((bestPairStep M i j (ne_of_lt hlt)).scoreOn M).toNat
    else if hgt : j < i then
      ((bestPairStep M j i (ne_of_lt hgt)).scoreOn M).toNat
    else
      0

theorem scoreGraphMatrix_symm {n : ℕ} (M : List (PauliVec n)) (i j : Fin n) :
    scoreGraphMatrix M j i = scoreGraphMatrix M i j := by
  simp only [scoreGraphMatrix]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot : ¬(j < i) := not_lt_of_ge (le_of_lt hlt)
    simp [hlt, hnot]
  · simp
  · have hnot : ¬(i < j) := not_lt_of_ge (le_of_lt hgt)
    simp [hgt, hnot]

theorem scoreGraphMatrix_diag {n : ℕ} (M : List (PauliVec n)) (i : Fin n) :
    scoreGraphMatrix M i i = 0 := by
  simp [scoreGraphMatrix]

/-- All unordered qubit pairs `i < j` whose best chunk step has strictly positive score. -/
@[expose] def positivePairSteps {n : ℕ} (M : List (PauliVec n)) : List (ChunkStep n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i < j then
        let s := bestPairStep M i j (ne_of_lt h)
        if 0 < s.scoreOn M then some s else none
      else
        none

theorem mem_positivePairSteps_pos {n : ℕ} {M : List (PauliVec n)} {s : ChunkStep n}
    (hs : s ∈ positivePairSteps M) : 0 < s.scoreOn M := by
  rw [positivePairSteps, List.mem_flatMap] at hs
  obtain ⟨i, _, hi⟩ := hs
  rw [List.mem_filterMap] at hi
  obtain ⟨j, _, hj⟩ := hi
  dsimp only at hj
  split_ifs at hj with hlt hpos
  injection hj with heq
  rw [← heq]
  exact hpos

/-- For any positive-score step `t`, `positivePairSteps M` contains a step `s` on the same
unordered qubit pair `{t.ctrl, t.targ}` with `t.scoreOn M ≤ s.scoreOn M`. -/
theorem exists_positivePairStep_ge {n : ℕ} (M : List (PauliVec n)) (t : ChunkStep n)
    (ht : 0 < t.scoreOn M) :
    ∃ s ∈ positivePairSteps M,
      ((s.ctrl = t.ctrl ∧ s.targ = t.targ) ∨ (s.ctrl = t.targ ∧ s.targ = t.ctrl)) ∧
      t.scoreOn M ≤ s.scoreOn M := by
  rcases lt_or_gt_of_ne t.ne with hlt | hgt
  · let s := bestPairStep M t.ctrl t.targ (ne_of_lt hlt)
    have hspec := bestPairStep_spec M t.ctrl t.targ (ne_of_lt hlt)
    have hge : t.scoreOn M ≤ s.scoreOn M := (hspec.2 t.chunk).1
    have hspos : 0 < s.scoreOn M := lt_of_lt_of_le ht hge
    refine ⟨s, ?_, hspec.1, hge⟩
    rw [positivePairSteps, List.mem_flatMap]
    refine ⟨t.ctrl, List.mem_finRange _, List.mem_filterMap.mpr ⟨t.targ, List.mem_finRange _, ?_⟩⟩
    simp [s, hlt, hspos]
  · let s := bestPairStep M t.targ t.ctrl (ne_of_lt hgt)
    have hspec := bestPairStep_spec M t.targ t.ctrl (ne_of_lt hgt)
    have hge : t.scoreOn M ≤ s.scoreOn M := (hspec.2 t.chunk).2
    have hspos : 0 < s.scoreOn M := lt_of_lt_of_le ht hge
    refine ⟨s, ?_, hspec.1.symm, hge⟩
    rw [positivePairSteps, List.mem_flatMap]
    refine ⟨t.targ, List.mem_finRange _, List.mem_filterMap.mpr ⟨t.ctrl, List.mem_finRange _, ?_⟩⟩
    simp [s, hgt, hspos]

/-- Computable exact maximum-weight matching search over a candidate list of positive-score
edges (branch-and-bound on edge inclusion). -/
@[expose] def maxWeightMatchingAux {n : ℕ} (M : List (PauliVec n)) :
    List (ChunkStep n) → List (ChunkStep n)
  | [] => []
  | e :: rest =>
    let withoutE := maxWeightMatchingAux M rest
    let withE := e :: maxWeightMatchingAux M (rest.filter fun x => decide (e.Disjoint x))
    if matchingWeight M withE ≥ matchingWeight M withoutE then withE else withoutE
termination_by l => l.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (by
      rw [List.length_unattach]
      exact (List.length_filter_le _ rest.attach).trans_eq List.length_attach)

/-- Computable exact maximum-weight matching solver for Algorithm 2 (`main.tex:428`). -/
@[expose] def solveMaxWeightMatching {n : ℕ} (M : List (PauliVec n)) : List (ChunkStep n) :=
  maxWeightMatchingAux M (positivePairSteps M)

private theorem maxWeightMatchingAux_valid {n : ℕ} (M : List (PauliVec n))
    (edges : List (ChunkStep n)) (hpos : ∀ e ∈ edges, 0 < e.scoreOn M) :
    IsValidMatching M (maxWeightMatchingAux M edges) ∧
      ∀ s ∈ maxWeightMatchingAux M edges, s ∈ edges := by
  induction hn : edges.length using Nat.strong_induction_on generalizing edges with
  | ind k ih =>
    cases edges with
    | nil =>
      rw [maxWeightMatchingAux]
      exact ⟨⟨isStepMatching_nil n, by simp⟩, by simp⟩
    | cons e rest =>
      simp only [List.length_cons] at hn
      have hpos_e : 0 < e.scoreOn M := hpos e List.mem_cons_self
      have hpos_rest : ∀ x ∈ rest, 0 < x.scoreOn M :=
        fun x hx => hpos x (List.mem_cons_of_mem e hx)
      have hrec1 := ih rest.length (by omega) rest hpos_rest rfl
      let filt := rest.filter fun x => decide (e.Disjoint x)
      have hfilt_le : filt.length < k := by
        dsimp only [filt]
        have := List.length_filter_le (fun x => decide (e.Disjoint x)) rest; omega
      have hpos_filt : ∀ x ∈ filt, 0 < x.scoreOn M :=
        fun x hx => hpos_rest x (List.mem_of_mem_filter hx)
      have hrec2 := ih filt.length hfilt_le filt hpos_filt rfl
      rw [maxWeightMatchingAux]
      split_ifs
      · refine ⟨⟨(isStepMatching_cons.mpr ⟨fun t ht => ?_, hrec2.1.1⟩), fun s hs => ?_⟩,
            fun s hs => ?_⟩
        · have ht' := hrec2.2 t ht
          exact of_decide_eq_true (List.mem_filter.mp ht').2
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact hpos_e
          · exact hrec2.1.2 s hs'
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e (List.mem_of_mem_filter (hrec2.2 s hs'))
      · exact ⟨hrec1.1, fun s hs => List.mem_cons_of_mem e (hrec1.2 s hs)⟩

private theorem maxWeightMatchingAux_ge {n : ℕ} (M : List (PauliVec n))
    (edges : List (ChunkStep n)) (L : List (ChunkStep n))
    (hL : IsStepMatching L)
    (hcov : ∀ t ∈ L, ∃ s ∈ edges,
      ((s.ctrl = t.ctrl ∧ s.targ = t.targ) ∨ (s.ctrl = t.targ ∧ s.targ = t.ctrl)) ∧
      t.scoreOn M ≤ s.scoreOn M) :
    matchingWeight M L ≤ matchingWeight M (maxWeightMatchingAux M edges) := by
  induction hn : edges.length using Nat.strong_induction_on generalizing edges L with
  | ind k ih =>
    cases edges with
    | nil =>
      cases L with
      | nil => simp [maxWeightMatchingAux]
      | cons t _ =>
        obtain ⟨s, hs, _⟩ := hcov t List.mem_cons_self
        simp at hs
    | cons e rest =>
      simp only [List.length_cons] at hn
      rw [maxWeightMatchingAux]
      by_cases hrest_cov : ∀ x ∈ L, ∃ s ∈ rest,
          ((s.ctrl = x.ctrl ∧ s.targ = x.targ) ∨ (s.ctrl = x.targ ∧ s.targ = x.ctrl)) ∧
          x.scoreOn M ≤ s.scoreOn M
      · have hrec := ih rest.length (by omega) rest L hL hrest_cov rfl
        split_ifs with hcmp
        · exact le_trans hrec hcmp
        · exact hrec
      · push Not at hrest_cov
        obtain ⟨t, htL, ht_not_rest⟩ := hrest_cov
        have ht_e : ((e.ctrl = t.ctrl ∧ e.targ = t.targ) ∨ (e.ctrl = t.targ ∧ e.targ = t.ctrl)) ∧
            t.scoreOn M ≤ e.scoreOn M := by
          obtain ⟨s, hs, hse, hge⟩ := hcov t htL
          rcases List.mem_cons.mp hs with rfl | hs_rest
          · exact ⟨hse, hge⟩
          · have hlt := ht_not_rest s hs_rest hse
            omega
        obtain ⟨hte, ht_le_e⟩ := ht_e
        obtain ⟨L₁, L₂, hLeq⟩ := List.append_of_mem htL
        let L' := L₁ ++ L₂
        have hdisj_t : ∀ x ∈ L', t.Disjoint x := by
          intro x hx
          rw [hLeq, IsStepMatching, List.pairwise_append] at hL
          have hcons := List.pairwise_cons.mp hL.2.1
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (hL.2.2 x hx1 t List.mem_cons_self).symm
          · exact hcons.1 x hx2
        have hdisj_e : ∀ x ∈ L', e.Disjoint x := by
          intro x hx
          have hd := hdisj_t x hx
          rcases hte with ⟨hc, ht⟩ | ⟨hc, ht⟩
          · exact ⟨hc ▸ hd.1, hc ▸ hd.2.1, ht ▸ hd.2.2.1, ht ▸ hd.2.2.2⟩
          · exact ⟨hc ▸ hd.2.2.1, hc ▸ hd.2.2.2, ht ▸ hd.1, ht ▸ hd.2.1⟩
        have hL'_match : IsStepMatching L' := by
          rw [hLeq, IsStepMatching, List.pairwise_append] at hL
          rw [IsStepMatching, List.pairwise_append]
          refine ⟨hL.1, (List.pairwise_cons.mp hL.2.1).2, fun a ha b hb =>
            hL.2.2 a ha b (List.mem_cons_of_mem t hb)⟩
        let filt := rest.filter fun x => decide (e.Disjoint x)
        have hcov' : ∀ x ∈ L', ∃ s ∈ filt,
            ((s.ctrl = x.ctrl ∧ s.targ = x.targ) ∨ (s.ctrl = x.targ ∧ s.targ = x.ctrl)) ∧
            x.scoreOn M ≤ s.scoreOn M := by
          intro x hx
          have hxL : x ∈ L := by
            rw [hLeq]
            rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem t h2)
          obtain ⟨s, hs, hse, hge⟩ := hcov x hxL
          have hde : e.Disjoint x := hdisj_e x hx
          have hdes : e.Disjoint s := by
            rcases hse with ⟨hc, ht⟩ | ⟨hc, ht⟩
            · exact ⟨by rw [hc]; exact hde.1, by rw [ht]; exact hde.2.1,
                by rw [hc]; exact hde.2.2.1, by rw [ht]; exact hde.2.2.2⟩
            · exact ⟨by rw [hc]; exact hde.2.1, by rw [ht]; exact hde.1,
                by rw [hc]; exact hde.2.2.2, by rw [ht]; exact hde.2.2.1⟩
          rcases List.mem_cons.mp hs with rfl | hs_rest
          · exact absurd rfl hdes.1
          · exact ⟨s, List.mem_filter.mpr ⟨hs_rest, decide_eq_true hdes⟩, hse, hge⟩
        have hfilt_lt : filt.length < k := by
          dsimp only [filt]
          have := List.length_filter_le (fun x => decide (e.Disjoint x)) rest; omega
        have hrec := ih filt.length hfilt_lt filt L' hL'_match hcov' rfl
        have hweight_L : matchingWeight M L = (t.scoreOn M).toNat + matchingWeight M L' := by
          simp only [matchingWeight, hLeq, L', List.map_append, List.map_cons, List.sum_append,
            List.sum_cons]
          omega
        have hnat_le : (t.scoreOn M).toNat ≤ (e.scoreOn M).toNat := by omega
        have hwithE : matchingWeight M L ≤
            matchingWeight M (e :: maxWeightMatchingAux M filt) := by
          rw [hweight_L, matchingWeight_cons]
          exact Nat.add_le_add hnat_le hrec
        split_ifs with hcmp
        · exact hwithE
        · exact le_trans hwithE (le_of_not_ge hcmp)

/-- **Optimality of `solveMaxWeightMatching`**: produces a genuine maximum-weight valid matching
over all disjoint positive-score chunk layers (`main.tex:428`). -/
theorem solveMaxWeightMatching_isMaxWeight {n : ℕ} (M : List (PauliVec n)) :
    IsMaxWeightMatching M (solveMaxWeightMatching M) := by
  refine ⟨(maxWeightMatchingAux_valid M (positivePairSteps M)
      (fun _ h => mem_positivePairSteps_pos h)).1, fun L' hL' => ?_⟩
  exact maxWeightMatchingAux_ge M (positivePairSteps M) L' hL'.1 fun t ht =>
    exists_positivePairStep_ge M t (hL'.2 t ht)

/-- Whenever `M = v :: rest` with `2 ≤ v.supportSize`, every maximum-weight matching is non-empty
(in particular, `solveMaxWeightMatching (v :: rest) ≠ []`). -/
theorem maxWeightMatching_nonempty {n : ℕ} {v : PauliVec n} {rest : List (PauliVec n)}
    (hv : 2 ≤ v.supportSize) {L : List (ChunkStep n)}
    (hmax : IsMaxWeightMatching (v :: rest) L) :
    L ≠ [] := by
  obtain ⟨a, b, hab, ha, hb⟩ := PauliVec.exists_two_mem_support hv
  obtain ⟨d, hd⟩ := exists_chunk_score_pos a b hab v rest ha hb
  let s : ChunkStep n := ⟨d, a, b, hab⟩
  have hsingle : IsValidMatching (v :: rest) [s] := by
    refine ⟨List.pairwise_singleton _ _, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx
    change 0 < score (v :: rest) d a b hab
    omega
  have hge := hmax.2 [s] hsingle
  intro hnil
  rw [hnil, matchingWeight_nil, matchingWeight_cons, matchingWeight_nil] at hge
  have hspos : 1 ≤ (s.scoreOn (v :: rest)).toNat := by
    change 1 ≤ (score (v :: rest) d a b hab).toNat
    omega
  omega

/-! ### Order-statistic lexicographic decrease theorem (unconditional termination) -/

/-- Well-foundedness of strict lexicographic order `List.Lex (· < ·)` on fixed-length `List ℕ`. -/
def FixedLenLt (k : ℕ) (a b : { l : List ℕ // l.length = k }) : Prop :=
  List.Lex (· < ·) a.1 b.1

theorem wf_fixedLenLt (k : ℕ) : WellFounded (FixedLenLt k) := by
  induction k with
  | zero =>
    refine ⟨fun ⟨l, hl⟩ => ?_⟩
    refine Acc.intro _ fun ⟨l', hl'⟩ hlt => ?_
    have h1 : l = [] := List.eq_nil_of_length_eq_zero hl
    have h2 : l' = [] := List.eq_nil_of_length_eq_zero hl'
    simp [FixedLenLt, h1, h2] at hlt
  | succ k ih =>
    let split : { l : List ℕ // l.length = k + 1 } → ℕ × { l : List ℕ // l.length = k } :=
      fun ⟨l, hl⟩ =>
        match l, hl with
        | x :: xs, h => (x, ⟨xs, by simpa using h⟩)
    have hsub : Subrelation (FixedLenLt (k + 1))
        (InvImage (Prod.Lex (· < ·) (FixedLenLt k)) split) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hlt
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases b with
        | nil => simp at hb
        | cons y ys =>
          change Prod.Lex (· < ·) (FixedLenLt k) (x, ⟨xs, _⟩) (y, ⟨ys, _⟩)
          cases hlt with
          | rel hxy => exact Prod.Lex.left _ _ hxy
          | cons htail => exact Prod.Lex.right x htail
    exact Subrelation.wf hsub (InvImage.wf split (WellFounded.prod_lex Nat.lt_wfRel.wf ih))

/-- Lexicographic termination measure for `DepthSynthesis`: `(M.length, sorted support sizes)`. -/
@[ext]
structure DepthMeasure where
  /-- Number of active Pauli operators remaining in the table. -/
  len : ℕ
  /-- Ascending sorted list of support sizes, of length `len`. -/
  vals : { l : List ℕ // l.length = len }

/-- Strict lexicographic order on `DepthMeasure`. -/
def DepthLt (a b : DepthMeasure) : Prop :=
  a.len < b.len ∨ (a.len = b.len ∧ List.Lex (· < ·) a.vals.1 b.vals.1)

theorem wf_depthLt : WellFounded DepthLt := by
  refine ⟨fun ⟨k, v⟩ => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    induction v using (wf_fixedLenLt k).induction with
    | h v ihv =>
      refine Acc.intro _ fun y hlt => ?_
      rcases y with ⟨k', v'⟩
      rcases hlt with hlt_len | ⟨heq_len, hlex⟩
      · exact ihk k' hlt_len v'
      · dsimp only at heq_len
        subst heq_len
        exact ihv v' hlex

instance : WellFoundedRelation DepthMeasure where
  rel := DepthLt
  wf := wf_depthLt

/-- Sorted ascending list of support sizes of `M`. -/
@[expose] def supportProfile {n : ℕ} (M : List (PauliVec n)) : List ℕ :=
  sortByKey id (M.map PauliVec.supportSize)

theorem supportProfile_length {n : ℕ} (M : List (PauliVec n)) :
    (supportProfile M).length = M.length := by
  simp only [supportProfile]
  exact (sortByKey_perm id _).length_eq.trans (List.length_map _)

/-- Measure attached to table `M` for proving unconditional termination of Algorithm 2. -/
@[expose] def depthMeasure {n : ℕ} (M : List (PauliVec n)) : DepthMeasure :=
  ⟨M.length, ⟨supportProfile M, supportProfile_length M⟩⟩

private theorem sortByKey_id_eq_of_perm {a b : List ℕ} (ha : a.Pairwise (· ≤ ·))
    (hb : b.Pairwise (· ≤ ·)) (hp : a.Perm b) : a = b := by
  induction a generalizing b with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    cases b with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil x xs)
    | cons y ys =>
      have hx_le : x ≤ y := by
        have hy_mem : y ∈ x :: xs := hp.symm.mem_iff.mp List.mem_cons_self
        rcases List.mem_cons.mp hy_mem with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp ha).1 y hmem
      have hy_le : y ≤ x := by
        have hx_mem : x ∈ y :: ys := hp.mem_iff.mp List.mem_cons_self
        rcases List.mem_cons.mp hx_mem with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp hb).1 x hmem
      have hxy : x = y := le_antisymm hx_le hy_le
      subst hxy
      congr 1
      exact ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
        ((List.perm_cons x).mp hp)

private theorem sorted_getElem_lt_of_card_lt {s v : List ℕ} (hs : s.Pairwise (· ≤ ·))
    (hperm : s.Perm v) (t k : ℕ) (hk : k < s.length)
    (hcard : k + 1 ≤ (Finset.univ.filter fun j : Fin v.length => v[j] < t).card) :
    s[k]'hk < t := by
  have hcount : ∀ l : List ℕ, (l.countP (fun x => decide (x < t))) =
      (Finset.univ.filter fun j : Fin l.length => l[j] < t).card := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.countP_cons, ih]
      have hsplit : (Finset.univ.filter fun j : Fin (a :: rest).length => (a :: rest)[j] < t).card =
          (if a < t then 1 else 0) +
          (Finset.univ.filter fun j : Fin rest.length => rest[j] < t).card := by
        have hbij : (Finset.univ.filter fun j : Fin (a :: rest).length => (a :: rest)[j] < t) =
            (if a < t then {(0 : Fin (a :: rest).length)} else ∅) ∪
            (Finset.univ.filter fun j : Fin rest.length => rest[j] < t).map
              ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.cases ?_ ?_ j
          · split_ifs with ha <;> simp [ha]
          · intro j'
            split_ifs with ha <;> simp [Fin.succ_ne_zero]
        rw [hbij, Finset.card_union_of_disjoint, Finset.card_map]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk] at hj2
          obtain ⟨j', _, rfl⟩ := hj2
          split_ifs at hj1
          · exact Fin.succ_ne_zero j' (Finset.mem_singleton.mp hj1)
          · simp at hj1
      rw [hsplit]
      by_cases ha : a < t <;> simp [ha, Nat.add_comm]
  have hs_card : k + 1 ≤ (Finset.univ.filter fun j : Fin s.length => s[j] < t).card := by
    rw [← hcount s, hperm.countP_eq, hcount v]
    exact hcard
  by_contra hge
  push Not at hge
  have hsub : (Finset.univ.filter fun j : Fin s.length => s[j] < t) ⊆
      Finset.univ.filter (fun j : Fin s.length => j.1 < k) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hjge
    push Not at hjge
    have hmono : s[k]'hk ≤ s[j.1]'j.2 := by
      rcases lt_or_eq_of_le hjge with hlt | heq
      · exact List.pairwise_iff_getElem.mp hs k j.1 hk j.2 hlt
      · simp [heq]
    have hj' : s[j.1]'j.2 < t := hj
    omega
  have hcard_lt : (Finset.univ.filter fun j : Fin s.length => j.1 < k).card ≤ k := by
    have hinj : (Finset.univ.filter fun j : Fin s.length => j.1 < k).card =
        ((Finset.univ.filter fun j : Fin s.length => j.1 < k).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hinj]
    have hsub2 : (Finset.univ.filter fun j : Fin s.length => j.1 < k).image Fin.val ⊆
        Finset.range k := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    exact le_trans (Finset.card_le_card hsub2) (by simp)
  have := le_trans hs_card (le_trans (Finset.card_le_card hsub) hcard_lt)
  omega

/-- **Order-Statistic Lexicographic Decrease Theorem**: if `u` is sorted ascending, `v` has the
same length, `v[k] = u[k]` for all `k < a`, and `v[a] < u[a]`, then `sortByKey id v` is strictly
smaller than `u` in `List.Lex (· < ·)`. -/
theorem order_statistic_lex_lt {u v : List ℕ} (hu : u.Pairwise (· ≤ ·))
    (hlen : u.length = v.length) (a : ℕ) (ha : a < u.length)
    (heq : ∀ (k : ℕ) (hk : k < a), v[k]'(by omega) = u[k]'(by omega))
    (hlt : v[a]'(by omega) < u[a]'ha) :
    List.Lex (· < ·) (sortByKey id v) u := by
  let s := sortByKey id v
  have hs_pw : s.Pairwise (· ≤ ·) := sortByKey_pairwise id v
  have hs_perm : s.Perm v := sortByKey_perm id v
  have hs_len : s.length = u.length := hs_perm.length_eq.trans hlen.symm
  -- Step 1: For every `k ≤ a`, `s[k] ≤ u[k]`.
  have hle_all : ∀ (k : ℕ) (hk : k ≤ a), s[k]'(by omega) ≤ u[k]'(by omega) := by
    intro k hk
    have hlt_succ : s[k]'(by omega) < u[k]'(by omega) + 1 := by
      apply sorted_getElem_lt_of_card_lt hs_pw hs_perm (u[k]'(by omega) + 1) k (by omega)
      have hsub : (Finset.univ.filter fun j : Fin v.length => j.1 ≤ k) ⊆
          (Finset.univ.filter fun j : Fin v.length => v[j] < u[k]'(by omega) + 1) := by
        intro j hj
        have hjk : j.1 ≤ k := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change v[j.1]'j.2 < u[k]'(by omega) + 1
        by_cases hja : j.1 < a
        · rw [heq j.1 hja]
          have hmono : u[j.1]'(by omega) ≤ u[k]'(by omega) := by
            rcases lt_or_eq_of_le hjk with h1 | h2
            · exact List.pairwise_iff_getElem.mp hu j.1 k (by omega) (by omega) h1
            · simp [h2]
          omega
        · have hjeq : j.1 = a := by omega
          have hkeq : k = a := by omega
          have hvj : v[j.1]'j.2 = v[a]'(by omega) := by simp [hjeq]
          have huk : u[k]'(by omega) = u[a]'ha := by simp [hkeq]
          rw [hvj, huk]
          omega
      have hcard_le : k + 1 ≤ (Finset.univ.filter fun j : Fin v.length => j.1 ≤ k).card := by
        let f : Fin (k + 1) ↪ Fin v.length :=
          ⟨fun i => ⟨i.1, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
        have himg : (Finset.univ.map f) ⊆
            (Finset.univ.filter fun j : Fin v.length => j.1 ≤ k) := by
          intro j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ i.2
        calc k + 1 = (Finset.univ.map f).card := by simp
          _ ≤ (Finset.univ.filter fun j : Fin v.length => j.1 ≤ k).card :=
              Finset.card_le_card himg
      exact le_trans hcard_le (Finset.card_le_card hsub)
    omega
  -- Step 2: There exists `j ≤ a` with `s[j] < u[j]`.
  have hex_lt : ∃ j : ℕ, ∃ hj : j ≤ a, s[j]'(by omega) < u[j]'(by omega) := by
    classical
    have hex_eq : ∃ j : ℕ, ∃ hj : j ≤ a, u[j]'(by omega) = u[a]'ha := ⟨a, le_rfl, rfl⟩
    let j₀ := Nat.find hex_eq
    have hj₀_spec : ∃ hj : j₀ ≤ a, u[j₀]'(by omega) = u[a]'ha := Nat.find_spec hex_eq
    obtain ⟨hj₀_le, hj₀_eq⟩ := hj₀_spec
    refine ⟨j₀, hj₀_le, ?_⟩
    rw [hj₀_eq]
    apply sorted_getElem_lt_of_card_lt hs_pw hs_perm (u[a]'ha) j₀ (by omega)
    let S : Finset (Fin v.length) :=
      insert ⟨a, by omega⟩ (Finset.univ.filter fun j : Fin v.length => j.1 < j₀)
    have hnotmem : (⟨a, by omega⟩ : Fin v.length) ∉
        Finset.univ.filter (fun j : Fin v.length => j.1 < j₀) := by
      simp; omega
    have hScard : j₀ + 1 ≤ S.card := by
      rw [Finset.card_insert_of_notMem hnotmem]
      let f : Fin j₀ ↪ Fin v.length :=
        ⟨fun i => ⟨i.1, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
      have himg : Finset.univ.map f ⊆ Finset.univ.filter (fun j : Fin v.length => j.1 < j₀) := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact i.2
      have h1 : j₀ ≤ (Finset.univ.filter fun j : Fin v.length => j.1 < j₀).card := by
        calc j₀ = (Finset.univ.map f).card := by simp
          _ ≤ _ := Finset.card_le_card himg
      omega
    have hSsub : S ⊆ Finset.univ.filter (fun j : Fin v.length => v[j] < u[a]'ha) := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      change v[j.1]'j.2 < u[a]'ha
      rcases hj with rfl | hjlt
      · exact hlt
      · have hja : j.1 < a := lt_of_lt_of_le hjlt hj₀_le
        rw [heq j.1 hja]
        have hmono : u[j.1]'(by omega) ≤ u[a]'ha :=
          List.pairwise_iff_getElem.mp hu j.1 a (by omega) ha hja
        have hne : u[j.1]'(by omega) ≠ u[a]'ha := by
          intro hsame
          exact Nat.find_min hex_eq hjlt ⟨le_of_lt hja, hsame⟩
        omega
    exact le_trans hScard (Finset.card_le_card hSsub)
  -- Step 3: Lift pointwise `≤` up to the first strict index `j*` to `List.Lex (· < ·) s u`.
  classical
  have hex_nat : ∃ j : ℕ, ∃ hj : j < u.length, s[j]'(hs_len ▸ hj) < u[j]'hj := by
    obtain ⟨j, hj, hltj⟩ := hex_lt
    exact ⟨j, by omega, hltj⟩
  let jstar := Nat.find hex_nat
  have hjstar_spec : ∃ hj : jstar < u.length, s[jstar]'(hs_len ▸ hj) < u[jstar]'hj :=
    Nat.find_spec hex_nat
  obtain ⟨hjstar_lt, hjstar_val⟩ := hjstar_spec
  have hprefix : ∀ (k : ℕ) (hk : k < jstar), s[k]'(by omega) = u[k]'(by omega) := by
    intro k hk
    have hnot : ¬∃ hku : k < u.length, s[k]'(hs_len ▸ hku) < u[k]'hku := Nat.find_min hex_nat hk
    have hge : u[k]'(by omega) ≤ s[k]'(by omega) := by
      by_contra hlt_k
      exact hnot ⟨by omega, lt_of_not_ge hlt_k⟩
    have hjstar_le_a : jstar ≤ a := by
      obtain ⟨j, hj, hltj⟩ := hex_lt
      exact le_trans (Nat.find_min' hex_nat ⟨by omega, hltj⟩) hj
    have hle := hle_all k (by omega)
    omega
  have hlex : ∀ (l₁ l₂ : List ℕ) (j : ℕ) (hlen : l₁.length = l₂.length) (hj : j < l₂.length),
      (∀ (k : ℕ) (hk : k < j), l₁[k]'(by omega) = l₂[k]'(by omega)) →
      l₁[j]'(by omega) < l₂[j]'(by omega) →
      List.Lex (· < ·) l₁ l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ j hlen hj; simp at hlen; omega
    | cons x xs ih =>
      intro l₂ j hlen hj hpre hltj
      cases l₂ with
      | nil => simp at hj
      | cons y ys =>
        cases j with
        | zero =>
          exact List.Lex.rel (by simpa using hltj)
        | succ j' =>
          have hxy : x = y := by simpa using hpre 0 (Nat.zero_lt_succ j')
          subst hxy
          refine List.Lex.cons (ih ys j' (by simpa using hlen) (by simpa using hj) ?_ ?_)
          · intro k hk
            simpa using hpre (k + 1) (Nat.succ_lt_succ hk)
          · simpa using hltj
  exact hlex s u jstar hs_len hjstar_lt hprefix hjstar_val

/-! ### Support-size additivity across a disjoint matching layer -/

private theorem chunkStep_isNonId_congr_of_local {n : ℕ} (t : ChunkStep n) (w v : PauliVec n)
    (hzc : w.z t.ctrl = v.z t.ctrl) (hxc : w.x t.ctrl = v.x t.ctrl)
    (hzt : w.z t.targ = v.z t.targ) (hxt : w.x t.targ = v.x t.targ) :
    (t.applyVec w).isNonId t.ctrl = (t.applyVec v).isNonId t.ctrl ∧
      (t.applyVec w).isNonId t.targ = (t.applyVec v).isNonId t.targ := by
  have h := t.applyVec_local_congr hzc hxc hzt hxt
  exact ⟨PauliVec.isNonId_congr h.1 h.2.1, PauliVec.isNonId_congr h.2.2.1 h.2.2.2⟩

private theorem disjoint_step_supportSize_add {n : ℕ} (L : List (ChunkStep n))
    (hL : IsStepMatching L) (v : PauliVec n) :
    ((applyChunkSteps L v).supportSize : ℤ) - (v.supportSize : ℤ) =
      (L.map fun s => ((s.applyVec v).supportSize : ℤ) - (v.supportSize : ℤ)).sum := by
  induction L generalizing v with
  | nil => simp [applyChunkSteps_nil]
  | cons s rest ih =>
    rw [isStepMatching_cons] at hL
    simp only [applyChunkSteps_cons, List.map_cons, List.sum_cons]
    have hrest_pres : ∀ t ∈ rest,
        ((t.applyVec (s.applyVec v)).supportSize : ℤ) - ((s.applyVec v).supportSize : ℤ) =
          ((t.applyVec v).supportSize : ℤ) - (v.supportSize : ℤ) := by
      intro t ht
      have hdisj : s.Disjoint t := hL.1 t ht
      have htc := s.applyVec_ne hdisj.1.symm hdisj.2.2.1.symm v
      have htt := s.applyVec_ne hdisj.2.1.symm hdisj.2.2.2.symm v
      have hsame_out := chunkStep_isNonId_congr_of_local t (s.applyVec v) v
        htc.1 htc.2 htt.1 htt.2
      have hchg1 := chunk_supportSize_change t.chunk t.ctrl t.targ t.ne (s.applyVec v)
      have hchg2 := chunk_supportSize_change t.chunk t.ctrl t.targ t.ne v
      have hi1 : (s.applyVec v).isNonId t.ctrl = v.isNonId t.ctrl :=
        PauliVec.isNonId_congr htc.1 htc.2
      have hj1 : (s.applyVec v).isNonId t.targ = v.isNonId t.targ :=
        PauliVec.isNonId_congr htt.1 htt.2
      change (t.applyVec (s.applyVec v)).supportSize +
          (if (s.applyVec v).isNonId t.ctrl then 1 else 0) +
          (if (s.applyVec v).isNonId t.targ then 1 else 0) =
        (s.applyVec v).supportSize +
          (if (t.applyVec (s.applyVec v)).isNonId t.ctrl then 1 else 0) +
          (if (t.applyVec (s.applyVec v)).isNonId t.targ then 1 else 0) at hchg1
      change (t.applyVec v).supportSize +
          (if v.isNonId t.ctrl then 1 else 0) + (if v.isNonId t.targ then 1 else 0) =
        v.supportSize +
          (if (t.applyVec v).isNonId t.ctrl then 1 else 0) +
          (if (t.applyVec v).isNonId t.targ then 1 else 0) at hchg2
      rw [hi1, hj1, hsame_out.1, hsame_out.2] at hchg1
      omega
    have hmap_eq : (rest.map fun t =>
          ((t.applyVec (s.applyVec v)).supportSize : ℤ) - ((s.applyVec v).supportSize : ℤ)) =
        (rest.map fun t => ((t.applyVec v).supportSize : ℤ) - (v.supportSize : ℤ)) :=
      List.map_congr_left hrest_pres
    have hrec := ih hL.2 (s.applyVec v)
    rw [hmap_eq] at hrec
    omega

/-- **Unconditional termination lemma for Algorithm 2 (`DepthSynthesis`)**: applying ANY non-empty
valid matching `L` to a sorted table `M` strictly decreases `depthMeasure M` in `DepthLt`. -/
theorem depthMeasure_matching_step_lt {n : ℕ} (M : List (PauliVec n))
    (hsorted : M.Pairwise (fun a b => a.supportSize ≤ b.supportSize))
    (L : List (ChunkStep n)) (hvalid : IsValidMatching M L) (hne : L ≠ []) :
    DepthLt (depthMeasure (M.map (applyChunkSteps L))) (depthMeasure M) := by
  have ha_spec : ∀ s ∈ L, ∃ a : ℕ, ∃ ha : a < M.length,
      (∀ (k : ℕ) (hk : k < a), (s.applyVec (M[k]'(lt_trans hk ha))).supportSize =
        (M[k]'(lt_trans hk ha)).supportSize) ∧
      (s.applyVec (M[a]'ha)).supportSize + 1 = (M[a]'ha).supportSize := by
    intro s hs
    have hpos : 0 < score M s.chunk s.ctrl s.targ s.ne := hvalid.2 s hs
    rw [score_pos_iff] at hpos
    rcases hpos with hi | hj
    · have hi_lt : cli M s.ctrl < M.length := by
        have h1 := cli_lt_of_cliDelta_pos hi
        have h2 : cli (M.map (s.chunk.applyVec s.ctrl s.targ s.ne)) s.ctrl ≤ M.length :=
          le_trans (cli_le_length _ s.ctrl) (by simp)
        omega
      have hbeh := chunk_supportSize_behavior_of_cliDelta_left_pos M s.chunk s.ctrl s.targ s.ne hi
      exact ⟨cli M s.ctrl, hi_lt, hbeh.1, hbeh.2 hi_lt⟩
    · have hj_lt : cli M s.targ < M.length := by
        have h1 := cli_lt_of_cliDelta_pos hj
        have h2 : cli (M.map (s.chunk.applyVec s.ctrl s.targ s.ne)) s.targ ≤ M.length :=
          le_trans (cli_le_length _ s.targ) (by simp)
        omega
      have hbeh := chunk_supportSize_behavior_of_cliDelta_right_pos M s.chunk s.ctrl s.targ s.ne hj
      exact ⟨cli M s.targ, hj_lt, hbeh.1, hbeh.2 hj_lt⟩
  classical
  let idxOf (s : ChunkStep n) : ℕ :=
    if h : s ∈ L then (ha_spec s h).choose else M.length
  have hidx_lt (s : ChunkStep n) (hs : s ∈ L) : idxOf s < M.length := by
    simp only [idxOf, hs, ↓reduceDIte]
    exact (ha_spec s hs).choose_spec.1
  have hidx_pre (s : ChunkStep n) (hs : s ∈ L) (k : ℕ) (hk : k < idxOf s) :
      (s.applyVec (M[k]'(lt_trans hk (hidx_lt s hs)))).supportSize =
        (M[k]'(lt_trans hk (hidx_lt s hs))).supportSize := by
    have hk' : k < (ha_spec s hs).choose := by simpa [idxOf, hs] using hk
    exact (ha_spec s hs).choose_spec.2.1 k hk'
  have hidx_at (s : ChunkStep n) (hs : s ∈ L) :
      (s.applyVec (M[idxOf s]'(hidx_lt s hs))).supportSize + 1 =
        (M[idxOf s]'(hidx_lt s hs)).supportSize := by
    have h1 := (ha_spec s hs).choose_spec.2.2
    simpa [idxOf, hs] using h1
  have hex_min : ∃ s₀ ∈ L, ∀ s ∈ L, idxOf s₀ ≤ idxOf s := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin L.length))
      (fun i => idxOf (L[i]))
      ⟨⟨0, List.length_pos_iff.mpr hne⟩, Finset.mem_univ _⟩
    refine ⟨L[k], List.getElem_mem k.2, fun s hs => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact hk ⟨j, hj⟩ (Finset.mem_univ _)
  obtain ⟨s₀, hs₀L, hs₀_min⟩ := hex_min
  let astar := idxOf s₀
  have hastar_lt : astar < M.length := hidx_lt s₀ hs₀L
  have hprefix_eq : ∀ (k : ℕ) (hk : k < astar),
      (applyChunkSteps L (M[k]'(lt_trans hk hastar_lt))).supportSize =
        (M[k]'(lt_trans hk hastar_lt)).supportSize := by
    intro k hk
    have hadd := disjoint_step_supportSize_add L hvalid.1 (M[k]'(lt_trans hk hastar_lt))
    have hzero : (L.map fun s =>
        ((s.applyVec (M[k]'(lt_trans hk hastar_lt))).supportSize : ℤ) -
          ((M[k]'(lt_trans hk hastar_lt)).supportSize : ℤ)).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      have hks : k < idxOf s := lt_of_lt_of_le hk (hs₀_min s hs)
      have heq := hidx_pre s hs k hks
      omega
    rw [hzero] at hadd
    omega
  have hastar_drop :
      (applyChunkSteps L (M[astar]'hastar_lt)).supportSize < (M[astar]'hastar_lt).supportSize := by
    have hadd := disjoint_step_supportSize_add L hvalid.1 (M[astar]'hastar_lt)
    have hterm_le : ∀ s ∈ L,
        ((s.applyVec (M[astar]'hastar_lt)).supportSize : ℤ) -
          ((M[astar]'hastar_lt).supportSize : ℤ) ≤ 0 := by
      intro s hs
      have hle := hs₀_min s hs
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := hidx_pre s hs astar hlt
        omega
      · have h1 := hidx_at s hs
        have h1' : (s.applyVec (M[astar]'hastar_lt)).supportSize + 1 =
            (M[astar]'hastar_lt).supportSize := by
          simpa [astar, heq] using h1
        omega
    have hs₀_neg :
        ((s₀.applyVec (M[astar]'hastar_lt)).supportSize : ℤ) -
          ((M[astar]'hastar_lt).supportSize : ℤ) = -1 := by
      have h1 : (s₀.applyVec (M[astar]'hastar_lt)).supportSize + 1 =
          (M[astar]'hastar_lt).supportSize := hidx_at s₀ hs₀L
      omega
    have hsum_neg : (L.map fun s =>
        ((s.applyVec (M[astar]'hastar_lt)).supportSize : ℤ) -
          ((M[astar]'hastar_lt).supportSize : ℤ)).sum ≤ -1 := by
      have haux : ∀ (l : List (ChunkStep n)) (f : ChunkStep n → ℤ),
          (∀ x ∈ l, f x ≤ 0) → (∃ x ∈ l, f x ≤ -1) → (l.map f).sum ≤ -1 := by
        intro l f hle hex
        induction l with
        | nil => obtain ⟨_, h, _⟩ := hex; simp at h
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsum_le : ∀ (m : List (ChunkStep n)), (∀ y ∈ m, f y ≤ 0) → (m.map f).sum ≤ 0 := by
            intro m hm
            induction m with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons]
              have := hm y List.mem_cons_self
              have := ihy (fun z hz => hm z (List.mem_cons_of_mem y hz))
              omega
          obtain ⟨y, hy, hy_neg⟩ := hex
          rcases List.mem_cons.mp hy with rfl | hy'
          · have := hsum_le xs (fun z hz => hle z (List.mem_cons_of_mem y hz)); omega
          · have hx0 := hle x List.mem_cons_self
            have hxs := ih (fun z hz => hle z (List.mem_cons_of_mem x hz)) ⟨y, hy', hy_neg⟩
            omega
      exact haux L _ hterm_le ⟨s₀, hs₀L, by omega⟩
    omega
  have hlen_eq : (M.map (applyChunkSteps L)).length = M.length := List.length_map _
  have hu_pw : (M.map PauliVec.supportSize).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]; exact hsorted
  have hu_eq : supportProfile M = M.map PauliVec.supportSize :=
    sortByKey_id_eq_of_perm (sortByKey_pairwise id _) hu_pw (sortByKey_perm id _)
  have hlex : List.Lex (· < ·)
      (supportProfile (M.map (applyChunkSteps L))) (supportProfile M) := by
    rw [hu_eq, supportProfile, List.map_map]
    refine order_statistic_lex_lt hu_pw (by simp) astar (by simpa using hastar_lt) ?_ ?_
    · intro k hk
      simpa [Function.comp_def] using hprefix_eq k hk
    · simpa [Function.comp_def] using hastar_drop
  exact Or.inr ⟨hlen_eq, hlex⟩

/-! ### Algorithm 2 (`DepthSynthesis`): parameterized & concrete implementations -/

private theorem depthMeasure_step_lt {n : ℕ} (M : List (PauliVec n))
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    {v : PauliVec n} {rest : List (PauliVec n)}
    (heq : dropSupportOne (sortByKey (·.supportSize) M) = v :: rest) :
    DepthLt (depthMeasure ((v :: rest).map (applyChunkSteps (solver (v :: rest)))))
      (depthMeasure M) := by
  have hsort_perm : (sortByKey (·.supportSize) M).Perm M := sortByKey_perm _ M
  have hsort_pw :
      (sortByKey (·.supportSize) M).Pairwise (fun a b => a.supportSize ≤ b.supportSize) :=
    sortByKey_pairwise _ M
  have hM2_pw : (v :: rest).Pairwise (fun a b => a.supportSize ≤ b.supportSize) := by
    rw [← heq]; exact dropSupportOne_pairwise hsort_pw
  have hne : solver (v :: rest) ≠ [] :=
    hnonempty v rest (dropSupportOne_head_ge_two heq)
  have hstep := depthMeasure_matching_step_lt (v :: rest) hM2_pw (solver (v :: rest))
    (hvalid (v :: rest)) hne
  obtain ⟨pre, hsplit, _⟩ := dropSupportOne_suffix (sortByKey (·.supportSize) M)
  rw [heq] at hsplit
  cases pre with
  | nil =>
    simp only [List.nil_append] at hsplit
    have hperm_M2 : (v :: rest).Perm M := hsplit ▸ hsort_perm
    have hprof_eq : supportProfile (v :: rest) = supportProfile M :=
      sortByKey_id_eq_of_perm (sortByKey_pairwise id _) (sortByKey_pairwise id _)
        ((sortByKey_perm id _).trans ((hperm_M2.map _).trans (sortByKey_perm id _).symm))
    have hdm_eq : depthMeasure (v :: rest) = depthMeasure M := by
      have hlen : (v :: rest).length = M.length := hperm_M2.length_eq
      have hmk : ∀ (k₁ k₂ : ℕ) (l₁ l₂ : List ℕ) (h1 : l₁.length = k₁) (h2 : l₂.length = k₂),
          k₁ = k₂ → l₁ = l₂ →
          (DepthMeasure.mk k₁ ⟨l₁, h1⟩) = DepthMeasure.mk k₂ ⟨l₂, h2⟩ := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      exact hmk _ _ _ _ _ _ hlen hprof_eq
    rw [← hdm_eq]
    exact hstep
  | cons p ps =>
    have hlen_lt : ((v :: rest).map (applyChunkSteps (solver (v :: rest)))).length < M.length := by
      have h1 : (sortByKey (·.supportSize) M).length = (p :: ps).length + (v :: rest).length := by
        rw [hsplit, List.length_append]
      rw [hsort_perm.length_eq] at h1
      simp only [List.length_map, List.length_cons] at h1 ⊢
      omega
    exact Or.inl hlen_lt

/-- **Algorithm 2 (`DepthSynthesis`, `main.tex:406-435`)**, parameterized by ANY positive-weight
matching solver (such as Gabow's blossom algorithm or `solveMaxWeightMatching`), returning the
list of depth-1 parallel entangling layers `List (List (ChunkStep n))`. -/
def depthSynthesisLayersWith {n : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (M : List (PauliVec n)) : List (List (ChunkStep n)) :=
  match _heq : dropSupportOne (sortByKey (·.supportSize) M) with
  | [] => []
  | v :: rest =>
    let L := solver (v :: rest)
    L :: depthSynthesisLayersWith solver hvalid hnonempty ((v :: rest).map (applyChunkSteps L))
termination_by depthMeasure M
decreasing_by exact depthMeasure_step_lt M solver hvalid hnonempty _heq

/-- Concrete Algorithm 2 using the computable exact maximum-weight matching solver
`solveMaxWeightMatching`. -/
def depthSynthesisLayers {n : ℕ} (ps : List (PauliVec n)) : List (List (ChunkStep n)) :=
  depthSynthesisLayersWith solveMaxWeightMatching
    (fun M' => (solveMaxWeightMatching_isMaxWeight M').1)
    (fun v rest hv =>
      maxWeightMatching_nonempty hv (solveMaxWeightMatching_isMaxWeight (v :: rest)))
    ps

/-- Flattened chunk steps emitted by `depthSynthesisLayersWith`. -/
def depthSynthesisStepsWith {n : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (ps : List (PauliVec n)) : List (ChunkStep n) :=
  (depthSynthesisLayersWith solver hvalid hnonempty ps).flatten

/-- Flattened chunk steps emitted by concrete `depthSynthesisLayers`. -/
def depthSynthesisSteps {n : ℕ} (ps : List (PauliVec n)) : List (ChunkStep n) :=
  (depthSynthesisLayers ps).flatten

/-- Entangling depth of a layered synthesis output (`main.tex:396, 404`). -/
@[expose] def entanglingDepth {n : ℕ} (layers : List (List (ChunkStep n))) : ℕ :=
  layers.length

/-- Algorithm 2 emitted as a `{CNOT, H, √X, S}` Clifford circuit. -/
noncomputable def depthSynthesis {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuit (depthSynthesisSteps ps)

/-- Algorithm 2 emitted strictly as a `{CNOT, H, √X}` Clifford circuit (`main.tex:411`). -/
noncomputable def depthSynthesisNoS {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuitNoS (depthSynthesisSteps ps)

/-- Every emitted layer of Algorithm 2 is a genuine depth-1 matching (`IsStepMatching`). -/
theorem depthSynthesisLayersWith_all_matchings {n : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (M : List (PauliVec n)) :
    ∀ L ∈ depthSynthesisLayersWith solver hvalid hnonempty M, IsStepMatching L := by
  have haux : ∀ (dm : DepthMeasure) (M' : List (PauliVec n)), depthMeasure M' = dm →
      ∀ L ∈ depthSynthesisLayersWith solver hvalid hnonempty M', IsStepMatching L := by
    intro dm
    induction dm using wf_depthLt.induction with
    | h dm ih =>
      intro M' hdm L hL
      rw [depthSynthesisLayersWith] at hL
      split at hL
      · simp at hL
      · rename_i v rest heq
        rcases List.mem_cons.mp hL with rfl | hL'
        · exact (hvalid (v :: rest)).1
        · have hlt : DepthLt
              (depthMeasure ((v :: rest).map (applyChunkSteps (solver (v :: rest))))) dm := by
            rw [← hdm]; exact depthMeasure_step_lt M' solver hvalid hnonempty heq
          exact ih _ hlt _ rfl L hL'
  exact haux (depthMeasure M) M rfl

theorem depthSynthesisLayers_all_matchings {n : ℕ} (ps : List (PauliVec n)) :
    ∀ L ∈ depthSynthesisLayers ps, IsStepMatching L :=
  depthSynthesisLayersWith_all_matchings solveMaxWeightMatching _ _ ps

private theorem applyChunkSteps_supportSize_pos {n : ℕ} (steps : List (ChunkStep n))
    {v : PauliVec n} (hv : 1 ≤ v.supportSize) :
    1 ≤ (applyChunkSteps steps v).supportSize := by
  induction steps generalizing v with
  | nil => exact hv
  | cons s rest ih => exact ih (s.applyVec_supportSize_pos hv)

/-- Step-level soundness of `depthSynthesisStepsWith`: for ANY valid positive-weight matching
solver, every non-identity input `v ∈ ps` reaches support size `1` at a layer boundary. -/
theorem depthSynthesisStepsWith_reduces_all {n : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (M : List (PauliVec n)) (hnonid : ∀ v ∈ M, 1 ≤ v.supportSize) :
    ∀ v ∈ M, ∃ k ≤ (depthSynthesisStepsWith solver hvalid hnonempty M).length,
      (applyChunkSteps ((depthSynthesisStepsWith solver hvalid hnonempty M).take k) v).supportSize =
        1 := by
  have haux : ∀ (dm : DepthMeasure) (M' : List (PauliVec n)), depthMeasure M' = dm →
      (∀ v ∈ M', 1 ≤ v.supportSize) →
      ∀ v ∈ M', ∃ k ≤ (depthSynthesisStepsWith solver hvalid hnonempty M').length,
        (applyChunkSteps
          ((depthSynthesisStepsWith solver hvalid hnonempty M').take k) v).supportSize = 1 := by
    intro dm
    induction dm using wf_depthLt.induction with
    | h dm ih =>
      intro M' hdm hnonid' v hv
      have hv_sort : v ∈ sortByKey (·.supportSize) M' := (sortByKey_perm _ M').mem_iff.mpr hv
      obtain ⟨pre, hsplit, hpre_le⟩ := dropSupportOne_suffix (sortByKey (·.supportSize) M')
      rw [depthSynthesisStepsWith, depthSynthesisLayersWith]
      split
      · rename_i heq
        rw [heq, List.append_nil] at hsplit
        have hle1 : v.supportSize ≤ 1 := hpre_le v (hsplit ▸ hv_sort)
        have hge1 : 1 ≤ v.supportSize := hnonid' v hv
        exact ⟨0, Nat.zero_le _, by simp [applyChunkSteps_nil]; omega⟩
      · rename_i hd rest heq
        rw [heq] at hsplit
        rw [hsplit, List.mem_append] at hv_sort
        rcases hv_sort with hv_pre | hv_rem
        · have hle1 : v.supportSize ≤ 1 := hpre_le v hv_pre
          have hge1 : 1 ≤ v.supportSize := hnonid' v hv
          exact ⟨0, Nat.zero_le _, by simp [applyChunkSteps_nil]; omega⟩
        · let L := solver (hd :: rest)
          have hlt : DepthLt (depthMeasure ((hd :: rest).map (applyChunkSteps L))) dm := by
            rw [← hdm]; exact depthMeasure_step_lt M' solver hvalid hnonempty heq
          have hnonid_next : ∀ w ∈ (hd :: rest).map (applyChunkSteps L), 1 ≤ w.supportSize := by
            intro w hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            have huM : u ∈ M' :=
              (sortByKey_perm _ M').mem_iff.mp (hsplit ▸ List.mem_append_right pre hu)
            exact applyChunkSteps_supportSize_pos L (hnonid' u huM)
          obtain ⟨k, hk, hsupp⟩ := ih _ hlt _ rfl hnonid_next (applyChunkSteps L v)
            (List.mem_map_of_mem hv_rem)
          simp only [List.flatten_cons, List.length_append]
          refine ⟨L.length + k, Nat.add_le_add_left hk L.length, ?_⟩
          have htake : (L ++ (depthSynthesisLayersWith solver hvalid hnonempty
              ((hd :: rest).map (applyChunkSteps L))).flatten).take (L.length + k) =
              L ++ ((depthSynthesisLayersWith solver hvalid hnonempty
                ((hd :: rest).map (applyChunkSteps L))).flatten.take k) := by
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          rw [htake, applyChunkSteps_append]
          exact hsupp
  exact haux (depthMeasure M) M rfl hnonid

/-- **Correctness of Algorithm 2 (`main.tex:411`)** for ANY positive-weight matching solver:
emits a valid `{CNOT, H, √X}`-Pauli network on every list of non-identity Pauli operators. -/
theorem depthSynthesisWith_isPauliNetwork {n : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (ps : List (PauliVec n)) (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsPauliNetwork (chunkStepsToCircuit (depthSynthesisStepsWith solver hvalid hnonempty ps)) ps ∧
      IsPauliNetwork
        (chunkStepsToCircuitNoS (depthSynthesisStepsWith solver hvalid hnonempty ps)) ps :=
  chunkSteps_isPauliNetwork_of_prefixes _ ps
    (depthSynthesisStepsWith_reduces_all solver hvalid hnonempty ps hnonid)

theorem depthSynthesis_isPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsPauliNetwork (depthSynthesis ps) ps :=
  (depthSynthesisWith_isPauliNetwork solveMaxWeightMatching _ _ ps hnonid).1

theorem depthSynthesisNoS_isPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsPauliNetwork (depthSynthesisNoS ps) ps :=
  (depthSynthesisWith_isPauliNetwork solveMaxWeightMatching _ _ ps hnonid).2

theorem depthSynthesisNoS_isElementaryCircuit {n : ℕ} (ps : List (PauliVec n)) :
    IsElementaryCircuit (depthSynthesisNoS ps) :=
  chunkStepsToCircuitNoS_isElementaryCircuit (depthSynthesisSteps ps)

/-! ### Per-iteration graph-build complexity `O(n² m)` (`main.tex:437`) -/

/-- Number of score-column inspections to build the weighted complete graph `A` on `n` qubits and
table `M`: `n(n - 1)/2` unordered pairs × `18` oriented chunk evaluations × `|M|` columns. -/
@[expose] def graphBuildWork {n : ℕ} (M : List (PauliVec n)) : ℕ :=
  (n * (n - 1) / 2) * 18 * M.length

/-- **Per-iteration graph-build complexity bound (`main.tex:437`)**: `O(n² m)`. -/
theorem graphBuildWork_le {n : ℕ} (M : List (PauliVec n)) :
    graphBuildWork M ≤ 9 * n * n * M.length := by
  have h1 : (n * (n - 1) / 2) * 18 ≤ 9 * (n * n) := by
    have hdiv : (n * (n - 1) / 2) * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
    have hsub : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    calc (n * (n - 1) / 2) * 18 = ((n * (n - 1) / 2) * 2) * 9 := by omega
      _ ≤ (n * (n - 1)) * 9 := Nat.mul_le_mul_right 9 hdiv
      _ ≤ (n * n) * 9 := Nat.mul_le_mul_right 9 hsub
      _ = 9 * (n * n) := Nat.mul_comm _ _
  calc graphBuildWork M = ((n * (n - 1) / 2) * 18) * M.length := rfl
    _ ≤ (9 * (n * n)) * M.length := Nat.mul_le_mul_right M.length h1
    _ = 9 * n * n * M.length := by ac_rfl

/-! ### Non-degenerate `n = 4` witness exhibiting a 2-edge parallel layer -/

/-- Non-degenerate 4-qubit witness exercising `DepthSynthesis` on `[Z⊗Z⊗Z⊗Z, Z⊗Y⊗Z⊗Y]`:
Algorithm 2 selects a genuine 2-edge parallel matching in its first layer, achieves entangling
depth strictly less than CNOT count, and emits a valid `{CNOT, H, √X}`-Pauli network. -/
theorem depthSynthesis_witness_n4 :
    let ps : List (PauliVec 4) :=
      [⟨![true, true, true, true], ![false, false, false, false]⟩,
       ⟨![true, true, true, true], ![false, true, false, true]⟩]
    IsPauliNetwork (depthSynthesisNoS ps) ps ∧
      IsElementaryCircuit (depthSynthesisNoS ps) ∧
      (∃ L ∈ depthSynthesisLayers ps, L.length = 2 ∧ IsStepMatching L) ∧
      entanglingDepth (depthSynthesisLayers ps) < cnotCount (depthSynthesisNoS ps) := by
  intro ps
  have hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  have hnet := depthSynthesisNoS_isPauliNetwork ps hnonid
  have helem := depthSynthesisNoS_isElementaryCircuit ps
  -- Both elements of `ps` have support size 4, so `M0 := dropSupportOne (sortByKey _ ps)` is
  -- `[v0, v1]` or `[v1, v0]`.
  let v0 : PauliVec 4 := ⟨![true, true, true, true], ![false, false, false, false]⟩
  let v1 : PauliVec 4 := ⟨![true, true, true, true], ![false, true, false, true]⟩
  have hv0 : v0.supportSize = 4 := by decide
  have hv1 : v1.supportSize = 4 := by decide
  let M0 : List (PauliVec 4) := dropSupportOne (sortByKey (·.supportSize) ps)
  have hM0_perm : M0.Perm [v0, v1] := by
    have hsp : (sortByKey (·.supportSize) ps).Perm [v0, v1] := sortByKey_perm _ ps
    obtain ⟨pre, hsplit, hpre_le⟩ := dropSupportOne_suffix (sortByKey (·.supportSize) ps)
    have hpre_nil : pre = [] := by
      cases pre with
      | nil => rfl
      | cons u _ =>
        have hu_mem : u ∈ [v0, v1] :=
          hsp.mem_iff.mp (hsplit ▸ List.mem_append_left _ List.mem_cons_self)
        have hle := hpre_le u List.mem_cons_self
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
        rcases hu_mem with rfl | rfl <;> omega
    rw [hpre_nil, List.nil_append] at hsplit
    dsimp only [M0]
    rw [← hsplit]
    exact hsp
  have hM0_cases : M0 = [v0, v1] ∨ M0 = [v1, v0] := by
    have hlen : M0.length = 2 := hM0_perm.length_eq
    rcases M0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have ha : a ∈ [v0, v1] := hM0_perm.mem_iff.mp List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · left
        have hb : [b].Perm [v1] := (List.perm_cons v0).mp hM0_perm
        have : [b] = [v1] := List.perm_singleton.mp hb
        cases this; rfl
      · right
        have hsw : [v1, b].Perm [v1, v0] := hM0_perm.trans (List.Perm.swap v1 v0 [])
        have hb : [b].Perm [v0] := (List.perm_cons v1).mp hsw
        have : [b] = [v0] := List.perm_singleton.mp hb
        cases this; rfl
    · simp at hlen
  -- Concrete 2-edge matching `[CNOT_{0,1}, CNOT_{2,3}]` has weight `4` on `M0`.
  let s01 : ChunkStep 4 := ⟨⟨.id, .id⟩, 0, 1, by decide⟩
  let s23 : ChunkStep 4 := ⟨⟨.id, .id⟩, 2, 3, by decide⟩
  have htwo_valid : IsValidMatching M0 [s01, s23] := by
    refine ⟨?_, fun s hs => ?_⟩
    · simp only [IsStepMatching, List.pairwise_cons, List.mem_singleton, List.Pairwise.nil,
        and_true]
      exact ⟨fun t ht => by subst ht; decide, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hM0_cases with hM0 | hM0 <;> rw [hM0] <;> (rcases hs with rfl | rfl <;> decide)
  have htwo_weight : matchingWeight M0 [s01, s23] = 4 := by
    rcases hM0_cases with hM0 | hM0 <;> rw [hM0] <;> decide
  have hmax := solveMaxWeightMatching_isMaxWeight M0
  have hL0_ge4 : 4 ≤ matchingWeight M0 (solveMaxWeightMatching M0) := by
    have h := hmax.2 [s01, s23] htwo_valid; omega
  -- Every single step has score ≤ `M0.length = 2`, so `L₀.length ≥ 2`.
  have hstep_le2 : ∀ s : ChunkStep 4, (s.scoreOn M0).toNat ≤ 2 := by
    intro s
    have hlen : M0.length = 2 := hM0_perm.length_eq
    have h1 : cli (M0.map (s.chunk.applyVec s.ctrl s.targ s.ne)) s.ctrl ≤ 2 :=
      le_trans (cli_le_length _ _) (by simp [hlen])
    have h2 : cli (M0.map (s.chunk.applyVec s.ctrl s.targ s.ne)) s.targ ≤ 2 :=
      le_trans (cli_le_length _ _) (by simp [hlen])
    change (max ((cli _ s.ctrl : ℤ) - (cli M0 s.ctrl : ℤ))
      ((cli _ s.targ : ℤ) - (cli M0 s.targ : ℤ))).toNat ≤ 2
    omega
  have hweight_le_2len : ∀ L : List (ChunkStep 4), matchingWeight M0 L ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a b ih =>
      simp only [matchingWeight_cons, List.length_cons]
      have := hstep_le2 a
      omega
  have hL0_ge2 : 2 ≤ (solveMaxWeightMatching M0).length := by
    have := hweight_le_2len (solveMaxWeightMatching M0); omega
  -- Any matching on `Fin 4` has at most `2` edges (each edge covers 2 distinct qubits).
  have hmatch_le2 : ∀ L : List (ChunkStep 4), IsStepMatching L → L.length ≤ 2 := by
    intro L hL
    let verts (L' : List (ChunkStep 4)) : List (Fin 4) := L'.flatMap fun s => [s.ctrl, s.targ]
    have hnodup : (verts L).Nodup := by
      induction L with
      | nil => simp [verts]
      | cons a b ih =>
        rw [isStepMatching_cons] at hL
        simp only [verts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, ?_, ih hL.2⟩
        · simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and,
            List.not_mem_nil, or_false]
          exact ⟨a.ne, fun t ht => ⟨(hL.1 t ht).1, (hL.1 t ht).2.1⟩⟩
        · simp only [List.mem_flatMap, not_exists, not_and, List.mem_cons, not_or,
            List.not_mem_nil, or_false]
          exact fun t ht => ⟨(hL.1 t ht).2.2.1, (hL.1 t ht).2.2.2⟩
    have hlen_verts : (verts L).length = 2 * L.length := by
      clear hL hnodup
      induction L with
      | nil => simp [verts]
      | cons a b ih =>
        dsimp only [verts] at ih ⊢
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    have hcard_le : (verts L).length ≤ 4 := by
      have := hnodup.length_le_card
      simpa using this
    omega
  have hL0_len : (solveMaxWeightMatching M0).length = 2 :=
    le_antisymm (hmatch_le2 _ hmax.1.1) hL0_ge2
  have hL0_mem : solveMaxWeightMatching M0 ∈ depthSynthesisLayers ps := by
    rw [depthSynthesisLayers, depthSynthesisLayersWith]
    split
    · rename_i heq
      have hlen := hM0_perm.length_eq
      change M0 = [] at heq
      rw [heq] at hlen; simp at hlen
    · rename_i v rest heq
      change M0 = v :: rest at heq
      rw [← heq]
      exact List.mem_cons_self
  have hL0_match : IsStepMatching (solveMaxWeightMatching M0) :=
    depthSynthesisLayers_all_matchings ps _ hL0_mem
  have hdepth_lt :
      entanglingDepth (depthSynthesisLayers ps) < cnotCount (depthSynthesisNoS ps) := by
    rw [depthSynthesisNoS, cnotCount_chunkStepsToCircuitNoS, depthSynthesisSteps, entanglingDepth]
    have hall_ne : ∀ L ∈ depthSynthesisLayers ps, 1 ≤ L.length := by
      have haux : ∀ (dm : DepthMeasure) (M' : List (PauliVec 4)), depthMeasure M' = dm →
          ∀ L ∈ depthSynthesisLayers M', 1 ≤ L.length := by
        intro dm
        induction dm using wf_depthLt.induction with
        | h dm ih =>
          intro M' hdm L hL
          rw [depthSynthesisLayers, depthSynthesisLayersWith] at hL
          split at hL
          · simp at hL
          · rename_i v rest heq
            rcases List.mem_cons.mp hL with rfl | hL'
            · have hne := maxWeightMatching_nonempty (dropSupportOne_head_ge_two heq)
                (solveMaxWeightMatching_isMaxWeight (v :: rest))
              exact Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne |> Nat.ne_of_gt)
            · have hlt : DepthLt (depthMeasure ((v :: rest).map
                  (applyChunkSteps (solveMaxWeightMatching (v :: rest))))) dm := by
                rw [← hdm]
                exact depthMeasure_step_lt M' solveMaxWeightMatching
                  (fun M'' => (solveMaxWeightMatching_isMaxWeight M'').1)
                  (fun v' r' hv' =>
                    maxWeightMatching_nonempty hv' (solveMaxWeightMatching_isMaxWeight (v' :: r')))
                  heq
              exact ih _ hlt _ rfl L hL'
      exact haux (depthMeasure ps) ps rfl
    have hsum_gt : ∀ (ls : List (List (ChunkStep 4))),
        (∀ L ∈ ls, 1 ≤ L.length) → (∃ L ∈ ls, 2 ≤ L.length) → ls.length < ls.flatten.length := by
      intro ls
      induction ls with
      | nil => intro _ ⟨_, h, _⟩; simp at h
      | cons hd tl ih =>
        intro h1 ⟨L, hL, hL2⟩
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        have htl_ge : ∀ (ms : List (List (ChunkStep 4))),
            (∀ M ∈ ms, 1 ≤ M.length) → ms.length ≤ ms.flatten.length := by
          intro ms hm
          induction ms with
          | nil => simp
          | cons a b ihb =>
            simp only [List.length_cons, List.flatten_cons, List.length_append]
            have := hm a List.mem_cons_self
            have := ihb (fun x hx => hm x (List.mem_cons_of_mem a hx))
            omega
        rcases List.mem_cons.mp hL with heq | hL'
        · subst heq
          have := htl_ge tl (fun x hx => h1 x (List.mem_cons_of_mem L hx)); omega
        · have hhd := h1 hd List.mem_cons_self
          have := ih (fun x hx => h1 x (List.mem_cons_of_mem hd hx)) ⟨L, hL', hL2⟩
          omega
    exact hsum_gt _ hall_ne ⟨solveMaxWeightMatching M0, hL0_mem, by omega⟩
  exact ⟨hnet, helem, ⟨solveMaxWeightMatching M0, hL0_mem, hL0_len, hL0_match⟩, hdepth_lt⟩

end Papers.arxiv_2404_03280

