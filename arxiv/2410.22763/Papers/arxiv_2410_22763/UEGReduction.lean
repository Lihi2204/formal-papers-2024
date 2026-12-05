module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.Encoding
public import PaperLib.Computability.Complexity.UndirectedEdgeGeography.Hardness

/-!
# UEG Reduction: Induced Model and Formula Semantic Correspondence

Formalizes the induced model `M_G`, induced formula `φ_G`, and game-formula semantic
correspondence from Section 3.3.1 of Xiaolong Liang and Yì N. Wáng,
*Epistemic Skills: Logical Dynamics of Knowing and Forgetting* (`arXiv:2410.22763`, EPTCS 409,
2024):

* Induced model `M_G` (`example.tex:757-766`) and induced formula `φ_G` (Definition `def:indf`,
  `example.tex:770-788`), together with their variants for `□` and `⊟` (Remark,
  `example.tex:906-908`).
* Lemma (`example.tex:802-804`): Player I has a winning strategy in UEG on `(G, d)` iff
  `M_G, d ⊨ φ_G`.
* Sublanguage membership of `φ_G` and token-tag characterization `inSublanguage_iff_tokens_all`.

Polynomial-time computability of the reduction and `PSPACE`-hardness are proved in
`Papers.arxiv_2410_22763.PSpaceHard`.

## Main definitions

* `Papers.arxiv_2410_22763.QuantMode`: selects `⊞`, `□`, or `⊟` for the reduction.
* `Papers.arxiv_2410_22763.inducedModel`: the induced finite model `M_G` (with `C ≡ ∅` for
  `⊞`/`□`, and `C(a_i) = {s_e | e ∈ R}` for `⊟`).
* `Papers.arxiv_2410_22763.inducedFormula`: the induced formula `φ_G` (`def:indf`).
* `Papers.arxiv_2410_22763.reduceUEG`: the reduction from UEG to model checking.

## Main results

* `Papers.arxiv_2410_22763.ueg_iff_satisfies_induced`: Lemma (`example.tex:802`).
* `Papers.arxiv_2410_22763.reduceUEG_mem_iff`: semantic correctness of `reduceUEG`.
* `Papers.arxiv_2410_22763.inSublanguage_iff_tokens_all`: token-tag sublanguage check.
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity PaperLib.Complexity.UndirectedEdgeGeography
  FinFormula

/-- Quantifier modality used in the UEG reduction (`⊞`, `□`, or `⊟`). -/
inductive QuantMode : Type
  | boxplus
  | box
  | boxminus
  deriving DecidableEq, Repr, Inhabited

namespace QuantMode

/-- The corresponding `Op` of a `QuantMode`. -/
@[expose]
def toOp : QuantMode → Op
  | .boxplus => .boxplus
  | .box => .box
  | .boxminus => .boxminus

/-- Universal quantifier constructor for a `QuantMode`. -/
@[expose]
def mkBox : QuantMode → ℕ → FinFormula → FinFormula
  | .boxplus => FinFormula.boxplus
  | .box => FinFormula.box
  | .boxminus => FinFormula.boxminus

/-- Existential quantifier constructor for a `QuantMode`. -/
@[expose]
def mkDiamond : QuantMode → ℕ → FinFormula → FinFormula
  | .boxplus => FinFormula.diamondplus
  | .box => FinFormula.diamond
  | .boxminus => FinFormula.diamondminus

end QuantMode

/-! ### Induced model `M_G` and induced formula `φ_G` -/

/-- Unique skill encoding an unordered pair `{x, y}` of world indices. -/
@[expose]
def edgeSkill (x y : ℕ) : ℕ :=
  Nat.pair (min x y) (max x y)

theorem edgeSkill_symm (x y : ℕ) : edgeSkill x y = edgeSkill y x := by
  simp [edgeSkill, min_comm, max_comm]

theorem edgeSkill_eq_iff {x y x' y' : ℕ} :
    edgeSkill x y = edgeSkill x' y' ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  simp only [edgeSkill, Nat.pair_eq_pair]
  omega

/-- The list of all undirected edge pairs `(i, j)` (`i < j < |V|`) adjacent in `G`. -/
@[expose]
def undirEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun i =>
    (List.range V.length).flatMap fun j =>
      if decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0) then [(i, j)] else []

/-- Number of undirected edges `|R|` of `G` on its declared vertices. -/
@[expose]
def undirEdgeCount (G : Graph) : ℕ :=
  (undirEdgePairs G).length

/-- Smallest positive even integer `n ≥ |R|` (`example.tex:771`). -/
@[expose]
def evenMoveCount (G : Graph) : ℕ :=
  let r := undirEdgeCount G
  if r = 0 then 2 else if r % 2 = 0 then r else r + 1

theorem evenMoveCount_ge (G : Graph) : undirEdgeCount G ≤ evenMoveCount G := by
  unfold evenMoveCount; dsimp only; split_ifs <;> omega

theorem two_le_evenMoveCount (G : Graph) : 2 ≤ evenMoveCount G := by
  unfold evenMoveCount; dsimp only; split_ifs <;> omega

theorem evenMoveCount_even (G : Graph) : evenMoveCount G % 2 = 0 := by
  unfold evenMoveCount; dsimp only; split_ifs <;> omega

/-- All skills assigned to undirected edges of `G`. -/
@[expose]
def allEdgeSkills (G : Graph) : List ℕ :=
  (undirEdgePairs G).map fun p => edgeSkill p.1 p.2

/-- The **induced model** `M_G` (`example.tex:757-766`, and `boxminus` variant `example.tex:907`).
For `V = G.distinctVertices` nonempty, worlds are `Fin V.length` with `E(i, j) = {edgeSkill i j}`
iff `V[i]` and `V[j]` are adjacent in `G`, and `β(i) = {i}`. -/
@[expose]
def inducedModel (G : Graph) (mode : QuantMode) : FinModel :=
  let V := G.distinctVertices
  let n := evenMoveCount G
  let edges := (undirEdgePairs G).map fun p => (p.1, p.2, [edgeSkill p.1 p.2])
  let caps := match mode with
    | .boxminus => (List.range n).map fun i => (i, allEdgeSkills G)
    | _ => []
  let vals := (List.range V.length).map fun i => (i, [i])
  ⟨V.length - 1, edges, caps, vals⟩

/-- Formula `ψ_i := ¬K_{a_i} ⊥ ∧ ⋁_{x ∈ D} K_{a_i} p_x`
(Definition `def:indf`, `example.tex:773`). -/
@[expose]
def psiFormula (numD i : ℕ) : FinFormula :=
  (FinFormula.know i (FinFormula.bot 0)).neg.and
    (FinFormula.disj 0 ((List.range numD).map fun x => .know i (.atom x)))

/-- Formula `χ_i := ⋁_{x ≠ y ∈ D, j < i} (p_x ∧ K̂_{a_j} p_y ∧ K_{a_i} p_y)` (`example.tex:774`). -/
@[expose]
def chiFormula (numD i : ℕ) : FinFormula :=
  FinFormula.disj 0 ((List.range numD).flatMap fun x =>
    (List.range numD).flatMap fun y =>
      if x == y then []
      else (List.range i).map fun j =>
        (FinFormula.atom x).and ((FinFormula.kHat j (.atom y)).and (.know i (.atom y))))

/-- One 2-move layer wrapping an optional continuation `cont` (for `k` even, `k + 2 ≤ n`). -/
@[expose]
def phiStep (mode : QuantMode) (numD k : ℕ) (cont : Option FinFormula) : FinFormula :=
  let ψ1 := psiFormula numD k
  let χ1 := chiFormula numD k
  let ψ2 := psiFormula numD (k + 1)
  let χ2 := chiFormula numD (k + 1)
  let inner2 := match cont with
    | none => ψ2.neg.or χ2
    | some next => ψ2.neg.or (χ2.or (FinFormula.kHat (k + 1) next))
  mode.mkDiamond k (ψ1.and (χ1.neg.and (.know k (mode.mkBox (k + 1) inner2))))

/-- Tail of the induced formula starting at even index `2 * (half - m)` for `m` remaining
2-move rounds (`1 ≤ m ≤ half`). -/
@[expose]
def phiTail (mode : QuantMode) (numD half : ℕ) : ℕ → FinFormula
  | 0 => phiStep mode numD (2 * (half - 1)) none
  | m + 1 => phiStep mode numD (2 * (half - (m + 2))) (some (phiTail mode numD half m))

/-- The **induced formula** `φ_G` (Definition `def:indf`, `example.tex:770-788`, and
`box`/`boxminus` variants from the Remark at `example.tex:906-908`). -/
@[expose]
def inducedFormula (G : Graph) (mode : QuantMode) : FinFormula :=
  let half := evenMoveCount G / 2
  phiTail mode G.distinctVertices.length half (half - 1)

/-- The polynomial-time reduction from `UndirectedEdgeGeography` to `ModelChecking {mode.toOp}`:
valid instances `(G, d)` with `d ∈ G.vertices` map to `(M_G, idx(d), φ_G)`, and invalid ones map
to a fixed rejecting instance. -/
@[expose]
def reduceUEG (mode : QuantMode) (x : UndirectedEdgeGeographyInstance) : ModelCheckingInstance :=
  if decide (x.start ∈ x.graph.vertices) then
    ⟨inducedModel x.graph mode, x.graph.distinctVertices.idxOf x.start, inducedFormula x.graph mode⟩
  else
    ⟨⟨0, [], [], []⟩, 0, .atom 0⟩

theorem QuantMode.mkBox_eq : ∀ (mode : QuantMode) (a : ℕ) (φ : FinFormula),
    mode.mkBox a φ = match mode with
      | .boxplus => .boxplus a φ
      | .box => .box a φ
      | .boxminus => .boxminus a φ := by
  intro mode; cases mode <;> intros <;> rfl

theorem QuantMode.mkDiamond_eq : ∀ (mode : QuantMode) (a : ℕ) (φ : FinFormula),
    mode.mkDiamond a φ = match mode with
      | .boxplus => FinFormula.diamondplus a φ
      | .box => FinFormula.diamond a φ
      | .boxminus => FinFormula.diamondminus a φ := by
  intro mode; cases mode <;> intros <;> rfl

theorem undirEdgePairs_eq_flatMap (G : Graph) :
    undirEdgePairs G =
      let V := G.distinctVertices
      (List.range V.length).flatMap fun i =>
        (List.range V.length).flatMap fun j =>
          if decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0) then [(i, j)] else [] := rfl

theorem undirEdgeCount_eq_length (G : Graph) : undirEdgeCount G = (undirEdgePairs G).length := rfl

theorem evenMoveCount_eq_ite (G : Graph) :
    evenMoveCount G =
      let r := undirEdgeCount G
      if r = 0 then 2 else if r % 2 = 0 then r else r + 1 := rfl

theorem allEdgeSkills_eq_map (G : Graph) :
    allEdgeSkills G = (undirEdgePairs G).map fun p => edgeSkill p.1 p.2 := rfl

theorem inducedModel_eq_mk (G : Graph) (mode : QuantMode) :
    inducedModel G mode =
      let V := G.distinctVertices
      let n := evenMoveCount G
      let edges := (undirEdgePairs G).map fun p => (p.1, p.2, [edgeSkill p.1 p.2])
      let caps := match mode with
        | .boxminus => (List.range n).map fun i => (i, allEdgeSkills G)
        | _ => []
      let vals := (List.range V.length).map fun i => (i, [i])
      ⟨V.length - 1, edges, caps, vals⟩ := rfl

theorem psiFormula_eq_and (numD i : ℕ) :
    psiFormula numD i =
      (FinFormula.know i (FinFormula.bot 0)).neg.and
        (FinFormula.disj 0 ((List.range numD).map fun x => .know i (.atom x))) := rfl

theorem chiFormula_eq_disj (numD i : ℕ) :
    chiFormula numD i =
      FinFormula.disj 0 ((List.range numD).flatMap fun x =>
        (List.range numD).flatMap fun y =>
          if x == y then []
          else (List.range i).map fun j =>
            (FinFormula.atom x).and ((FinFormula.kHat j (.atom y)).and (.know i (.atom y)))) :=
  rfl

theorem phiStep_eq_mkDiamond (mode : QuantMode) (numD k : ℕ) (cont : Option FinFormula) :
    phiStep mode numD k cont =
      let ψ1 := psiFormula numD k
      let χ1 := chiFormula numD k
      let ψ2 := psiFormula numD (k + 1)
      let χ2 := chiFormula numD (k + 1)
      let inner2 := match cont with
        | none => ψ2.neg.or χ2
        | some next => ψ2.neg.or (χ2.or (FinFormula.kHat (k + 1) next))
      mode.mkDiamond k (ψ1.and (χ1.neg.and (.know k (mode.mkBox (k + 1) inner2)))) := rfl

theorem inducedFormula_eq_phiTail (G : Graph) (mode : QuantMode) :
    inducedFormula G mode =
      let half := evenMoveCount G / 2
      phiTail mode G.distinctVertices.length half (half - 1) := rfl

theorem reduceUEG_eq_ite (mode : QuantMode) (x : UndirectedEdgeGeographyInstance) :
    reduceUEG mode x =
      if decide (x.start ∈ x.graph.vertices) then
        ⟨inducedModel x.graph mode, x.graph.distinctVertices.idxOf x.start,
          inducedFormula x.graph mode⟩
      else ⟨⟨0, [], [], []⟩, 0, .atom 0⟩ := rfl

/-! ### Semantic correctness of the induced model and formula -/

private theorem mem_undirEdgePairs_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ undirEdgePairs G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [undirEdgePairs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', h⟩
    split_ifs at h with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hc
      exact ⟨hi', hj', hc.1, hc.2⟩
    · simp at h
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨i, hi, j, hj, ?_⟩
    have hc : (decide (i < j) &&
        G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨hij, hadj⟩
    rw [hc]; simp

private theorem inducedModel_numWorlds_succ_eq {G : Graph} {mode : QuantMode}
    (hV : G.distinctVertices ≠ []) :
    (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
  have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hV
  simp [inducedModel]; omega

/-- World-index characterization of edges in `(inducedModel G mode).toModel`. -/
private theorem inducedModel_edge_iff {G : Graph} {mode : QuantMode}
    {w u : Fin ((inducedModel G mode).numWorlds + 1)} {s : ℕ}
    (hV : G.distinctVertices ≠ []) :
    s ∈ (inducedModel G mode).toModel.edge w u ↔
      G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0) (G.distinctVertices.getD u.val 0) ∧
        s = edgeSkill w.val u.val := by
  have hlen := inducedModel_numWorlds_succ_eq (mode := mode) hV
  have hw : w.val < G.distinctVertices.length := hlen ▸ w.isLt
  have hu : u.val < G.distinctVertices.length := hlen ▸ u.isLt
  rw [FinModel.toModel_edge_eq]
  simp only [inducedModel, Set.mem_ofPred_eq, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨a, b, S, ⟨i, j, hij, hmk⟩, hcond, hs⟩
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨rfl, rfl, rfl⟩ := hmk
    rw [mem_undirEdgePairs_iff] at hij
    simp only [List.mem_singleton] at hs
    subst hs
    rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hij.2.2.2, rfl⟩
    · exact ⟨hij.2.2.2.symm, edgeSkill_symm _ _⟩
  · rintro ⟨hadj, rfl⟩
    have hne : w.val ≠ u.val := fun heq => by rw [heq] at hadj; exact hadj.ne rfl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨w.val, u.val, [edgeSkill w.val u.val],
        ⟨w.val, u.val, mem_undirEdgePairs_iff.2 ⟨hw, hu, hlt, hadj⟩, rfl⟩,
        Or.inl ⟨rfl, rfl⟩, List.mem_singleton.2 rfl⟩
    · refine ⟨u.val, w.val, [edgeSkill u.val w.val],
        ⟨u.val, w.val, mem_undirEdgePairs_iff.2 ⟨hu, hw, hgt, hadj.symm⟩, rfl⟩,
        Or.inr ⟨rfl, rfl⟩, List.mem_singleton.2 (edgeSkill_symm _ _)⟩

/-- Valuation characterization of `(inducedModel G mode).toModel`. -/
private theorem inducedModel_val_iff {G : Graph} {mode : QuantMode}
    {w : Fin ((inducedModel G mode).numWorlds + 1)} {p : ℕ}
    (hV : G.distinctVertices ≠ []) :
    p ∈ (inducedModel G mode).toModel.val w ↔ p = w.val := by
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hV
    simp [inducedModel]; omega
  have hw : w.val < G.distinctVertices.length := hlen ▸ w.isLt
  rw [FinModel.toModel_val_eq]
  simp only [inducedModel, Set.mem_ofPred_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, -, rfl⟩, rfl, hp⟩
    simpa using hp
  · rintro rfl
    exact ⟨(w.val, [w.val]), ⟨w.val, hw, rfl⟩, rfl, by simp⟩

/-- Number of undirected edges on `Fin V.length` equals `undirEdgeCount G`. -/
private theorem card_undirEdges_eq {G : Graph}
    [DecidablePred fun e : Sym2 (Fin G.distinctVertices.length) =>
      ∃ w u : Fin G.distinctVertices.length, e = s(w, u) ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0)
          (G.distinctVertices.getD u.val 0)] :
    (Finset.univ.filter fun e : Sym2 (Fin G.distinctVertices.length) =>
      ∃ w u : Fin G.distinctVertices.length, e = s(w, u) ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0)
          (G.distinctVertices.getD u.val 0)).card = undirEdgeCount G := by
  let S := Finset.univ.filter fun e : Sym2 (Fin G.distinctVertices.length) =>
    ∃ w u : Fin G.distinctVertices.length, e = s(w, u) ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0) (G.distinctVertices.getD u.val 0)
  have hnodup : (undirEdgePairs G).Nodup := by
    unfold undirEdgePairs
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => by split_ifs <;> simp, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne p hp₁ hp₂ => ?_
      dsimp only at hp₁ hp₂
      split_ifs at hp₁ hp₂ <;> simp_all
    · refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ => ?_
      simp only [List.mem_flatMap, List.mem_range] at hp₁ hp₂
      obtain ⟨j₁, -, h1⟩ := hp₁
      obtain ⟨j₂, -, h2⟩ := hp₂
      split_ifs at h1 h2 <;> simp_all
  have hbij : S.card = (undirEdgePairs G).toFinset.card := by
    symm
    refine Finset.card_bij
      (fun p hp =>
        let h := mem_undirEdgePairs_iff.1 (List.mem_toFinset.1 hp)
        s((⟨p.1, h.1⟩ : Fin G.distinctVertices.length), ⟨p.2, h.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      have h := mem_undirEdgePairs_iff.1 (List.mem_toFinset.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, rfl, h.2.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_undirEdgePairs_iff.1 (List.mem_toFinset.1 hp₁)
      have h2 := mem_undirEdgePairs_iff.1 (List.mem_toFinset.1 hp₂)
      rw [Sym2.eq_iff] at heq
      cases heq with
      | inl h => exact Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2)
      | inr h =>
        have : p₁.1 = p₂.2 := congrArg Fin.val h.1
        have : p₁.2 = p₂.1 := congrArg Fin.val h.2
        omega
    · intro e he
      obtain ⟨-, w, u, rfl, hadj⟩ := Finset.mem_filter.1 he
      have hne : w.val ≠ u.val := fun heq => by rw [heq] at hadj; exact hadj.ne rfl
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(w.val, u.val), List.mem_toFinset.2 (mem_undirEdgePairs_iff.2
          ⟨w.isLt, u.isLt, hlt, hadj⟩), rfl⟩
      · refine ⟨(u.val, w.val), List.mem_toFinset.2 (mem_undirEdgePairs_iff.2
          ⟨u.isLt, w.isLt, hgt, hadj.symm⟩), Sym2.eq_swap⟩
  change S.card = undirEdgeCount G
  rw [hbij, List.toFinset_card_of_nodup hnodup, undirEdgeCount]

/-- Exact semantic characterization of `psiFormula` when `|V| ≥ 2`: in `M_G` with arbitrary
capability function `C`, `psiFormula` holds for agent `i` at world `w` iff `C(i)` is the singleton
`{edgeSkill w u}` for a unique neighbor `u` of `w`. -/
private theorem satisfies_psi_iff {G : Graph} {mode : QuantMode}
    (hD : 2 ≤ G.distinctVertices.length) (C : ℕ → Set ℕ)
    {w : Fin ((inducedModel G mode).numWorlds + 1)} {i : ℕ} :
    Satisfies { (inducedModel G mode).toModel with cap := C } w
        (psiFormula G.distinctVertices.length i).toFormula ↔
      ∃ u : Fin ((inducedModel G mode).numWorlds + 1),
        G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0)
          (G.distinctVertices.getD u.val 0) ∧
        C i = {edgeSkill w.val u.val} ∧
        (∀ v : Fin ((inducedModel G mode).numWorlds + 1),
          C i ⊆ (inducedModel G mode).toModel.edge w v ↔ v = u) := by
  have hV : G.distinctVertices ≠ [] := by
    intro h; rw [h] at hD; simp at hD
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    simp [inducedModel]; omega
  simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_disj,
    FinFormula.toFormula_neg, FinFormula.toFormula_know, satisfies_and, satisfies_neg,
    satisfies_know, satisfies_disj_iff,
    List.mem_map, List.mem_range, not_forall, exists_prop, not_false_eq_true, and_true,
    FinFormula.toFormula_bot, satisfies_bot]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hkx⟩⟩
    have hsub : ∀ v, C i ⊆ (inducedModel G mode).toModel.edge w v → v.val = x := by
      intro v hv
      exact ((inducedModel_val_iff hV).1 (hkx v hv)).symm
    have hu_eq : u.val = x := hsub u hu
    have huniq : ∀ v, C i ⊆ (inducedModel G mode).toModel.edge w v ↔ v = u := fun v =>
      ⟨fun hv => Fin.ext ((hsub v hv).trans hu_eq.symm), fun h => h ▸ hu⟩
    have hne : (C i).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨v, hv⟩ : ∃ v : Fin ((inducedModel G mode).numWorlds + 1), v ≠ u := by
        by_cases hu0 : u.val = 0
        · refine ⟨⟨1, by rw [hlen]; omega⟩, fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega⟩
        · refine ⟨⟨0, by rw [hlen]; omega⟩, fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega⟩
      exact hv ((huniq v).1 (hempty ▸ Set.empty_subset _))
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨hadj, rfl⟩ := (inducedModel_edge_iff hV).1 (hu hs₀)
    refine ⟨u, hadj, ?_, huniq⟩
    ext s
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hs => ((inducedModel_edge_iff hV).1 (hu hs)).2, fun hs => hs ▸ hs₀⟩
  · rintro ⟨u, hadj, hCi, huniq⟩
    refine ⟨⟨u, (huniq u).2 rfl⟩, ⟨(FinFormula.know i (.atom u.val)).toFormula,
      ⟨.know i (.atom u.val), ⟨u.val, hlen ▸ u.isLt, rfl⟩, rfl⟩, fun v hv => ?_⟩⟩
    rw [(huniq v).1 hv]
    exact (inducedModel_val_iff hV).2 rfl

/-- Exact semantic characterization of `chiFormula` when agent `i` uniquely accesses `u ≠ w`
(as guaranteed by `psiFormula`): `chiFormula` holds at `w` iff some earlier agent `j < i` already
accesses `u` from `w`. -/
private theorem satisfies_chi_iff {G : Graph} {mode : QuantMode}
    (hV : G.distinctVertices ≠ []) (C : ℕ → Set ℕ)
    {w u : Fin ((inducedModel G mode).numWorlds + 1)} {i : ℕ}
    (huw : u ≠ w)
    (huniq : ∀ v : Fin ((inducedModel G mode).numWorlds + 1),
      C i ⊆ (inducedModel G mode).toModel.edge w v ↔ v = u) :
    Satisfies { (inducedModel G mode).toModel with cap := C } w
        (chiFormula G.distinctVertices.length i).toFormula ↔
      ∃ j < i, C j ⊆ (inducedModel G mode).toModel.edge w u := by
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hV
    simp [inducedModel]; omega
  simp only [chiFormula, FinFormula.toFormula_disj, satisfies_disj_iff, List.mem_map,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, hmem⟩, rfl⟩, hsat⟩
    split_ifs at hmem with hxy
    · simp at hmem
    · simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      simp only [FinFormula.toFormula_and, FinFormula.toFormula_kHat, satisfies_and,
        satisfies_kHat] at hsat
      obtain ⟨-, ⟨v, hjv, hvy⟩, hiy⟩ := hsat
      have huy : u.val = y := ((inducedModel_val_iff hV).1 (hiy u ((huniq u).2 rfl))).symm
      have hvy' : v.val = y := ((inducedModel_val_iff hV).1 hvy).symm
      have hvu : v = u := Fin.ext (hvy'.trans huy.symm)
      exact ⟨j, hj, hvu ▸ hjv⟩
  · rintro ⟨j, hj, hju⟩
    refine ⟨((FinFormula.atom w.val).and
        ((FinFormula.kHat j (.atom u.val)).and (.know i (.atom u.val)))).toFormula,
      ⟨(FinFormula.atom w.val).and
        ((FinFormula.kHat j (.atom u.val)).and (.know i (.atom u.val))),
        ⟨w.val, hlen ▸ w.isLt, u.val, hlen ▸ u.isLt, ?_⟩, rfl⟩, ?_⟩
    · have hne : (w.val == u.val) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => huw (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, Bool.false_eq_true, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
    · simp only [FinFormula.toFormula_and, FinFormula.toFormula_kHat, satisfies_and,
        satisfies_kHat]
      refine ⟨(inducedModel_val_iff hV).2 rfl,
        ⟨u, hju, (inducedModel_val_iff hV).2 rfl⟩, fun v hv => ?_⟩
      rw [(huniq v).1 hv]
      exact (inducedModel_val_iff hV).2 rfl

/-- Converting a world index `Fin (numWorlds + 1)` to its vertex in `G.distinctVertices`. -/
private def worldVertex (G : Graph) (mode : QuantMode)
    (w : Fin ((inducedModel G mode).numWorlds + 1)) : ℕ :=
  G.distinctVertices.getD w.val 0

private theorem worldVertex_mem {G : Graph} {mode : QuantMode}
    (hV : G.distinctVertices ≠ []) (w : Fin ((inducedModel G mode).numWorlds + 1)) :
    worldVertex G mode w ∈ G.vertices := by
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hV
    simp [inducedModel]; omega
  have hw : w.val < G.distinctVertices.length := hlen ▸ w.isLt
  unfold worldVertex
  rw [List.getD_eq_getElem _ _ hw]
  exact Graph.mem_distinctVertices.1 (List.getElem_mem hw)

private theorem worldVertex_inj {G : Graph} {mode : QuantMode}
    (hV : G.distinctVertices ≠ []) {w u : Fin ((inducedModel G mode).numWorlds + 1)}
    (h : worldVertex G mode w = worldVertex G mode u) : w = u := by
  have hlen := inducedModel_numWorlds_succ_eq (mode := mode) hV
  have hw : w.val < G.distinctVertices.length := hlen ▸ w.isLt
  have hu : u.val < G.distinctVertices.length := hlen ▸ u.isLt
  unfold worldVertex at h
  rw [List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hu] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).1 h)

/-- Helper: every skill update quantifier in `mode` can produce any singleton `{edgeSkill w u}`
when `w, u` are adjacent in `G` and the initial capability of agent `k` matches `mode`. -/
private theorem exists_quant_singleton {G : Graph} {mode : QuantMode}
    {C : ℕ → Set ℕ} {k : ℕ}
    {w u : Fin ((inducedModel G mode).numWorlds + 1)}
    (hV : G.distinctVertices ≠ [])
    (hadj : G.toSimpleGraph.Adj (worldVertex G mode w) (worldVertex G mode u))
    (hinit : C k = (inducedModel G mode).toModel.cap k)
    (hk : k < evenMoveCount G) :
    ∃ S : Finset ℕ, S.Nonempty ∧
      (match mode with
        | .boxplus => capAdd C k (S : Set ℕ)
        | .box => capAssign C k (S : Set ℕ)
        | .boxminus => capSub C k (S : Set ℕ)) k = {edgeSkill w.val u.val} := by
  have hlen := inducedModel_numWorlds_succ_eq (mode := mode) hV
  have hw : w.val < G.distinctVertices.length := hlen ▸ w.isLt
  have hu : u.val < G.distinctVertices.length := hlen ▸ u.isLt
  have hne : w.val ≠ u.val := fun heq => by
    have : worldVertex G mode w = worldVertex G mode u := by simp [worldVertex, heq]
    rw [this] at hadj; exact hadj.ne rfl
  cases mode with
  | boxplus =>
    have hCk : C k = ∅ := by
      rw [hinit]; ext s; simp [FinModel.toModel_cap_eq, inducedModel]
    refine ⟨{edgeSkill w.val u.val}, Finset.singleton_nonempty _, ?_⟩
    simp [capAdd_apply, hCk]
  | box =>
    refine ⟨{edgeSkill w.val u.val}, Finset.singleton_nonempty _, ?_⟩
    simp [capAssign_apply]
  | boxminus =>
    -- Initial `C k` is `allEdgeSkills G`, which contains `edgeSkill w.val u.val`!
    have hmem : edgeSkill w.val u.val ∈ allEdgeSkills G := by
      simp only [allEdgeSkills, List.mem_map, Prod.exists]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨w.val, u.val, mem_undirEdgePairs_iff.2 ⟨hw, hu, hlt, hadj⟩, rfl⟩
      · exact ⟨u.val, w.val, mem_undirEdgePairs_iff.2 ⟨hu, hw, hgt, hadj.symm⟩, edgeSkill_symm _ _⟩
    have hCk : C k = {s | s ∈ allEdgeSkills G} := by
      rw [hinit]
      ext s
      simp only [FinModel.toModel_cap_eq, inducedModel, Set.mem_ofPred_eq, List.mem_map,
        List.mem_range]
      exact ⟨fun ⟨_, ⟨i, _, rfl⟩, _, hs⟩ => hs, fun hs => ⟨(k, allEdgeSkills G), ⟨k, hk, rfl⟩,
        rfl, hs⟩⟩
    -- Subtract all other edge skills plus a fresh skill `s_fresh ∉ allEdgeSkills G` so `S` is
    -- nonempty!
    let S_all : Finset ℕ := (allEdgeSkills G).toFinset
    obtain ⟨s_fresh, hs_fresh⟩ := Infinite.exists_notMem_finset S_all
    let S : Finset ℕ := insert s_fresh (S_all.erase (edgeSkill w.val u.val))
    refine ⟨S, Finset.insert_nonempty _ _, ?_⟩
    ext s
    simp only [capSub_apply, ite_true, Set.mem_sdiff, Finset.mem_coe, S, Finset.mem_insert,
      Finset.mem_erase, List.mem_toFinset, S_all, hCk, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hnot⟩
      push Not at hnot
      by_contra hne_s
      exact hnot.2 hne_s hs
    · rintro rfl
      refine ⟨hmem, fun h => ?_⟩
      rcases h with heq | ⟨hne', _⟩
      · exact hs_fresh (heq ▸ List.mem_toFinset.2 hmem)
      · exact hne' rfl

/-- Helper: every quantifier move `mode` leaves `cap` unchanged on all agents `≠ k`. -/
private theorem quant_cap_other (mode : QuantMode) (C : ℕ → Set ℕ) (k : ℕ) (S : Set ℕ)
    {a : ℕ} (ha : a ≠ k) :
    (match mode with
      | .boxplus => capAdd C k S
      | .box => capAssign C k S
      | .boxminus => capSub C k S) a = C a := by
  cases mode <;> simp [capAdd_apply, capAssign_apply, capSub_apply, ha]

/-- Helper: every quantifier in `mode` has semantics matching `match mode with ...`. -/
private theorem satisfies_mkDiamond_iff {n : ℕ} (mode : QuantMode) (M : Model (Fin n) ℕ ℕ ℕ)
    (w : Fin n) (a : ℕ) (φ : FinFormula) :
    Satisfies M w (mode.mkDiamond a φ).toFormula ↔
      ∃ S : Finset ℕ, S.Nonempty ∧
        Satisfies { M with cap := match mode with
          | .boxplus => capAdd M.cap a (S : Set ℕ)
          | .box => capAssign M.cap a (S : Set ℕ)
          | .boxminus => capSub M.cap a (S : Set ℕ) } w φ.toFormula := by
  cases mode <;>
    simp [QuantMode.mkDiamond, FinFormula.toFormula_diamondplus, FinFormula.toFormula_diamond,
      FinFormula.toFormula_diamondminus, Model.updateAdd_eq, Model.updateAssign_eq,
        Model.updateSub_eq]

private theorem satisfies_mkBox_iff {n : ℕ} (mode : QuantMode) (M : Model (Fin n) ℕ ℕ ℕ)
    (w : Fin n) (a : ℕ) (φ : FinFormula) :
    Satisfies M w (mode.mkBox a φ).toFormula ↔
      ∀ S : Finset ℕ, S.Nonempty →
        Satisfies { M with cap := match mode with
          | .boxplus => capAdd M.cap a (S : Set ℕ)
          | .box => capAssign M.cap a (S : Set ℕ)
          | .boxminus => capSub M.cap a (S : Set ℕ) } w φ.toFormula := by
  cases mode with
  | boxplus => simp [QuantMode.mkBox, satisfies_boxplus, Model.updateAdd_eq]
  | box => simp [QuantMode.mkBox, satisfies_box, Model.updateAssign_eq]
  | boxminus => simp [QuantMode.mkBox, satisfies_boxminus, Model.updateSub_eq]

/-- Main game-formula correspondence for `phiTail` (`|V| ≥ 2`): starting at even move index
`k = 2 * (half - (m + 1))` with `used` storing the `k` previously played edges as singletons
`C(j) = {edgeSkill x_j y_j}` (`j < k`) and `C(j)` uninitialized for `j ≥ k`, Player I wins UEG
from `w` with `used` iff `phiTail mode |V| half m` is satisfied at `w`. -/
private theorem ueg_iff_satisfies_phiTail {G : Graph} {mode : QuantMode}
    (hD : 2 ≤ G.distinctVertices.length) :
    ∀ (m : ℕ), 2 * (m + 1) ≤ evenMoveCount G →
    ∀ (C : ℕ → Set ℕ) (used : List (Sym2 ℕ)) (w : Fin ((inducedModel G mode).numWorlds + 1)),
      let half := evenMoveCount G / 2
      let k := 2 * (half - (m + 1))
      (∀ j < k, ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
        C j = {edgeSkill x.val y.val} ∧ s(worldVertex G mode x, worldVertex G mode y) ∈ used) →
      (∀ e ∈ used, ∃ j < k, ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
        C j = {edgeSkill x.val y.val} ∧ e = s(worldVertex G mode x, worldVertex G mode y)) →
      (∀ j, k ≤ j → C j = (inducedModel G mode).toModel.cap j) →
      (∀ e ∈ used, ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
        e = s(worldVertex G mode x, worldVertex G mode y) ∧
        G.toSimpleGraph.Adj (worldVertex G mode x) (worldVertex G mode y)) →
      used.Nodup →
      used.length = k →
      (EdgeGeographyWins G used (worldVertex G mode w) ↔
        Satisfies { (inducedModel G mode).toModel with cap := C } w
          (phiTail mode G.distinctVertices.length half m).toFormula) := by
  have hV : G.distinctVertices ≠ [] := by intro h; rw [h] at hD; simp at hD
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    simp [inducedModel]; omega
  have heven := evenMoveCount_even G
  have hge := evenMoveCount_ge G
  have hno_extra_edge : ∀ (L : List (Sym2 ℕ)),
      L.Nodup →
      (∀ e ∈ L, ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
        e = s(worldVertex G mode x, worldVertex G mode y) ∧
        G.toSimpleGraph.Adj (worldVertex G mode x) (worldVertex G mode y)) →
      L.length ≤ undirEdgeCount G := by
    classical
    intro L hnd hvalid
    let S_V := Finset.univ.filter fun e : Sym2 (Fin G.distinctVertices.length) =>
      ∃ w u : Fin G.distinctVertices.length, e = s(w, u) ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD w.val 0)
          (G.distinctVertices.getD u.val 0)
    have hS : S_V.card = undirEdgeCount G := card_undirEdges_eq
    rw [← hS, ← List.toFinset_card_of_nodup hnd]
    let f : Sym2 ℕ → Sym2 (Fin G.distinctVertices.length) := fun e =>
      if h : ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
          e = s(worldVertex G mode x, worldVertex G mode y) then
        let x := Classical.choose h
        let y := Classical.choose (Classical.choose_spec h)
        s(⟨x.val, hlen ▸ x.isLt⟩, ⟨y.val, hlen ▸ y.isLt⟩)
      else s(⟨0, by omega⟩, ⟨0, by omega⟩)
    have hmap : ∀ e ∈ L.toFinset, f e ∈ S_V := by
      intro e he
      have he' := hvalid e (List.mem_toFinset.1 he)
      have hex : ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
          e = s(worldVertex G mode x, worldVertex G mode y) :=
        let ⟨x, y, heq, _⟩ := he'; ⟨x, y, heq⟩
      simp only [f, hex, ↓reduceDIte]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      let x := Classical.choose hex
      let y := Classical.choose (Classical.choose_spec hex)
      have hxy : e = s(worldVertex G mode x, worldVertex G mode y) :=
        Classical.choose_spec (Classical.choose_spec hex)
      obtain ⟨x', y', heq', hadj'⟩ := he'
      have hsym : s(worldVertex G mode x, worldVertex G mode y) =
          s(worldVertex G mode x', worldVertex G mode y') := hxy.symm.trans heq'
      rw [Sym2.eq_iff] at hsym
      cases hsym with
      | inl h =>
        refine ⟨⟨x.val, hlen ▸ x.isLt⟩, ⟨y.val, hlen ▸ y.isLt⟩, rfl, ?_⟩
        rw [show G.distinctVertices.getD x.val 0 = worldVertex G mode x from rfl,
            show G.distinctVertices.getD y.val 0 = worldVertex G mode y from rfl, h.1, h.2]
        exact hadj'
      | inr h =>
        refine ⟨⟨x.val, hlen ▸ x.isLt⟩, ⟨y.val, hlen ▸ y.isLt⟩, rfl, ?_⟩
        rw [show G.distinctVertices.getD x.val 0 = worldVertex G mode x from rfl,
            show G.distinctVertices.getD y.val 0 = worldVertex G mode y from rfl, h.1, h.2]
        exact hadj'.symm
    have hinj : ∀ e₁ ∈ L.toFinset, ∀ e₂ ∈ L.toFinset, f e₁ = f e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hfeq
      obtain ⟨x₁, y₁, heq₁, _⟩ := hvalid e₁ (List.mem_toFinset.1 he₁)
      obtain ⟨x₂, y₂, heq₂, _⟩ := hvalid e₂ (List.mem_toFinset.1 he₂)
      have hex₁ : ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
          e₁ = s(worldVertex G mode x, worldVertex G mode y) := ⟨x₁, y₁, heq₁⟩
      have hex₂ : ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
          e₂ = s(worldVertex G mode x, worldVertex G mode y) := ⟨x₂, y₂, heq₂⟩
      simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
      set a₁ := Classical.choose hex₁
      set b₁ := Classical.choose (Classical.choose_spec hex₁)
      set a₂ := Classical.choose hex₂
      set b₂ := Classical.choose (Classical.choose_spec hex₂)
      have hspec₁ : e₁ = s(worldVertex G mode a₁, worldVertex G mode b₁) :=
        Classical.choose_spec (Classical.choose_spec hex₁)
      have hspec₂ : e₂ = s(worldVertex G mode a₂, worldVertex G mode b₂) :=
        Classical.choose_spec (Classical.choose_spec hex₂)
      rw [hspec₁, hspec₂]
      rw [Sym2.eq_iff] at hfeq
      cases hfeq with
      | inl h =>
        have h1 : a₁ = a₂ := Fin.ext (Fin.mk.inj h.1)
        have h2 : b₁ = b₂ := Fin.ext (Fin.mk.inj h.2)
        rw [h1, h2]
      | inr h =>
        have h1 : a₁ = b₂ := Fin.ext (Fin.mk.inj h.1)
        have h2 : b₁ = a₂ := Fin.ext (Fin.mk.inj h.2)
        rw [h1, h2, Sym2.eq_swap]
    exact Finset.card_le_card_of_injOn f hmap hinj
  have hedge_sym2_eq : ∀ {x y u v : Fin ((inducedModel G mode).numWorlds + 1)},
      s(worldVertex G mode x, worldVertex G mode y) =
        s(worldVertex G mode u, worldVertex G mode v) →
      edgeSkill x.val y.val = edgeSkill u.val v.val := by
    intro x y u v h
    rw [Sym2.eq_iff] at h
    cases h with
    | inl h => rw [worldVertex_inj hV h.1, worldVertex_inj hV h.2]
    | inr h => rw [worldVertex_inj hV h.1, worldVertex_inj hV h.2, edgeSkill_symm]
  have hsub_to_sym2 : ∀ {x y w u : Fin ((inducedModel G mode).numWorlds + 1)},
      ({edgeSkill x.val y.val} : Set ℕ) ⊆ (inducedModel G mode).toModel.edge w u →
      s(worldVertex G mode w, worldVertex G mode u) =
        s(worldVertex G mode x, worldVertex G mode y) := by
    intro x y w u hsub
    have hmem := (inducedModel_edge_iff hV).1 (hsub rfl)
    rcases edgeSkill_eq_iff.1 hmem.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hx' : x = w := Fin.ext hx
      have hy' : y = u := Fin.ext hy
      rw [hx', hy']
    · have hx' : x = u := Fin.ext hx
      have hy' : y = w := Fin.ext hy
      rw [hx', hy', Sym2.eq_swap]
  intro m hm C used w
  induction m generalizing C used w with
  | zero =>
    dsimp only [phiTail, phiStep]
    set half := evenMoveCount G / 2
    set k := 2 * (half - 1)
    intro hused_fwd hused_bwd hinit hvalid hnodup hlen_u
    have hk_eq : k + 2 = evenMoveCount G := by omega
    rw [satisfies_mkDiamond_iff]
    constructor
    · intro hwin
      rw [edgeGeographyWins_iff] at hwin
      obtain ⟨u_nat, hadj, hu_mem, hnot_u, hopp_lose⟩ := hwin
      have hu_dv : u_nat ∈ G.distinctVertices := Graph.mem_distinctVertices.2 hu_mem
      obtain ⟨ui, hui, rfl⟩ := List.getElem_of_mem hu_dv
      let u : Fin ((inducedModel G mode).numWorlds + 1) := ⟨ui, hlen.symm ▸ hui⟩
      have hu_eq : worldVertex G mode u = G.distinctVertices[ui] := by
        dsimp only [worldVertex, u]; exact List.getD_eq_getElem _ _ hui
      rw [← hu_eq] at hadj hnot_u hopp_lose
      obtain ⟨S₁, hS₁, hC₁⟩ := exists_quant_singleton hV hadj (hinit k le_rfl) (by omega)
      let C₁ := match mode with
        | .boxplus => capAdd C k (S₁ : Set ℕ)
        | .box => capAssign C k (S₁ : Set ℕ)
        | .boxminus => capSub C k (S₁ : Set ℕ)
      have huniq₁ : ∀ v : Fin ((inducedModel G mode).numWorlds + 1),
          C₁ k ⊆ (inducedModel G mode).toModel.edge w v ↔ v = u := by
        intro v
        dsimp only [C₁]
        rw [hC₁, Set.singleton_subset_iff, inducedModel_edge_iff hV]
        constructor
        · rintro ⟨_, heq⟩
          rcases edgeSkill_eq_iff.1 heq with ⟨_, hvu⟩ | ⟨_, huw⟩
          · exact Fin.ext hvu.symm
          · exfalso; exact hadj.ne (by simp [worldVertex, huw])
        · rintro rfl; exact ⟨hadj, rfl⟩
      have hpsi₁ : Satisfies { (inducedModel G mode).toModel with cap := C₁ } w
          (psiFormula G.distinctVertices.length k).toFormula :=
        (satisfies_psi_iff hD C₁).2 ⟨u, hadj, hC₁, huniq₁⟩
      have huw : u ≠ w := fun h => by rw [h] at hadj; exact hadj.ne rfl
      have hnot_chi₁ : ¬ Satisfies { (inducedModel G mode).toModel with cap := C₁ } w
          (chiFormula G.distinctVertices.length k).toFormula := by
        rw [satisfies_chi_iff hV C₁ huw huniq₁]
        rintro ⟨j, hj, hju⟩
        dsimp only [C₁] at hju
        rw [quant_cap_other mode C k _ (by omega)] at hju
        obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j hj
        rw [hxy] at hju
        exact hnot_u ((hsub_to_sym2 hju) ▸ hmem)
      refine ⟨S₁, hS₁, ?_⟩
      simp only [FinFormula.toFormula_and, FinFormula.toFormula_neg, FinFormula.toFormula_know,
        satisfies_and]
      refine ⟨hpsi₁, hnot_chi₁, fun v hv => ?_⟩
      rw [(huniq₁ v).1 hv, satisfies_mkBox_iff]
      intro S₂ hS₂
      let C₂ := match mode with
        | .boxplus => capAdd C₁ (k + 1) (S₂ : Set ℕ)
        | .box => capAssign C₁ (k + 1) (S₂ : Set ℕ)
        | .boxminus => capSub C₁ (k + 1) (S₂ : Set ℕ)
      simp only [FinFormula.toFormula_or, FinFormula.toFormula_neg, satisfies_or]
      by_cases hpsi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (psiFormula G.distinctVertices.length (k + 1)).toFormula
      · right
        obtain ⟨v₂, hadj₂, hC₂, huniq₂⟩ := (satisfies_psi_iff hD C₂).1 hpsi₂
        have hv₂u : v₂ ≠ u := fun h => by rw [h] at hadj₂; exact hadj₂.ne rfl
        rw [satisfies_chi_iff hV C₂ hv₂u huniq₂]
        by_contra hnot_prev
        push Not at hnot_prev
        have hnot_v₂ : s(worldVertex G mode u, worldVertex G mode v₂) ∉
            s(worldVertex G mode w, worldVertex G mode u) :: used := by
          intro hm'
          rcases List.mem_cons.1 hm' with heq | hm_u
          · refine hnot_prev k (by omega) ?_
            dsimp only [C₂]
            rw [quant_cap_other mode C₁ (k + 1) _ (by omega)]
            dsimp only [C₁]
            rw [hC₁, Set.singleton_subset_iff, inducedModel_edge_iff hV]
            exact ⟨hadj₂, (hedge_sym2_eq heq).symm⟩
          · obtain ⟨j, hj, x, y, hxy, heq⟩ := hused_bwd _ hm_u
            refine hnot_prev j (by omega) ?_
            dsimp only [C₂]
            rw [quant_cap_other mode C₁ (k + 1) _ (by omega)]
            dsimp only [C₁]
            rw [quant_cap_other mode C k _ (by omega), hxy, Set.singleton_subset_iff,
              inducedModel_edge_iff hV]
            exact ⟨hadj₂, (hedge_sym2_eq heq).symm⟩
        rw [not_edgeGeographyWins_iff] at hopp_lose
        have hwin_v₂ := hopp_lose (worldVertex G mode v₂) hadj₂ (worldVertex_mem hV v₂) hnot_v₂
        rw [edgeGeographyWins_iff] at hwin_v₂
        obtain ⟨v₃_nat, hadj₃, hv₃_mem, hnot_v₃, _⟩ := hwin_v₂
        obtain ⟨vi₃, hvi₃, rfl⟩ :=
          List.getElem_of_mem (Graph.mem_distinctVertices.2 hv₃_mem)
        let v₃ : Fin ((inducedModel G mode).numWorlds + 1) := ⟨vi₃, hlen.symm ▸ hvi₃⟩
        have hv₃_eq : worldVertex G mode v₃ = G.distinctVertices[vi₃] := by
          dsimp only [worldVertex, v₃]; exact List.getD_eq_getElem _ _ hvi₃
        rw [← hv₃_eq] at hadj₃ hnot_v₃
        let L3 := s(worldVertex G mode v₂, worldVertex G mode v₃) ::
          s(worldVertex G mode u, worldVertex G mode v₂) ::
          s(worldVertex G mode w, worldVertex G mode u) :: used
        have hnd3 : L3.Nodup := List.nodup_cons.2 ⟨hnot_v₃, List.nodup_cons.2
          ⟨hnot_v₂, List.nodup_cons.2 ⟨hnot_u, hnodup⟩⟩⟩
        have hval3 : ∀ e ∈ L3, ∃ x y : Fin ((inducedModel G mode).numWorlds + 1),
            e = s(worldVertex G mode x, worldVertex G mode y) ∧
            G.toSimpleGraph.Adj (worldVertex G mode x) (worldVertex G mode y) := by
          intro e he
          simp only [L3, List.mem_cons] at he
          rcases he with rfl | rfl | rfl | he'
          · exact ⟨v₂, v₃, rfl, hadj₃⟩
          · exact ⟨u, v₂, rfl, hadj₂⟩
          · exact ⟨w, u, rfl, hadj⟩
          · exact hvalid e he'
        have hle := hno_extra_edge L3 hnd3 hval3
        simp only [L3, List.length_cons, hlen_u] at hle
        omega
      · left; exact hpsi₂
    · rintro ⟨S₁, -, hsat₁⟩
      simp only [FinFormula.toFormula_and, FinFormula.toFormula_neg, FinFormula.toFormula_know,
        satisfies_and] at hsat₁
      obtain ⟨hpsi₁, hnot_chi₁, hk₁⟩ := hsat₁
      let C₁ := match mode with
        | .boxplus => capAdd C k (S₁ : Set ℕ)
        | .box => capAssign C k (S₁ : Set ℕ)
        | .boxminus => capSub C k (S₁ : Set ℕ)
      obtain ⟨u, hadj, hC₁, huniq₁⟩ := (satisfies_psi_iff hD C₁).1 hpsi₁
      have huw : u ≠ w := fun h => by rw [h] at hadj; exact hadj.ne rfl
      have hnot_u : s(worldVertex G mode w, worldVertex G mode u) ∉ used := by
        intro hm_u
        obtain ⟨j, hj, x, y, hxy, heq⟩ := hused_bwd _ hm_u
        refine hnot_chi₁ ((satisfies_chi_iff hV C₁ huw huniq₁).2 ⟨j, hj, ?_⟩)
        dsimp only [C₁]
        rw [quant_cap_other mode C k _ (by omega), hxy, Set.singleton_subset_iff,
          inducedModel_edge_iff hV]
        exact ⟨hadj, (hedge_sym2_eq heq).symm⟩
      rw [edgeGeographyWins_iff]
      refine ⟨worldVertex G mode u, hadj, worldVertex_mem hV u, hnot_u, ?_⟩
      rw [not_edgeGeographyWins_iff]
      intro v₂_nat hadj₂ hv₂_mem hnot_v₂
      obtain ⟨vi₂, hvi₂, rfl⟩ :=
        List.getElem_of_mem (Graph.mem_distinctVertices.2 hv₂_mem)
      let v₂ : Fin ((inducedModel G mode).numWorlds + 1) := ⟨vi₂, hlen.symm ▸ hvi₂⟩
      have hv₂_eq : worldVertex G mode v₂ = G.distinctVertices[vi₂] := by
        dsimp only [worldVertex, v₂]; exact List.getD_eq_getElem _ _ hvi₂
      rw [← hv₂_eq] at hadj₂ hnot_v₂
      have hbox := hk₁ u ((huniq₁ u).2 rfl)
      rw [satisfies_mkBox_iff] at hbox
      have hinit₁ : C₁ (k + 1) = (inducedModel G mode).toModel.cap (k + 1) :=
        (quant_cap_other mode C k _ (by omega)).trans (hinit (k + 1) (by omega))
      obtain ⟨S₂, hS₂, hC₂⟩ := exists_quant_singleton hV hadj₂ hinit₁ (by omega)
      let C₂ := match mode with
        | .boxplus => capAdd C₁ (k + 1) (S₂ : Set ℕ)
        | .box => capAssign C₁ (k + 1) (S₂ : Set ℕ)
        | .boxminus => capSub C₁ (k + 1) (S₂ : Set ℕ)
      have huniq₂ : ∀ v : Fin ((inducedModel G mode).numWorlds + 1),
          C₂ (k + 1) ⊆ (inducedModel G mode).toModel.edge u v ↔ v = v₂ := by
        intro v
        dsimp only [C₂]
        rw [hC₂, Set.singleton_subset_iff, inducedModel_edge_iff hV]
        constructor
        · rintro ⟨_, heq⟩
          rcases edgeSkill_eq_iff.1 heq with ⟨_, hv⟩ | ⟨_, hv₂u⟩
          · exact Fin.ext hv.symm
          · exfalso; exact hadj₂.ne (by simp [worldVertex, hv₂u])
        · rintro rfl; exact ⟨hadj₂, rfl⟩
      have hpsi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (psiFormula G.distinctVertices.length (k + 1)).toFormula :=
        (satisfies_psi_iff hD C₂).2 ⟨v₂, hadj₂, hC₂, huniq₂⟩
      have hv₂u : v₂ ≠ u := fun h => by rw [h] at hadj₂; exact hadj₂.ne rfl
      have hstep₂ := hbox S₂ hS₂
      simp only [FinFormula.toFormula_or, FinFormula.toFormula_neg, satisfies_or] at hstep₂
      have hchi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (chiFormula G.distinctVertices.length (k + 1)).toFormula :=
        hstep₂.resolve_left (not_not.2 hpsi₂)
      obtain ⟨j, hj, hju⟩ := (satisfies_chi_iff hV C₂ hv₂u huniq₂).1 hchi₂
      exfalso
      by_cases hjk : j = k
      · subst hjk
        dsimp only [C₂] at hju
        rw [quant_cap_other mode C₁ (k + 1) _ (by omega), hC₁] at hju
        exact hnot_v₂ (List.mem_cons.2 (Or.inl (hsub_to_sym2 hju)))
      · dsimp only [C₂] at hju
        rw [quant_cap_other mode C₁ (k + 1) _ (by omega)] at hju
        dsimp only [C₁] at hju
        rw [quant_cap_other mode C k _ (by omega)] at hju
        obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j (by omega)
        rw [hxy] at hju
        exact hnot_v₂ (List.mem_cons.2 (Or.inr ((hsub_to_sym2 hju) ▸ hmem)))
  | succ m' ih =>
    dsimp only [phiTail, phiStep]
    set half := evenMoveCount G / 2
    set k := 2 * (half - (m' + 2))
    intro hused_fwd hused_bwd hinit hvalid hnodup hlen_u
    have hk2_eq : 2 * (half - (m' + 1)) = k + 2 := by omega
    rw [satisfies_mkDiamond_iff]
    constructor
    · intro hwin
      rw [edgeGeographyWins_iff] at hwin
      obtain ⟨u_nat, hadj, hu_mem, hnot_u, hopp_lose⟩ := hwin
      obtain ⟨ui, hui, rfl⟩ :=
        List.getElem_of_mem (Graph.mem_distinctVertices.2 hu_mem)
      let u : Fin ((inducedModel G mode).numWorlds + 1) := ⟨ui, hlen.symm ▸ hui⟩
      have hu_eq : worldVertex G mode u = G.distinctVertices[ui] := by
        dsimp only [worldVertex, u]; exact List.getD_eq_getElem _ _ hui
      rw [← hu_eq] at hadj hnot_u hopp_lose
      obtain ⟨S₁, hS₁, hC₁⟩ := exists_quant_singleton hV hadj (hinit k le_rfl) (by omega)
      let C₁ := match mode with
        | .boxplus => capAdd C k (S₁ : Set ℕ)
        | .box => capAssign C k (S₁ : Set ℕ)
        | .boxminus => capSub C k (S₁ : Set ℕ)
      have huniq₁ : ∀ v : Fin ((inducedModel G mode).numWorlds + 1),
          C₁ k ⊆ (inducedModel G mode).toModel.edge w v ↔ v = u := by
        intro v
        dsimp only [C₁]
        rw [hC₁, Set.singleton_subset_iff, inducedModel_edge_iff hV]
        constructor
        · rintro ⟨_, heq⟩
          rcases edgeSkill_eq_iff.1 heq with ⟨_, hvu⟩ | ⟨_, huw⟩
          · exact Fin.ext hvu.symm
          · exfalso; exact hadj.ne (by simp [worldVertex, huw])
        · rintro rfl; exact ⟨hadj, rfl⟩
      have hpsi₁ : Satisfies { (inducedModel G mode).toModel with cap := C₁ } w
          (psiFormula G.distinctVertices.length k).toFormula :=
        (satisfies_psi_iff hD C₁).2 ⟨u, hadj, hC₁, huniq₁⟩
      have huw : u ≠ w := fun h => by rw [h] at hadj; exact hadj.ne rfl
      have hnot_chi₁ : ¬ Satisfies { (inducedModel G mode).toModel with cap := C₁ } w
          (chiFormula G.distinctVertices.length k).toFormula := by
        rw [satisfies_chi_iff hV C₁ huw huniq₁]
        rintro ⟨j, hj, hju⟩
        dsimp only [C₁] at hju
        rw [quant_cap_other mode C k _ (by omega)] at hju
        obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j hj
        rw [hxy] at hju
        exact hnot_u ((hsub_to_sym2 hju) ▸ hmem)
      refine ⟨S₁, hS₁, ?_⟩
      simp only [FinFormula.toFormula_and, FinFormula.toFormula_neg, FinFormula.toFormula_know,
        satisfies_and]
      refine ⟨hpsi₁, hnot_chi₁, fun v hv => ?_⟩
      rw [(huniq₁ v).1 hv, satisfies_mkBox_iff]
      intro S₂ hS₂
      let C₂ := match mode with
        | .boxplus => capAdd C₁ (k + 1) (S₂ : Set ℕ)
        | .box => capAssign C₁ (k + 1) (S₂ : Set ℕ)
        | .boxminus => capSub C₁ (k + 1) (S₂ : Set ℕ)
      simp only [FinFormula.toFormula_or, FinFormula.toFormula_neg, FinFormula.toFormula_kHat,
        satisfies_or, satisfies_kHat]
      by_cases hpsi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (psiFormula G.distinctVertices.length (k + 1)).toFormula
      · obtain ⟨v₂, hadj₂, hC₂, huniq₂⟩ := (satisfies_psi_iff hD C₂).1 hpsi₂
        have hv₂u : v₂ ≠ u := fun h => by rw [h] at hadj₂; exact hadj₂.ne rfl
        by_cases hchi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
            (chiFormula G.distinctVertices.length (k + 1)).toFormula
        · exact Or.inr (Or.inl hchi₂)
        · refine Or.inr (Or.inr ⟨v₂, (huniq₂ v₂).2 rfl, ?_⟩)
          have hnot_v₂ : s(worldVertex G mode u, worldVertex G mode v₂) ∉
              s(worldVertex G mode w, worldVertex G mode u) :: used := by
            intro hm'
            refine hchi₂ ((satisfies_chi_iff hV C₂ hv₂u huniq₂).2 ?_)
            rcases List.mem_cons.1 hm' with heq | hm_u
            · refine ⟨k, by omega, ?_⟩
              dsimp only [C₂]
              rw [quant_cap_other mode C₁ (k + 1) _ (by omega)]
              dsimp only [C₁]
              rw [hC₁, Set.singleton_subset_iff, inducedModel_edge_iff hV]
              exact ⟨hadj₂, (hedge_sym2_eq heq).symm⟩
            · obtain ⟨j, hj, x, y, hxy, heq⟩ := hused_bwd _ hm_u
              refine ⟨j, by omega, ?_⟩
              dsimp only [C₂]
              rw [quant_cap_other mode C₁ (k + 1) _ (by omega)]
              dsimp only [C₁]
              rw [quant_cap_other mode C k _ (by omega), hxy, Set.singleton_subset_iff,
                inducedModel_edge_iff hV]
              exact ⟨hadj₂, (hedge_sym2_eq heq).symm⟩
          rw [not_edgeGeographyWins_iff] at hopp_lose
          have hwin_v₂ := hopp_lose (worldVertex G mode v₂) hadj₂ (worldVertex_mem hV v₂) hnot_v₂
          refine (ih (by omega) C₂ _ v₂ ?_ ?_ ?_ ?_ ?_ ?_).1 hwin_v₂
          · intro j hj
            rw [hk2_eq] at hj
            by_cases hjk1 : j = k + 1
            · subst hjk1; exact ⟨u, v₂, hC₂, List.mem_cons_self⟩
            · by_cases hjk : j = k
              · subst hjk
                exact ⟨w, u, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans hC₁,
                  List.mem_cons_of_mem _ List.mem_cons_self⟩
              · obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j (by omega)
                exact ⟨x, y, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
                  ((quant_cap_other mode C k _ (by omega)).trans hxy),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
          · intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | he'
            · exact ⟨k + 1, by omega, u, v₂, hC₂, rfl⟩
            · exact ⟨k, by omega, w, u, (quant_cap_other mode C₁ (k +
              1) _ (by omega)).trans hC₁, rfl⟩
            · obtain ⟨j, hj, x, y, hxy, rfl⟩ := hused_bwd e he'
              exact ⟨j, by omega, x, y, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
                ((quant_cap_other mode C k _ (by omega)).trans hxy), rfl⟩
          · intro j hj
            rw [hk2_eq] at hj
            exact (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
              ((quant_cap_other mode C k _ (by omega)).trans (hinit j (by omega)))
          · intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | he'
            · exact ⟨u, v₂, rfl, hadj₂⟩
            · exact ⟨w, u, rfl, hadj⟩
            · exact hvalid e he'
          · exact List.nodup_cons.2 ⟨hnot_v₂, List.nodup_cons.2 ⟨hnot_u, hnodup⟩⟩
          · simp [List.length_cons, hlen_u, hk2_eq]
      · exact Or.inl hpsi₂
    · rintro ⟨S₁, -, hsat₁⟩
      simp only [FinFormula.toFormula_and, FinFormula.toFormula_neg, FinFormula.toFormula_know,
        satisfies_and] at hsat₁
      obtain ⟨hpsi₁, hnot_chi₁, hk₁⟩ := hsat₁
      let C₁ := match mode with
        | .boxplus => capAdd C k (S₁ : Set ℕ)
        | .box => capAssign C k (S₁ : Set ℕ)
        | .boxminus => capSub C k (S₁ : Set ℕ)
      obtain ⟨u, hadj, hC₁, huniq₁⟩ := (satisfies_psi_iff hD C₁).1 hpsi₁
      have huw : u ≠ w := fun h => by rw [h] at hadj; exact hadj.ne rfl
      have hnot_u : s(worldVertex G mode w, worldVertex G mode u) ∉ used := by
        intro hm_u
        obtain ⟨j, hj, x, y, hxy, heq⟩ := hused_bwd _ hm_u
        refine hnot_chi₁ ((satisfies_chi_iff hV C₁ huw huniq₁).2 ⟨j, hj, ?_⟩)
        dsimp only [C₁]
        rw [quant_cap_other mode C k _ (by omega), hxy, Set.singleton_subset_iff,
          inducedModel_edge_iff hV]
        exact ⟨hadj, (hedge_sym2_eq heq).symm⟩
      rw [edgeGeographyWins_iff]
      refine ⟨worldVertex G mode u, hadj, worldVertex_mem hV u, hnot_u, ?_⟩
      rw [not_edgeGeographyWins_iff]
      intro v₂_nat hadj₂ hv₂_mem hnot_v₂
      obtain ⟨vi₂, hvi₂, rfl⟩ :=
        List.getElem_of_mem (Graph.mem_distinctVertices.2 hv₂_mem)
      let v₂ : Fin ((inducedModel G mode).numWorlds + 1) := ⟨vi₂, hlen.symm ▸ hvi₂⟩
      have hv₂_eq : worldVertex G mode v₂ = G.distinctVertices[vi₂] := by
        dsimp only [worldVertex, v₂]; exact List.getD_eq_getElem _ _ hvi₂
      rw [← hv₂_eq] at hadj₂ hnot_v₂
      have hbox := hk₁ u ((huniq₁ u).2 rfl)
      rw [satisfies_mkBox_iff] at hbox
      have hinit₁ : C₁ (k + 1) = (inducedModel G mode).toModel.cap (k + 1) :=
        (quant_cap_other mode C k _ (by omega)).trans (hinit (k + 1) (by omega))
      obtain ⟨S₂, hS₂, hC₂⟩ := exists_quant_singleton hV hadj₂ hinit₁ (by omega)
      let C₂ := match mode with
        | .boxplus => capAdd C₁ (k + 1) (S₂ : Set ℕ)
        | .box => capAssign C₁ (k + 1) (S₂ : Set ℕ)
        | .boxminus => capSub C₁ (k + 1) (S₂ : Set ℕ)
      have huniq₂ : ∀ v : Fin ((inducedModel G mode).numWorlds + 1),
          C₂ (k + 1) ⊆ (inducedModel G mode).toModel.edge u v ↔ v = v₂ := by
        intro v
        dsimp only [C₂]
        rw [hC₂, Set.singleton_subset_iff, inducedModel_edge_iff hV]
        constructor
        · rintro ⟨_, heq⟩
          rcases edgeSkill_eq_iff.1 heq with ⟨_, hv⟩ | ⟨_, hv₂u⟩
          · exact Fin.ext hv.symm
          · exfalso; exact hadj₂.ne (by simp [worldVertex, hv₂u])
        · rintro rfl; exact ⟨hadj₂, rfl⟩
      have hpsi₂ : Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (psiFormula G.distinctVertices.length (k + 1)).toFormula :=
        (satisfies_psi_iff hD C₂).2 ⟨v₂, hadj₂, hC₂, huniq₂⟩
      have hv₂u : v₂ ≠ u := fun h => by rw [h] at hadj₂; exact hadj₂.ne rfl
      have hnot_chi₂ : ¬ Satisfies { (inducedModel G mode).toModel with cap := C₂ } u
          (chiFormula G.distinctVertices.length (k + 1)).toFormula := by
        rw [satisfies_chi_iff hV C₂ hv₂u huniq₂]
        rintro ⟨j, hj, hju⟩
        by_cases hjk : j = k
        · subst hjk
          dsimp only [C₂] at hju
          rw [quant_cap_other mode C₁ (k + 1) _ (by omega), hC₁] at hju
          exact hnot_v₂ (List.mem_cons.2 (Or.inl (hsub_to_sym2 hju)))
        · dsimp only [C₂] at hju
          rw [quant_cap_other mode C₁ (k + 1) _ (by omega)] at hju
          dsimp only [C₁] at hju
          rw [quant_cap_other mode C k _ (by omega)] at hju
          obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j (by omega)
          rw [hxy] at hju
          exact hnot_v₂ (List.mem_cons.2 (Or.inr ((hsub_to_sym2 hju) ▸ hmem)))
      have hstep₂ := hbox S₂ hS₂
      simp only [FinFormula.toFormula_or, FinFormula.toFormula_neg, FinFormula.toFormula_kHat,
        satisfies_or, satisfies_kHat] at hstep₂
      obtain ⟨v₃, hsub₃, hsat₃⟩ := (hstep₂.resolve_left (not_not.2 hpsi₂)).resolve_left hnot_chi₂
      have hv₃ : v₃ = v₂ := (huniq₂ v₃).1 hsub₃
      subst hv₃
      rw [← hv₂_eq]
      refine (ih (by omega) C₂ _ v₂ ?_ ?_ ?_ ?_ ?_ ?_).2 hsat₃
      · intro j hj
        rw [hk2_eq] at hj
        by_cases hjk1 : j = k + 1
        · subst hjk1; exact ⟨u, v₂, hC₂, List.mem_cons_self⟩
        · by_cases hjk : j = k
          · subst hjk
            exact ⟨w, u, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans hC₁,
              List.mem_cons_of_mem _ List.mem_cons_self⟩
          · obtain ⟨x, y, hxy, hmem⟩ := hused_fwd j (by omega)
            exact ⟨x, y, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
              ((quant_cap_other mode C k _ (by omega)).trans hxy),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · exact ⟨k + 1, by omega, u, v₂, hC₂, rfl⟩
        · exact ⟨k, by omega, w, u, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans hC₁, rfl⟩
        · obtain ⟨j, hj, x, y, hxy, rfl⟩ := hused_bwd e he'
          exact ⟨j, by omega, x, y, (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
            ((quant_cap_other mode C k _ (by omega)).trans hxy), rfl⟩
      · intro j hj
        rw [hk2_eq] at hj
        exact (quant_cap_other mode C₁ (k + 1) _ (by omega)).trans
          ((quant_cap_other mode C k _ (by omega)).trans (hinit j (by omega)))
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · exact ⟨u, v₂, rfl, hadj₂⟩
        · exact ⟨w, u, rfl, hadj⟩
        · exact hvalid e he'
      · exact List.nodup_cons.2 ⟨hnot_v₂, List.nodup_cons.2 ⟨hnot_u, hnodup⟩⟩
      · simp [List.length_cons, hlen_u, hk2_eq]

/-- **Lemma (`example.tex:802-804`)**: Player I has a winning strategy in Undirected Edge Geography
on `(G, d)` (with `d ∈ G.vertices`) iff `M_G, idx(d) ⊨ φ_G` (for any of the three quantifier modes
`⊞`, `□`, `⊟`). -/
theorem ueg_iff_satisfies_induced {G : Graph} {d : ℕ} (mode : QuantMode) (hd : d ∈ G.vertices) :
    EdgeGeographyWins G [] d ↔
      ∃ h : G.distinctVertices.idxOf d < (inducedModel G mode).numWorlds + 1,
        Satisfies (inducedModel G mode).toModel ⟨G.distinctVertices.idxOf d, h⟩
          (inducedFormula G mode).toFormula := by
  have hd_dv : d ∈ G.distinctVertices := Graph.mem_distinctVertices.2 hd
  have hV : G.distinctVertices ≠ [] := List.ne_nil_of_mem hd_dv
  have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hV
  have hlen : (inducedModel G mode).numWorlds + 1 = G.distinctVertices.length := by
    simp [inducedModel]; omega
  have hidx : G.distinctVertices.idxOf d < (inducedModel G mode).numWorlds + 1 :=
    hlen.symm ▸ List.idxOf_lt_length_of_mem hd_dv
  let w : Fin ((inducedModel G mode).numWorlds + 1) := ⟨G.distinctVertices.idxOf d, hidx⟩
  have hw_eq : worldVertex G mode w = d := by
    simp only [worldVertex, w, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hd_dv),
      List.getElem_idxOf]
  rw [show (∃ h, Satisfies (inducedModel G mode).toModel ⟨_, h⟩ _) ↔
      Satisfies (inducedModel G mode).toModel w (inducedFormula G mode).toFormula from
    ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨hidx, hs⟩⟩]
  by_cases hD : 2 ≤ G.distinctVertices.length
  · have h2 := two_le_evenMoveCount G
    have hev := evenMoveCount_even G
    have hmain := ueg_iff_satisfies_phiTail (G := G) (mode := mode) hD
      (evenMoveCount G / 2 - 1) (by omega) (inducedModel G mode).toModel.cap [] w
    have hk0 : 2 * (evenMoveCount G / 2 - (evenMoveCount G / 2 - 1 + 1)) = 0 := by omega
    simp only [hk0, Nat.not_lt_zero, false_implies, implies_true, List.not_mem_nil,
      List.nodup_nil, List.length_nil, true_implies] at hmain
    rw [hw_eq] at hmain
    exact hmain
  · have hlen1 : G.distinctVertices.length = 1 := by omega
    have hno_adj : ∀ u, ¬ (G.toSimpleGraph.Adj d u ∧ u ∈ G.vertices) := by
      intro u ⟨hadj, hu⟩
      have hu_dv : u ∈ G.distinctVertices := Graph.mem_distinctVertices.2 hu
      have h1 : G.distinctVertices.idxOf d < 1 := hlen1 ▸ List.idxOf_lt_length_of_mem hd_dv
      have h2 : G.distinctVertices.idxOf u < 1 := hlen1 ▸ List.idxOf_lt_length_of_mem hu_dv
      have : d = u := by
        have hidx_eq : G.distinctVertices.idxOf d = G.distinctVertices.idxOf u := by omega
        have := congrArg (fun i => G.distinctVertices.getD i 0) hidx_eq
        rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hd_dv),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hu_dv),
          List.getElem_idxOf, List.getElem_idxOf] at this
        exact this
      exact hadj.ne this
    have hlose : ¬ EdgeGeographyWins G [] d := by
      rw [not_edgeGeographyWins_iff]
      intro u hadj hu _; exact False.elim (hno_adj u ⟨hadj, hu⟩)
    refine iff_of_false hlose ?_
    have hrc : undirEdgeCount G = 0 := by
      classical
      rw [← card_undirEdges_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      rintro ⟨x, y, _, hadj⟩
      have hx : x.val = 0 := by omega
      have hy : y.val = 0 := by omega
      rw [hx, hy] at hadj
      exact hadj.ne rfl
    have hev2 : evenMoveCount G = 2 := by simp [evenMoveCount, hrc]
    simp only [inducedFormula, hev2, Nat.reduceDiv, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
      phiTail, phiStep, hlen1]
    rw [satisfies_mkDiamond_iff]
    rintro ⟨S₁, hS₁, hsat₁⟩
    simp only [FinFormula.toFormula_and, FinFormula.toFormula_neg, FinFormula.toFormula_know,
      satisfies_and] at hsat₁
    obtain ⟨hpsi₁, _, hk₁⟩ := hsat₁
    have hbox := hk₁ w (by
      simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_neg,
        FinFormula.toFormula_know, FinFormula.toFormula_bot, satisfies_and, satisfies_neg,
        satisfies_know, satisfies_bot, not_forall, exists_prop, not_false_eq_true,
        and_true] at hpsi₁
      obtain ⟨v, hv⟩ := hpsi₁.1
      have : v = w := Fin.ext (by omega)
      exact this ▸ hv)
    rw [satisfies_mkBox_iff] at hbox
    have hstep := hbox {0} (Finset.singleton_nonempty 0)
    simp only [FinFormula.toFormula_or, FinFormula.toFormula_neg, satisfies_or] at hstep
    rcases hstep with hnot_psi₂ | hchi₂
    · cases mode with
      | boxplus =>
        simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_neg,
          FinFormula.toFormula_know, FinFormula.toFormula_bot, satisfies_and, satisfies_neg,
          satisfies_know, satisfies_bot, not_forall, exists_prop, not_false_eq_true,
          and_true] at hpsi₁
        obtain ⟨v, hv⟩ := hpsi₁.1
        obtain ⟨s, hs⟩ := hS₁
        obtain ⟨hadj, _⟩ := (inducedModel_edge_iff hV).1 (hv (Or.inr hs))
        exact hno_adj (worldVertex G .boxplus v) ⟨hw_eq ▸ hadj, worldVertex_mem hV v⟩
      | box =>
        simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_neg,
          FinFormula.toFormula_know, FinFormula.toFormula_bot, satisfies_and, satisfies_neg,
          satisfies_know, satisfies_bot, not_forall, exists_prop, not_false_eq_true,
          and_true] at hpsi₁
        obtain ⟨v, hv⟩ := hpsi₁.1
        obtain ⟨s, hs⟩ := hS₁
        obtain ⟨hadj, _⟩ := (inducedModel_edge_iff hV).1 (hv hs)
        exact hno_adj (worldVertex G .box v) ⟨hw_eq ▸ hadj, worldVertex_mem hV v⟩
      | boxminus =>
        refine hnot_psi₂ ?_
        simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_neg,
          FinFormula.toFormula_know, FinFormula.toFormula_bot, FinFormula.toFormula_disj,
          satisfies_and, satisfies_neg, satisfies_know, satisfies_bot, satisfies_disj_iff,
          List.mem_map, List.mem_range, not_forall, exists_prop, not_false_eq_true, and_true]
        have hC₂_empty : ∀ s,
          s ∉ capSub (capSub (inducedModel G .boxminus).toModel.cap 0 (S₁ : Set ℕ))
            1 (({0} : Finset ℕ) : Set ℕ) 1 := by
          intro s hs
          simp only [capSub_apply, ite_true, Set.mem_sdiff, FinModel.toModel_cap_eq, inducedModel,
            List.mem_map, List.mem_range] at hs
          obtain ⟨⟨_, ⟨_, _, rfl⟩, rfl, hs'⟩, _⟩ := hs
          simp only [allEdgeSkills, List.mem_map] at hs'
          obtain ⟨p, hp, _⟩ := hs'
          have := List.length_pos_of_mem hp
          change 0 < undirEdgeCount G at this; omega
        refine ⟨⟨w, fun s hs => False.elim (hC₂_empty s hs)⟩,
          (FinFormula.know 1 (.atom 0)).toFormula,
          ⟨.know 1 (.atom 0), ⟨0, by omega, rfl⟩, rfl⟩,
          fun v _ => (inducedModel_val_iff hV).2 (by omega)⟩
    · simp only [chiFormula, FinFormula.toFormula_disj, satisfies_disj_iff, List.mem_map,
        List.mem_flatMap, List.mem_range] at hchi₂
      obtain ⟨_, ⟨_, ⟨x, hx, y, hy, hm⟩, rfl⟩, _⟩ := hchi₂
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0
      simp at hm

/-! ### Sublanguage membership and polynomial-time computability -/

theorem inducedFormula_inSublanguage (G : Graph) (mode : QuantMode) :
    (inducedFormula G mode).toFormula.InSublanguage {mode.toOp} := by
  have hand : ∀ {ops : Finset Op} {φ ψ : Formula ℕ ℕ ℕ},
      (φ.and ψ).InSublanguage ops ↔ φ.InSublanguage ops ∧ ψ.InSublanguage ops := by
    intro ops φ ψ; simp [Formula.and_eq, Formula.inSublanguage_imp]
  have hor : ∀ {ops : Finset Op} {φ ψ : Formula ℕ ℕ ℕ},
      (φ.or ψ).InSublanguage ops ↔ φ.InSublanguage ops ∧ ψ.InSublanguage ops := by
    intro ops φ ψ; simp [Formula.or_eq, Formula.inSublanguage_imp]
  have hdisj : ∀ {ops : Finset Op} {p₀ : ℕ} {l : List (Formula ℕ ℕ ℕ)},
      (Formula.disj p₀ l).InSublanguage ops ↔ ∀ φ ∈ l, φ.InSublanguage ops := by
    intro ops p₀ l
    induction l with
    | nil => simp [Formula.bot_eq, Formula.top_eq, Formula.inSublanguage_imp]
    | cons φ rest ih =>
      cases rest with
      | nil => simp
      | cons ψ tl =>
        simp only [Formula.disj_cons_cons, hor, ih, List.mem_cons, forall_eq_or_imp]
  have hpsi : ∀ numD i, (psiFormula numD i).toFormula.InSublanguage {mode.toOp} := by
    intro numD i
    simp only [psiFormula, FinFormula.toFormula_and, FinFormula.toFormula_neg,
      FinFormula.toFormula_know, FinFormula.toFormula_disj, hand, hdisj, List.mem_map]
    refine ⟨?_, ?_⟩
    · simp [Formula.bot_eq, Formula.top_eq, Formula.inSublanguage_imp]
    · rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp
  have hchi : ∀ numD i, (chiFormula numD i).toFormula.InSublanguage {mode.toOp} := by
    intro numD i
    simp only [chiFormula, FinFormula.toFormula_disj, hdisj, List.mem_map, List.mem_flatMap]
    rintro _ ⟨_, ⟨x, _, y, _, hm⟩, rfl⟩
    split_ifs at hm with hxy
    · simp at hm
    · simp only [List.mem_map] at hm
      obtain ⟨j, _, rfl⟩ := hm
      simp [hand, Formula.kHat_eq]
  have hstep : ∀ numD k cont,
      (∀ φ, cont = some φ → φ.toFormula.InSublanguage {mode.toOp}) →
      (phiStep mode numD k cont).toFormula.InSublanguage {mode.toOp} := by
    intro numD k cont hcont
    dsimp only [phiStep]
    have hmkD : ∀ a φ, φ.toFormula.InSublanguage {mode.toOp} →
        (mode.mkDiamond a φ).toFormula.InSublanguage {mode.toOp} := by
      intro a φ hφ
      cases mode with
      | boxplus =>
        simpa only [QuantMode.mkDiamond, QuantMode.toOp, FinFormula.toFormula_diamondplus,
          Formula.diamondplus_eq, Formula.inSublanguage_neg, Formula.inSublanguage_boxplus,
          Finset.mem_singleton, true_and] using hφ
      | box =>
        simpa only [QuantMode.mkDiamond, QuantMode.toOp, FinFormula.toFormula_diamond,
          Formula.diamond_eq, Formula.inSublanguage_neg, Formula.inSublanguage_box,
          Finset.mem_singleton, true_and] using hφ
      | boxminus =>
        simpa only [QuantMode.mkDiamond, QuantMode.toOp, FinFormula.toFormula_diamondminus,
          Formula.diamondminus_eq, Formula.inSublanguage_neg, Formula.inSublanguage_boxminus,
          Finset.mem_singleton, true_and] using hφ
    have hmkB : ∀ a φ, φ.toFormula.InSublanguage {mode.toOp} →
        (mode.mkBox a φ).toFormula.InSublanguage {mode.toOp} := by
      intro a φ hφ
      cases mode with
      | boxplus =>
        simpa only [QuantMode.mkBox, QuantMode.toOp, FinFormula.toFormula_boxplus,
          Formula.inSublanguage_boxplus, Finset.mem_singleton, true_and] using hφ
      | box =>
        simpa only [QuantMode.mkBox, QuantMode.toOp, FinFormula.toFormula_box,
          Formula.inSublanguage_box, Finset.mem_singleton, true_and] using hφ
      | boxminus =>
        simpa only [QuantMode.mkBox, QuantMode.toOp, FinFormula.toFormula_boxminus,
          Formula.inSublanguage_boxminus, Finset.mem_singleton, true_and] using hφ
    refine hmkD _ _ ?_
    rw [FinFormula.toFormula_and, hand]
    refine ⟨hpsi _ _, ?_⟩
    rw [FinFormula.toFormula_and, hand]
    refine ⟨hchi _ _, ?_⟩
    change (mode.mkBox (k + 1) _).toFormula.InSublanguage {mode.toOp}
    refine hmkB _ _ ?_
    cases cont with
    | none =>
      simp [FinFormula.toFormula_or, hor, hpsi, hchi]
    | some next =>
      simp [FinFormula.toFormula_or, hor, FinFormula.toFormula_kHat, Formula.kHat_eq, hpsi, hchi,
        hcont next rfl]
  have htail : ∀ m numD half,
      (phiTail mode numD half m).toFormula.InSublanguage {mode.toOp} := by
    intro m numD half
    induction m with
    | zero => exact hstep _ _ _ (by simp)
    | succ m ih => exact hstep _ _ _ (by rintro _ h; injection h with h; subst h; exact ih)
  exact htail _ _ _

theorem reduceUEG_mem_iff (mode : QuantMode) (x : UndirectedEdgeGeographyInstance) :
    reduceUEG mode x ∈ ModelChecking {mode.toOp} ↔ x ∈ UndirectedEdgeGeography := by
  by_cases hmem : x.start ∈ x.graph.vertices
  · simp only [reduceUEG, hmem, decide_true, ↓reduceIte, mem_ModelChecking_iff,
      mem_UndirectedEdgeGeography]
    have hsub := inducedFormula_inSublanguage x.graph mode
    have hiff := ueg_iff_satisfies_induced mode hmem
    exact ⟨fun ⟨hw, _, hsat⟩ => ⟨trivial, hiff.2 ⟨hw, hsat⟩⟩,
      fun ⟨_, hwin⟩ => let ⟨hw, hsat⟩ := hiff.1 hwin; ⟨hw, hsub, hsat⟩⟩
  · simp only [reduceUEG, hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_ModelChecking_iff,
      mem_UndirectedEdgeGeography]
    refine iff_of_false ?_ (fun h => h.1)
    rintro ⟨_, _, hsat⟩
    simp [FinModel.toModel_val_eq, satisfies_atom] at hsat

/-- Boolean token-tag check for sublanguage membership. -/
@[expose]
def tokenTagInOps (ops : Finset Op) (tag : Fin 15) : Bool :=
  match tag.val with
  | 4 => decide (Op.C ∈ ops)
  | 5 => decide (Op.D ∈ ops)
  | 6 => decide (Op.E ∈ ops)
  | 7 => decide (Op.F ∈ ops)
  | 8 => decide (Op.add ∈ ops)
  | 9 => decide (Op.sub ∈ ops)
  | 10 => decide (Op.assign ∈ ops)
  | 11 => decide (Op.learn ∈ ops)
  | 12 => decide (Op.boxplus ∈ ops)
  | 13 => decide (Op.boxminus ∈ ops)
  | 14 => decide (Op.box ∈ ops)
  | _ => true

/-- `φ.toFormula.InSublanguage ops` iff `φ.tokens.all (tokenTagInOps ops ∘ Prod.fst)`. -/
theorem inSublanguage_iff_tokens_all (ops : Finset Op) (φ : FinFormula) :
    φ.toFormula.InSublanguage ops ↔
      φ.tokens.all (fun t => tokenTagInOps ops t.1) = true := by
  induction φ with
  | atom _ | neg _ | know _ _ =>
    simp_all [tokenTagInOps]
  | imp φ ψ ih₁ ih₂ =>
    simp_all [Formula.inSublanguage_imp, tokenTagInOps]
  | common _ _ ih => simp_all [Formula.inSublanguage_common, tokenTagInOps]
  | distrib _ _ ih => simp_all [Formula.inSublanguage_distrib, tokenTagInOps]
  | everybody _ _ ih => simp_all [Formula.inSublanguage_everybody, tokenTagInOps]
  | field _ _ ih => simp_all [Formula.inSublanguage_field, tokenTagInOps]
  | upskill _ _ _ ih => simp_all [Formula.inSublanguage_upskill, tokenTagInOps]
  | downskill _ _ _ ih => simp_all [Formula.inSublanguage_downskill, tokenTagInOps]
  | reskill _ _ _ ih => simp_all [Formula.inSublanguage_reskill, tokenTagInOps]
  | learn _ _ _ ih => simp_all [Formula.inSublanguage_learn, tokenTagInOps]
  | boxplus _ _ ih => simp_all [Formula.inSublanguage_boxplus, tokenTagInOps]
  | boxminus _ _ ih => simp_all [Formula.inSublanguage_boxminus, tokenTagInOps]
  | box _ _ ih => simp_all [Formula.inSublanguage_box, tokenTagInOps]

end Papers.arxiv_2410_22763
