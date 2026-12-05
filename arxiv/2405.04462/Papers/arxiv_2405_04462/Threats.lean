module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.Defs

/-!
# Threats, $C_4$-Freeness, and Exact Threat Cardinality

Graph-theoretic properties of $C_4$-free edge sets and Breaker's threat sets $T_e$ from Sowa and
Srivastav, *A Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game*
(`arXiv:2405.04462`), proved under standard Lean axioms.

## Main results

- `mem_c4WinningFamily_of_four_cycle`, `common_neighbor_unique_of_not_mem_c4`, and
  `card_inter_neighborFinset_le_one_of_not_mem_c4`: $C_4$-containment from four distinct vertices
  forming a $4$-cycle, and the common-neighbor bound for $C_4$-free graphs.
- `mem_threats_symm` and `threats_eq_filter_mem`: symmetry of the threat relation (switching
  edges).
- `card_threats_le_mul_degree` and `card_threats_le_sq_of_forall_degree_le`: general upper bounds
  on $|T_e|$ in terms of endpoint degrees.
- `card_threats_eq_of_not_mem_c4`, `card_threats_of_not_mem_c4_of_not_mem`, and
  `card_threats_of_not_mem_c4`: exact threat-cardinality identity in $C_4$-free graphs and sharp
  repairs of the threat-count formula.
- `lemma_threats_counterexample`: $K_3$ counterexample to the literal threat-count claim when
  the edge $e$ already belongs to $M$.
- `insert_threat_mem_c4WinningFamily` and `insert_mem_c4WinningFamily_of_threat_mem`:
  $C_4$-completion upon adding an edge together with one of its threats.

## Source correspondence

- `mem_threats_symm`, `threats_eq_filter_mem`: Remark 2.5 `\label{remark: switching edges}`
  (`C_4-Maker.tex:175-182`, `arXiv:2405.04462`).
- `card_threats_eq_of_not_mem_c4`, `card_threats_of_not_mem_c4_of_not_mem`,
  `card_threats_of_not_mem_c4`, `lemma_threats_counterexample`: Lemma 2.6 `\label{lemma: threats}`
  (`C_4-Maker.tex:184-195`, `arXiv:2405.04462`).
- `insert_threat_mem_c4WinningFamily`, `insert_mem_c4WinningFamily_of_threat_mem`: threat
  completion underlying the endgame (`C_4-Maker.tex:173,265-267`, `arXiv:2405.04462`).

## Formalization Notes

Lemma 2.6 (`\label{lemma: threats}`, `C_4-Maker.tex:184-195`) asserts
$|T_e| \in \{d^2 - 1, d^2\}$ for $e = \{v_1, v_2\}$ with $\deg_M(v_1) = \deg_M(v_2) = d$ in a
$C_4$-free graph $M$, omitting the hypothesis $e \notin M$. When $e \in M$ and
$|N_M(v_1) \cap N_M(v_2)| = 1$, $e$ is already removed in the definition of $T_e$, yielding
$|T_e| = d^2 - 2$ (`lemma_threats_counterexample`). Adding $e \notin M$ restores
$|T_e| \in \{d^2 - 1, d^2\}$ (`card_threats_of_not_mem_c4_of_not_mem`).
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. $C_4$-Containment and Common-Neighbor Bound -/

/-- Four pairwise distinct vertices forming a $4$-cycle in `edgeSetToGraph M` witness that `M`
belongs to `c4WinningFamily n`. -/
theorem mem_c4WinningFamily_of_four_cycle {n : ℕ} {M : Finset (Sym2 (Fin n))} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (edgeSetToGraph M).Adj a b) (h2 : (edgeSetToGraph M).Adj b c)
    (h3 : (edgeSetToGraph M).Adj c d) (h4 : (edgeSetToGraph M).Adj d a) :
    M ∈ c4WinningFamily n := by
  rw [mem_c4WinningFamily]
  let f : Fin 4 → Fin n
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
    · exact absurd hij hcd
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · exact absurd hij.symm hcd
    · rfl
  have hf_adj : ∀ {i j : Fin 4},
      (SimpleGraph.cycleGraph 4).Adj i j → (edgeSetToGraph M).Adj (f i) (f j) := by
    intro i j hij
    rw [SimpleGraph.cycleGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact absurd hij (by decide)
    · exact h1
    · exact absurd hij (by decide)
    · exact h4.symm
    · exact h1.symm
    · exact absurd hij (by decide)
    · exact h2
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h2.symm
    · exact absurd hij (by decide)
    · exact h3
    · exact h4
    · exact absurd hij (by decide)
    · exact h3.symm
    · exact absurd hij (by decide)
  exact ⟨SimpleGraph.Copy.mk ⟨f, hf_adj⟩ hf_inj⟩

/-- In a $C_4$-free edge set `M`, any two distinct vertices have at most one common neighbor. -/
theorem common_neighbor_unique_of_not_mem_c4 {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hFree : M ∉ c4WinningFamily n) {v₁ v₂ x y : Fin n} (hv : v₁ ≠ v₂)
    (hx1 : (edgeSetToGraph M).Adj v₁ x) (hx2 : (edgeSetToGraph M).Adj v₂ x)
    (hy1 : (edgeSetToGraph M).Adj v₁ y) (hy2 : (edgeSetToGraph M).Adj v₂ y) :
    x = y := by
  by_contra hxy
  exact hFree (mem_c4WinningFamily_of_four_cycle
    hx1.ne hv hy1.ne hx2.ne.symm hxy hy2.ne hx1 hx2.symm hy2 hy1.symm)

/-- In a $C_4$-free edge set `M`, the common-neighbor finset of two distinct vertices has
cardinality at most `1`. -/
theorem card_inter_neighborFinset_le_one_of_not_mem_c4 {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hFree : M ∉ c4WinningFamily n) {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂) :
    ((edgeSetToGraph M).neighborFinset v₁ ∩ (edgeSetToGraph M).neighborFinset v₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  exact common_neighbor_unique_of_not_mem_c4 hFree hv hx.1 hx.2 hy.1 hy.2

/-! ### 2. Symmetry of the Threat Relation -/

/-- The threat relation is symmetric on edges of $K_n$: an edge `e` is a threat of `a` if and
only if `a` is a threat of `e`. -/
theorem mem_threats_symm {n : ℕ} {M : Finset (Sym2 (Fin n))} {a e : Sym2 (Fin n)}
    (ha : a ∈ completeEdgeFinset n) (he : e ∈ completeEdgeFinset n) :
    e ∈ threats M a ↔ a ∈ threats M e := by
  constructor
  · intro h
    rw [mem_threats] at h ⊢
    rcases h with ⟨_, hne, a₁, a₂, b₁, b₂, haEq, heEq, h1, h2⟩
    exact ⟨ha, hne.symm, b₁, b₂, a₁, a₂, heEq, haEq, h1.symm, h2.symm⟩
  · intro h
    rw [mem_threats] at h ⊢
    rcases h with ⟨_, hne, b₁, b₂, a₁, a₂, heEq, haEq, h1, h2⟩
    exact ⟨he, hne.symm, a₁, a₂, b₁, b₂, haEq, heEq, h1.symm, h2.symm⟩

/-- For any edge `e` of $K_n$, `threats M e` coincides with the set of edges `a` of $K_n$ whose
own threat set contains `e`. -/
theorem threats_eq_filter_mem {n : ℕ} {M : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ completeEdgeFinset n) :
    threats M e = (completeEdgeFinset n).filter (fun a ↦ e ∈ threats M a) := by
  ext a
  simp only [Finset.mem_filter]
  constructor
  · intro ha
    have haComp : a ∈ completeEdgeFinset n := (mem_threats.mp ha).1
    exact ⟨haComp, (mem_threats_symm he haComp).mp ha⟩
  · rintro ⟨haComp, hMem⟩
    exact (mem_threats_symm haComp he).mp hMem

/-! ### 3. General Threat-Cardinality Upper Bounds -/

/-- For any edge set `M` and vertices `v₁, v₂`, the number of threats of `s(v₁, v₂)` is at most
the product of the `M`-degrees of `v₁` and `v₂`. -/
theorem card_threats_le_mul_degree {n : ℕ} {M : Finset (Sym2 (Fin n))} {v₁ v₂ : Fin n} :
    (threats M s(v₁, v₂)).card ≤ (edgeSetToGraph M).degree v₁ * (edgeSetToGraph M).degree v₂ := by
  have hSub :
      threats M s(v₁, v₂) ⊆
        ((edgeSetToGraph M).neighborFinset v₁ ×ˢ (edgeSetToGraph M).neighborFinset v₂).image
          (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    intro e he
    rcases (mem_threats_mk.mp he) with ⟨_, _, b₁, b₂, rfl, h1, h2⟩
    refine Finset.mem_image.mpr ⟨(b₁, b₂), ?_, rfl⟩
    simp only [Finset.mem_product, SimpleGraph.mem_neighborFinset]
    exact ⟨h1, h2⟩
  calc
    (threats M s(v₁, v₂)).card
        ≤ (((edgeSetToGraph M).neighborFinset v₁ ×ˢ
            (edgeSetToGraph M).neighborFinset v₂).image
            (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := Finset.card_le_card hSub
    _ ≤ ((edgeSetToGraph M).neighborFinset v₁ ×ˢ (edgeSetToGraph M).neighborFinset v₂).card :=
          Finset.card_image_le
    _ = (edgeSetToGraph M).degree v₁ * (edgeSetToGraph M).degree v₂ := by
          rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree]

/-- If every vertex has `M`-degree at most `D`, then every edge has at most `D ^ 2` threats. -/
theorem card_threats_le_sq_of_forall_degree_le {n D : ℕ} {M : Finset (Sym2 (Fin n))}
    (hDeg : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ D) (e : Sym2 (Fin n)) :
    (threats M e).card ≤ D ^ 2 := by
  induction e using Sym2.ind with
  | _ v₁ v₂ =>
    exact (card_threats_le_mul_degree.trans (Nat.mul_le_mul (hDeg v₁) (hDeg v₂))).trans_eq
      (sq D).symm

/-! ### 4. Exact Threat-Cardinality Formula and Sharp Repairs -/

/-- Exact threat-cardinality formula for a pair of distinct vertices in a $C_4$-free graph:
`|T_{s(v₁, v₂)}| = deg_M(v₁) * deg_M(v₂) - |N_M(v₁) ∩ N_M(v₂)| - 1_{s(v₁, v₂) ∈ M}`. -/
theorem card_threats_eq_of_not_mem_c4 {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (hFree : M ∉ c4WinningFamily n)
    {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂) :
    (threats M s(v₁, v₂)).card =
      (edgeSetToGraph M).degree v₁ * (edgeSetToGraph M).degree v₂ -
        ((edgeSetToGraph M).neighborFinset v₁ ∩ (edgeSetToGraph M).neighborFinset v₂).card -
        (if s(v₁, v₂) ∈ M then 1 else 0) := by
  let G := edgeSetToGraph M
  let N₁ := G.neighborFinset v₁
  let N₂ := G.neighborFinset v₂
  let P : Finset (Fin n × Fin n) :=
    (N₁ ×ˢ N₂).filter (fun p ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ≠ s(v₁, v₂))
  let toEdge : Fin n × Fin n → Sym2 (Fin n) := fun p ↦ s(p.1, p.2)
  have hImage : P.image toEdge = threats M s(v₁, v₂) := by
    ext e
    simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_product, N₁, N₂, G,
      SimpleGraph.mem_neighborFinset, mem_threats_mk, toEdge]
    constructor
    · rintro ⟨⟨b₁, b₂⟩, ⟨⟨h1, h2⟩, hne, hneEdge⟩, rfl⟩
      exact ⟨mk_mem_completeEdgeFinset.mpr hne, hneEdge, b₁, b₂, rfl, h1, h2⟩
    · rintro ⟨heComp, hneEdge, b₁, b₂, rfl, h1, h2⟩
      exact ⟨(b₁, b₂), ⟨⟨h1, h2⟩, mk_mem_completeEdgeFinset.mp heComp, hneEdge⟩, rfl⟩
  have hInj : Set.InjOn toEdge (P : Set (Fin n × Fin n)) := by
    intro p hp q hq hEq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, N₁, N₂, G,
      SimpleGraph.mem_neighborFinset] at hp hq
    dsimp [toEdge] at hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hp1 : (edgeSetToGraph M).Adj v₂ p.1 := h1 ▸ hq.1.2
      have hp2 : (edgeSetToGraph M).Adj v₁ p.2 := h2 ▸ hq.1.1
      exact hp.2.1 (common_neighbor_unique_of_not_mem_c4 hFree hv hp.1.1 hp1 hp2 hp.1.2)
  have hCardThreats : (threats M s(v₁, v₂)).card = P.card := by
    rw [← hImage, Finset.card_image_of_injOn hInj]
  let diagPairs : Finset (Fin n × Fin n) := (N₁ ∩ N₂).image (fun x ↦ (x, x))
  let edgePairs : Finset (Fin n × Fin n) := if s(v₁, v₂) ∈ M then {(v₂, v₁)} else ∅
  have hDiagSub : diagPairs ⊆ N₁ ×ˢ N₂ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_inter] at hx
    exact Finset.mem_product.mpr hx
  have hEdgeSub : edgePairs ⊆ N₁ ×ˢ N₂ := by
    intro p hp
    dsimp [edgePairs] at hp
    split_ifs at hp with hMem
    · rw [Finset.mem_singleton] at hp
      subst hp
      have hadj : (edgeSetToGraph M).Adj v₁ v₂ := (edgeSetToGraph_adj_iff_mem hM).mpr hMem
      simp only [Finset.mem_product, N₁, N₂, G, SimpleGraph.mem_neighborFinset]
      exact ⟨hadj, hadj.symm⟩
    · exact absurd hp (Finset.notMem_empty _)
  have hDisj : Disjoint diagPairs edgePairs := by
    rw [Finset.disjoint_left]
    intro p hpDiag hpEdge
    rcases Finset.mem_image.mp hpDiag with ⟨x, _, rfl⟩
    dsimp [edgePairs] at hpEdge
    split_ifs at hpEdge with hMem
    · rw [Finset.mem_singleton, Prod.mk.injEq] at hpEdge
      exact hv (hpEdge.2.symm.trans hpEdge.1)
    · exact Finset.notMem_empty _ hpEdge
  have hPeq : P = (N₁ ×ˢ N₂) \ (diagPairs ∪ edgePairs) := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hab, hne, hneEdge⟩
      refine ⟨hab, ?_⟩
      rintro (hDiag | hEdge)
      · rcases Finset.mem_image.mp hDiag with ⟨x, _, hEq⟩
        rw [Prod.mk.injEq] at hEq
        exact hne (hEq.1.symm.trans hEq.2)
      · dsimp [edgePairs] at hEdge
        split_ifs at hEdge with hMem
        · rw [Finset.mem_singleton, Prod.mk.injEq] at hEdge
          rcases hEdge with ⟨rfl, rfl⟩
          exact hneEdge Sym2.eq_swap
        · exact Finset.notMem_empty _ hEdge
    · rintro ⟨hab, hNot⟩
      refine ⟨hab, ?_, ?_⟩
      · intro hEq
        subst hEq
        apply hNot
        left
        refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        exact Finset.mem_inter.mpr (Finset.mem_product.mp hab)
      · intro hEq
        apply hNot
        right
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · exfalso
          have h1 : (edgeSetToGraph M).Adj v₁ a := by
            simpa [N₁, G, SimpleGraph.mem_neighborFinset] using (Finset.mem_product.mp hab).1
          exact h1.ne ha1.symm
        · have h1 : (edgeSetToGraph M).Adj v₁ a := by
            simpa [N₁, G, SimpleGraph.mem_neighborFinset] using (Finset.mem_product.mp hab).1
          rw [ha2] at h1
          have hMem : s(v₁, v₂) ∈ M := (edgeSetToGraph_adj_iff_mem hM).mp h1
          simp [edgePairs, hMem, ha2, hb1]
  have hDiagCard : diagPairs.card = (N₁ ∩ N₂).card := by
    refine Finset.card_image_of_injective _ ?_
    intro x y hxy
    exact (Prod.mk.inj hxy).1
  have hEdgeCard : edgePairs.card = if s(v₁, v₂) ∈ M then 1 else 0 := by
    dsimp [edgePairs]
    split_ifs <;> simp
  rw [hCardThreats, hPeq, Finset.card_sdiff_of_subset (Finset.union_subset hDiagSub hEdgeSub),
    Finset.card_union_of_disjoint hDisj, hDiagCard, hEdgeCard, Finset.card_product,
    Nat.sub_add_eq]
  simp only [N₁, N₂, G, SimpleGraph.card_neighborFinset_eq_degree]

/-- Sharp repair for non-edges: in a $C_4$-free edge set `M`, if `s(v₁, v₂) ∉ M` and both
endpoints have `M`-degree `d`, then `|T_{s(v₁, v₂)}|` equals `d ^ 2 - 1` or `d ^ 2`. -/
theorem card_threats_of_not_mem_c4_of_not_mem {n d : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (hFree : M ∉ c4WinningFamily n)
    {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂) (heM : s(v₁, v₂) ∉ M)
    (hd₁ : (edgeSetToGraph M).degree v₁ = d) (hd₂ : (edgeSetToGraph M).degree v₂ = d) :
    (threats M s(v₁, v₂)).card = d ^ 2 - 1 ∨ (threats M s(v₁, v₂)).card = d ^ 2 := by
  have hEq := card_threats_eq_of_not_mem_c4 hM hFree hv
  have hCommon := card_inter_neighborFinset_le_one_of_not_mem_c4 hFree hv
  rw [hd₁, hd₂, ← sq] at hEq
  simp only [heM, ↓reduceIte, Nat.sub_zero] at hEq
  omega

/-- Sharp repair for all pairs of distinct vertices: in a $C_4$-free edge set `M`, if `v₁` and
`v₂` both have `M`-degree `d`, then `|T_{s(v₁, v₂)}|` equals `d ^ 2 - 2`, `d ^ 2 - 1`, or
`d ^ 2`. -/
theorem card_threats_of_not_mem_c4 {n d : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (hFree : M ∉ c4WinningFamily n)
    {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂)
    (hd₁ : (edgeSetToGraph M).degree v₁ = d) (hd₂ : (edgeSetToGraph M).degree v₂ = d) :
    (threats M s(v₁, v₂)).card = d ^ 2 - 2 ∨ (threats M s(v₁, v₂)).card = d ^ 2 - 1 ∨
      (threats M s(v₁, v₂)).card = d ^ 2 := by
  have hEq := card_threats_eq_of_not_mem_c4 hM hFree hv
  have hCommon := card_inter_neighborFinset_le_one_of_not_mem_c4 hFree hv
  rw [hd₁, hd₂, ← sq] at hEq
  by_cases heM : s(v₁, v₂) ∈ M
  · simp only [heM, ↓reduceIte] at hEq
    omega
  · simp only [heM, ↓reduceIte, Nat.sub_zero] at hEq
    omega

/-! ### 5. Counterexample to the Unqualified Threat-Count Claim -/

private theorem completeEdgeFinset_not_mem_c4_three :
    completeEdgeFinset 3 ∉ c4WinningFamily 3 := by
  rw [mem_c4WinningFamily]
  rintro ⟨f⟩
  have hCard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective _ f.injective
  simp at hCard

/-- Counterexample showing that without the hypothesis `s(v₁, v₂) ∉ M`, a $C_4$-free edge set `M`
with `deg_M(v₁) = deg_M(v₂) = d` can satisfy `|T_{s(v₁, v₂)}| = d ^ 2 - 2`: take `M = E(K_3)`,
`v₁ = 0`, `v₂ = 1`, and `d = 2`, giving `|T_{s(0, 1)}| = 2 ∉ {3, 4}`. -/
theorem lemma_threats_counterexample :
    ∃ (M : Finset (Sym2 (Fin 3))) (v₁ v₂ : Fin 3) (d : ℕ),
      M ⊆ completeEdgeFinset 3 ∧ v₁ ≠ v₂ ∧ M ∉ c4WinningFamily 3 ∧
      (edgeSetToGraph M).degree v₁ = d ∧ (edgeSetToGraph M).degree v₂ = d ∧
      (threats M s(v₁, v₂)).card ≠ d ^ 2 - 1 ∧ (threats M s(v₁, v₂)).card ≠ d ^ 2 := by
  have hN0 : (edgeSetToGraph (completeEdgeFinset 3)).neighborFinset (0 : Fin 3) = {1, 2} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      edgeSetToGraph_adj_iff_mem (Finset.Subset.refl _), mk_mem_completeEdgeFinset]
    fin_cases x <;> decide
  have hN1 : (edgeSetToGraph (completeEdgeFinset 3)).neighborFinset (1 : Fin 3) = {0, 2} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      edgeSetToGraph_adj_iff_mem (Finset.Subset.refl _), mk_mem_completeEdgeFinset]
    fin_cases x <;> decide
  have hDeg0 : (edgeSetToGraph (completeEdgeFinset 3)).degree (0 : Fin 3) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN0]
    decide
  have hDeg1 : (edgeSetToGraph (completeEdgeFinset 3)).degree (1 : Fin 3) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN1]
    decide
  have hInter :
      ((edgeSetToGraph (completeEdgeFinset 3)).neighborFinset (0 : Fin 3) ∩
        (edgeSetToGraph (completeEdgeFinset 3)).neighborFinset (1 : Fin 3)) = {2} := by
    rw [hN0, hN1]
    decide
  have hEq := card_threats_eq_of_not_mem_c4 (Finset.Subset.refl _)
    completeEdgeFinset_not_mem_c4_three (v₁ := (0 : Fin 3)) (v₂ := (1 : Fin 3)) (by decide)
  have hMem : s((0 : Fin 3), 1) ∈ completeEdgeFinset 3 :=
    mk_mem_completeEdgeFinset.mpr (by decide)
  rw [hDeg0, hDeg1, hInter, Finset.card_singleton] at hEq
  simp only [hMem, ↓reduceIte] at hEq
  refine ⟨completeEdgeFinset 3, 0, 1, 2, Finset.Subset.refl _, by decide,
    completeEdgeFinset_not_mem_c4_three, hDeg0, hDeg1, ?_, ?_⟩ <;> omega

/-! ### 6. $C_4$-Completion Lemmas -/

/-- Adding an unclaimed edge `e` together with any threat `f ∈ threats M e` creates a $4$-cycle. -/
theorem insert_threat_mem_c4WinningFamily {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) {e f : Sym2 (Fin n)}
    (he : e ∈ completeEdgeFinset n) (heM : e ∉ M) (hf : f ∈ threats M e) :
    insert f (insert e M) ∈ c4WinningFamily n := by
  induction e using Sym2.ind with
  | _ v₁ v₂ =>
    have hv : v₁ ≠ v₂ := mk_mem_completeEdgeFinset.mp he
    rcases mem_threats_mk.mp hf with ⟨hfComp, _, b₁, b₂, rfl, h1, h2⟩
    have hb : b₁ ≠ b₂ := mk_mem_completeEdgeFinset.mp hfComp
    have hv₁b₂ : v₁ ≠ b₂ := by
      rintro rfl
      have hMem : s(v₂, v₁) ∈ M := (edgeSetToGraph_adj_iff_mem hM).mp h2
      rw [Sym2.eq_swap] at hMem
      exact heM hMem
    have hv₂b₁ : v₂ ≠ b₁ := by
      rintro rfl
      exact heM ((edgeSetToGraph_adj_iff_mem hM).mp h1)
    let M' : Finset (Sym2 (Fin n)) := insert s(b₁, b₂) (insert s(v₁, v₂) M)
    have hSub : M ⊆ M' := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    refine mem_c4WinningFamily_of_four_cycle hv hv₁b₂ h1.ne h2.ne hv₂b₁ hb.symm ?_ ?_ ?_ ?_
    · exact edgeSetToGraph_adj.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hv⟩
    · exact edgeSetToGraph_mono hSub h2
    · exact edgeSetToGraph_adj.mpr
        ⟨by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _, hb.symm⟩
    · exact edgeSetToGraph_mono hSub h1.symm

/-- If an unclaimed edge `e` already has a threat `f ∈ M`, then adding `e` alone completes a
$4$-cycle. -/
theorem insert_mem_c4WinningFamily_of_threat_mem {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) {e f : Sym2 (Fin n)}
    (he : e ∈ completeEdgeFinset n) (heM : e ∉ M) (hf : f ∈ threats M e) (hfM : f ∈ M) :
    insert e M ∈ c4WinningFamily n := by
  have hWin := insert_threat_mem_c4WinningFamily hM he heM hf
  rwa [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hfM)] at hWin

end Papers.arxiv_2405_04462
