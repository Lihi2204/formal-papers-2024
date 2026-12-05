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

public import PaperLib.Combinatorics.PositionalGame.BiasedMakerBreaker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for the Maker-Breaker $C_4$-Game

Core graph-theoretic and game-theoretic definitions from Sowa and Srivastav,
*A Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`),
built on canonical `Mathlib` (`SimpleGraph`, `SimpleGraph.cycleGraph 4`, `Sym2`) and
`PaperLib` (`Combinatorics.BiasedMakerWins`, `Combinatorics.MakerWinsBiased`) carriers.

## Main definitions

- `completeEdgeFinset`: the edge set $E(K_n)$ of the complete graph on `Fin n`.
- `edgeSetToGraph`: the `SimpleGraph (Fin n)` induced by an edge set `M : Finset (Sym2 (Fin n))`.
- `partialMinDegFamily`: the winning family $\mathcal{F}_{\beta, d}$ of the partial minimum degree
  game.
- `c4WinningFamily`: the winning family of edge sets containing a copy of $C_4$.
- `IsDegStrategyMove`: a legal move under Maker's $d$-degree strategy.
- `highDegSet`, `threats`, `dangerousEdges`, `directlyDeactivated`, `indirectlyDeactivated`,
  `activeDangerous`: the high-degree vertex set, threat sets, and dangerous-edge partition.

## Source correspondence

- `partialMinDegFamily`: Definition 2.1 (`C_4-Maker.tex:77-84`, `arXiv:2405.04462`).
- `IsDegStrategyMove`: the $d$-degree strategy (`C_4-Maker.tex:91`, `arXiv:2405.04462`).
- `c4WinningFamily`: the $C_4$-game winning condition (`C_4-Maker.tex:62,115-118`,
  `arXiv:2405.04462`).
- `highDegSet`, `threats`, `dangerousEdges`, `directlyDeactivated`, `indirectlyDeactivated`,
  `activeDangerous`: Definition 2.4 `\label{definition: dangerous}` (`C_4-Maker.tex:125-171`,
  `arXiv:2405.04462`), including the TikZ diagram illustrating $T_e$ (`C_4-Maker.tex:137-170`).

## Formalization Notes

None (all definitions in this module match the compiled definitions faithfully).
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Complete Graph Board and Induced Subgraphs -/

/-- The edge set $E(K_n)$ of the complete graph on `Fin n`, represented as non-diagonal unordered
pairs in `Sym2 (Fin n)`. -/
def completeEdgeFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- Definitional unfolding of `completeEdgeFinset`. -/
theorem completeEdgeFinset_def (n : ℕ) :
    completeEdgeFinset n = (⊤ : SimpleGraph (Fin n)).edgeFinset := by rfl

/-- Membership in `completeEdgeFinset n` is equivalent to being non-diagonal. -/
@[simp]
theorem mem_completeEdgeFinset {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ completeEdgeFinset n ↔ ¬ e.IsDiag := by
  simp [completeEdgeFinset]

/-- An edge `s(u, v)` belongs to `completeEdgeFinset n` iff `u ≠ v`. -/
theorem mk_mem_completeEdgeFinset {n : ℕ} {u v : Fin n} :
    s(u, v) ∈ completeEdgeFinset n ↔ u ≠ v := by
  simp [completeEdgeFinset]

/-- The number of edges of $K_n$ is `n.choose 2`. -/
theorem card_completeEdgeFinset (n : ℕ) :
    (completeEdgeFinset n).card = n.choose 2 := by
  simpa [completeEdgeFinset] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

/-- The `SimpleGraph (Fin n)` with edge set determined by `M : Finset (Sym2 (Fin n))`. -/
def edgeSetToGraph {n : ℕ} (M : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))

/-- Definitional unfolding of `edgeSetToGraph`. -/
theorem edgeSetToGraph_def {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    edgeSetToGraph M = SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n))) := by rfl

/-- Adjacency in `edgeSetToGraph M`. -/
@[simp]
theorem edgeSetToGraph_adj {n : ℕ} {M : Finset (Sym2 (Fin n))} {u v : Fin n} :
    (edgeSetToGraph M).Adj u v ↔ s(u, v) ∈ M ∧ u ≠ v := by
  simp [edgeSetToGraph, SimpleGraph.fromEdgeSet_adj]

/-- Computable decidability of adjacency in `edgeSetToGraph M`. -/
scoped instance instDecidableRelEdgeSetToGraphAdj {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    DecidableRel (edgeSetToGraph M).Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ M ∧ u ≠ v) edgeSetToGraph_adj.symm

/-- For a valid edge subset `M ⊆ completeEdgeFinset n`, adjacency in `edgeSetToGraph M` is simply
membership `s(u, v) ∈ M`. -/
theorem edgeSetToGraph_adj_iff_mem {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) {u v : Fin n} :
    (edgeSetToGraph M).Adj u v ↔ s(u, v) ∈ M := by
  rw [edgeSetToGraph_adj]
  refine ⟨And.left, fun h ↦ ⟨h, mk_mem_completeEdgeFinset.mp (hM h)⟩⟩

/-- For a valid edge subset `M ⊆ completeEdgeFinset n`, the `edgeFinset` of `edgeSetToGraph M`
recovers `M`. -/
theorem edgeFinset_edgeSetToGraph {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) :
    (edgeSetToGraph M).edgeFinset = M := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, edgeSetToGraph_adj_iff_mem hM]

/-- `edgeSetToGraph` is monotone with respect to edge inclusion. -/
theorem edgeSetToGraph_mono {n : ℕ} {M₁ M₂ : Finset (Sym2 (Fin n))} (h : M₁ ⊆ M₂) :
    edgeSetToGraph M₁ ≤ edgeSetToGraph M₂ := by
  intro u v huv
  rw [edgeSetToGraph_adj] at huv ⊢
  exact ⟨h huv.1, huv.2⟩

/-- Adding edges cannot decrease vertex degrees. -/
theorem degree_edgeSetToGraph_mono {n : ℕ} {M₁ M₂ : Finset (Sym2 (Fin n))} (h : M₁ ⊆ M₂)
    (v : Fin n) :
    (edgeSetToGraph M₁).degree v ≤ (edgeSetToGraph M₂).degree v :=
  SimpleGraph.degree_le_of_le (edgeSetToGraph_mono h)

/-- Handshaking lemma for `edgeSetToGraph M` when `M ⊆ completeEdgeFinset n`. -/
theorem sum_degrees_edgeSetToGraph {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) :
    ∑ v : Fin n, (edgeSetToGraph M).degree v = 2 * M.card := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (G := edgeSetToGraph M)
  rwa [edgeFinset_edgeSetToGraph hM] at h

/-- Degree of `v` in `edgeSetToGraph (insert e M)` increases by `1` iff `v ∈ e` (for a new
non-diagonal edge `e ∉ M`). -/
theorem degree_edgeSetToGraph_insert {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) {e : Sym2 (Fin n)} (he : e ∈ completeEdgeFinset n)
    (heM : e ∉ M) (v : Fin n) :
    (edgeSetToGraph (insert e M)).degree v =
      (edgeSetToGraph M).degree v + if v ∈ e then 1 else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mk_mem_completeEdgeFinset.mp he
    have hM' : insert s(a, b) M ⊆ completeEdgeFinset n :=
      Finset.insert_subset_iff.mpr ⟨he, hM⟩
    by_cases hv : v = a ∨ v = b
    · have hve : v ∈ s(a, b) := by simpa [Sym2.mem_iff] using hv
      simp only [hve, ↓reduceIte]
      rcases hv with rfl | rfl
      · have hnb : (edgeSetToGraph (insert s(v, b) M)).neighborFinset v =
            insert b ((edgeSetToGraph M).neighborFinset v) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            edgeSetToGraph_adj_iff_mem hM', edgeSetToGraph_adj_iff_mem hM]
          constructor
          · rintro (hEq | hMem)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, rfl⟩ | ⟨hvb, _⟩
              · exact Or.inl rfl
              · exact absurd hvb hab
            · exact Or.inr hMem
          · rintro (rfl | hMem)
            · exact Or.inl rfl
            · exact Or.inr hMem
        have hbNot : b ∉ (edgeSetToGraph M).neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM]
          exact heM
        simp only [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
          Finset.card_insert_of_notMem hbNot]
      · have hnb : (edgeSetToGraph (insert s(a, v) M)).neighborFinset v =
            insert a ((edgeSetToGraph M).neighborFinset v) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            edgeSetToGraph_adj_iff_mem hM', edgeSetToGraph_adj_iff_mem hM]
          constructor
          · rintro (hEq | hMem)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hva, _⟩ | ⟨_, rfl⟩
              · exact absurd hva.symm hab
              · exact Or.inl rfl
            · exact Or.inr hMem
          · rintro (rfl | hMem)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr hMem
        have haNot : a ∉ (edgeSetToGraph M).neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM, Sym2.eq_swap]
          exact heM
        simp only [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
          Finset.card_insert_of_notMem haNot]
    · have hve : v ∉ s(a, b) := by simpa [Sym2.mem_iff] using hv
      simp only [hve, ↓reduceIte, Nat.add_zero]
      have hnb : (edgeSetToGraph (insert s(a, b) M)).neighborFinset v =
          (edgeSetToGraph M).neighborFinset v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM',
          edgeSetToGraph_adj_iff_mem hM, Finset.mem_insert]
        constructor
        · rintro (hEq | hMem)
          · exfalso
            have hvmem : v ∈ s(a, b) := by rw [← hEq]; exact Sym2.mem_mk_left v w
            exact hve hvmem
          · exact hMem
        · exact Or.inr
      simp only [← SimpleGraph.card_neighborFinset_eq_degree, hnb]

/-! ### 2. Winning Families and the $d$-Degree Strategy -/

/-- The winning family $\mathcal{F}_{\beta, d}$ of the $(\beta, d)$-partial minimum degree game
on $K_n$: edge sets `M` having a vertex subset `X` of size at least `β * n` in which every vertex
has `M`-degree at least `d`. -/
def partialMinDegFamily (n : ℕ) (β : ℝ) (d : ℝ) : Set (Finset (Sym2 (Fin n))) :=
  {M | ∃ X : Finset (Fin n), β * (n : ℝ) ≤ (X.card : ℝ) ∧
    ∀ x ∈ X, d ≤ ((edgeSetToGraph M).degree x : ℝ)}

/-- Definitional unfolding of `partialMinDegFamily`. -/
theorem partialMinDegFamily_def (n : ℕ) (β d : ℝ) :
    partialMinDegFamily n β d =
      {M | ∃ X : Finset (Fin n), β * (n : ℝ) ≤ (X.card : ℝ) ∧
        ∀ x ∈ X, d ≤ ((edgeSetToGraph M).degree x : ℝ)} := by rfl

/-- Membership characterization of `partialMinDegFamily`. -/
@[simp]
theorem mem_partialMinDegFamily {n : ℕ} {β d : ℝ} {M : Finset (Sym2 (Fin n))} :
    M ∈ partialMinDegFamily n β d ↔
      ∃ X : Finset (Fin n), β * (n : ℝ) ≤ (X.card : ℝ) ∧
        ∀ x ∈ X, d ≤ ((edgeSetToGraph M).degree x : ℝ) := by rfl

/-- `partialMinDegFamily n β d` is upward-closed. -/
theorem isUpperSet_partialMinDegFamily (n : ℕ) (β d : ℝ) :
    IsUpperSet (partialMinDegFamily n β d) := by
  rintro M₁ M₂ hSub ⟨X, hXcard, hXdeg⟩
  refine ⟨X, hXcard, fun x hx ↦ (hXdeg x hx).trans ?_⟩
  exact_mod_cast degree_edgeSetToGraph_mono hSub x

/-- The winning family of the Maker-Breaker $C_4$-game on $K_n$: edge sets whose induced simple
graph contains a copy of `SimpleGraph.cycleGraph 4`. -/
def c4WinningFamily (n : ℕ) : Set (Finset (Sym2 (Fin n))) :=
  {M | SimpleGraph.cycleGraph 4 ⊑ edgeSetToGraph M}

/-- Definitional unfolding of `c4WinningFamily`. -/
theorem c4WinningFamily_def (n : ℕ) :
    c4WinningFamily n = {M | SimpleGraph.cycleGraph 4 ⊑ edgeSetToGraph M} := by rfl

/-- Membership characterization of `c4WinningFamily`. -/
@[simp]
theorem mem_c4WinningFamily {n : ℕ} {M : Finset (Sym2 (Fin n))} :
    M ∈ c4WinningFamily n ↔ SimpleGraph.cycleGraph 4 ⊑ edgeSetToGraph M := by rfl

/-- `c4WinningFamily n` is upward-closed. -/
theorem isUpperSet_c4WinningFamily (n : ℕ) : IsUpperSet (c4WinningFamily n) := by
  rintro M₁ M₂ hSub ⟨f⟩
  exact ⟨SimpleGraph.Copy.mk
    ⟨f.toHom.toFun, fun h ↦ edgeSetToGraph_mono hSub (f.toHom.map_rel' h)⟩ f.injective'⟩

/-- A legal move under Maker's $d$-degree strategy: an unclaimed edge of $K_n$ both of whose
endpoints currently have `M`-degree strictly less than `d`. -/
def IsDegStrategyMove (n : ℕ) (d : ℝ) (M B : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : Prop :=
  e ∈ completeEdgeFinset n \ (M ∪ B) ∧ ∀ v ∈ e, ((edgeSetToGraph M).degree v : ℝ) < d

/-- Definitional unfolding of `IsDegStrategyMove`. -/
theorem isDegStrategyMove_def (n : ℕ) (d : ℝ) (M B : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    IsDegStrategyMove n d M B e =
      (e ∈ completeEdgeFinset n \ (M ∪ B) ∧
        ∀ v ∈ e, ((edgeSetToGraph M).degree v : ℝ) < d) := by rfl

/-- Characterization of `IsDegStrategyMove`. -/
@[simp]
theorem isDegStrategyMove_iff {n : ℕ} {d : ℝ} {M B : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    IsDegStrategyMove n d M B e ↔
      e ∈ completeEdgeFinset n \ (M ∪ B) ∧
        ∀ v ∈ e, ((edgeSetToGraph M).degree v : ℝ) < d := by rfl

/-! ### 3. Threats and Dangerous Edges -/

/-- The high-degree vertex set $X = \{v \in V : \deg_M(v) \ge \delta n^{1/3}\}$. -/
noncomputable def highDegSet (n : ℕ) (δ : ℝ) (M : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  let _ := Classical.decPred
    (fun v : Fin n ↦ δ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((edgeSetToGraph M).degree v : ℝ))
  Finset.univ.filter (fun v ↦ δ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((edgeSetToGraph M).degree v : ℝ))

/-- Membership characterization of `highDegSet`. -/
@[simp]
theorem mem_highDegSet {n : ℕ} {δ : ℝ} {M : Finset (Sym2 (Fin n))} {v : Fin n} :
    v ∈ highDegSet n δ M ↔ δ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((edgeSetToGraph M).degree v : ℝ) := by
  simp [highDegSet]

/-- The set $T_a$ of threats for Breaker induced by an edge $a = \{a_1, a_2\} \in E(K_n)$:
$$T_a = \{\{b_1, b_2\} \in E(K_n) : b_1 \in N_M(a_1) \land b_2 \in N_M(a_2)\} \setminus \{a\}.$$ -/
def threats {n : ℕ} (M : Finset (Sym2 (Fin n))) (a : Sym2 (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  (completeEdgeFinset n).filter (fun e ↦
    e ≠ a ∧ ∃ a₁ a₂ b₁ b₂ : Fin n, a = s(a₁, a₂) ∧ e = s(b₁, b₂) ∧
      (edgeSetToGraph M).Adj a₁ b₁ ∧ (edgeSetToGraph M).Adj a₂ b₂)

/-- Membership characterization of `threats`. -/
@[simp]
theorem mem_threats {n : ℕ} {M : Finset (Sym2 (Fin n))} {a e : Sym2 (Fin n)} :
    e ∈ threats M a ↔
      e ∈ completeEdgeFinset n ∧ e ≠ a ∧
        ∃ a₁ a₂ b₁ b₂ : Fin n, a = s(a₁, a₂) ∧ e = s(b₁, b₂) ∧
          (edgeSetToGraph M).Adj a₁ b₁ ∧ (edgeSetToGraph M).Adj a₂ b₂ := by
  simp [threats, and_assoc]

/-- Simplified membership characterization of `threats M s(a₁, a₂)` for explicit endpoints. -/
theorem mem_threats_mk {n : ℕ} {M : Finset (Sym2 (Fin n))} {a₁ a₂ : Fin n}
    {e : Sym2 (Fin n)} :
    e ∈ threats M s(a₁, a₂) ↔
      e ∈ completeEdgeFinset n ∧ e ≠ s(a₁, a₂) ∧
        ∃ b₁ b₂ : Fin n, e = s(b₁, b₂) ∧
          (edgeSetToGraph M).Adj a₁ b₁ ∧ (edgeSetToGraph M).Adj a₂ b₂ := by
  rw [mem_threats]
  constructor
  · rintro ⟨he, hne, x₁, x₂, b₁, b₂, hEq, heq, h1, h2⟩
    refine ⟨he, hne, ?_⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b₁, b₂, heq, h1, h2⟩
    · exact ⟨b₂, b₁, heq.trans Sym2.eq_swap, h2, h1⟩
  · rintro ⟨he, hne, b₁, b₂, heq, h1, h2⟩
    exact ⟨he, hne, a₁, a₂, b₁, b₂, rfl, heq, h1, h2⟩

/-- The set $D = \{e \in E(K_n) : |T_e| \ge \delta^2 n^{2/3} - 1\}$ of dangerous edges. -/
noncomputable def dangerousEdges (n : ℕ) (δ : ℝ) (M : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  let _ := Classical.decPred
    (fun e : Sym2 (Fin n) ↦ δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((threats M e).card : ℝ))
  (completeEdgeFinset n).filter
    (fun e ↦ δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((threats M e).card : ℝ))

/-- Membership characterization of `dangerousEdges`. -/
@[simp]
theorem mem_dangerousEdges {n : ℕ} {δ : ℝ} {M : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    e ∈ dangerousEdges n δ M ↔
      e ∈ completeEdgeFinset n ∧
        δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((threats M e).card : ℝ) := by
  simp [dangerousEdges]

/-- The set $D_d = D \cap B$ of directly deactivated dangerous edges. -/
noncomputable def directlyDeactivated (n : ℕ) (δ : ℝ)
    (M B : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  dangerousEdges n δ M ∩ B

/-- Definitional unfolding of `directlyDeactivated`. -/
theorem directlyDeactivated_def (n : ℕ) (δ : ℝ) (M B : Finset (Sym2 (Fin n))) :
    directlyDeactivated n δ M B = dangerousEdges n δ M ∩ B := by rfl

/-- Membership characterization of `directlyDeactivated`. -/
@[simp]
theorem mem_directlyDeactivated {n : ℕ} {δ : ℝ} {M B : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} :
    e ∈ directlyDeactivated n δ M B ↔ e ∈ dangerousEdges n δ M ∧ e ∈ B := by
  simp [directlyDeactivated]

/-- The set $D_i = \{e \in D : |T_e \setminus B| \le q\}$ of indirectly deactivated dangerous
edges. -/
noncomputable def indirectlyDeactivated (n : ℕ) (δ : ℝ) (q : ℕ)
    (M B : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  (dangerousEdges n δ M).filter (fun e ↦ (threats M e \ B).card ≤ q)

/-- Definitional unfolding of `indirectlyDeactivated`. -/
theorem indirectlyDeactivated_def (n : ℕ) (δ : ℝ) (q : ℕ) (M B : Finset (Sym2 (Fin n))) :
    indirectlyDeactivated n δ q M B =
      (dangerousEdges n δ M).filter (fun e ↦ (threats M e \ B).card ≤ q) := by rfl

/-- Membership characterization of `indirectlyDeactivated`. -/
@[simp]
theorem mem_indirectlyDeactivated {n : ℕ} {δ : ℝ} {q : ℕ} {M B : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} :
    e ∈ indirectlyDeactivated n δ q M B ↔
      e ∈ dangerousEdges n δ M ∧ (threats M e \ B).card ≤ q := by
  simp [indirectlyDeactivated]

/-- The set $D_a = D \setminus (D_d \cup D_i)$ of active dangerous edges. -/
noncomputable def activeDangerous (n : ℕ) (δ : ℝ) (q : ℕ)
    (M B : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ indirectlyDeactivated n δ q M B)

/-- Definitional unfolding of `activeDangerous`. -/
theorem activeDangerous_def (n : ℕ) (δ : ℝ) (q : ℕ) (M B : Finset (Sym2 (Fin n))) :
    activeDangerous n δ q M B =
      dangerousEdges n δ M \
        (directlyDeactivated n δ M B ∪ indirectlyDeactivated n δ q M B) := by rfl

/-- Membership characterization of `activeDangerous`. -/
@[simp]
theorem mem_activeDangerous {n : ℕ} {δ : ℝ} {q : ℕ} {M B : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} :
    e ∈ activeDangerous n δ q M B ↔
      e ∈ dangerousEdges n δ M ∧ e ∉ B ∧ q < (threats M e \ B).card := by
  simp only [activeDangerous, Finset.mem_sdiff, Finset.mem_union,
    mem_directlyDeactivated, mem_indirectlyDeactivated, not_or, not_and, not_le]
  tauto

end Papers.arxiv_2405_04462
