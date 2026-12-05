module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.PlanarCutDuality
public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2406_04728.CutUpperBound

/-!
# Triangulated Planar Graphs and Exact Decomposition Norm of Wheel Graphs

Formalization of the remaining Section 7.2 examples (`decomposition.tex`, `\label{ex:planar}`
and the wheel-graph example `\label{eq:wheel1}`–`\label{eq:wheel4}`) of *Monotonic Decompositions
of Submodular Set Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`,
under standard Lean axioms: `1`-bounded monotonic sum-decomposition for simple planar
triangulations (`ex:planar`), combinatorial structure and `‖d_{W_n}‖_+ = 3 * (n - 1) / 2` for
`5 ≤ n`, and non-integrality for even `n ≥ 6`.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Hypergraph

private lemma graphCut_one_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Set V) : 0 ≤ graphCut G (fun _ ↦ 1) X := by
  rw [graphCut_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma supNormOn_graphCut_one_le_sumDecompMin {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    supNormOn Set.univ (graphCut G (fun _ ↦ 1)) ≤
      sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) := by
  refine le_sumDecompMin_of_forall ⟨_, _, isSumDecompOn_graphCut G fun _ _ ↦ zero_le_one⟩
    fun φ₁ _ h ↦ supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
  rw [abs_of_nonneg (graphCut_one_nonneg G X)]
  exact (h.le_fst (Set.mem_univ ∅) (Set.mem_univ X)).trans
    (h.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X))

/-! ### 1. Constructive `ν*`-Decomposition and Triangulated Planar Graphs (`ex:planar`) -/

section PlanarTriangulations

private noncomputable def edgeLift' {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : Sym2 V → ℝ) (K : Finset V) : ℝ :=
  if K.card = 2 then ∑ e ∈ G.edgeFinset with e.toFinset = K, f e else 0

private lemma toFinset_mem_cliqueFinset' {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e.toFinset ∈ cliqueFinset G ∧ e.toFinset.card = 2 ∧ e ∈ e.toFinset.sym2 := by
  induction e using Sym2.ind with | _ u v =>
  have hadj := SimpleGraph.mem_edgeFinset.mp he; rw [Sym2.toFinset_mk_eq]
  exact ⟨mem_cliqueFinset_iff.mpr ⟨⟨u, by simp⟩,
      by simpa using SimpleGraph.isClique_pair.mpr fun _ ↦ hadj⟩,
    Finset.card_pair hadj.ne, Finset.mk_mem_sym2_iff.mpr ⟨by simp, by simp⟩⟩

private lemma edge_toFinset_eq_iff' {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ G.edgeFinset) :
    e₁.toFinset = e₂.toFinset ↔ e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, congrArg Sym2.toFinset⟩
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ u v =>
  have hab := (SimpleGraph.mem_edgeFinset.mp h₁).ne; simp only [Sym2.toFinset_mk_eq] at heq
  have ha : a = u ∨ a = v := by simpa using (heq ▸ by simp : a ∈ ({u, v} : Finset V))
  have hb : b = u ∨ b = v := by simpa using (heq ▸ by simp : b ∈ ({u, v} : Finset V))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hab rfl).elim, rfl, Sym2.eq_swap, (hab rfl).elim]

private lemma sum_cliqueFinset_edgeLift_mem' {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (f : Sym2 V → ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (∑ K ∈ cliqueFinset G with e ∈ K.sym2, edgeLift' G f K) = f e := by
  obtain ⟨hcl, hc, hsym⟩ := toFinset_mem_cliqueFinset' he
  have huniq : ∀ K ∈ cliqueFinset G, e ∈ K.sym2 → K.card = 2 → K = e.toFinset := by
    intro K _ heK hKc; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv⟩ := Finset.mk_mem_sym2_iff.mp heK; rw [Sym2.toFinset_mk_eq]
    exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hv])
      (by rw [hKc, Finset.card_pair (SimpleGraph.mem_edgeFinset.mp he).ne])).symm
  refine (Finset.sum_eq_single_of_mem e.toFinset (Finset.mem_filter.mpr ⟨hcl, hsym⟩)
    fun K hK hne ↦ ?_).trans ?_
  · by_cases h2 : K.card = 2
    · exact absurd (huniq K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2 h2) hne
    · simp [edgeLift', h2]
  · simp only [edgeLift', hc, ↓reduceIte]
    exact Finset.sum_eq_single_of_mem e (Finset.mem_filter.mpr ⟨he, rfl⟩) fun e' he' hne ↦
      absurd ((edge_toFinset_eq_iff' (Finset.mem_filter.mp he').1).mp
        (Finset.mem_filter.mp he').2) hne

private lemma sum_cliqueFinset_card_two_edgeLift' {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ K ∈ cliqueFinset G with K.card = 2, edgeLift' G f K) = ∑ e ∈ G.edgeFinset, f e := by
  rw [Finset.sum_congr rfl (fun K hK ↦ show edgeLift' G f K = ∑ e ∈ G.edgeFinset,
      if K = e.toFinset then f e else 0 by
      simp only [edgeLift', (Finset.mem_filter.mp hK).2, ↓reduceIte, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨hcl, hc, _⟩ := toFinset_mem_cliqueFinset' he
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mpr ⟨hcl, hc⟩) h]

/-- Constructive `ν*`-decomposition realizing `φ₁(V) = w(E) - ν*_w(G)` for nonnegative `w`. -/
theorem exists_isSumDecompOn_graphCut_sub_fracTriPackingNum {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ φ₁ φ₂ : Set V → ℝ, IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂ ∧
      φ₁ Set.univ = G.totalEdgeWeight w - G.fracTriPackingNum w := by
  classical
  obtain ⟨x, hx, hx_opt⟩ := G.exists_optimal_isFracTriPacking hw
  let rem : Sym2 V → ℝ := fun e ↦ w e - ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T
  let z : Finset V → ℝ := fun K ↦ (if K.card = 3 then x K else 0) + edgeLift' G rem K
  have hrem : ∀ e ∈ G.edgeFinset, 0 ≤ rem e := fun e he ↦ sub_nonneg.mpr (hx.sum_le he)
  have hz0 : ∀ K ∈ cliqueFinset G, 0 ≤ z K := fun K hK ↦ add_nonneg (by
      split_ifs with h3
      · exact hx.nonneg (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨(mem_cliqueFinset_iff.mp hK).2, h3⟩)
      · exact le_rfl)
    (by dsimp [edgeLift']; split_ifs; exacts [Finset.sum_nonneg fun e he ↦
      hrem e (Finset.mem_filter.mp he).1, le_rfl])
  have hcl3 : (cliqueFinset G).filter (·.card = 3) = G.cliqueFinset 3 := by
    ext K; simp only [Finset.mem_filter, mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff]
    exact ⟨fun ⟨⟨_, hcl⟩, hc⟩ ↦ ⟨hcl, hc⟩,
      fun ⟨hcl, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hcl⟩, hc⟩⟩
  have hze : ∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e := fun e he ↦ by
    have h1 : (∑ K ∈ cliqueFinset G with e ∈ K.sym2, if K.card = 3 then x K else 0) =
        ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T := by
      rw [← Finset.sum_filter, Finset.filter_comm, hcl3]
    rw [Finset.sum_add_distrib, h1, sum_cliqueFinset_edgeLift_mem' G rem he]; dsimp [rem]; ring
  have hdbl : ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T =
      3 * G.fracTriPackingNum w := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, ← hx_opt, SimpleGraph.triPackingTotal_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, G.card_filter_edgeFinset_mem_sym2_eq_three hT,
        nsmul_eq_mul]; simp [mul_comm]
  have h3 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * (if K.card = 3 then x K else 0) =
      2 * G.fracTriPackingNum w := by
    rw [Finset.sum_congr rfl (fun K _ ↦ show cliqueDecompUpperObj K * (if K.card = 3 then x K
        else 0) = if K.card = 3 then cliqueDecompUpperObj K * x K else 0 by split_ifs <;> ring),
      ← Finset.sum_filter, hcl3, ← hx_opt, SimpleGraph.triPackingTotal_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by
      simp [cliqueDecompUpperObj_def, (SimpleGraph.mem_cliqueFinset_iff.mp hT).2]
  have h2 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * edgeLift' G rem K =
      G.totalEdgeWeight w - 3 * G.fracTriPackingNum w := by
    rw [Finset.sum_congr rfl (fun K _ ↦ show cliqueDecompUpperObj K * edgeLift' G rem K =
        if K.card = 2 then edgeLift' G rem K else 0 by
        by_cases hc : K.card = 2 <;> simp [hc, cliqueDecompUpperObj_def, edgeLift']),
      ← Finset.sum_filter, sum_cliqueFinset_card_two_edgeLift' G rem]
    simp_rw [rem, Finset.sum_sub_distrib, hdbl, ← SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset]
  obtain ⟨φ₁, φ₂, hdec, huniv⟩ := exists_isSumDecompOn_graphCut_cliqueDecomp G hz0 hze
  exact ⟨φ₁, φ₂, hdec, huniv.trans (by simp_rw [z, mul_add, Finset.sum_add_distrib, h3, h2]; ring)⟩

private lemma isCBoundedSumDecompOn_one_of_isSumDecompOn {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) {φ₁ φ₂ : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂)
    (hle : φ₁ Set.univ ≤ supNormOn Set.univ (graphCut G w)) :
    IsCBoundedSumDecompOn Set.univ 1 (graphCut G w) φ₁ φ₂ := by
  refine ⟨hdec, isBoundedOn_univ_of_finite _, isBoundedOn_univ_of_finite _,
    (by rw [one_mul]; refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
        rw [abs_of_nonneg (hdec.monotoneOn_fst.nonneg_of_empty_eq_zero (Set.mem_univ ∅)
          hdec.fst_empty (Set.mem_univ X))]
        exact (hdec.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ)
          (Set.subset_univ X)).trans hle),
    (by rw [one_mul]; refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
        rw [abs_of_nonpos (hdec.antitoneOn_snd.nonpos_of_empty_eq_zero (Set.mem_univ ∅)
          hdec.snd_empty (Set.mem_univ X))]
        have huniv := hdec.apply (Set.mem_univ (Set.univ : Set V)); rw [graphCut_univ] at huniv
        linarith [hdec.antitoneOn_snd (Set.mem_univ X) (Set.mem_univ Set.univ)
          (Set.subset_univ X)])⟩

universe u

/-- Example (`ex:planar`): For a simple planar triangulation `M`, the unweighted cut sup-norm is
`2 * M.edgeCount / 3`. -/
theorem supNormOn_graphCut_one_planar_triangulation {M : PaperLib.RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    supNormOn Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) = 2 * (M.edgeCount : ℝ) / 3 := by
  rw [supNormOn_graphCut_one_eq_bipartiteDensity_mul,
    hplan.bipartiteDensity_toSimpleGraph hM htri, hM.card_edgeFinset_toSimpleGraph]; ring

/-- Example (`ex:planar`): For a simple planar triangulation `M`, the extremal monotonic
sum-decomposition norm satisfies `‖d_{M.toSimpleGraph}‖_+ = 2 * M.edgeCount / 3`. -/
theorem sumDecompMin_graphCut_one_planar_triangulation {M : PaperLib.RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    sumDecompMin Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) = 2 * (M.edgeCount : ℝ) / 3 := by
  have hub : sumDecompMin Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) ≤
      2 * (M.edgeCount : ℝ) / 3 := by
    have hle := sumDecompMin_graphCut_le_sub_fracTriPackingNum M.toSimpleGraph
      (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    rw [SimpleGraph.totalEdgeWeight_one, hM.card_edgeFinset_toSimpleGraph,
      hplan.fracTriPackingNum_eq_edgeCount_div_three hM htri] at hle
    linarith
  have hlo : 2 * (M.edgeCount : ℝ) / 3 ≤
      sumDecompMin Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) := by
    simpa only [supNormOn_graphCut_one_planar_triangulation hplan hM htri] using
      supNormOn_graphCut_one_le_sumDecompMin M.toSimpleGraph
  exact le_antisymm hub hlo

/-- Example (`ex:planar`): The unweighted cut function of any simple planar triangulation `M`
admits a `1`-bounded monotonic sum-decomposition. -/
theorem exists_one_bounded_sumDecomp_planar_triangulation {M : PaperLib.RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    ∃ φ₁ φ₂ : Set M.Vertex → ℝ,
      IsCBoundedSumDecompOn Set.univ 1 (graphCut M.toSimpleGraph (fun _ ↦ 1)) φ₁ φ₂ := by
  obtain ⟨φ₁, φ₂, hdec, huniv⟩ := exists_isSumDecompOn_graphCut_sub_fracTriPackingNum
    M.toSimpleGraph (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  rw [SimpleGraph.totalEdgeWeight_one, hM.card_edgeFinset_toSimpleGraph,
    hplan.fracTriPackingNum_eq_edgeCount_div_three hM htri] at huniv
  refine ⟨φ₁, φ₂, isCBoundedSumDecompOn_one_of_isSumDecompOn M.toSimpleGraph _ hdec ?_⟩
  rw [supNormOn_graphCut_one_planar_triangulation hplan hM htri]; linarith

end PlanarTriangulations

/-! ### 2. Wheel Graphs `W_n`: Combinatorial Structure and Upper Bound (`cor:nu*`) -/

section WheelGraphs

/-- The wheel graph on `Option (Fin m)`: `none` is the hub `u` adjacent to every rim vertex
`some i`, and rim vertices `some i`, `some j` are adjacent along `SimpleGraph.cycleGraph m`. -/
def wheelGraph (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj
    | none, some _ => True
    | some _, none => True
    | some i, some j => (SimpleGraph.cycleGraph m).Adj i j
    | none, none => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [h, trivial, trivial, (SimpleGraph.cycleGraph m).symm.symm _ _ h]⟩
  loopless := ⟨by rintro (a | a) h; exacts [h, (SimpleGraph.cycleGraph m).loopless.irrefl _ h]⟩

/-- Definitional adjacency characterization of `wheelGraph`. -/
theorem wheelGraph_adj_iff (m : ℕ) (a b : Option (Fin m)) :
    (wheelGraph m).Adj a b ↔
      (a = none ∧ b.isSome) ∨ (a.isSome ∧ b = none) ∨
        ∃ i j : Fin m, a = some i ∧ b = some j ∧ (SimpleGraph.cycleGraph m).Adj i j := by
  cases a <;> cases b <;> simp [wheelGraph]

/-- The hub vertex `none` has no loop in `wheelGraph`. -/
theorem wheelGraph_not_adj_none_none (m : ℕ) : ¬ (wheelGraph m).Adj none none := not_false

@[simp]
theorem wheelGraph_adj_none_some (m : ℕ) (i : Fin m) : (wheelGraph m).Adj none (some i) := trivial

@[simp]
theorem wheelGraph_adj_some_none (m : ℕ) (i : Fin m) : (wheelGraph m).Adj (some i) none := trivial

@[simp, grind =]
theorem wheelGraph_adj_some_some (m : ℕ) (i j : Fin m) :
    (wheelGraph m).Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph m).Adj i j := by rfl

instance instDecidableRelWheelGraphAdj (m : ℕ) : DecidableRel (wheelGraph m).Adj
  | none, none => isFalse (wheelGraph_not_adj_none_none m)
  | none, some i => isTrue (wheelGraph_adj_none_some m i)
  | some i, none => isTrue (wheelGraph_adj_some_none m i)
  | some i, some j => decidable_of_iff ((SimpleGraph.cycleGraph m).Adj i j)
      (wheelGraph_adj_some_some m i j).symm

private lemma fin_add_one_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i + 1 ≠ i := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (a := i)
    (by rw [add_zero, h] : i + 1 = i + 0))
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hm] at hv; omega

private lemma fin_sub_one_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hm (i - 1) (by rw [sub_add_cancel]; exact h.symm)

private lemma fin_add_one_ne_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i + 1 ≠ i - 1 := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (a := i)
    (by rw [add_zero, ← add_assoc, h, sub_add_cancel] : i + (1 + 1) = i + 0))
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < m)] at hv; omega

private lemma fin_add_two_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i + 1 + 1 ≠ i := fun h ↦ fin_add_one_ne_sub_one hm i (eq_sub_iff_add_eq.mpr h)

/-- Adjacency characterization of `SimpleGraph.cycleGraph m` for `2 ≤ m`. -/
theorem cycleGraph_adj_iff_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i j : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  obtain ⟨k, hmk⟩ := Nat.exists_eq_add_of_le' hm; subst hmk
  simpa [or_comm] using Set.ext_iff.mp (SimpleGraph.cycleGraph_neighborSet (n := k) (v := i)) j

/-- For `4 ≤ m`, `SimpleGraph.cycleGraph m` is triangle-free. -/
theorem cliqueFree_three_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    (SimpleGraph.cycleGraph m).CliqueFree 3 := by
  have : NeZero m := ⟨by omega⟩
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hT
  rw [cycleGraph_adj_iff_of_two_le (by omega)] at hab hac
  have hpair : (SimpleGraph.cycleGraph m).Adj (a + 1) (a - 1) := by
    rcases hab with rfl | rfl <;> rcases hac with rfl | rfl
    exacts [(hbc.ne rfl).elim, hbc, hbc.symm, (hbc.ne rfl).elim]
  rw [cycleGraph_adj_iff_of_two_le (by omega)] at hpair
  rcases hpair with h | h
  · have hv := congrArg Fin.val (add_left_cancel (a := a)
      (by rw [add_zero, ← add_assoc, ← add_assoc, ← h, sub_add_cancel] : a + (1 + 1 + 1) = a + 0))
    rw [Fin.val_add, Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < m), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < m)] at hv
    omega
  · rw [sub_eq_add_neg, sub_eq_add_neg] at h
    exact absurd (add_right_cancel h).symm (fin_add_one_ne_self (by omega) a)

/-- Degree of the hub vertex `none` in `wheelGraph m` is `m`. -/
theorem degree_wheelGraph_none (m : ℕ) : (wheelGraph m).degree none = m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show (wheelGraph m).neighborFinset none = Finset.univ.image some by ext x; cases x <;> simp,
    Finset.card_image_of_injective _ fun _ _ ↦ Option.some.inj, Finset.card_univ, Fintype.card_fin]

/-- Degree of every rim vertex `some i` in `wheelGraph m` (`3 ≤ m`) is `3`. -/
theorem degree_wheelGraph_some {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).degree (some i) = 3 := by
  have : NeZero m := ⟨by omega⟩
  have hnb : (wheelGraph m).neighborFinset (some i) = {none, some (i - 1), some (i + 1)} := by
    ext x; cases x with
    | none => simp
    | some j => simp only [SimpleGraph.mem_neighborFinset, wheelGraph_adj_some_some,
        cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ m), Finset.mem_insert,
        Finset.mem_singleton, Option.some.injEq, reduceCtorEq, false_or, or_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
  refine Finset.card_eq_three.mpr ⟨none, some (i - 1), some (i + 1), by simp, by simp,
    by simpa using (fin_add_one_ne_sub_one hm i).symm, rfl⟩

/-- Exact edge count `#((wheelGraph m).edgeFinset) = 2 * m` for `3 ≤ m`. -/
theorem card_edgeFinset_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    #(wheelGraph m).edgeFinset = 2 * m := by
  have hdeg := (wheelGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, degree_wheelGraph_none] at hdeg
  have hsum : ∑ i : Fin m, (wheelGraph m).degree (some i) = 3 * m := by
    simp [degree_wheelGraph_some hm, mul_comm]
  rw [hsum] at hdeg; omega

/-- Total unit edge weight of `wheelGraph m` for `3 ≤ m` is `2 * m`. -/
theorem totalEdgeWeight_one_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    (wheelGraph m).totalEdgeWeight (fun _ ↦ 1) = 2 * (m : ℝ) := by
  rw [SimpleGraph.totalEdgeWeight_one, card_edgeFinset_wheelGraph hm]; push_cast; ring

/-- The `i`-th rim triangle `{none, some i, some (i + 1)}` of `wheelGraph m`. -/
def wheelTri (m : ℕ) [NeZero m] (i : Fin m) : Finset (Option (Fin m)) :=
  {none, some i, some (i + 1)}

/-- Definitional unfolding of `wheelTri`. -/
theorem wheelTri_def (m : ℕ) [NeZero m] (i : Fin m) :
    wheelTri m i = {none, some i, some (i + 1)} := by rfl

@[simp, grind =]
theorem mem_wheelTri_iff (m : ℕ) [NeZero m] (i : Fin m) (x : Option (Fin m)) :
    x ∈ wheelTri m i ↔ x = none ∨ x = some i ∨ x = some (i + 1) := by
  simp [wheelTri_def]

private lemma wheelRimPair_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (fun i : Fin m ↦ ({some i, some (i + 1)} : Set (Option (Fin m)))) := by
  intro i j heq; dsimp only at heq
  have hi0 : (some i : Option (Fin m)) ∈ ({some j, some (j + 1)} : Set (Option (Fin m))) := by
    rw [← heq]; simp
  have hi1 : (some (i + 1) : Option (Fin m)) ∈ ({some j, some (j + 1)} : Set _) := by
    rw [← heq]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq] at hi0 hi1
  rcases hi0 with rfl | rfl
  · rfl
  · rcases hi1 with h | h
    exacts [absurd h (fin_add_two_ne_self hm j),
      absurd (add_right_cancel h : j + 1 = j) (fin_add_one_ne_self (by omega) j)]

private lemma wheelTri_set_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Function.Injective
      (fun i : Fin m ↦ ({none, some i, some (i + 1)} : Set (Option (Fin m)))) := by
  intro i j heq; dsimp only at heq
  refine wheelRimPair_injective hm ?_; dsimp only
  have h1 : ({none, some i, some (i + 1)} : Set (Option (Fin m))) \ {none} =
      {some i, some (i + 1)} := by ext x; cases x <;> simp
  have h2 : ({none, some j, some (j + 1)} : Set (Option (Fin m))) \ {none} =
      {some j, some (j + 1)} := by ext x; cases x <;> simp
  rw [← h1, ← h2, heq]

private lemma wheelTri_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (wheelTri m) := fun _ _ h ↦ wheelTri_set_injective hm
  (by simpa [wheelTri_def] using congrArg (fun s : Finset (Option (Fin m)) ↦
    (s : Set (Option (Fin m)))) h)

/-- Every clique hyperedge of `wheelGraph m` (`4 ≤ m`) has one of the five canonical shapes of
size at most `3`. -/
theorem mem_cliqueHypergraph_wheelGraph_iff {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    {K : Set (Option (Fin m))} :
    K ∈ E(cliqueHypergraph (wheelGraph m)) ↔
      K = {none} ∨ (∃ i : Fin m, K = {some i}) ∨ (∃ i : Fin m, K = {none, some i}) ∨
      (∃ i : Fin m, K = {some i, some (i + 1)}) ∨
      (∃ i : Fin m, K = {none, some i, some (i + 1)}) := by
  classical
  constructor
  · intro hK
    rw [mem_cliqueHypergraph_edgeSet_iff] at hK
    let R : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ some i ∈ K
    have hR_cl : (SimpleGraph.cycleGraph m).IsClique (R : Set (Fin m)) := fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      exact (wheelGraph_adj_some_some m i j).mp (hK.2.2 hi.2 hj.2 (by simpa using hij))
    have hR_le : R.card ≤ 2 := by
      by_contra! h3
      obtain ⟨T, hTR, hTc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h3)
      exact cliqueFree_three_cycleGraph hm T ⟨hR_cl.subset hTR, hTc⟩
    have hset_R (x : Option (Fin m)) : x ∈ K ↔ (x = none ∧ none ∈ K) ∨ ∃ i ∈ R, x = some i := by
      cases x <;> simp [R]
    interval_cases hRc : R.card
    · rw [Finset.card_eq_zero] at hRc
      have hnone : none ∈ K := by
        obtain ⟨x, hx⟩ := hK.2.1; cases x with
        | none => exact hx
        | some i =>
          have hi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          simp [hRc] at hi
      left; ext x; rw [hset_R]; simp [hRc, hnone]
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hRc
      by_cases hnone : none ∈ K
      · right; right; left; exact ⟨i, Set.ext fun x ↦ by rw [hset_R]; simp [hi, hnone]⟩
      · right; left; exact ⟨i, Set.ext fun x ↦ by rw [hset_R]; simp [hi, hnone]⟩
    · obtain ⟨i, j, hij, hijR⟩ := Finset.card_eq_two.mp hRc
      have hadj := (cycleGraph_adj_iff_of_two_le (by omega) i j).mp
        (hR_cl (by simp [hijR]) (by simp [hijR]) hij)
      obtain ⟨k, hk⟩ : ∃ k : Fin m, R = {k, k + 1} := by
        rcases hadj with rfl | rfl
        exacts [⟨i, hijR⟩, ⟨i - 1, by rw [hijR, Finset.pair_comm, sub_add_cancel]⟩]
      by_cases hnone : none ∈ K
      · right; right; right; right; exact ⟨k, Set.ext fun x ↦ by rw [hset_R, hk]; simp [hnone]⟩
      · right; right; right; left; exact ⟨k, Set.ext fun x ↦ by rw [hset_R, hk]; simp [hnone]⟩
  · have hpair_adj (i : Fin m) : (SimpleGraph.cycleGraph m).Adj i (i + 1) :=
      (cycleGraph_adj_iff_of_two_le (by omega) i (i + 1)).mpr (Or.inl rfl)
    rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact singleton_mem_cliqueHypergraph_edgeSet _ _
    · exact singleton_mem_cliqueHypergraph_edgeSet _ _
    · exact pair_mem_cliqueHypergraph_edgeSet (wheelGraph_adj_none_some m i)
    · exact pair_mem_cliqueHypergraph_edgeSet ((wheelGraph_adj_some_some m i (i + 1)).mpr
        (hpair_adj i))
    · refine mem_cliqueHypergraph_edgeSet_iff.mpr
        ⟨Set.toFinite _, Set.insert_nonempty _ _, fun a ha b hb hab ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | simp [hpair_adj i, (hpair_adj i).symm]

/-- Exact classification of triangles (`3`-cliques) in `wheelGraph m` for `4 ≤ m`. -/
theorem cliqueFinset_three_wheelGraph {m : ℕ} [NeZero m] (hm : 4 ≤ m) :
    (wheelGraph m).cliqueFinset 3 = Finset.univ.image (wheelTri m) := by
  ext T; simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcl, hcard⟩
    have hmem : (T : Set (Option (Fin m))) ∈ E(cliqueHypergraph (wheelGraph m)) :=
      mem_cliqueHypergraph_edgeSet_iff.mpr
        ⟨Set.toFinite _, Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega)), hcl⟩
    rw [mem_cliqueHypergraph_wheelGraph_iff hm] at hmem
    have hnc : (T : Set (Option (Fin m))).ncard = 3 := by simpa using hcard
    rcases hmem with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
    · have := h ▸ hnc; simp at this
    · have := h ▸ hnc; simp at this
    · have hle : (T : Set (Option (Fin m))).ncard ≤ 2 :=
        h ▸ (Set.ncard_insert_le _ _).trans (by simp)
      omega
    · have hle : (T : Set (Option (Fin m))).ncard ≤ 2 :=
        h ▸ (Set.ncard_insert_le _ _).trans (by simp)
      omega
    · refine ⟨i, Finset.coe_injective ?_⟩; simpa [wheelTri_def] using h.symm
  · rintro ⟨i, rfl⟩
    have hmem : ((wheelTri m i : Finset (Option (Fin m))) : Set (Option (Fin m))) ∈
        E(cliqueHypergraph (wheelGraph m)) := (mem_cliqueHypergraph_wheelGraph_iff hm).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by simp [wheelTri_def]⟩))))
    refine ⟨(mem_cliqueHypergraph_edgeSet_iff.mp hmem).2.2, Finset.card_eq_three.mpr
      ⟨none, some i, some (i + 1), by simp, by simp,
        by simpa using (fin_add_one_ne_self (by omega) i).symm, rfl⟩⟩

/-- Number of triangles in `wheelGraph m` (`4 ≤ m`) is `m`. -/
theorem card_cliqueFinset_three_wheelGraph {m : ℕ} (hm : 4 ≤ m) :
    #((wheelGraph m).cliqueFinset 3) = m := by
  have : NeZero m := ⟨by omega⟩
  rw [cliqueFinset_three_wheelGraph hm, Finset.card_image_of_injective _ (wheelTri_injective
    (by omega)), Finset.card_univ, Fintype.card_fin]

/-- Weight `1 / 2` on every triangle is a feasible fractional triangle packing of `wheelGraph m`
(`4 ≤ m`). -/
theorem isFracTriPacking_half_wheelGraph {m : ℕ} (hm : 4 ≤ m) :
    (wheelGraph m).IsFracTriPacking (fun _ ↦ 1) (fun _ ↦ 1 / 2) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun _ _ ↦ by norm_num, fun e he ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, cliqueFinset_three_wheelGraph hm]
  have himg : (Finset.univ.image (wheelTri m)).filter (e ∈ ·.sym2) =
      (Finset.univ.filter fun j : Fin m ↦ e ∈ (wheelTri m j).sym2).image (wheelTri m) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, hj ▸ h, hj⟩, fun ⟨j, h, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ h⟩⟩
  have hsub : ∃ u v : Fin m,
      (Finset.univ.filter fun j : Fin m ↦ e ∈ (wheelTri m j).sym2) ⊆ {u, v} := by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := ((SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)).ne
    have hmem (j x : Fin m) : some x ∈ wheelTri m j ↔ j = x ∨ x = j + 1 := by simp [eq_comm]
    rcases a with _ | i₁ <;> rcases b with _ | i₂
    · exact absurd rfl hab
    · exact ⟨i₂, i₂ - 1, fun j hj ↦ by
        rcases (hmem j i₂).mp (Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hj).2).2 with
          rfl | h; exacts [by simp, by simp [eq_sub_iff_add_eq.mpr h.symm]]⟩
    · exact ⟨i₁, i₁ - 1, fun j hj ↦ by
        rcases (hmem j i₁).mp (Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hj).2).1 with
          rfl | h; exacts [by simp, by simp [eq_sub_iff_add_eq.mpr h.symm]]⟩
    · exact ⟨i₁, i₂, fun j hj ↦ by
        have h12 := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hj).2
        rcases (hmem j i₁).mp h12.1 with rfl | h1
        · simp
        · rcases (hmem j i₂).mp h12.2 with rfl | h2; exacts [by simp,
            absurd (h1.trans h2.symm) fun eq_i ↦ hab (congrArg some eq_i)]⟩
  obtain ⟨u, v, huv⟩ := hsub
  have hle : #((Finset.univ.image (wheelTri m)).filter (e ∈ ·.sym2)) ≤ 2 := by
    rw [himg, Finset.card_image_of_injOn fun _ _ _ _ h ↦ wheelTri_injective (by omega) h]
    exact (Finset.card_le_card huv).trans Finset.card_le_two
  exact_mod_cast (by
    have : ((#((Finset.univ.image (wheelTri m)).filter (e ∈ ·.sym2)) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hle
    linarith : (#((Finset.univ.image (wheelTri m)).filter (e ∈ ·.sym2)) : ℝ) * (1 / 2) ≤ 1)

/-- Total weight of the uniform `1 / 2` fractional triangle packing on `wheelGraph m` (`4 ≤ m`). -/
theorem triPackingTotal_half_wheelGraph {m : ℕ} (hm : 4 ≤ m) :
    (wheelGraph m).triPackingTotal (fun _ ↦ 1 / 2) = (m : ℝ) / 2 := by
  rw [SimpleGraph.triPackingTotal_def, Finset.sum_const, card_cliqueFinset_three_wheelGraph hm,
    nsmul_eq_mul]; ring

/-- Upper bound `‖d_{W_{m+1}}‖_+ ≤ 3 * m / 2` for `4 ≤ m` via Corollary 7.8 (`cor:nu*`). -/
theorem sumDecompMin_wheelGraph_le {m : ℕ} (hm : 4 ≤ m) :
    sumDecompMin Set.univ (graphCut (wheelGraph m) (fun _ ↦ 1)) ≤ 3 * (m : ℝ) / 2 := by
  have hcor := sumDecompMin_graphCut_le_sub_fracTriPackingNum (wheelGraph m)
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have hpack : (m : ℝ) / 2 ≤ (wheelGraph m).fracTriPackingNum (fun _ ↦ 1) :=
    (triPackingTotal_half_wheelGraph hm) ▸
      (wheelGraph m).triPackingTotal_le_fracTriPackingNum (isFracTriPacking_half_wheelGraph hm)
  rw [totalEdgeWeight_one_wheelGraph (by omega)] at hcor; linarith

/-! ### 3. Lower Bound (`eq:wheel1`–`eq:wheel4`), Exact Norm, and Non-Integrality -/

private lemma graphCut_one_singleton {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v : V) :
    graphCut G (fun _ ↦ 1) {v} = (G.degree v : ℝ) := by
  classical
  rw [graphCut_apply, Finset.sum_boole, ← G.card_neighborFinset_eq_degree]; congr 1; symm
  refine Finset.card_bij (fun u _ ↦ s(v, u)) (fun u hu ↦ Finset.mem_filter.mpr ?_) ?_ ?_
  · have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    exact ⟨G.mem_edgeFinset.mpr hadj, (isCutEdge_mk_iff {v} v u).mpr (Or.inl ⟨rfl, hadj.ne.symm⟩)⟩
  · intro u₁ _ u₂ _ heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩; exacts [h, h₂.trans h₁]
  · intro e he; obtain ⟨heG, hcut⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
    rw [isCutEdge_mk_iff] at hcut; rcases hcut with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ⟨b, (G.mem_neighborFinset a b).mpr (G.mem_edgeFinset.mp heG), rfl⟩
    · exact ⟨a, (G.mem_neighborFinset b a).mpr (G.mem_edgeFinset.mp heG).symm, Sym2.eq_swap⟩

private lemma graphCut_one_pair_add_two_of_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    graphCut G (fun _ ↦ 1) {u, v} + 2 =
      graphCut G (fun _ ↦ 1) {u} + graphCut G (fun _ ↦ 1) {v} := by
  classical
  rw [graphCut_apply, graphCut_apply, graphCut_apply,
    show (2 : ℝ) = ∑ e ∈ G.edgeFinset, if e = s(u, v) then 2 else 0 by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (G.mem_edgeFinset.mpr huv) h],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hab := (G.mem_edgeFinset.mp he).ne; have hne := huv.ne
  by_cases hau : a = u <;> by_cases hav : a = v <;>
    by_cases hbu : b = u <;> by_cases hbv : b = v <;> simp_all [isCutEdge_mk_iff] <;> ring

private lemma sum_ite_eq_single_fin {m : ℕ} (a : Fin m) (g : Fin m → ℝ) :
    (∑ j : Fin m, if j = a then g j else 0) = g a := by simp [Finset.sum_ite_eq']

private lemma sum_ite_eq_or_eq_fin {m : ℕ} {a b : Fin m} (hab : a ≠ b) (g : Fin m → ℝ) :
    (∑ j : Fin m, if j = a ∨ j = b then g j else 0) = g a + g b := by
  rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin m ↦ j = a ∨ j = b) = {a, b} by
    ext j; simp, Finset.sum_pair hab]

private def wheelEdgeCode {m : ℕ} [NeZero m] :
    Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m → Set (Option (Fin m))
  | Sum.inl _ => {none}
  | Sum.inr (Sum.inl i) => {some i}
  | Sum.inr (Sum.inr (Sum.inl i)) => {none, some i}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => {some i, some (i + 1)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => {none, some i, some (i + 1)}

private def wheelEdgeTag {m : ℕ} : Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m → Bool × ℕ
  | Sum.inl _ => (true, 1)
  | Sum.inr (Sum.inl _) => (false, 1)
  | Sum.inr (Sum.inr (Sum.inl _)) => (true, 2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => (false, 2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => (true, 3)

private lemma wheelEdgeCode_injective {m : ℕ} [NeZero m] (hm : 4 ≤ m) :
    Function.Injective (wheelEdgeCode (m := m)) := by
  have hnone : ∀ x, none ∈ wheelEdgeCode (m := m) x ↔ (wheelEdgeTag x).1 = true := by
    rintro (_ | i | i | i | i) <;> simp [wheelEdgeCode, wheelEdgeTag]
  have hnc : ∀ x, (wheelEdgeCode (m := m) x).ncard = (wheelEdgeTag x).2 := by
    rintro (_ | i | i | i | i) <;> simp only [wheelEdgeCode, wheelEdgeTag]
    exacts [Set.ncard_singleton _, Set.ncard_singleton _, Set.ncard_pair (by simp),
      Set.ncard_pair (by simpa using (fin_add_one_ne_self (by omega) i).symm),
      by rw [Set.ncard_insert_of_notMem (by simp),
        Set.ncard_pair (by simpa using (fin_add_one_ne_self (by omega) i).symm)]]
  intro x y h
  have ht1 : (wheelEdgeTag x).1 = true ↔ (wheelEdgeTag y).1 = true :=
    (hnone x).symm.trans ((congrArg (none ∈ ·) h).to_iff.trans (hnone y))
  have ht2 : (wheelEdgeTag x).2 = (wheelEdgeTag y).2 :=
    (hnc x).symm.trans ((congrArg Set.ncard h).trans (hnc y))
  have htag : wheelEdgeTag x = wheelEdgeTag y := Prod.ext (by
    cases h1 : (wheelEdgeTag x).1 <;> cases h2 : (wheelEdgeTag y).1 <;> simp_all) ht2
  rcases x with _ | i | i | i | i <;> rcases y with _ | j | j | j | j <;>
    simp only [wheelEdgeTag, Prod.mk.injEq] at htag
  all_goals try (exfalso; exact Bool.noConfusion htag.1)
  all_goals try (exfalso; omega)
  · rfl
  · exact congrArg (Sum.inr ∘ Sum.inl) (Option.some.inj (Set.singleton_eq_singleton_iff.mp h))
  · have hi := (Set.ext_iff.mp h (some i)).mp (by simp [wheelEdgeCode])
    simp only [wheelEdgeCode, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
      Option.some.injEq, false_or] at hi
    rw [hi]
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (wheelRimPair_injective (by omega) h)
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (wheelTri_set_injective (by omega) h)

private lemma sum_cliqueHypergraph_wheelGraph {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (f : Set (Option (Fin m)) → ℝ) :
    (∑ K ∈ (finite_edgeSet_cliqueHypergraph (wheelGraph m)).toFinset, f K) =
      f {none} + ∑ i : Fin m, f {some i} + ∑ i : Fin m, f {none, some i} +
        ∑ i : Fin m, f {some i, some (i + 1)} + ∑ i : Fin m, f {none, some i, some (i + 1)} := by
  have hpart : (finite_edgeSet_cliqueHypergraph (wheelGraph m)).toFinset =
      Finset.univ.image (wheelEdgeCode (m := m)) := by
    ext K; simp only [Set.Finite.mem_toFinset, mem_cliqueHypergraph_wheelGraph_iff hm,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨Sum.inl (), rfl⟩, ⟨Sum.inr (Sum.inl i), rfl⟩,
        ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), rfl⟩,
        ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i))), rfl⟩]
    · rintro ⟨_ | i | i | i | i, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))]
  rw [hpart, Finset.sum_image fun x _ y _ h ↦ wheelEdgeCode_injective hm h]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, wheelEdgeCode]; ring

private lemma finsum_mem_cliqueHypergraph_wheel_filter {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (w' : Set (Option (Fin m)) → ℝ) (P : Set (Option (Fin m)) → Prop) [DecidablePred P] :
    (∑ᶠ K ∈ {K ∈ E(cliqueHypergraph (wheelGraph m)) | P K}, w' K) =
      (if P {none} then w' {none} else 0) + (∑ i : Fin m, if P {some i} then w' {some i} else 0) +
      (∑ i : Fin m, if P {none, some i} then w' {none, some i} else 0) +
      (∑ i : Fin m, if P {some i, some (i + 1)} then w' {some i, some (i + 1)} else 0) +
      (∑ i : Fin m, if P {none, some i, some (i + 1)} then
        w' {none, some i, some (i + 1)} else 0) := by
  classical
  have hS : {K ∈ E(cliqueHypergraph (wheelGraph m)) | P K} ⊆ E(cliqueHypergraph (wheelGraph m)) :=
    fun _ h ↦ h.1
  have hto : ((finite_edgeSet_cliqueHypergraph (wheelGraph m)).subset hS).toFinset =
      (finite_edgeSet_cliqueHypergraph (wheelGraph m)).toFinset.filter P := by ext K; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ ((finite_edgeSet_cliqueHypergraph _).subset hS),
    hto, Finset.sum_filter, sum_cliqueHypergraph_wheelGraph hm]

private lemma hypergraphInduced_wheel_eq_sum {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (w' : Set (Option (Fin m)) → ℝ) (X : Set (Option (Fin m))) [DecidablePred (· ∈ X)] :
    hypergraphInduced (cliqueHypergraph (wheelGraph m)) w' X =
      (if none ∈ X then w' {none} else 0) + (∑ i : Fin m, if some i ∈ X then w' {some i} else 0) +
      (∑ i : Fin m, if none ∈ X ∧ some i ∈ X then w' {none, some i} else 0) +
      (∑ i : Fin m, if some i ∈ X ∧ some (i + 1) ∈ X then w' {some i, some (i + 1)} else 0) +
      (∑ i : Fin m, if none ∈ X ∧ some i ∈ X ∧ some (i + 1) ∈ X then
        w' {none, some i, some (i + 1)} else 0) := by
  classical
  rw [hypergraphInduced_apply, show hypergraphIndEdges (cliqueHypergraph (wheelGraph m)) X =
      {K ∈ E(cliqueHypergraph (wheelGraph m)) | K ⊆ X} by ext K; simp [mem_hypergraphIndEdges_iff],
    finsum_mem_cliqueHypergraph_wheel_filter hm]
  simp only [Set.singleton_subset_iff, Set.insert_subset_iff]

/-- Lower bound `3 * m / 2 ≤ ‖d_{W_{m+1}}‖_+` for `4 ≤ m`, following the four wheel
inequalities (`eq:wheel1`–`eq:wheel4`) via `lem:clique` and `lem:9`. -/
theorem le_sumDecompMin_wheelGraph {m : ℕ} (hm : 4 ≤ m) :
    3 * (m : ℝ) / 2 ≤ sumDecompMin Set.univ (graphCut (wheelGraph m) (fun _ ↦ 1)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  refine le_sumDecompMin_of_forall ⟨_, _, isSumDecompOn_graphCut (wheelGraph m) fun _ _ ↦
    zero_le_one⟩ fun φ₁ φ₂ hdec ↦ ?_
  obtain ⟨w', _, hw', _⟩ := exists_cliqueWeight_hypergraphInduced_eq (wheelGraph m) hdec
  have hne_sub : ∀ i : Fin m, i ≠ i - 1 := fun i h ↦ fin_sub_one_ne_self (by omega) i h.symm
  have heq1 (i : Fin m) :
      0 ≤ w' {some i} + w' {some (i - 1), some i} + w' {some i, some (i + 1)} := by
    have hmono := hdec.monotoneOn_fst (Set.mem_univ (Set.univ \ {none, some i}))
      (Set.mem_univ (Set.univ \ {none})) (Set.sdiff_subset_sdiff_right (by simp))
    rw [hw', hw', hypergraphInduced_wheel_eq_sum hm, hypergraphInduced_wheel_eq_sum hm] at hmono
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, not_true_eq_false, and_false,
      false_and, ↓reduceIte, true_and, Set.mem_insert_iff, Option.some.injEq, reduceCtorEq,
      false_or, not_or, not_false_eq_true, Finset.sum_const_zero, zero_add] at hmono
    have hsum1 : (∑ j : Fin m, if j ≠ i then w' {some j} else 0) =
        (∑ j : Fin m, w' {some j}) - w' {some i} := by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin m ↦ j ≠ i) =
        Finset.univ.erase i by ext j; simp [Finset.mem_erase], Finset.sum_erase_eq_sub (by simp)]
    have hsum2 : (∑ j : Fin m, if j ≠ i ∧ j + 1 ≠ i then w' {some j, some (j + 1)} else 0) =
        (∑ j : Fin m, w' {some j, some (j + 1)}) -
          w' {some i, some (i + 1)} - w' {some (i - 1), some i} := by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin m ↦ j ≠ i ∧ j + 1 ≠ i) =
          (Finset.univ.erase i).erase (i - 1) by
          ext j; simp [Finset.mem_erase, eq_sub_iff_add_eq]; tauto,
        Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨(hne_sub i).symm, Finset.mem_univ _⟩),
        Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_add_cancel]
    rw [hsum1, hsum2] at hmono; linarith
  have heq2 (i : Fin m) : 1 ≤ w' {some i} + w' {none, some i} := by
    have hd_pair := graphCut_one_pair_add_two_of_adj (wheelGraph m) (wheelGraph_adj_none_some m i)
    rw [graphCut_one_singleton, graphCut_one_singleton, degree_wheelGraph_none,
      degree_wheelGraph_some (by omega), show ((3 : ℕ) : ℝ) = 3 by norm_num] at hd_pair
    have hd_none : graphCut (wheelGraph m) (fun _ ↦ 1) {none} = (m : ℝ) := by
      rw [graphCut_one_singleton, degree_wheelGraph_none]
    have hanti := hdec.antitoneOn_snd (Set.mem_univ ({none} : Set (Option (Fin m))))
      (Set.mem_univ {none, some i}) (by simp)
    have hdiff_d : 1 ≤ φ₁ {none, some i} - φ₁ {none} := by
      linarith [hdec.apply (Set.mem_univ ({none, some i} : Set (Option (Fin m)))),
        hdec.apply (Set.mem_univ ({none} : Set (Option (Fin m))))]
    rw [hw', hw', hypergraphInduced_wheel_eq_sum hm, hypergraphInduced_wheel_eq_sum hm] at hdiff_d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or, true_or,
      true_and, ↓reduceIte, Option.some.injEq, and_false, Finset.sum_const_zero,
      add_zero] at hdiff_d
    have hpair0 (g : Fin m → ℝ) : (∑ j : Fin m, if j = i ∧ j + 1 = i then g j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (h.1 ▸ h.2) (fin_add_one_ne_self (by omega) j)
    rw [sum_ite_eq_single_fin i, sum_ite_eq_single_fin i, hpair0, hpair0] at hdiff_d; linarith
  have heq3 (i : Fin m) :
      3 ≤ 2 * w' {some i} + w' {none, some i} + w' {some (i - 1), some i} +
        w' {some i, some (i + 1)} + w' {none, some (i - 1), some i} +
        w' {none, some i, some (i + 1)} := by
    have h9 := graphCut_singleton_le_cliqueWeight_sum (wheelGraph m) hdec hw' (some i)
    rw [graphCut_one_singleton, degree_wheelGraph_some (by omega),
      finsum_mem_cliqueHypergraph_wheel_filter hm] at h9
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, reduceCtorEq, ↓reduceIte,
      Option.some.injEq, false_or, zero_add, eq_comm (a := i)] at h9
    have hsum_or (g : Fin m → ℝ) :
        (∑ j : Fin m, if j = i ∨ j + 1 = i then g j else 0) = g i + g (i - 1) := by
      simp_rw [← eq_sub_iff_add_eq]; exact sum_ite_eq_or_eq_fin (hne_sub i) g
    rw [sum_ite_eq_single_fin i, sum_ite_eq_single_fin i, hsum_or, hsum_or, sub_add_cancel] at h9
    norm_num at h9; linarith
  have heq4 : 2 * (m : ℝ) ≤ 4 * w' {none} + 2 * ∑ j : Fin m, w' {none, some j} +
      2 * ∑ j : Fin m, w' {none, some j, some (j + 1)} := by
    have h9 := graphCut_singleton_le_cliqueWeight_sum (wheelGraph m) hdec hw' none
    rw [graphCut_one_singleton, degree_wheelGraph_none,
      finsum_mem_cliqueHypergraph_wheel_filter hm] at h9
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, reduceCtorEq, ↓reduceIte, true_or,
      or_self, Finset.sum_const_zero, add_zero] at h9; linarith
  have hsum_i : 4 * (m : ℝ) ≤ 4 * (∑ i : Fin m, w' {some i}) +
      2 * (∑ i : Fin m, w' {none, some i}) + 4 * (∑ i : Fin m, w' {some i, some (i + 1)}) +
      2 * (∑ i : Fin m, w' {none, some i, some (i + 1)}) := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (by linarith [heq1 i, heq2 i, heq3 i] : (4 : ℝ) ≤ 4 * w' {some i} + 2 * w' {none, some i} +
        2 * w' {some i, some (i + 1)} + 2 * w' {some (i - 1), some i} +
        w' {none, some i, some (i + 1)} + w' {none, some (i - 1), some i})
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hr1 : ∑ i : Fin m, w' {some (i - 1), some i} = ∑ i : Fin m, w' {some i, some (i + 1)} :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin m)) _ _ fun i ↦ by
        simp [Equiv.subRight_apply, sub_add_cancel]
    have hr2 : ∑ i : Fin m, w' {none, some (i - 1), some i} =
        ∑ i : Fin m, w' {none, some i, some (i + 1)} :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin m)) _ _ fun i ↦ by
        simp [Equiv.subRight_apply, sub_add_cancel]
    rw [hr1, hr2] at hs; linarith
  have huniv : φ₁ Set.univ = w' {none} + ∑ i : Fin m, w' {some i} +
      ∑ i : Fin m, w' {none, some i} + ∑ i : Fin m, w' {some i, some (i + 1)} +
      ∑ i : Fin m, w' {none, some i, some (i + 1)} := by
    rw [hw', hypergraphInduced_wheel_eq_sum hm]; simp
  linarith

/-- Exact extremal monotonic sum-decomposition norm of `W_{m+1}` (`4 ≤ m`): `‖d‖_+ = 3 * m / 2`. -/
theorem sumDecompMin_wheelGraph_eq {m : ℕ} (hm : 4 ≤ m) :
    sumDecompMin Set.univ (graphCut (wheelGraph m) (fun _ ↦ 1)) = 3 * (m : ℝ) / 2 :=
  le_antisymm (sumDecompMin_wheelGraph_le hm) (le_sumDecompMin_wheelGraph hm)

/-- Exact extremal monotonic sum-decomposition norm of `W_n` (`5 ≤ n`):
`‖d_{W_n}‖_+ = 3 * ((n : ℝ) - 1) / 2`. -/
theorem sumDecompMin_wheelGraph_sub_one_eq {n : ℕ} (hn : 5 ≤ n) :
    sumDecompMin Set.univ (graphCut (wheelGraph (n - 1)) (fun _ ↦ 1)) =
      3 * ((n : ℝ) - 1) / 2 := by
  rw [sumDecompMin_wheelGraph_eq (by omega), Nat.cast_sub (by omega), Nat.cast_one]

/-- For odd rim size `m ≥ 4`, `‖d_{W_{m+1}}‖_+ = 3 * m / 2` is not an integer. -/
theorem not_mem_range_intCast_sumDecompMin_wheelGraph_of_odd {m : ℕ} (hm : 4 ≤ m)
    (hodd : Odd m) :
    sumDecompMin Set.univ (graphCut (wheelGraph m) (fun _ ↦ 1)) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rw [sumDecompMin_wheelGraph_eq hm]
  rintro ⟨k, hk⟩
  have h2 : (3 * (m : ℤ) : ℝ) = (2 * k : ℝ) := by push_cast; linarith
  have hZ : 3 * (m : ℤ) = 2 * k := by exact_mod_cast h2
  obtain ⟨r, rfl⟩ := hodd; omega

/-- Corollary (`decomposition.tex`): For even `n ≥ 6`, `‖d_{W_n}‖_+` is not an integer. -/
theorem not_mem_range_intCast_sumDecompMin_wheelGraph {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    sumDecompMin Set.univ (graphCut (wheelGraph (n - 1)) (fun _ ↦ 1)) ∉
      Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨k, hk⟩ := heven
  exact not_mem_range_intCast_sumDecompMin_wheelGraph_of_odd (by omega) ⟨k - 1, by omega⟩

end WheelGraphs

end Papers.arxiv_2406_04728
