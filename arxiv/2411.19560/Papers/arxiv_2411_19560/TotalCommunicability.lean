module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Daniele Bertaccini,
   Alessandro Filippo, "Updating Katz Centrality by Counting Walks", arXiv:2411.19560,
   https://arxiv.org/abs/2411.19560, DOI: https://doi.org/10.1137/24m1713995. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19560.KatzUpdate

/-!
# Total Network Communicability Bounds

Formalization of Section 5 (total network communicability definition, upper bounds on total
communicability loss under single-node and single-edge removal, minimization analysis of the
edge-removal bound, and a benchmark witness on `toyGraph`) of *Updating Katz Centrality by
Counting Walks* by Francesca Arrigo, Daniele Bertaccini, and Alessandro Filippo
(`arXiv:2411.19560`), under standard Lean axioms.

## Main declarations

- **Total network communicability**: `totalCommunicability`, `totalCommunicability_def`,
  `totalCommunicability_eq_dotProduct_div`, `totalCommunicability_sub_eq_sum_sub_div`,
  `one_le_totalCommunicability`, `totalCommunicability_nonneg`,
  `totalCommunicability_mono_of_le`, `totalCommunicability_deleteNodes_singleton_eq_deleteEdges`.
- **Node-removal and edge-removal bounds**: `sum_katzVec_sub_deleteNodes_singleton`,
  `totalCommunicability_sub_deleteNodes_singleton_le`, `sum_katzVec_sub_deleteEdges_singleton`,
  `totalCommunicability_sub_deleteEdges_singleton_le`,
  `totalCommunicability_sub_deleteEdges_singleton_le_edgeLossBoundFn`.
- **Box minimization analysis of the edge-removal bound**: `edgeLossBoundFn`,
  `edgeLossBoundFn_def`, `edgeLossBoundFn_symm`, `edgeLossBoundFn_sub_diag`,
  `edgeLossBoundFn_concave_interp`, `isMinOn_edgeLossBoundFn_diag_of_le`,
  `eq_diag_of_isMinOn_edgeLossBoundFn_of_lt`, `isMinOn_prod_fst_snd_diag`,
  `eq_diag_of_isMinOn_prod_fst_snd`, `isMinOn_edgeLossBoundFn_corner_of_ge`,
  `totalCommunicability_sub_deleteEdges_le_of_le`,
  `totalCommunicability_sub_deleteEdges_le_of_minMax`.
- **Benchmark witness**: `katzVec_toyGraph_pointOne`, `totalCommunicability_toyGraph_pointOne`,
  `totalCommunicability_toyGraph_bounds_witness`.

## Source correspondence

Corresponds to `main_arXiv.tex` (Section 5, lines 898–1014):
- Equation (line 905): `totalCommunicability`, `totalCommunicability_def`,
  `totalCommunicability_eq_dotProduct_div`.
- Theorem 2 (`\label{thm:bounds_total_comm}`, `\label{eq:bounds_total_comm}`):
  `sum_katzVec_sub_deleteNodes_singleton`, `totalCommunicability_sub_deleteNodes_singleton_le`.
- Theorem 3 (`\label{thm:bounds_total_comm_arc}`, `\label{eq:bounds_total_comm_arc}`):
  `sum_katzVec_sub_deleteEdges_singleton`, `totalCommunicability_sub_deleteEdges_singleton_le`.
- Remark 7 (lines 994–1013): `edgeLossBoundFn`, `isMinOn_edgeLossBoundFn_diag_of_le`,
  `eq_diag_of_isMinOn_edgeLossBoundFn_of_lt`, `isMinOn_prod_fst_snd_diag`,
  `eq_diag_of_isMinOn_prod_fst_snd`, `isMinOn_edgeLossBoundFn_corner_of_ge`,
  `totalCommunicability_sub_deleteEdges_le_of_le`,
  `totalCommunicability_sub_deleteEdges_le_of_minMax`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19560

open Matrix SimpleGraph

/-! ### 1. Total Network Communicability -/

section TotalCommunicability

/-- Total network communicability `TC(G, α) = (1 / |V|) ∑_{i ∈ V} x_i` of a finite simple graph
`G` at damping parameter `α` (defaulting to `0` when `V` is empty). -/
noncomputable def totalCommunicability {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (∑ i : V, katzVec G α i) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `totalCommunicability`. -/
theorem totalCommunicability_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    totalCommunicability G α = (∑ i : V, katzVec G α i) / (Fintype.card V : ℝ) := rfl

/-- Dot-product formulation `TC(G, α) = (1ᵀ x) / |V|` of `totalCommunicability`. -/
theorem totalCommunicability_eq_dotProduct_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    totalCommunicability G α = (onesVec V ⬝ᵥ katzVec G α) / (Fintype.card V : ℝ) := by
  rw [totalCommunicability_def]
  simp [dotProduct]

/-- Difference of total network communicabilities over the same vertex type `V` as the average of
coordinatewise Katz centrality differences. -/
theorem totalCommunicability_sub_eq_sum_sub_div {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (α : ℝ) :
    totalCommunicability G α - totalCommunicability H α =
      (∑ i : V, (katzVec G α i - katzVec H α i)) / (Fintype.card V : ℝ) := by
  rw [totalCommunicability_def, totalCommunicability_def, ← sub_div, Finset.sum_sub_distrib]

/-- On any nonempty finite simple graph with `0 < α` and `α * G.adjSpectralRadius < 1`, total
network communicability is at least `1`. -/
theorem one_le_totalCommunicability {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    1 ≤ totalCommunicability G α := by
  rw [totalCommunicability_def]
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard, one_mul]
  calc (Fintype.card V : ℝ) = ∑ _i : V, (1 : ℝ) := by simp
    _ ≤ ∑ i : V, katzVec G α i := Finset.sum_le_sum fun i _ ↦ one_le_katzVec G hα hρα i

/-- Nonnegativity of `totalCommunicability` when `0 < α` and `α * G.adjSpectralRadius < 1`. -/
theorem totalCommunicability_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    0 ≤ totalCommunicability G α := by
  rw [totalCommunicability_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ (katzVec_pos G hα hρα i).le) (Nat.cast_nonneg _)

/-- Monotonicity of total network communicability under spanning subgraphs `H ≤ G`. -/
theorem totalCommunicability_mono_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    totalCommunicability H α ≤ totalCommunicability G α := by
  rw [totalCommunicability_def, totalCommunicability_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ katzVec_mono_of_le hHG hα hρα i) (Nat.cast_nonneg _)

/-- Deleting a singleton node `{w}` produces the same total network communicability as deleting
the incidence edge set of `w`. -/
theorem totalCommunicability_deleteNodes_singleton_eq_deleteEdges {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) :
    totalCommunicability (deleteNodes G {w}) α =
      totalCommunicability (G.deleteIncidenceSet w) α := by
  simp only [totalCommunicability_def, katzVec_deleteNodes_singleton_eq_deleteEdges]

end TotalCommunicability

/-! ### 2. Node-Removal and Edge-Removal Bounds -/

section CommunicabilityBounds

private lemma adjMatrix_eq_of_eq {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) :
    H.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, hHG]

private lemma katzVec_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) (α : ℝ) :
    katzVec H α = katzVec G α := by
  rw [katzVec_def, katzVec_def, adjMatrix_eq_of_eq hHG]

private lemma onesVec_dotProduct_inv_one_sub_smul_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (α : ℝ) (v : V → ℝ) :
    onesVec V ⬝ᵥ (((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ)⁻¹ *ᵥ v) = katzVec H α ⬝ᵥ v := by
  let M : Matrix V V ℝ := (1 : Matrix V V ℝ) - α • H.adjMatrix ℝ
  have hsymm : Mᵀ = M := by
    ext i j
    simp [M, Matrix.sub_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, H.adj_comm, eq_comm]
  have hinv_symm : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymm]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm, ← katzVec_def]

/-- Exact sum of Katz centrality losses after deleting a single node `w` (all incident edges),
expressed in terms of the updated neighbor centralities and the original centrality of `w`. -/
theorem sum_katzVec_sub_deleteNodes_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    ∑ i : V, (katzVec G α i - katzVec (deleteNodes G {w}) α i) =
      α * katzVec G α w * (∑ v ∈ G.neighborFinset w, katzVec (deleteNodes G {w}) α v) +
        (katzVec G α w - 1) := by
  classical
  let E : Finset (Sym2 V) := (G.neighborFinset w).image (fun v ↦ s(w, v))
  have hE : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simp only [E, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      SimpleGraph.mem_neighborFinset] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact hv
  have hGe : G.deleteEdges (E : Set (Sym2 V)) = deleteNodes G {w} := by
    ext a b
    simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, E, Finset.mem_image,
      SimpleGraph.mem_neighborFinset, deleteNodes_adj, Finset.mem_singleton]
    constructor
    · rintro ⟨hab, hnot⟩
      refine ⟨hab, ?_, ?_⟩
      · rintro rfl; exact hnot ⟨b, hab, rfl⟩
      · rintro rfl; exact hnot ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨hab, haw, hbw⟩
      refine ⟨hab, ?_⟩
      rintro ⟨v, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact haw rfl; exact hbw rfl]
  have hres := katzVec_sub_deleteEdges_eq_resolvent G E hE hα hρα
  have hdot : (∑ i : V, (katzVec G α i - katzVec (deleteNodes G {w}) α i)) =
      onesVec V ⬝ᵥ (katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α) := by
    rw [katzVec_eq_of_eq hGe α]
    simp [dotProduct]
  have hinj : ∀ a ∈ G.neighborFinset w, ∀ b ∈ G.neighborFinset w, s(w, a) = s(w, b) → a = b := by
    intro a _ b _ h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hvec : (∑ e ∈ E, edgeMatrix e *ᵥ katzVec G α) =
      ∑ v ∈ G.neighborFinset w,
        (katzVec G α w • stdBasisVec v + katzVec G α v • stdBasisVec w) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v _ ↦ edgeMatrix_mk_mulVec w v (katzVec G α)
  rw [hdot, hres, dotProduct_smul, smul_eq_mul,
    onesVec_dotProduct_inv_one_sub_smul_mulVec (G.deleteEdges (E : Set (Sym2 V))) α,
    katzVec_eq_of_eq hGe α, hvec]
  simp only [dotProduct_sum, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_stdBasisVec]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    katzVec_deleteNodes_apply_of_mem G {w} hα hρα (Finset.mem_singleton_self w), mul_one,
    mul_add, ← mul_assoc]
  have hw := katzVec_apply_eq_one_add_mul_sum_neighbors G hα hρα w
  linarith

/-- Upper bound on the loss in total network communicability after removing a single node `w`. -/
theorem totalCommunicability_sub_deleteNodes_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    totalCommunicability G α - totalCommunicability (deleteNodes G {w}) α ≤
      (katzVec G α w ^ 2 * (1 - α ^ 2 * (G.degree w : ℝ)) - 1) / (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨w⟩)
  rw [totalCommunicability_sub_eq_sum_sub_div]
  refine div_le_div_of_nonneg_right ?_ hcard.le
  rw [sum_katzVec_sub_deleteNodes_singleton G w hα hρα]
  have hterm : ∀ v ∈ G.neighborFinset w,
      katzVec (deleteNodes G {w}) α v ≤ katzVec G α v - α * katzVec G α w := by
    intro v hv
    have hvw : G.Adj v w := ((G.mem_neighborFinset w v).mp hv).symm
    have hdiv := katzVec_deleteNodes_singleton_div_le G hvw hα hρα
    have hv_pos := katzVec_pos G hα hρα v
    rwa [div_le_iff₀ hv_pos, sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne'] at hdiv
  have hsum_le : (∑ v ∈ G.neighborFinset w, katzVec (deleteNodes G {w}) α v) ≤
      (∑ v ∈ G.neighborFinset w, katzVec G α v) -
        (G.degree w : ℝ) * (α * katzVec G α w) := by
    calc (∑ v ∈ G.neighborFinset w, katzVec (deleteNodes G {w}) α v)
        ≤ ∑ v ∈ G.neighborFinset w, (katzVec G α v - α * katzVec G α w) :=
          Finset.sum_le_sum hterm
      _ = (∑ v ∈ G.neighborFinset w, katzVec G α v) -
            (G.degree w : ℝ) * (α * katzVec G α w) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            G.card_neighborFinset_eq_degree]
  have hw_pos := katzVec_pos G hα hρα w
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hα.le hw_pos.le)
  have hw := katzVec_apply_eq_one_add_mul_sum_neighbors G hα hρα w
  nlinarith

/-- Exact sum of Katz centrality losses after removing a single edge `s(u, v)`. -/
theorem sum_katzVec_sub_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    ∑ i : V, (katzVec G α i - katzVec (G.deleteEdges {s(u, v)}) α i) =
      α * katzVec G α u * katzVec (G.deleteEdges {s(u, v)}) α v +
        α * katzVec G α v * katzVec (G.deleteEdges {s(u, v)}) α u := by
  have hdot : (∑ i : V, (katzVec G α i - katzVec (G.deleteEdges {s(u, v)}) α i)) =
      onesVec V ⬝ᵥ (katzVec G α - katzVec (G.deleteEdges {s(u, v)}) α) := by
    simp [dotProduct]
  rw [hdot, katzVec_sub_deleteEdges_singleton_eq_resolvent G huv hα hρα, dotProduct_smul,
    smul_eq_mul, onesVec_dotProduct_inv_one_sub_smul_mulVec (G.deleteEdges {s(u, v)}) α]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_stdBasisVec]
  ring

/-- Upper bound on the loss in total network communicability after removing a single edge
`s(u, v)`. -/
theorem totalCommunicability_sub_deleteEdges_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
      (2 * α * katzVec G α u * katzVec G α v -
        α ^ 2 * katzVec G α u ^ 2 - α ^ 2 * katzVec G α v ^ 2) / (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  rw [totalCommunicability_sub_eq_sum_sub_div]
  refine div_le_div_of_nonneg_right ?_ hcard.le
  rw [sum_katzVec_sub_deleteEdges_singleton G huv hα hρα]
  obtain ⟨hru, hrv⟩ := katzVec_deleteEdges_singleton_div_le G huv hα hρα
  have hu_pos := katzVec_pos G hα hρα u
  have hv_pos := katzVec_pos G hα hρα v
  rw [div_le_iff₀ hu_pos, sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne'] at hru
  rw [div_le_iff₀ hv_pos, sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne'] at hrv
  have h1 := mul_le_mul_of_nonneg_left hrv (mul_nonneg hα.le hu_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hru (mul_nonneg hα.le hv_pos.le)
  linarith [show α * katzVec G α u * (katzVec G α v - α * katzVec G α u) +
      α * katzVec G α v * (katzVec G α u - α * katzVec G α v) =
    2 * α * katzVec G α u * katzVec G α v - α ^ 2 * katzVec G α u ^ 2 -
      α ^ 2 * katzVec G α v ^ 2 by ring]

end CommunicabilityBounds

/-! ### 3. Minimization Analysis of the Edge-Removal Bound -/

section EdgeBoundMinimization

/-- Quadratic bound function `f_α(x, y) = 2αxy - α²x² - α²y²` governing single-edge total
communicability loss. -/
def edgeLossBoundFn (α x y : ℝ) : ℝ := 2 * α * x * y - α ^ 2 * x ^ 2 - α ^ 2 * y ^ 2

/-- Definitional unfolding of `edgeLossBoundFn`. -/
theorem edgeLossBoundFn_def (α x y : ℝ) :
    edgeLossBoundFn α x y = 2 * α * x * y - α ^ 2 * x ^ 2 - α ^ 2 * y ^ 2 := rfl

/-- Symmetry of `edgeLossBoundFn` in its two centrality arguments. -/
theorem edgeLossBoundFn_symm (α x y : ℝ) :
    edgeLossBoundFn α x y = edgeLossBoundFn α y x := by
  simp only [edgeLossBoundFn_def]
  ring

/-- Difference between the corner value `edgeLossBoundFn α t T` and the diagonal value
`edgeLossBoundFn α t t`. -/
theorem edgeLossBoundFn_sub_diag (α t T : ℝ) :
    edgeLossBoundFn α t T - edgeLossBoundFn α t t = α * (T - t) * ((2 - α) * t - α * T) := by
  simp only [edgeLossBoundFn_def]
  ring

/-- Concavity identity along `[t, T]` in the first coordinate of `edgeLossBoundFn`. -/
theorem edgeLossBoundFn_concave_interp (α t T x y : ℝ) :
    (T - t) * edgeLossBoundFn α x y -
        ((T - x) * edgeLossBoundFn α t y + (x - t) * edgeLossBoundFn α T y) =
      α ^ 2 * (T - t) * (T - x) * (x - t) := by
  simp only [edgeLossBoundFn_def]
  ring

/-- Reformulation of the single-edge total communicability bound in terms of `edgeLossBoundFn`. -/
theorem totalCommunicability_sub_deleteEdges_singleton_le_edgeLossBoundFn
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
      edgeLossBoundFn α (katzVec G α u) (katzVec G α v) / (Fintype.card V : ℝ) :=
  totalCommunicability_sub_deleteEdges_singleton_le G huv hα hρα

private lemma edgeLossBoundFn_diag_lt_diag {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (htT : t < T) :
    edgeLossBoundFn α t t < edgeLossBoundFn α T T := by
  have hdiff : edgeLossBoundFn α T T - edgeLossBoundFn α t t =
      2 * α * (1 - α) * (T - t) * (T + t) := by
    simp only [edgeLossBoundFn_def]
    ring
  have hpos : 0 < 2 * α * (1 - α) * (T - t) * (T + t) :=
    mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hα1)) (sub_pos.mpr htT)) (by linarith)
  linarith

private lemma edgeLossBoundFn_box_lower {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (htT : t < T) {x y : ℝ} (hx : x ∈ Set.Icc t T) (hy : y ∈ Set.Icc t T) :
    min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T) ≤ edgeLossBoundFn α x y ∧
      ((x ∈ Set.Ioo t T ∨ y ∈ Set.Ioo t T) →
        min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T) < edgeLossBoundFn α x y) := by
  let m : ℝ := min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T)
  have htT_pos : 0 < T - t := sub_pos.mpr htT
  have hdiag : m < edgeLossBoundFn α T T :=
    (min_le_left _ _).trans_lt (edgeLossBoundFn_diag_lt_diag hα hα1 ht htT)
  have hm_corners : ∀ a ∈ ({t, T} : Set ℝ), ∀ b ∈ ({t, T} : Set ℝ), m ≤ edgeLossBoundFn α a b := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
    · rw [edgeLossBoundFn_symm]; exact min_le_right _ _
    · exact hdiag.le
  have hline_fst : ∀ z ∈ Set.Icc t T, ∀ b ∈ ({t, T} : Set ℝ), m ≤ edgeLossBoundFn α z b ∧
      (z ∈ Set.Ioo t T → m < edgeLossBoundFn α z b) := by
    intro z hz b hb
    have h0 : m ≤ edgeLossBoundFn α t b := hm_corners t (Or.inl rfl) b hb
    have h1 : m ≤ edgeLossBoundFn α T b := hm_corners T (Or.inr rfl) b hb
    have hid := edgeLossBoundFn_concave_interp α t T z b
    have hcomb : (T - t) * m ≤
        (T - z) * edgeLossBoundFn α t b + (z - t) * edgeLossBoundFn α T b := by
      have hp1 : 0 ≤ T - z := sub_nonneg.mpr hz.2
      have hp2 : 0 ≤ z - t := sub_nonneg.mpr hz.1
      nlinarith
    have hnn : 0 ≤ α ^ 2 * (T - t) * (T - z) * (z - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) htT_pos.le) (sub_nonneg.mpr hz.2))
        (sub_nonneg.mpr hz.1)
    refine ⟨by nlinarith, fun hzoo ↦ ?_⟩
    have hpos : 0 < α ^ 2 * (T - t) * (T - z) * (z - t) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hα) htT_pos) (sub_pos.mpr hzoo.2))
        (sub_pos.mpr hzoo.1)
    nlinarith
  have hrow_t := (hline_fst x hx t (Or.inl rfl)).1
  have hrow_T := (hline_fst x hx T (Or.inr rfl)).1
  have hidy := edgeLossBoundFn_concave_interp α t T y x
  rw [edgeLossBoundFn_symm α t x, edgeLossBoundFn_symm α T x] at hidy
  rw [edgeLossBoundFn_symm α x y]
  have hcomby : (T - t) * m ≤
      (T - y) * edgeLossBoundFn α x t + (y - t) * edgeLossBoundFn α x T := by
    have hp1 : 0 ≤ T - y := sub_nonneg.mpr hy.2
    have hp2 : 0 ≤ y - t := sub_nonneg.mpr hy.1
    nlinarith
  have hnny : 0 ≤ α ^ 2 * (T - t) * (T - y) * (y - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) htT_pos.le) (sub_nonneg.mpr hy.2))
      (sub_nonneg.mpr hy.1)
  refine ⟨by nlinarith, ?_⟩
  rintro (hxoo | hyoo)
  · have hlt_t := (hline_fst x hx t (Or.inl rfl)).2 hxoo
    have hlt_T := (hline_fst x hx T (Or.inr rfl)).2 hxoo
    have hstrict : (T - t) * m <
        (T - y) * edgeLossBoundFn α x t + (y - t) * edgeLossBoundFn α x T := by
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · have : (T - t) * m < (T - t) * edgeLossBoundFn α x t := mul_lt_mul_of_pos_left hlt_t htT_pos
        linarith
      · have h1 : 0 < (y - t) * (edgeLossBoundFn α x T - m) :=
          mul_pos (sub_pos.mpr hy1) (sub_pos.mpr hlt_T)
        have h2 : 0 ≤ (T - y) * (edgeLossBoundFn α x t - m) :=
          mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hrow_t)
        linarith
    nlinarith
  · have hpos : 0 < α ^ 2 * (T - t) * (T - y) * (y - t) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hα) htT_pos) (sub_pos.mpr hyoo.2))
        (sub_pos.mpr hyoo.1)
    nlinarith

/-- When `T ≤ (2 - α) / α * t`, `(t, t)` minimizes `edgeLossBoundFn α` on `[t, T] × [t, T]`. -/
theorem isMinOn_edgeLossBoundFn_diag_of_le {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (htT : t < T) (hreg : T ≤ (2 - α) / α * t) :
    IsMinOn (fun p : ℝ × ℝ ↦ edgeLossBoundFn α p.1 p.2) (Set.Icc t T ×ˢ Set.Icc t T) (t, t) := by
  have hle_mul : α * T ≤ (2 - α) * t := by
    have h := mul_le_mul_of_nonneg_left hreg hα.le
    calc α * T ≤ α * ((2 - α) / α * t) := h
      _ = α * ((2 - α) / α) * t := by ring
      _ = (2 - α) * t := by rw [mul_div_cancel₀ _ hα.ne']
  have hsub : 0 ≤ edgeLossBoundFn α t T - edgeLossBoundFn α t t := by
    rw [edgeLossBoundFn_sub_diag]
    exact mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr htT.le)) (sub_nonneg.mpr hle_mul)
  have hm : min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T) = edgeLossBoundFn α t t :=
    min_eq_left (sub_nonneg.mp hsub)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  dsimp only
  rw [← hm]
  exact (edgeLossBoundFn_box_lower hα hα1 ht htT hx hy).1

/-- When `T < (2 - α) / α * t`, `(t, t)` is the unique minimizer of `edgeLossBoundFn α` on
`[t, T] × [t, T]`. -/
theorem eq_diag_of_isMinOn_edgeLossBoundFn_of_lt {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (htT : t < T) (hreg : T < (2 - α) / α * t) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc t T ×ˢ Set.Icc t T)
    (hle : edgeLossBoundFn α p.1 p.2 ≤ edgeLossBoundFn α t t) :
    p = (t, t) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy⟩
  have hlt_mul : α * T < (2 - α) * t := by
    have h := mul_lt_mul_of_pos_left hreg hα
    calc α * T < α * ((2 - α) / α * t) := h
      _ = α * ((2 - α) / α) * t := by ring
      _ = (2 - α) * t := by rw [mul_div_cancel₀ _ hα.ne']
  have hlt_corner : edgeLossBoundFn α t t < edgeLossBoundFn α t T := by
    have hsub : 0 < edgeLossBoundFn α t T - edgeLossBoundFn α t t := by
      rw [edgeLossBoundFn_sub_diag]
      exact mul_pos (mul_pos hα (sub_pos.mpr htT)) (sub_pos.mpr hlt_mul)
    linarith
  have hm : min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T) = edgeLossBoundFn α t t :=
    min_eq_left hlt_corner.le
  have hlow := edgeLossBoundFn_box_lower hα hα1 ht htT hx hy
  rw [hm] at hlow
  have hx_end : x = t ∨ x = T := by
    by_contra hnot
    push Not at hnot
    have hxoo : x ∈ Set.Ioo t T :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hnot.1), lt_of_le_of_ne hx.2 hnot.2⟩
    linarith [hlow.2 (Or.inl hxoo)]
  have hy_end : y = t ∨ y = T := by
    by_contra hnot
    push Not at hnot
    have hyoo : y ∈ Set.Ioo t T :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hnot.1), lt_of_le_of_ne hy.2 hnot.2⟩
    linarith [hlow.2 (Or.inr hyoo)]
  rcases hx_end with rfl | rfl <;> rcases hy_end with rfl | rfl
  · rfl
  · exfalso; linarith
  · exfalso; rw [edgeLossBoundFn_symm] at hle; linarith
  · exfalso; linarith [edgeLossBoundFn_diag_lt_diag hα hα1 ht htT]

/-- On `[t, T] × [t, T]` with `0 < t`, `(t, t)` minimizes the product `(x, y) ↦ x * y`. -/
theorem isMinOn_prod_fst_snd_diag {t T : ℝ} (ht : 0 < t) :
    IsMinOn (fun p : ℝ × ℝ ↦ p.1 * p.2) (Set.Icc t T ×ˢ Set.Icc t T) (t, t) := by
  rintro ⟨x, y⟩ ⟨⟨hx, _⟩, ⟨hy, _⟩⟩
  exact mul_le_mul hx hy ht.le (ht.le.trans hx)

/-- Uniqueness of the minimizer `(t, t)` for `(x, y) ↦ x * y` on `[t, T] × [t, T]` when `0 < t`. -/
theorem eq_diag_of_isMinOn_prod_fst_snd {t T : ℝ} (ht : 0 < t) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc t T ×ˢ Set.Icc t T) (hle : p.1 * p.2 ≤ t * t) :
    p = (t, t) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨hx, _⟩, ⟨hy, _⟩⟩
  have hmul : t * t ≤ x * y := mul_le_mul hx hy ht.le (ht.le.trans hx)
  have hx_eq : x = t := by
    by_contra hne
    have hlt : t < x := lt_of_le_of_ne hx (Ne.symm hne)
    have : t * t < x * y := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hy ht.le (ht.trans_le hy)
    linarith
  have hy_eq : y = t := by
    subst hx_eq
    nlinarith
  exact Prod.ext hx_eq hy_eq

/-- When `(2 - α) / α * t ≤ T`, both corners `(t, T)` and `(T, t)` minimize `edgeLossBoundFn α`
on `[t, T] × [t, T]`. -/
theorem isMinOn_edgeLossBoundFn_corner_of_ge {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (htT : t < T) (hreg : (2 - α) / α * t ≤ T) :
    IsMinOn (fun p : ℝ × ℝ ↦ edgeLossBoundFn α p.1 p.2) (Set.Icc t T ×ˢ Set.Icc t T) (t, T) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ edgeLossBoundFn α p.1 p.2) (Set.Icc t T ×ˢ Set.Icc t T) (T, t) := by
  have hge_mul : (2 - α) * t ≤ α * T := by
    have h := mul_le_mul_of_nonneg_left hreg hα.le
    calc (2 - α) * t = α * ((2 - α) / α) * t := by rw [mul_div_cancel₀ _ hα.ne']
      _ = α * ((2 - α) / α * t) := by ring
      _ ≤ α * T := h
  have hsub : edgeLossBoundFn α t T - edgeLossBoundFn α t t ≤ 0 := by
    rw [edgeLossBoundFn_sub_diag]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (sub_nonneg.mpr htT.le))
      (sub_nonpos.mpr hge_mul)
  have hm : min (edgeLossBoundFn α t t) (edgeLossBoundFn α t T) = edgeLossBoundFn α t T :=
    min_eq_right (sub_nonpos.mp hsub)
  have hleft : IsMinOn (fun p : ℝ × ℝ ↦ edgeLossBoundFn α p.1 p.2)
      (Set.Icc t T ×ˢ Set.Icc t T) (t, T) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only
    rw [← hm]
    exact (edgeLossBoundFn_box_lower hα hα1 ht htT hx hy).1
  refine ⟨hleft, fun p hp ↦ ?_⟩
  change edgeLossBoundFn α T t ≤ edgeLossBoundFn α p.1 p.2
  rw [edgeLossBoundFn_symm]
  exact hleft hp

private lemma edgeLossBoundFn_diag_le_of_le_regime {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hreg : T ≤ (2 - α) / α * t) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc t T ×ˢ Set.Icc t T) :
    edgeLossBoundFn α t t ≤ edgeLossBoundFn α p.1 p.2 := by
  rcases eq_or_lt_of_le (hp.1.1.trans hp.1.2) with rfl | htT
  · have hp1 : p.1 = t := le_antisymm hp.1.2 hp.1.1
    have hp2 : p.2 = t := le_antisymm hp.2.2 hp.2.1
    rw [hp1, hp2]
  · exact isMinOn_edgeLossBoundFn_diag_of_le hα hα1 ht htT hreg hp

private lemma eq_diag_of_edgeLossBoundFn_le_of_lt_regime {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hreg : T < (2 - α) / α * t) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc t T ×ˢ Set.Icc t T)
    (hle : edgeLossBoundFn α p.1 p.2 ≤ edgeLossBoundFn α t t) :
    p = (t, t) := by
  rcases eq_or_lt_of_le (hp.1.1.trans hp.1.2) with rfl | htT
  · exact Prod.ext (le_antisymm hp.1.2 hp.1.1) (le_antisymm hp.2.2 hp.2.1)
  · exact eq_diag_of_isMinOn_edgeLossBoundFn_of_lt hα hα1 ht htT hreg hp hle

/-- Network-level edge-selection corollary: when every vertex centrality lies in `[t, T]` with
`0 < t` and `T < (2 - α) / α * t` (`0 < α < 1`), the total communicability loss from deleting
`s(u, v)` is bounded by `edgeLossBoundFn α x_u x_v / |V|`, the minimizers of `edgeLossBoundFn α`
and of `(x, y) ↦ x * y` on `[t, T] × [t, T]` both uniquely equal `(t, t)`, and an edge realizing
`x_u * x_v ≤ t * t` minimizes `edgeLossBoundFn α` over all edges of `G`. -/
theorem totalCommunicability_sub_deleteEdges_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α t T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hρα : α * G.adjSpectralRadius < 1) (ht : 0 < t)
    (hbounds : ∀ i : V, t ≤ katzVec G α i ∧ katzVec G α i ≤ T)
    (hregime : T < (2 - α) / α * t) :
    (totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
        edgeLossBoundFn α (katzVec G α u) (katzVec G α v) / (Fintype.card V : ℝ)) ∧
      (∀ p ∈ Set.Icc t T ×ˢ Set.Icc t T,
        (IsMinOn (fun q : ℝ × ℝ ↦ edgeLossBoundFn α q.1 q.2) (Set.Icc t T ×ˢ Set.Icc t T) p ↔
          p = (t, t)) ∧
        (IsMinOn (fun q : ℝ × ℝ ↦ q.1 * q.2) (Set.Icc t T ×ˢ Set.Icc t T) p ↔
          p = (t, t))) ∧
      (katzVec G α u * katzVec G α v ≤ t * t →
        (∀ u' v' : V, G.Adj u' v' →
          edgeLossBoundFn α (katzVec G α u) (katzVec G α v) ≤
            edgeLossBoundFn α (katzVec G α u') (katzVec G α v')) ∧
        totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
          edgeLossBoundFn α t t / (Fintype.card V : ℝ)) := by
  have htc := totalCommunicability_sub_deleteEdges_singleton_le_edgeLossBoundFn G huv hα hρα
  have htt : (t, t) ∈ Set.Icc t T ×ˢ Set.Icc t T := by
    have hu := hbounds u
    exact ⟨⟨le_rfl, hu.1.trans hu.2⟩, ⟨le_rfl, hu.1.trans hu.2⟩⟩
  refine ⟨htc, fun p hp ↦ ⟨⟨fun hmin ↦ ?_, fun hpeq ↦ ?_⟩, ⟨fun hmin ↦ ?_, fun hpeq ↦ ?_⟩⟩,
    fun hprod ↦ ?_⟩
  · exact eq_diag_of_edgeLossBoundFn_le_of_lt_regime hα hα1 ht hregime hp (hmin htt)
  · subst hpeq
    intro q hq
    exact edgeLossBoundFn_diag_le_of_le_regime hα hα1 ht hregime.le hq
  · exact eq_diag_of_isMinOn_prod_fst_snd ht hp (hmin htt)
  · subst hpeq
    exact isMinOn_prod_fst_snd_diag ht
  · have hpuv : (katzVec G α u, katzVec G α v) ∈ Set.Icc t T ×ˢ Set.Icc t T :=
      ⟨⟨(hbounds u).1, (hbounds u).2⟩, ⟨(hbounds v).1, (hbounds v).2⟩⟩
    have huv_eq := eq_diag_of_isMinOn_prod_fst_snd ht hpuv hprod
    have hu_eq : katzVec G α u = t := congrArg Prod.fst huv_eq
    have hv_eq : katzVec G α v = t := congrArg Prod.snd huv_eq
    refine ⟨fun u' v' _ ↦ ?_, ?_⟩
    · rw [hu_eq, hv_eq]
      exact edgeLossBoundFn_diag_le_of_le_regime hα hα1 ht hregime.le
        (p := (katzVec G α u', katzVec G α v'))
        ⟨⟨(hbounds u').1, (hbounds u').2⟩, ⟨(hbounds v').1, (hbounds v').2⟩⟩
    · simpa [hu_eq, hv_eq] using htc

/-- Specialization of `totalCommunicability_sub_deleteEdges_le_of_le` using the global minimum
and maximum Katz centralities `t = min_i x_i` and `T = max_i x_i`. -/
theorem totalCommunicability_sub_deleteEdges_le_of_minMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hρα : α * G.adjSpectralRadius < 1)
    (hregime : Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (katzVec G α) <
      (2 - α) / α * Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ (katzVec G α)) :
    let t := Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ (katzVec G α)
    let T := Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (katzVec G α)
    (totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
        edgeLossBoundFn α (katzVec G α u) (katzVec G α v) / (Fintype.card V : ℝ)) ∧
      (∀ p ∈ Set.Icc t T ×ˢ Set.Icc t T,
        (IsMinOn (fun q : ℝ × ℝ ↦ edgeLossBoundFn α q.1 q.2) (Set.Icc t T ×ˢ Set.Icc t T) p ↔
          p = (t, t)) ∧
        (IsMinOn (fun q : ℝ × ℝ ↦ q.1 * q.2) (Set.Icc t T ×ˢ Set.Icc t T) p ↔
          p = (t, t))) ∧
      (katzVec G α u * katzVec G α v ≤ t * t →
        (∀ u' v' : V, G.Adj u' v' →
          edgeLossBoundFn α (katzVec G α u) (katzVec G α v) ≤
            edgeLossBoundFn α (katzVec G α u') (katzVec G α v')) ∧
        totalCommunicability G α - totalCommunicability (G.deleteEdges {s(u, v)}) α ≤
          edgeLossBoundFn α t t / (Fintype.card V : ℝ)) := by
  have ht : 0 < Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ (katzVec G α) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨u, Finset.mem_univ u⟩ (katzVec G α)
    exact (katzVec_pos G hα hρα i₀).trans_eq hi₀.symm
  have hbounds : ∀ i : V,
      Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ (katzVec G α) ≤ katzVec G α i ∧
        katzVec G α i ≤ Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (katzVec G α) :=
    fun i ↦ ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
  exact totalCommunicability_sub_deleteEdges_le_of_le G huv hα hα1 hρα ht hbounds hregime

end EdgeBoundMinimization

/-! ### 4. Intended-Domain Joint Witness on `toyGraph` -/

section ToyGraphWitness

private lemma toyGraph_adj_iff (a b : Fin 5) :
    toyGraph.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3 ∨ b = 4)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2 ∨ b = 4)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3 ∨ b = 4)) ∨ (a = 3 ∧ (b = 2 ∨ b = 0 ∨ b = 4)) ∨
      (a = 4 ∧ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Exact Katz centrality vector of `toyGraph` at damping parameter `α = 0.1`: `55 / 38` on the
4-cycle rim vertices `0, 1, 2, 3` and `30 / 19` on the central hub `4`. -/
theorem katzVec_toyGraph_pointOne (i : Fin 5) :
    katzVec toyGraph (0.1 : ℝ) i = if i = 4 then 30 / 19 else 55 / 38 := by
  let v : Fin 5 → ℝ := fun j ↦ if j = 4 then 30 / 19 else 55 / 38
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    (1 : Matrix (Fin 5) (Fin 5) ℝ) - (0.1 : ℝ) • toyGraph.adjMatrix ℝ
  have hunit : IsUnit M :=
    isUnit_one_sub_smul_adjMatrix toyGraph toyGraph_damping_valid.1 toyGraph_damping_valid.2
  have hmul : M *ᵥ v = onesVec (Fin 5) := by
    ext j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, onesVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [SimpleGraph.adjMatrix_apply, toyGraph_adj_iff, v]
    fin_cases j <;> norm_num
  have hv : v = katzVec toyGraph (0.1 : ℝ) := by
    calc v = (1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (M⁻¹ * M) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hunit)]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ onesVec (Fin 5) := by rw [hmul]
      _ = katzVec toyGraph (0.1 : ℝ) := (katzVec_def toyGraph (0.1 : ℝ)).symm
  exact congrFun hv.symm i

/-- Exact total network communicability of `toyGraph` at `α = 0.1`: `TC = 28 / 19`. -/
theorem totalCommunicability_toyGraph_pointOne :
    totalCommunicability toyGraph (0.1 : ℝ) = 28 / 19 := by
  rw [totalCommunicability_def, Fin.sum_univ_five, Fintype.card_fin]
  simp only [katzVec_toyGraph_pointOne]
  norm_num

/-- Intended-domain witness on `toyGraph` at `α = 0.1`: verifies `1 < totalCommunicability`,
instantiates the node-removal and edge-removal bounds at hub `4` and edge `s(0, 4)`, verifies
every centrality lies in `[55 / 38, 30 / 19]` with `T < (2 - α) / α * t`, and shows that rim
edge `s(0, 1)` minimizes `edgeLossBoundFn 0.1` over all edges of `toyGraph`. -/
theorem totalCommunicability_toyGraph_bounds_witness :
    let α : ℝ := 0.1
    let t : ℝ := 55 / 38
    let T : ℝ := 30 / 19
    (1 < totalCommunicability toyGraph α) ∧
    (totalCommunicability toyGraph α - totalCommunicability (deleteNodes toyGraph {4}) α ≤
      (katzVec toyGraph α 4 ^ 2 * (1 - α ^ 2 * (toyGraph.degree 4 : ℝ)) - 1) /
        (Fintype.card (Fin 5) : ℝ)) ∧
    (totalCommunicability toyGraph α -
        totalCommunicability (toyGraph.deleteEdges {s(0, 4)}) α ≤
      (2 * α * katzVec toyGraph α 0 * katzVec toyGraph α 4 -
        α ^ 2 * katzVec toyGraph α 0 ^ 2 - α ^ 2 * katzVec toyGraph α 4 ^ 2) /
        (Fintype.card (Fin 5) : ℝ)) ∧
    (0 < t ∧ t < T ∧ T < (2 - α) / α * t ∧
      (∀ i : Fin 5, katzVec toyGraph α i ∈ Set.Icc t T) ∧
      (∀ u' v' : Fin 5, toyGraph.Adj u' v' →
        edgeLossBoundFn α (katzVec toyGraph α 0) (katzVec toyGraph α 1) ≤
          edgeLossBoundFn α (katzVec toyGraph α u') (katzVec toyGraph α v'))) := by
  have hα : (0 : ℝ) < 0.1 := toyGraph_damping_valid.1
  have hα1 : (0.1 : ℝ) < 1 := by norm_num
  have hρα : (0.1 : ℝ) * toyGraph.adjSpectralRadius < 1 := toyGraph_damping_valid.2
  have htc : (1 : ℝ) < totalCommunicability toyGraph 0.1 := by
    rw [totalCommunicability_toyGraph_pointOne]
    norm_num
  have hnode := totalCommunicability_sub_deleteNodes_singleton_le toyGraph 4 hα hρα
  have h04 : toyGraph.Adj 0 4 := by decide
  have hedge := totalCommunicability_sub_deleteEdges_singleton_le toyGraph h04 hα hρα
  have h01 : toyGraph.Adj 0 1 := by decide
  have ht : (0 : ℝ) < 55 / 38 := by norm_num
  have htT : (55 / 38 : ℝ) < 30 / 19 := by norm_num
  have hreg : (30 / 19 : ℝ) < (2 - 0.1) / 0.1 * (55 / 38) := by norm_num
  have hbounds : ∀ i : Fin 5, (55 / 38 : ℝ) ≤ katzVec toyGraph 0.1 i ∧
      katzVec toyGraph 0.1 i ≤ 30 / 19 := fun i ↦ by
    rw [katzVec_toyGraph_pointOne]
    fin_cases i <;> norm_num
  have hmin01 :=
    (totalCommunicability_sub_deleteEdges_le_of_le toyGraph h01 hα hα1 hρα ht hbounds hreg).2.2
  have hprod01 : katzVec toyGraph 0.1 0 * katzVec toyGraph 0.1 1 ≤
      (55 / 38 : ℝ) * (55 / 38) := by
    simp only [katzVec_toyGraph_pointOne]
    norm_num
  exact ⟨htc, hnode, hedge, ht, htT, hreg, (fun i ↦ hbounds i), (hmin01 hprod01).1⟩

end ToyGraphWitness

end Papers.arxiv_2411_19560
