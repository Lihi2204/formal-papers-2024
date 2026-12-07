module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Clustering Attachment Model: Attachment Functions, Active Subgraphs, and Step Evolution

Deterministic graph infrastructure for the clustering attachment (CA) model on finite graphs:
1. Attachment functions: `IsValidAttachmentFun`, `IsZeroAtZeroPosOnIoc`,
   `powerAttachmentFun`, `uniformAttachmentFun`, `tendsto_powerAttachmentFun_atTop`.
2. Vertex triangles, active vertices, and Handshaking: `vertexTriangleCount`,
   `triangleCountAt_eq_two_mul_vertexTriangleCount`, `vertexClusteringCoeff_eq_piecewise`,
   `activeVertexFinset`, `completeEdgeFinset`,
   `card_activeVertexFinset_sub_one_lt_card_inter_edgeFinset`.
3. Growing graph carrier on `V₀ ⊕ ℕ`: `caVertexFinset`, `IsSupportedOn`,
   `induceFinset`, `supportedEquivInduce`, `supportedEdgeFinset`, `liftInitialGraph`,
   `caAppendStep`, `caTriangleCount_eq_one_third_sum_active`, edge-count recurrence,
   active-set monotonicity, and exact $m = 2$ dichotomy.
4. Benchmarks: `triangleInitialGraph`, `quadDiagGraph`, `twoTrianglesGraph`,
   `connectedTwoTrianglesGraph`.

## Main declarations

- `Papers.arxiv_2401_11548.IsValidAttachmentFun`,
  `Papers.arxiv_2401_11548.IsZeroAtZeroPosOnIoc`,
  `Papers.arxiv_2401_11548.powerAttachmentFun`, `Papers.arxiv_2401_11548.uniformAttachmentFun`,
  `Papers.arxiv_2401_11548.tendsto_powerAttachmentFun_atTop`
- `Papers.arxiv_2401_11548.activeVertexFinset`, `Papers.arxiv_2401_11548.vertexTriangleCount`,
  `Papers.arxiv_2401_11548.completeEdgeFinset`,
  `Papers.arxiv_2401_11548.card_activeVertexFinset_sub_one_lt_card_inter_edgeFinset`
- `Papers.arxiv_2401_11548.caVertexFinset`, `Papers.arxiv_2401_11548.IsSupportedOn`,
  `Papers.arxiv_2401_11548.induceFinset`, `Papers.arxiv_2401_11548.supportedEquivInduce`,
  `Papers.arxiv_2401_11548.supportedEdgeFinset`, `Papers.arxiv_2401_11548.caActiveVertices`,
  `Papers.arxiv_2401_11548.caActiveCompleteEdges`, `Papers.arxiv_2401_11548.caTriangleCount`,
  `Papers.arxiv_2401_11548.caTriangleCount_eq_one_third_sum_active`,
  `Papers.arxiv_2401_11548.liftInitialGraph`, `Papers.arxiv_2401_11548.caAppendStep`
- `Papers.arxiv_2401_11548.triangleInitialGraph`, `Papers.arxiv_2401_11548.quadDiagGraph`,
  `Papers.arxiv_2401_11548.twoTrianglesGraph`,
  `Papers.arxiv_2401_11548.connectedTwoTrianglesGraph`

## Source correspondence

Formalizes `arXiv:2401.11548v1`: Section 1,
Section 2, Section 3, and Section 4. For attachment weights, sampling `PMF`s, and
Ionescu--Tulcea trajectories, see
`Papers.arxiv_2401_11548.TrajectoryMeasure`.

## Formalization Notes

In `arXiv:2401.11548v1`, Section 4, the proof states `#(\tilde{E}_1 \cap E_1) =
#\tilde{V}_1 + 1` as the minimum active edge count when `#\tilde{V}_1 > 3`; both disconnected
`twoTrianglesGraph` and connected `connectedTwoTrianglesGraph` have `6` active vertices and `6`
active edges, while `#\tilde{V}_n - 1 < #(\tilde{E}_n \cap E_n)` holds
unconditionally via active-subgraph Handshaking.
-/

public section

namespace Papers.arxiv_2401_11548

open SimpleGraph
open scoped BigOperators Topology

/-! ### 1. Attachment Functions and the $\alpha \downarrow 0$ Limit -/

section AttachmentFunctions

/-- Admissibility predicate for an attachment function `f : ℝ → ℝ` on `[0, 1]`. -/
@[expose] def IsValidAttachmentFun (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x
theorem isValidAttachmentFun_def (f : ℝ → ℝ) : IsValidAttachmentFun f =
    (MonotoneOn f (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) := rfl
@[simp, grind =] theorem isValidAttachmentFun_iff {f : ℝ → ℝ} : IsValidAttachmentFun f ↔
    MonotoneOn f (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := Iff.rfl

/-- Positivity condition for an attachment function: `f 0 = 0` and `0 < f x` on `(0, 1]`. -/
@[expose]
def IsZeroAtZeroPosOnIoc (f : ℝ → ℝ) : Prop := f 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < f x
theorem isZeroAtZeroPosOnIoc_def (f : ℝ → ℝ) :
    IsZeroAtZeroPosOnIoc f = (f 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < f x) := rfl
@[simp, grind =] theorem isZeroAtZeroPosOnIoc_iff {f : ℝ → ℝ} :
    IsZeroAtZeroPosOnIoc f ↔ f 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < f x := Iff.rfl
/-- On `[0, 1]`, an `IsZeroAtZeroPosOnIoc` function is strictly positive iff `0 < x`. -/
theorem IsZeroAtZeroPosOnIoc.pos_iff {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < f x ↔ 0 < x := by
  refine ⟨fun hfx ↦ ?_, fun hxpos ↦ hf.2 x ⟨hxpos, hx.2⟩⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · linarith [hf.1]
  · exact hpos

/-- Power attachment function `f(x) = x ^ α` for `x > 0` and `0` for `x ≤ 0`. -/
@[expose] noncomputable def powerAttachmentFun (α x : ℝ) : ℝ := if x ≤ 0 then 0 else x ^ α
theorem powerAttachmentFun_def (α x : ℝ) :
    powerAttachmentFun α x = if x ≤ 0 then 0 else x ^ α := rfl
@[simp] theorem powerAttachmentFun_zero (α : ℝ) :
    powerAttachmentFun α 0 = 0 := by simp [powerAttachmentFun_def]
/-- On `(0, ∞)`, `powerAttachmentFun α x` evaluates to `x ^ α`. -/
theorem powerAttachmentFun_of_pos {α x : ℝ} (hx : 0 < x) :
    powerAttachmentFun α x = x ^ α := by simp [powerAttachmentFun_def, not_le.mpr hx]
/-- For `0 ≤ α`, `powerAttachmentFun α` is a valid attachment function on `[0, 1]`. -/
theorem isValidAttachmentFun_powerAttachmentFun {α : ℝ} (hα : 0 ≤ α) :
    IsValidAttachmentFun (powerAttachmentFun α) := by
  refine isValidAttachmentFun_iff.mpr ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx0 : x ≤ 0
    · simp only [powerAttachmentFun_def, hx0, ↓reduceIte]; split_ifs
      exacts [le_rfl, Real.rpow_nonneg hy.1 α]
    · rw [powerAttachmentFun_of_pos (lt_of_not_ge hx0),
        powerAttachmentFun_of_pos (lt_of_lt_of_le (lt_of_not_ge hx0) hxy)]
      exact Real.rpow_le_rpow hx.1 hxy hα
  · by_cases hx0 : x ≤ 0
    · simp [powerAttachmentFun_def, hx0]
    · rw [powerAttachmentFun_of_pos (lt_of_not_ge hx0)]; exact Real.rpow_nonneg hx.1 α
/-- For every real exponent `α`, `powerAttachmentFun α` vanishes at `0` and is positive on
`(0, 1]`. -/
theorem isZeroAtZeroPosOnIoc_powerAttachmentFun (α : ℝ) :
    IsZeroAtZeroPosOnIoc (powerAttachmentFun α) :=
  isZeroAtZeroPosOnIoc_iff.mpr ⟨powerAttachmentFun_zero α, fun x hx ↦ by
    rw [powerAttachmentFun_of_pos hx.1]; exact Real.rpow_pos_of_pos hx.1 α⟩

/-- Uniform limit attachment function `f(x) = 1` for `x > 0` and `0` for `x ≤ 0`. -/
@[expose] noncomputable def uniformAttachmentFun (x : ℝ) : ℝ := if 0 < x then 1 else 0
theorem uniformAttachmentFun_def (x : ℝ) :
    uniformAttachmentFun x = if 0 < x then 1 else 0 := rfl
@[simp] theorem uniformAttachmentFun_zero :
    uniformAttachmentFun 0 = 0 := by simp [uniformAttachmentFun_def]
/-- On `(0, ∞)`, `uniformAttachmentFun x` evaluates to `1`. -/
theorem uniformAttachmentFun_of_pos {x : ℝ} (hx : 0 < x) :
    uniformAttachmentFun x = 1 := by simp [uniformAttachmentFun_def, hx]
/-- `uniformAttachmentFun` is a valid attachment function on `[0, 1]`. -/
theorem isValidAttachmentFun_uniformAttachmentFun : IsValidAttachmentFun uniformAttachmentFun := by
  refine isValidAttachmentFun_iff.mpr ⟨fun x _ y _ hxy ↦ ?_, fun x _ ↦ ?_⟩ <;>
    simp only [uniformAttachmentFun_def] <;> split_ifs <;> linarith
/-- `uniformAttachmentFun` vanishes at `0` and is positive on `(0, 1]`. -/
theorem isZeroAtZeroPosOnIoc_uniformAttachmentFun : IsZeroAtZeroPosOnIoc uniformAttachmentFun :=
  isZeroAtZeroPosOnIoc_iff.mpr ⟨uniformAttachmentFun_zero, fun x hx ↦ by
    rw [uniformAttachmentFun_of_pos hx.1]; exact zero_lt_one⟩

/-- Pointwise convergence of `powerAttachmentFun (1 / (k + 1)) x` to `uniformAttachmentFun x`. -/
theorem tendsto_powerAttachmentFun_atTop (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ powerAttachmentFun (1 / ((k + 1 : ℕ) : ℝ)) x)
      Filter.atTop (nhds (uniformAttachmentFun x)) := by
  by_cases hx0 : x ≤ 0
  · simp only [powerAttachmentFun_def, hx0, ↓reduceIte, uniformAttachmentFun_def, not_lt.mpr hx0]
    exact tendsto_const_nhds
  · have hxpos : 0 < x := lt_of_not_ge hx0
    rw [uniformAttachmentFun_of_pos hxpos]; simp_rw [powerAttachmentFun_of_pos hxpos]
    simpa [Function.comp_def, Real.rpow_zero] using
      (continuousAt_const.rpow continuousAt_id (Or.inl hxpos.ne')).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat

end AttachmentFunctions

/-! ### 2. Vertex Triangle Counts, Active Vertices, and Active Handshaking -/

section VertexTriangles
variable {V : Type*} [Fintype V]

/-- The active vertex finset `Ṽ` of `G` with respect to `f`. -/
@[expose]
noncomputable def activeVertexFinset (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    Finset V := by classical exact Finset.univ.filter fun v ↦ 0 < f (G.vertexClusteringCoeff v)
theorem activeVertexFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    activeVertexFinset G f =
      by classical exact Finset.univ.filter fun v ↦ 0 < f (G.vertexClusteringCoeff v) := rfl
@[simp, grind =] theorem mem_activeVertexFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : ℝ → ℝ} {v : V} : v ∈ activeVertexFinset G f ↔ 0 < f (G.vertexClusteringCoeff v) := by
  classical simp [activeVertexFinset_def]

section WithDecidableEq
variable [DecidableEq V]

/-- The number `Δ_v` of triangles (`3`-cliques) containing vertex `v` in `G`. -/
@[expose]
def vertexTriangleCount (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (v ∈ ·)).card
theorem vertexTriangleCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexTriangleCount G v = ((G.cliqueFinset 3).filter (v ∈ ·)).card := rfl
/-- `vertexTriangleCount G v` is positive iff `v` belongs to at least one `3`-clique of `G`. -/
theorem vertexTriangleCount_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 < vertexTriangleCount G v ↔ ∃ s ∈ G.cliqueFinset 3, v ∈ s := by
  rw [vertexTriangleCount_def, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, and_comm]

/-- Twice `vertexTriangleCount G v` equals `G.triangleCountAt v`. -/
theorem triangleCountAt_eq_two_mul_vertexTriangleCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.triangleCountAt v = 2 * vertexTriangleCount G v := by
  let P := (G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hP : G.triangleCountAt v = P.card := by
    rw [triangleCountAt_eq_sum_neighborFinset]; simp_rw [P, Finset.card_filter, Finset.sum_product]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ ({v, p.1, p.2} : Finset V))
    (s := P) (t := (G.cliqueFinset 3).filter (v ∈ ·)) fun ⟨u, w⟩ hp ↦ by
      dsimp only [P] at hp; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        mem_neighborFinset, mem_neighborFinset] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff, is3Clique_triple_iff]
      exact ⟨⟨hp.1.1, hp.1.2, hp.2⟩, by simp⟩
  have htwo : ∀ s ∈ (G.cliqueFinset 3).filter (v ∈ ·),
      (P.filter fun p ↦ ({v, p.1, p.2} : Finset V) = s).card = 2 := fun s hs ↦ by
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hs
    obtain ⟨u, w, huw, her⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hs.2, hs.1.card_eq])
    have hu_mem : u ∈ s := Finset.mem_of_mem_erase (by rw [her]; simp)
    have hw_mem : w ∈ s := Finset.mem_of_mem_erase (by rw [her]; simp)
    have hs_eq : s = {v, u, w} := by rw [← her, Finset.insert_erase hs.2]
    have hpair : P.filter (fun p ↦ ({v, p.1, p.2} : Finset V) = s) = {(u, w), (w, u)} := by
      ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_product, mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hs_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨hva, hvb⟩, hab⟩, hset⟩
        have hpa : a ∈ ({v, u, w} : Finset V) := hset ▸ by simp
        have hpb : b ∈ ({v, u, w} : Finset V) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        rcases hpa with rfl | rfl | rfl
        · exact (hva.ne rfl).elim
        · rcases hpb with rfl | rfl | rfl <;> simp_all [Ne.symm]
        · rcases hpb with rfl | rfl | rfl <;> simp_all [Ne.symm]
      · have hvu := hs.1.isClique hs.2 hu_mem (Finset.mem_erase.mp (by rw [her]; simp)).1.symm
        have hvw := hs.1.isClique hs.2 hw_mem (Finset.mem_erase.mp (by rw [her]; simp)).1.symm
        have hadj := hs.1.isClique hu_mem hw_mem huw
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hvu, hvw⟩, hadj⟩, rfl⟩
        · exact ⟨⟨⟨hvw, hvu⟩, hadj.symm⟩, by ext z; simp [or_comm]⟩
    rw [hpair, Finset.card_pair fun h ↦ huw (congrArg Prod.fst h)]
  rw [hP, hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm,
    vertexTriangleCount_def]

/-- Piecewise formula for `G.vertexClusteringCoeff v` in terms of `vertexTriangleCount G v`. -/
theorem vertexClusteringCoeff_eq_piecewise (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.vertexClusteringCoeff v = if G.degree v ≤ 1 then 0 else
      (2 * (vertexTriangleCount G v : ℝ)) / ((G.degree v * (G.degree v - 1) : ℕ) : ℝ) := by
  split_ifs with hdeg
  · exact G.vertexClusteringCoeff_eq_zero_of_degree_le_one hdeg
  · rw [vertexClusteringCoeff_def, triangleCountAt_eq_two_mul_vertexTriangleCount G v]
    push_cast; rfl
/-- `G.vertexClusteringCoeff v` is positive iff `0 < vertexTriangleCount G v`. -/
theorem vertexClusteringCoeff_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 < G.vertexClusteringCoeff v ↔ 0 < vertexTriangleCount G v := by
  rw [vertexClusteringCoeff_def, triangleCountAt_eq_two_mul_vertexTriangleCount]
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra! hz; rw [Nat.le_zero.mp hz] at hpos; simp at hpos
  · have htri : 0 < 2 * vertexTriangleCount G v := by omega
    have hle := G.triangleCountAt_le_degree_mul_pred v
    rw [triangleCountAt_eq_two_mul_vertexTriangleCount G v] at hle
    exact div_pos (by exact_mod_cast htri) (by exact_mod_cast lt_of_lt_of_le htri hle)
/-- Three times the number of triangles in `G` equals the sum of `vertexTriangleCount G v`. -/
theorem three_mul_card_cliqueFinset_eq_sum_vertexTriangleCount (G : SimpleGraph V)
    [DecidableRel G.Adj] : 3 * (G.cliqueFinset 3).card = ∑ v : V, vertexTriangleCount G v := by
  simp_rw [vertexTriangleCount_def, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ s ∈ G.cliqueFinset 3, (∑ v : V, if v ∈ s then 1 else 0) = 3 := fun s hs ↦ by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (mem_cliqueFinset_iff.mp hs).card_eq
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
/-- Under `IsZeroAtZeroPosOnIoc f`, `activeVertexFinset G f` is
`{v | 0 < vertexTriangleCount G v}`. -/
theorem activeVertexFinset_eq_filter_vertexTriangleCount_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) :
    activeVertexFinset G f = Finset.univ.filter fun v ↦ 0 < vertexTriangleCount G v := by
  ext v; simp only [mem_activeVertexFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf.pos_iff ⟨G.vertexClusteringCoeff_nonneg v, G.vertexClusteringCoeff_le_one v⟩,
    vertexClusteringCoeff_pos_iff G v]
/-- Total triangle count of `G` as one-third of the sum of `vertexTriangleCount` over active
vertices. -/
theorem card_cliqueFinset_three_eq_one_third_sum_active (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) : ((G.cliqueFinset 3).card : ℝ) =
      (1 / 3 : ℝ) * ∑ v ∈ activeVertexFinset G f, (vertexTriangleCount G v : ℝ) := by
  have hsum : (∑ v : V, (vertexTriangleCount G v : ℝ)) =
      ∑ v ∈ activeVertexFinset G f, (vertexTriangleCount G v : ℝ) := by
    rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos G hf]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvn ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hvn; simp [hvn]
  have h3 : (3 : ℝ) * ((G.cliqueFinset 3).card : ℝ) = ∑ v : V, (vertexTriangleCount G v : ℝ) := by
    exact_mod_cast three_mul_card_cliqueFinset_eq_sum_vertexTriangleCount G
  rw [hsum] at h3; linarith

end WithDecidableEq

/-- Every nonempty active vertex finset under `IsZeroAtZeroPosOnIoc f` has at least `3` vertices. -/
theorem three_le_card_activeVertexFinset_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) (hne : (activeVertexFinset G f).Nonempty) :
    3 ≤ (activeVertexFinset G f).card := by
  classical
  obtain ⟨v, hv⟩ := hne
  rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos G hf, Finset.mem_filter] at hv
  obtain ⟨s, hs, _⟩ := (vertexTriangleCount_pos_iff G v).mp hv.2
  have hsub : s ⊆ activeVertexFinset G f := fun w hws ↦ by
    rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos G hf, Finset.mem_filter]
    exact ⟨Finset.mem_univ w, (vertexTriangleCount_pos_iff G w).mpr ⟨s, hs, hws⟩⟩
  simpa [(mem_cliqueFinset_iff.mp hs).card_eq] using Finset.card_le_card hsub
/-- Any active vertex finset of size at least `2` under `IsZeroAtZeroPosOnIoc f` has size `≥ 3`. -/
theorem three_le_card_activeVertexFinset_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) (h2 : 2 ≤ (activeVertexFinset G f).card) :
    3 ≤ (activeVertexFinset G f).card :=
  three_le_card_activeVertexFinset_of_nonempty G hf (Finset.card_pos.mp (by omega))

end VertexTriangles

section CompleteEdges
variable {V : Type*} [DecidableEq V]

/-- All unordered pairs of distinct vertices in `S`. -/
@[expose]
def completeEdgeFinset (S : Finset V) : Finset (Sym2 V) := S.sym2.filter (¬ ·.IsDiag)
theorem completeEdgeFinset_def (S : Finset V) :
    completeEdgeFinset S = S.sym2.filter (¬ ·.IsDiag) := rfl
@[simp, grind =] theorem mem_completeEdgeFinset {S : Finset V} {e : Sym2 V} :
    e ∈ completeEdgeFinset S ↔ (∀ a ∈ e, a ∈ S) ∧ ¬ e.IsDiag := by simp [completeEdgeFinset_def]
/-- Pair-membership characterization for `completeEdgeFinset S`. -/
@[grind =] theorem mk_mem_completeEdgeFinset {S : Finset V} {u v : V} :
    s(u, v) ∈ completeEdgeFinset S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp [completeEdgeFinset_def, Sym2.mk_isDiag_iff, and_assoc]
/-- `completeEdgeFinset` is monotone with respect to finset inclusion. -/
theorem completeEdgeFinset_mono {S T : Finset V} (h : S ⊆ T) :
    completeEdgeFinset S ⊆ completeEdgeFinset T := fun _ he ↦
  mem_completeEdgeFinset.mpr ⟨fun a ha ↦ h ((mem_completeEdgeFinset.mp he).1 a ha),
    (mem_completeEdgeFinset.mp he).2⟩
private lemma completeEdgeFinset_eq_image_offDiag (S : Finset V) :
    completeEdgeFinset S = S.offDiag.image Sym2.mk.uncurry := by
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mk_mem_completeEdgeFinset, Finset.mem_image, Finset.mem_offDiag]
    refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩,
      fun ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp (by simpa using heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
/-- Twice `(completeEdgeFinset S).card` equals `S.card * (S.card - 1)`. -/
theorem two_mul_card_completeEdgeFinset (S : Finset V) :
    2 * (completeEdgeFinset S).card = S.card * (S.card - 1) := by
  rw [completeEdgeFinset_eq_image_offDiag, Sym2.two_mul_card_image_offDiag, Finset.offDiag_card,
    Nat.mul_sub_left_distrib, mul_one]
/-- Cardinality formula `(completeEdgeFinset S).card = S.card * (S.card - 1) / 2`. -/
theorem card_completeEdgeFinset (S : Finset V) :
    (completeEdgeFinset S).card = S.card * (S.card - 1) / 2 := by
  rw [← two_mul_card_completeEdgeFinset]; omega

/-- Active-subgraph Handshaking inequality `#Ṽ ≤ #(Ẽ ∩ E)` holding on all finite graphs. -/
theorem card_activeVertexFinset_le_card_inter_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) :
    (activeVertexFinset G f).card ≤
      (completeEdgeFinset (activeVertexFinset G f) ∩ G.edgeFinset).card := by
  let A := activeVertexFinset G f; let H : SimpleGraph ↥A := G.induce (A : Set V)
  have hdeg : ∀ x : ↥A, 2 ≤ H.degree x := fun x ↦ by
    have hx : x.1 ∈ activeVertexFinset G f := x.2
    rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos G hf, Finset.mem_filter] at hx
    obtain ⟨s, hs, hxs⟩ := (vertexTriangleCount_pos_iff G x.1).mp hx.2
    have hsubA : ∀ w ∈ s, w ∈ A := fun w hws ↦ by
      dsimp only [A]
      rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos G hf, Finset.mem_filter]
      exact ⟨Finset.mem_univ w, (vertexTriangleCount_pos_iff G w).mpr ⟨s, hs, hws⟩⟩
    let fn : ↥(s.erase x.1) ↪ ↥A :=
      ⟨fun w ↦ ⟨w.1, hsubA w.1 (Finset.mem_of_mem_erase w.2)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun y : ↥A ↦ y.1) h)⟩
    have hsubN : (s.erase x.1).attach.map fn ⊆ H.neighborFinset x := fun y hy ↦ by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_erase, fn] at hy
      rcases hy with ⟨w, ⟨hwne, hws⟩, rfl⟩
      exact (mem_neighborFinset _ _ _).mpr ((mem_cliqueFinset_iff.mp hs).isClique hxs hws hwne.symm)
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hxs,
      (mem_cliqueFinset_iff.mp hs).card_eq, card_neighborFinset_eq_degree] at hc; exact hc
  have hsum : 2 * A.card ≤ 2 * H.edgeFinset.card :=
    calc 2 * A.card = ∑ _ : ↥A, 2 := by simp [mul_comm]
      _ ≤ ∑ x : ↥A, H.degree x := Finset.sum_le_sum fun x _ ↦ hdeg x
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeFinset.map (Function.Embedding.subtype (· ∈ (A : Set V))).sym2Map =
      completeEdgeFinset A ∩ G.edgeFinset := by
    have hm : H.edgeFinset.map (Function.Embedding.subtype (· ∈ (A : Set V))).sym2Map =
        G.edgeFinset ∩ A.sym2 := by
      convert map_edgeFinset_induce (G := G) (s := (A : Set V)); simp [Finset.toFinset_coe]
    rw [hm]; ext e
    simp only [Finset.mem_inter, mem_edgeFinset, mem_completeEdgeFinset, Finset.mem_sym2_iff]
    exact ⟨fun ⟨heG, heA⟩ ↦ ⟨⟨heA, G.not_isDiag_of_mem_edgeSet heG⟩, heG⟩,
      fun ⟨⟨heA, _⟩, heG⟩ ↦ ⟨heG, heA⟩⟩
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ (A : Set V))).sym2Map, hedge] at hsum
  dsimp only [A] at hsum; omega
/-- Strict active Handshaking bound `#Ṽ - 1 < #(Ẽ ∩ E)` whenever `Ṽ` is nonempty. -/
theorem card_activeVertexFinset_sub_one_lt_card_inter_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f)
    (hne : (activeVertexFinset G f).Nonempty) :
    (activeVertexFinset G f).card - 1 <
      (completeEdgeFinset (activeVertexFinset G f) ∩ G.edgeFinset).card := by
  have h1 : 1 ≤ (activeVertexFinset G f).card := Finset.one_le_card.mpr hne
  have h2 := card_activeVertexFinset_le_card_inter_edgeFinset G hf; omega

end CompleteEdges

section IsoPreservation
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms preserve the number of `k`-cliques. -/
theorem isoCardCliqueFinsetEq [DecidableEq V] [DecidableEq W] (e : G ≃g H) (k : ℕ) :
    (H.cliqueFinset k).card = (G.cliqueFinset k).card := by
  have hmap : G.map e.toEquiv.toEmbedding = H := by
    ext a b; rw [map_adj]; simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨_, _, huv, rfl, rfl⟩; exact e.map_rel_iff.mpr huv
    · intro hab; exact ⟨e.symm a, e.symm b, e.map_rel_iff.mp (by simpa using hab),
        e.apply_symm_apply a, e.apply_symm_apply b⟩
  have hcl : ∀ (H' : SimpleGraph W) [DecidableRel H'.Adj], G.map e.toEquiv.toEmbedding = H' →
      (H'.cliqueFinset k).card = ((G.map e.toEquiv.toEmbedding).cliqueFinset k).card := by
    intro H' _ h; subst h
    exact congrArg (fun d ↦ (@cliqueFinset _ _ _ _ d k).card) (Subsingleton.elim _ _)
  have hc2 : ((G.map e.toEquiv.toEmbedding).cliqueFinset k).card = (G.cliqueFinset k).card := by
    convert congrArg Finset.card (cliqueFinset_map_of_equiv G e.toEquiv k); rw [Finset.card_map]
  exact (hcl H hmap).trans hc2
/-- Graph isomorphisms preserve `vertexTriangleCount` at corresponding vertices. -/
theorem isoVertexTriangleCountEq [DecidableEq V] [DecidableEq W] (e : G ≃g H) (v : V) :
    vertexTriangleCount H (e v) = vertexTriangleCount G v := by
  have h2 : 2 * vertexTriangleCount H (e v) = 2 * vertexTriangleCount G v := by
    rw [← triangleCountAt_eq_two_mul_vertexTriangleCount H (e v),
      ← triangleCountAt_eq_two_mul_vertexTriangleCount G v,
      triangleCountAt_eq_two_mul_card_edgeFinset_induce,
      triangleCountAt_eq_two_mul_card_edgeFinset_induce]
    let eN : G.induce (G.neighborSet v) ≃g H.induce (H.neighborSet (e v)) :=
      { toEquiv := e.mapNeighborSet v
        map_rel_iff' := fun {a b} ↦ by simp only [induce_adj]; exact e.map_rel_iff }
    exact congrArg (2 * ·) eN.card_edgeFinset_eq.symm
  omega
/-- Graph isomorphisms preserve `vertexClusteringCoeff` at corresponding vertices. -/
theorem isoVertexClusteringCoeffEq (e : G ≃g H) (v : V) :
    H.vertexClusteringCoeff (e v) = G.vertexClusteringCoeff v := by
  classical
  rw [vertexClusteringCoeff_def, vertexClusteringCoeff_def,
    triangleCountAt_eq_two_mul_vertexTriangleCount,
    triangleCountAt_eq_two_mul_vertexTriangleCount, isoVertexTriangleCountEq e v, e.degree_eq v]
/-- Mapping `activeVertexFinset G f` along `e : G ≃g H` yields `activeVertexFinset H f`. -/
theorem isoActiveVertexFinsetMap (e : G ≃g H) (f : ℝ → ℝ) :
    (activeVertexFinset G f).map e.toEquiv.toEmbedding = activeVertexFinset H f := by
  ext w; simp only [Finset.mem_map, mem_activeVertexFinset, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨v, hv, he⟩ ↦ he ▸ by simpa [isoVertexClusteringCoeffEq e v] using hv,
    fun hw ↦ ⟨e.symm w, by
      simpa [← isoVertexClusteringCoeffEq e (e.symm w), e.apply_symm_apply] using hw,
      e.apply_symm_apply w⟩⟩

end IsoPreservation

/-! ### 3. Growing Graph Carrier on `V₀ ⊕ ℕ` and Deterministic Step Evolution -/

section GrowingGraph

/-- The `1`-indexed vertex finset `V_n` on `V₀ ⊕ ℕ` containing `V₀` and `0, ..., n - 2`. -/
@[expose]
def caVertexFinset (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) : Finset (V₀ ⊕ ℕ) :=
  Finset.univ.map Function.Embedding.inl ∪ (Finset.range (n - 1)).map Function.Embedding.inr
theorem caVertexFinset_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    caVertexFinset V₀ n =
      Finset.univ.map Function.Embedding.inl ∪ (Finset.range (n - 1)).map Function.Embedding.inr :=
  rfl
@[simp, grind =] theorem mem_caVertexFinset {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {n : ℕ}
    {x : V₀ ⊕ ℕ} :
    x ∈ caVertexFinset V₀ n ↔ (∃ a : V₀, x = Sum.inl a) ∨ (∃ k < n - 1, x = Sum.inr k) := by
  simp only [caVertexFinset_def, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.inl_apply, Finset.mem_range, Function.Embedding.inr_apply]
  exact or_congr ⟨fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
/-- Every initial vertex `Sum.inl a` belongs to `caVertexFinset V₀ n`. -/
theorem inl_mem_caVertexFinset {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (a : V₀) : Sum.inl a ∈ caVertexFinset V₀ n := by simp
/-- An appended vertex `Sum.inr k` belongs to `caVertexFinset V₀ n` iff `k < n - 1`. -/
theorem inr_mem_caVertexFinset {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n k : ℕ) :
    Sum.inr k ∈ caVertexFinset V₀ n ↔ k < n - 1 := by simp
@[simp] theorem card_caVertexFinset_one (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] :
    (caVertexFinset V₀ 1).card = Fintype.card V₀ := by simp [caVertexFinset_def]
/-- The newly arriving vertex `Sum.inr (n - 1)` does not belong to `caVertexFinset V₀ n`. -/
theorem inr_pred_notMem_caVertexFinset (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    Sum.inr (n - 1) ∉ caVertexFinset V₀ n := by simp
/-- Step decomposition `caVertexFinset V₀ (n + 1) = insert (Sum.inr (n - 1)) (caVertexFinset V₀ n)`.
-/
theorem caVertexFinset_succ {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {n : ℕ} (hn : 1 ≤ n) :
    caVertexFinset V₀ (n + 1) = insert (Sum.inr (n - 1)) (caVertexFinset V₀ n) := by
  ext x; simp only [mem_caVertexFinset, Finset.mem_insert]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < n - 1 + 1 by omega) with hlt | rfl
      · exact Or.inr (Or.inr ⟨k, hlt, rfl⟩)
      · exact Or.inl rfl
  · rintro (rfl | ⟨a, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨n - 1, by omega, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨k, by omega, rfl⟩
/-- `caVertexFinset V₀ n` is a subset of `caVertexFinset V₀ (n + 1)`. -/
theorem caVertexFinset_subset_succ (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    caVertexFinset V₀ n ⊆ caVertexFinset V₀ (n + 1) := fun _ hx ↦ by
  rw [mem_caVertexFinset] at hx ⊢
  rcases hx with ⟨a, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨k, by omega, rfl⟩
/-- Vertex-count identity `#V_n = #V_1 + n - 1` for `1 ≤ n`. -/
theorem card_caVertexFinset {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {n : ℕ} (hn : 1 ≤ n) :
    (caVertexFinset V₀ n).card = (caVertexFinset V₀ 1).card + n - 1 := by
  have hdisj : Disjoint (Finset.univ.map (Function.Embedding.inl : V₀ ↪ V₀ ⊕ ℕ))
      ((Finset.range (n - 1)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Finset.mem_range, Function.Embedding.inr_apply] at h1 h2
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, _, h2⟩; cases (h1.trans h2.symm)
  rw [caVertexFinset_def, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_range, card_caVertexFinset_one]; omega

/-- Support predicate asserting that all edges of `G` lie inside `S`. -/
@[expose] def IsSupportedOn {α : Type*} (S : Finset α) (G : SimpleGraph α) : Prop :=
  ∀ ⦃u v : α⦄, G.Adj u v → u ∈ S ∧ v ∈ S
theorem isSupportedOn_def {α : Type*} (S : Finset α) (G : SimpleGraph α) :
    IsSupportedOn S G = (∀ ⦃u v : α⦄, G.Adj u v → u ∈ S ∧ v ∈ S) := rfl
@[simp, grind =] theorem isSupportedOn_iff {α : Type*} {S : Finset α} {G : SimpleGraph α} :
    IsSupportedOn S G ↔ ∀ ⦃u v : α⦄, G.Adj u v → u ∈ S ∧ v ∈ S := Iff.rfl

/-- Induced simple graph on the finite subtype `↥S`. -/
@[expose] def induceFinset {α : Type*} (G : SimpleGraph α) (S : Finset α) : SimpleGraph ↥S :=
  G.induce (S : Set α)
theorem induceFinset_def {α : Type*} (G : SimpleGraph α) (S : Finset α) :
    induceFinset G S = G.induce (S : Set α) := rfl
@[simp, grind =] theorem induceFinset_adj {α : Type*} {G : SimpleGraph α} {S : Finset α}
    {x y : ↥S} : (induceFinset G S).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl
/-- Decidable adjacency on `induceFinset G S` inherited from `[DecidableRel G.Adj]`. -/
instance instDecidableRelInduceFinsetAdj {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) : DecidableRel (induceFinset G S).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Equivalence between graphs supported on `S` and simple graphs on `↥S`. -/
@[expose] def supportedEquivInduce {α : Type*} (S : Finset α) :
    {G : SimpleGraph α // IsSupportedOn S G} ≃ SimpleGraph ↥S where
  toFun G := induceFinset G.1 S
  invFun H := ⟨H.spanningCoe, fun _ _ ⟨_, u', v', _, hu, hv⟩ ↦ ⟨hu ▸ u'.2, hv ▸ v'.2⟩⟩
  left_inv G := Subtype.ext (G.1.spanningCoe_induce_eq_self.mpr
    fun _ ⟨_, hadj⟩ ↦ (G.2 hadj).1)
  right_inv _ := induce_spanningCoe
@[simp] theorem supportedEquivInduce_apply {α : Type*} (S : Finset α)
    (G : {G : SimpleGraph α // IsSupportedOn S G}) :
    supportedEquivInduce S G = induceFinset G.1 S := rfl
@[simp] theorem supportedEquivInduce_symm_apply {α : Type*} (S : Finset α) (H : SimpleGraph ↥S) :
    ((supportedEquivInduce S).symm H).1 = H.spanningCoe := rfl
/-- Simple graphs on `α` supported on a finset `S` form a `Finite` subtype. -/
@[expose] instance instFiniteSupportedGraph {α : Type*} (S : Finset α) :
    Finite {G : SimpleGraph α // IsSupportedOn S G} :=
  Finite.of_equiv _ (supportedEquivInduce S).symm

/-- Edges of `G` with both endpoints in `S`. -/
@[expose]
def supportedEdgeFinset {α : Type*} [DecidableEq α] (S : Finset α) (G : SimpleGraph α)
    [DecidableRel G.Adj] : Finset (Sym2 α) := (completeEdgeFinset S).filter (· ∈ G.edgeSet)
theorem supportedEdgeFinset_def {α : Type*} [DecidableEq α] (S : Finset α) (G : SimpleGraph α)
    [DecidableRel G.Adj] :
    supportedEdgeFinset S G = (completeEdgeFinset S).filter (· ∈ G.edgeSet) := rfl
@[simp, grind =] theorem mem_supportedEdgeFinset {α : Type*} [DecidableEq α] {S : Finset α}
    {G : SimpleGraph α} [DecidableRel G.Adj] {e : Sym2 α} :
    e ∈ supportedEdgeFinset S G ↔ (∀ a ∈ e, a ∈ S) ∧ e ∈ G.edgeSet := by
  simp only [supportedEdgeFinset_def, Finset.mem_filter, mem_completeEdgeFinset]
  exact ⟨fun ⟨⟨hS, _⟩, hG⟩ ↦ ⟨hS, hG⟩, fun ⟨hS, hG⟩ ↦ ⟨⟨hS, G.not_isDiag_of_mem_edgeSet hG⟩, hG⟩⟩
/-- Pair-membership characterization for `supportedEdgeFinset S G`. -/
theorem mk_mem_supportedEdgeFinset {α : Type*} [DecidableEq α] {S : Finset α}
    {G : SimpleGraph α} [DecidableRel G.Adj] {u v : α} :
    s(u, v) ∈ supportedEdgeFinset S G ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  simp [mem_supportedEdgeFinset, Sym2.mem_iff, forall_eq_or_imp, and_assoc]
/-- `(supportedEdgeFinset S G).card` equals the edge count of `induceFinset G S`. -/
theorem card_supportedEdgeFinset_eq_card_edgeFinset_induceFinset {α : Type*} [DecidableEq α]
    (S : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj] :
    (supportedEdgeFinset S G).card = (induceFinset G S).edgeFinset.card := by
  have heq : supportedEdgeFinset S G =
      (induceFinset G S).edgeFinset.map (Function.Embedding.subtype (· ∈ (S : Set α))).sym2Map := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mk_mem_supportedEdgeFinset, Finset.mem_map, mem_edgeFinset,
        Function.Embedding.sym2Map_apply]
      refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩, fun ⟨e', he', heq⟩ ↦ ?_⟩
      induction e' using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, induceFinset_adj] at he'
        rcases Sym2.eq_iff.mp (by simpa using heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a.2, b.2, he'⟩
        · exact ⟨b.2, a.2, he'.symm⟩
  rw [heq, Finset.card_map]

/-- Active vertices `Ṽ_n` of `G` at time `n` with respect to `f`. -/
@[expose]
noncomputable def caActiveVertices (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] : Finset (V₀ ⊕ ℕ) :=
  (activeVertexFinset (induceFinset G (caVertexFinset V₀ n)) f).map (Function.Embedding.subtype _)
theorem caActiveVertices_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] : caActiveVertices V₀ f n G =
    (activeVertexFinset (induceFinset G (caVertexFinset V₀ n)) f).map
      (Function.Embedding.subtype _) := rfl
@[simp, grind =] theorem mem_caActiveVertices {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {f : ℝ → ℝ} {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj] {v : V₀ ⊕ ℕ} :
    v ∈ caActiveVertices V₀ f n G ↔ ∃ hv : v ∈ caVertexFinset V₀ n,
      ⟨v, hv⟩ ∈ activeVertexFinset (induceFinset G (caVertexFinset V₀ n)) f := by
  simp only [caActiveVertices_def, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, ha, hm, heq⟩ ↦ ⟨heq ▸ ha, by subst heq; exact hm⟩, fun ⟨hv, hm⟩ ↦ ⟨v, hv, hm, rfl⟩⟩
/-- Every active vertex at time `n` belongs to `caVertexFinset V₀ n`. -/
theorem caActiveVertices_subset_caVertexFinset (V₀ : Type*) [Fintype V₀] [DecidableEq V₀]
    (f : ℝ → ℝ) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    caActiveVertices V₀ f n G ⊆ caVertexFinset V₀ n := fun _ hv ↦ (mem_caActiveVertices.mp hv).1

/-- Active complete edges `Ẽ_n` at time `n`. -/
@[expose]
noncomputable def caActiveCompleteEdges (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ)
    (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] : Finset (Sym2 (V₀ ⊕ ℕ)) :=
  completeEdgeFinset (caActiveVertices V₀ f n G)
theorem caActiveCompleteEdges_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    caActiveCompleteEdges V₀ f n G = completeEdgeFinset (caActiveVertices V₀ f n G) := rfl

/-- All possible unordered pairs `\mathcal{E}_n` at time `n`. -/
@[expose]
def caCompleteEdges (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) : Finset (Sym2 (V₀ ⊕ ℕ)) :=
  completeEdgeFinset (caVertexFinset V₀ n)
theorem caCompleteEdges_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    caCompleteEdges V₀ n = completeEdgeFinset (caVertexFinset V₀ n) := rfl

/-- Total triangle count `Δ_n` of `G` restricted to `caVertexFinset V₀ n`. -/
@[expose]
def caTriangleCount (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    [DecidableRel G.Adj] : ℕ := ((induceFinset G (caVertexFinset V₀ n)).cliqueFinset 3).card
theorem caTriangleCount_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    caTriangleCount V₀ n G = ((induceFinset G (caVertexFinset V₀ n)).cliqueFinset 3).card := rfl

/-- Active-vertex triangle-sum identity `Δ_n = (1 / 3) ∑_{v ∈ Ṽ_n} Δ_{v, n}` at time `n`. -/
theorem caTriangleCount_eq_one_third_sum_active {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {f : ℝ → ℝ}
    (hf : IsZeroAtZeroPosOnIoc f) :
    (caTriangleCount V₀ n G : ℝ) =
      (1 / 3 : ℝ) * ∑ v ∈ activeVertexFinset (induceFinset G (caVertexFinset V₀ n)) f,
        (vertexTriangleCount (induceFinset G (caVertexFinset V₀ n)) v : ℝ) :=
  card_cliqueFinset_three_eq_one_third_sum_active (induceFinset G (caVertexFinset V₀ n)) hf

private lemma caTriangleCount_eq_powersetCard {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] : caTriangleCount V₀ n G =
      (((caVertexFinset V₀ n).powersetCard 3).filter
        (fun s : Finset (V₀ ⊕ ℕ) ↦ G.IsClique s)).card := by
  classical
  rw [caTriangleCount_def, ← Finset.card_map ⟨Finset.map (Function.Embedding.subtype _),
    Finset.map_injective _⟩]
  congr 1; ext s; simp only [Finset.mem_map, mem_cliqueFinset_iff, isNClique_iff,
    Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun ⟨t, ⟨hcl, hcard⟩, he⟩ ↦ he ▸ ⟨⟨Finset.map_subtype_subset t,
    by rw [Finset.card_map, hcard]⟩, fun a ha b hb hab ↦ ?_⟩,
    fun ⟨⟨hsub, hcard⟩, hcl⟩ ↦ ⟨s.subtype (· ∈ caVertexFinset V₀ n), ⟨fun a ha b hb hab ↦
      hcl (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) fun h ↦ hab (Subtype.ext h),
      by rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ hx ↦ hsub hx), hcard]⟩,
      Finset.subtype_map_of_mem (fun _ hx ↦ hsub hx)⟩⟩
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
    Subtype.exists] at ha hb
  rcases ha with ⟨a, ha, hat, rfl⟩; rcases hb with ⟨b, hb, hbt, rfl⟩
  exact hcl hat hbt fun h ↦ hab (congrArg Subtype.val h)

/-- Under `IsZeroAtZeroPosOnIoc f`, `v ∈ caActiveVertices V₀ f n G` iff `v` lies in a `3`-clique
inside `caVertexFinset V₀ n`. -/
theorem mem_caActiveVertices_iff_exists_triangle {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] {v : V₀ ⊕ ℕ} : v ∈ caActiveVertices V₀ f n G ↔
      ∃ s : Finset (V₀ ⊕ ℕ), s ⊆ caVertexFinset V₀ n ∧ s.card = 3 ∧ G.IsClique s ∧ v ∈ s := by
  let H := induceFinset G (caVertexFinset V₀ n)
  refine ⟨fun hv ↦ ?_, fun ⟨s, hsub, hcard, hcl, hvs⟩ ↦ ?_⟩
  · obtain ⟨hvn, hmem⟩ := mem_caActiveVertices.mp hv
    rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos H hf, Finset.mem_filter] at hmem
    obtain ⟨s, hs, hvs⟩ := (vertexTriangleCount_pos_iff H ⟨v, hvn⟩).mp hmem.2
    have hcl := mem_cliqueFinset_iff.mp hs
    refine ⟨s.map (Function.Embedding.subtype _), Finset.map_subtype_subset _,
      by rw [Finset.card_map, hcl.card_eq], fun a ha b hb hab ↦ ?_,
      Finset.mem_map.mpr ⟨⟨v, hvn⟩, hvs, rfl⟩⟩
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
      Subtype.exists] at ha hb
    rcases ha with ⟨a, ha, has, rfl⟩; rcases hb with ⟨b, hb, hbs, rfl⟩
    exact hcl.isClique has hbs fun h ↦ hab (congrArg Subtype.val h)
  · have hvn : v ∈ caVertexFinset V₀ n := hsub hvs
    refine mem_caActiveVertices.mpr ⟨hvn, ?_⟩
    rw [activeVertexFinset_eq_filter_vertexTriangleCount_pos H hf, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (vertexTriangleCount_pos_iff H ⟨v, hvn⟩).mpr
      ⟨s.subtype (· ∈ caVertexFinset V₀ n), mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦
        hcl (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) fun h ↦ hab (Subtype.ext h),
        by rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ hx ↦ hsub hx), hcard]⟩,
        by simpa using hvs⟩⟩

/-- Active Handshaking bound `#Ṽ_n - 1 < #(Ẽ_n ∩ E_n)` at time `n`. -/
theorem card_caActiveVertices_sub_one_lt_inter {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    [DecidableRel G.Adj] (hne : (caActiveVertices V₀ f n G).Nonempty) :
    (caActiveVertices V₀ f n G).card - 1 <
      (caActiveCompleteEdges V₀ f n G ∩ supportedEdgeFinset (caVertexFinset V₀ n) G).card := by
  let H := induceFinset G (caVertexFinset V₀ n)
  let emb : ↥(caVertexFinset V₀ n) ↪ V₀ ⊕ ℕ := Function.Embedding.subtype _
  obtain ⟨v, hv⟩ := hne
  have hlt := card_activeVertexFinset_sub_one_lt_card_inter_edgeFinset H hf
    ⟨⟨v, (mem_caActiveVertices.mp hv).1⟩, (mem_caActiveVertices.mp hv).2⟩
  have hcardV : (caActiveVertices V₀ f n G).card = (activeVertexFinset H f).card := by
    rw [caActiveVertices_def, Finset.card_map]
  have him : (completeEdgeFinset (activeVertexFinset H f) ∩ H.edgeFinset).map emb.sym2Map =
      caActiveCompleteEdges V₀ f n G ∩ supportedEdgeFinset (caVertexFinset V₀ n) G := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_map, Finset.mem_inter, mk_mem_completeEdgeFinset, mem_edgeFinset,
        Function.Embedding.sym2Map_apply, caActiveCompleteEdges_def, mk_mem_supportedEdgeFinset,
        mem_caActiveVertices]
      refine ⟨?_, ?_⟩
      · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ a b =>
          simp only [mk_mem_completeEdgeFinset, mem_edgeSet] at he'
          rcases he' with ⟨⟨ha, hb, hab⟩, hadj⟩; rcases a with ⟨a, haV⟩; rcases b with ⟨b, hbV⟩
          rcases Sym2.eq_iff.mp (by simpa using heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨⟨haV, ha⟩, ⟨hbV, hb⟩, fun h ↦ hab (Subtype.ext h)⟩, haV, hbV, hadj⟩
          · exact ⟨⟨⟨hbV, hb⟩, ⟨haV, ha⟩, fun h ↦ hab (Subtype.ext h).symm⟩, hbV, haV, hadj.symm⟩
      · rintro ⟨⟨⟨hu, hua⟩, ⟨hv, hva⟩, huv⟩, _, _, hadj⟩
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ⟨?_, ?_⟩, rfl⟩
        · exact mk_mem_completeEdgeFinset.mpr ⟨hua, hva, fun h ↦ huv (congrArg Subtype.val h)⟩
        · rw [mem_edgeSet, induceFinset_adj]; exact hadj
  rw [← Finset.card_map emb.sym2Map, him] at hlt; omega

/-- Lift initial finite graph `G₁ : SimpleGraph V₀` to `SimpleGraph (V₀ ⊕ ℕ)`. -/
@[expose] def liftInitialGraph {V₀ : Type*} (G₁ : SimpleGraph V₀) : SimpleGraph (V₀ ⊕ ℕ) :=
  G₁.map Function.Embedding.inl
theorem liftInitialGraph_def {V₀ : Type*} (G₁ : SimpleGraph V₀) :
    liftInitialGraph G₁ = G₁.map Function.Embedding.inl := rfl
@[simp, grind =] theorem liftInitialGraph_adj {V₀ : Type*} {G₁ : SimpleGraph V₀} {u v : V₀ ⊕ ℕ} :
    (liftInitialGraph G₁).Adj u v ↔ ∃ a b : V₀, G₁.Adj a b ∧ Sum.inl a = u ∧ Sum.inl b = v := by
  simp [liftInitialGraph_def]
/-- Decidable adjacency on `liftInitialGraph G₁` inherited from `[DecidableRel G₁.Adj]`. -/
instance instDecidableRelLiftInitialGraphAdj {V₀ : Type*} (G₁ : SimpleGraph V₀)
    [DecidableRel G₁.Adj] : DecidableRel (liftInitialGraph G₁).Adj
  | Sum.inl a, Sum.inl b => decidable_of_iff (G₁.Adj a b) (by simp)
  | Sum.inl _, Sum.inr _ => isFalse (by simp)
  | Sum.inr _, Sum.inl _ => isFalse (by simp)
  | Sum.inr _, Sum.inr _ => isFalse (by simp)
/-- `liftInitialGraph G₁` is supported on `caVertexFinset V₀ 1`. -/
theorem isSupportedOn_liftInitialGraph {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (G₁ : SimpleGraph V₀) : IsSupportedOn (caVertexFinset V₀ 1) (liftInitialGraph G₁) := by
  intro _ _ huv; obtain ⟨a, b, _, rfl, rfl⟩ := liftInitialGraph_adj.mp huv
  exact ⟨inl_mem_caVertexFinset 1 a, inl_mem_caVertexFinset 1 b⟩

/-- Canonical isomorphism `G₁ ≃g induceFinset (liftInitialGraph G₁) (caVertexFinset V₀ 1)`. -/
@[expose]
def inlGraphIso {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (G₁ : SimpleGraph V₀) :
    G₁ ≃g induceFinset (liftInitialGraph G₁) (caVertexFinset V₀ 1) where
  toFun a := ⟨Sum.inl a, inl_mem_caVertexFinset 1 a⟩
  invFun x := match x with | ⟨Sum.inl a, _⟩ => a | ⟨Sum.inr _, hk⟩ => False.elim (by simp at hk)
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨x, hk⟩; rcases x with a | k
    · rfl
    · exact False.elim (by simp at hk)
  map_rel_iff' := fun {a b} ↦ by simp

section LiftStats
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

/-- At `n = 1`, `liftInitialGraph G₁` has `G₁.edgeFinset.card` supported edges. -/
theorem card_supportedEdgeFinset_liftInitialGraph (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj] :
    (supportedEdgeFinset (caVertexFinset V₀ 1) (liftInitialGraph G₁)).card =
      G₁.edgeFinset.card := by
  rw [card_supportedEdgeFinset_eq_card_edgeFinset_induceFinset, (inlGraphIso G₁).card_edgeFinset_eq]
/-- At `n = 1`, `caTriangleCount` of `liftInitialGraph G₁` equals `(G₁.cliqueFinset 3).card`. -/
theorem caTriangleCount_liftInitialGraph (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj] :
    caTriangleCount V₀ 1 (liftInitialGraph G₁) = (G₁.cliqueFinset 3).card := by
  rw [caTriangleCount_def, isoCardCliqueFinsetEq (inlGraphIso G₁) 3]
/-- At `n = 1`, `caActiveVertices` of `liftInitialGraph G₁` is the `Sum.inl` image of
`activeVertexFinset G₁ f`. -/
theorem caActiveVertices_liftInitialGraph (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (f : ℝ → ℝ) : caActiveVertices V₀ f 1 (liftInitialGraph G₁) =
      (activeVertexFinset G₁ f).map Function.Embedding.inl := by
  rw [caActiveVertices_def, ← isoActiveVertexFinsetMap (inlGraphIso G₁) f, Finset.map_map]
  ext x; simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, Function.Embedding.coe_subtype, Function.Embedding.inl_apply]
  have h1 : ∀ a : V₀, (inlGraphIso G₁ a).1 = Sum.inl a := fun _ ↦ rfl
  simp_rw [h1]
/-- At `n = 1`, `liftInitialGraph G₁` has `(activeVertexFinset G₁ f).card` active vertices. -/
theorem card_caActiveVertices_liftInitialGraph (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (f : ℝ → ℝ) :
    (caActiveVertices V₀ f 1 (liftInitialGraph G₁)).card = (activeVertexFinset G₁ f).card := by
  rw [caActiveVertices_liftInitialGraph, Finset.card_map]
/-- At `n = 1`, `liftInitialGraph G₁` preserves the active-edge count of `G₁`. -/
theorem card_inter_caActiveCompleteEdges_liftInitialGraph (G₁ : SimpleGraph V₀)
    [DecidableRel G₁.Adj] (f : ℝ → ℝ) :
    (caActiveCompleteEdges V₀ f 1 (liftInitialGraph G₁) ∩
        supportedEdgeFinset (caVertexFinset V₀ 1) (liftInitialGraph G₁)).card =
      (completeEdgeFinset (activeVertexFinset G₁ f) ∩ G₁.edgeFinset).card := by
  have him : (completeEdgeFinset (activeVertexFinset G₁ f) ∩ G₁.edgeFinset).map
        Function.Embedding.inl.sym2Map =
      caActiveCompleteEdges V₀ f 1 (liftInitialGraph G₁) ∩
        supportedEdgeFinset (caVertexFinset V₀ 1) (liftInitialGraph G₁) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_map, Finset.mem_inter, mk_mem_completeEdgeFinset, mem_edgeFinset,
        Function.Embedding.sym2Map_apply, caActiveCompleteEdges_def,
        caActiveVertices_liftInitialGraph, mk_mem_supportedEdgeFinset, liftInitialGraph_adj]
      constructor
      · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ x y =>
          simp only [mk_mem_completeEdgeFinset, mem_edgeSet] at he'
          rcases he' with ⟨⟨hx, hy, hxy⟩, hadj⟩
          rcases Sym2.eq_iff.mp (by simpa using heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, by simp [hxy]⟩, inl_mem_caVertexFinset 1 x,
              inl_mem_caVertexFinset 1 y, x, y, hadj, rfl, rfl⟩
          · exact ⟨⟨⟨y, hy, rfl⟩, ⟨x, hx, rfl⟩, by simp [hxy.symm]⟩, inl_mem_caVertexFinset 1 y,
              inl_mem_caVertexFinset 1 x, y, x, hadj.symm, rfl, rfl⟩
      · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, _⟩, _, _, c, d, hcd, hc, hd⟩
        cases hc; cases hd
        exact ⟨s(a, b), ⟨mk_mem_completeEdgeFinset.mpr ⟨ha, hb, hcd.ne⟩, by simpa using hcd⟩, rfl⟩
  rw [← him, Finset.card_map]

end LiftStats

/-- Deterministic step appending `Sum.inr (n - 1)` connected to every vertex in `chosen`. -/
@[expose] def caAppendStep {V₀ : Type*} (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    (chosen : Finset (V₀ ⊕ ℕ)) : SimpleGraph (V₀ ⊕ ℕ) where
  Adj u v := G.Adj u v ∨ (u = Sum.inr (n - 1) ∧ v ∈ chosen ∧ v ≠ Sum.inr (n - 1)) ∨
    (v = Sum.inr (n - 1) ∧ u ∈ chosen ∧ u ≠ Sum.inr (n - 1))
  symm.symm _ _ h := by rcases h with h | h | h <;> tauto
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _)
    (Or.elim · (fun a ↦ a.2.2 a.1) (fun a ↦ a.2.2 a.1))⟩
theorem caAppendStep_def {V₀ : Type*} (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    (chosen : Finset (V₀ ⊕ ℕ)) : caAppendStep n G chosen =
    { Adj := fun u v ↦ G.Adj u v ∨ (u = Sum.inr (n - 1) ∧ v ∈ chosen ∧ v ≠ Sum.inr (n - 1)) ∨
        (v = Sum.inr (n - 1) ∧ u ∈ chosen ∧ u ≠ Sum.inr (n - 1))
      symm.symm := fun _ _ h ↦ by rcases h with h | h | h <;> tauto
      loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _)
        (Or.elim · (fun a ↦ a.2.2 a.1) (fun a ↦ a.2.2 a.1))⟩ } := rfl
@[simp, grind =] theorem caAppendStep_adj {V₀ : Type*} {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)}
    {chosen : Finset (V₀ ⊕ ℕ)} {u v : V₀ ⊕ ℕ} :
    (caAppendStep n G chosen).Adj u v ↔ G.Adj u v ∨
      (u = Sum.inr (n - 1) ∧ v ∈ chosen ∧ v ≠ Sum.inr (n - 1)) ∨
      (v = Sum.inr (n - 1) ∧ u ∈ chosen ∧ u ≠ Sum.inr (n - 1)) := Iff.rfl
/-- Decidable adjacency on `caAppendStep n G chosen` inherited from `[DecidableRel G.Adj]`. -/
instance instDecidableRelCaAppendStepAdj {V₀ : Type*} [DecidableEq V₀] (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] (chosen : Finset (V₀ ⊕ ℕ)) :
    DecidableRel (caAppendStep n G chosen).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))
/-- Away from the newly appended vertex `Sum.inr (n - 1)`, `caAppendStep` preserves adjacency. -/
theorem caAppendStep_adj_of_ne {V₀ : Type*} {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)}
    {chosen : Finset (V₀ ⊕ ℕ)} {u v : V₀ ⊕ ℕ}
    (hu : u ≠ Sum.inr (n - 1)) (hv : v ≠ Sum.inr (n - 1)) :
    (caAppendStep n G chosen).Adj u v ↔ G.Adj u v := by simp [hu, hv]

section AppendStepProps
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

/-- If `G` and `chosen` lie in `caVertexFinset V₀ n`, `caAppendStep n G chosen` is supported on
`caVertexFinset V₀ (n + 1)`. -/
theorem isSupportedOn_caAppendStep {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {chosen : Finset (V₀ ⊕ ℕ)}
    (hchosen : chosen ⊆ caVertexFinset V₀ n) :
    IsSupportedOn (caVertexFinset V₀ (n + 1)) (caAppendStep n G chosen) := by
  intro u v huv; rw [caVertexFinset_succ hn]
  rcases caAppendStep_adj.mp huv with hadj | ⟨rfl, hv, _⟩ | ⟨rfl, hu, _⟩
  · exact ⟨Finset.mem_insert_of_mem (hG hadj).1, Finset.mem_insert_of_mem (hG hadj).2⟩
  · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hchosen hv)⟩
  · exact ⟨Finset.mem_insert_of_mem (hchosen hu), Finset.mem_insert_self _ _⟩

/-- Appending `Sum.inr (n - 1)` connected to `chosen ⊆ caVertexFinset V₀ n` adds `chosen.card`
supported edges. -/
theorem card_supportedEdgeFinset_caAppendStep {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G)
    {chosen : Finset (V₀ ⊕ ℕ)} (hchosen : chosen ⊆ caVertexFinset V₀ n) :
    (supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G chosen)).card =
      (supportedEdgeFinset (caVertexFinset V₀ n) G).card + chosen.card := by
  let w : V₀ ⊕ ℕ := Sum.inr (n - 1)
  have hw : w ∉ caVertexFinset V₀ n := inr_pred_notMem_caVertexFinset V₀ n
  have hsplit : supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G chosen) =
      supportedEdgeFinset (caVertexFinset V₀ n) G ∪ chosen.image (fun v ↦ s(w, v)) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mk_mem_supportedEdgeFinset, caVertexFinset_succ hn, caAppendStep_adj,
        Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h with hadjG | ⟨huw, hvc, _⟩ | ⟨hvw, huc, _⟩
        · exact Or.inl ⟨(hG hadjG).1, (hG hadjG).2, hadjG⟩
        · exact Or.inr ⟨v, hvc, by rw [huw]⟩
        · exact Or.inr ⟨u, huc, by rw [hvw, Sym2.eq_swap]⟩
      · rcases h with ⟨hu, hv, hadjG⟩ | ⟨x, hx, heq⟩
        · exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, Or.inl hadjG⟩
        · have hxw : x ≠ w := fun h ↦ hw (h ▸ hchosen hx)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hchosen hx),
              Or.inr (Or.inl ⟨rfl, hx, hxw⟩)⟩
          · exact ⟨Finset.mem_insert_of_mem (hchosen hx), Finset.mem_insert_self _ _,
              Or.inr (Or.inr ⟨rfl, hx, hxw⟩)⟩
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ heG henew ↦ by
      rcases Finset.mem_image.mp henew with ⟨x, _, rfl⟩
      exact hw (mk_mem_supportedEdgeFinset.mp heG).1),
    Finset.card_image_of_injective _ fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, h2⟩
      · exact h'
      · exact h2.trans h1]

/-- Deterministic edge-count formula `#E_n = #E_1 + m * (n - 1)` along any `m`-edge CA
trajectory. -/
theorem card_supportedEdgeFinset_ca_trajectory (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj] (m : ℕ)
    (G : ℕ → SimpleGraph (V₀ ⊕ ℕ)) [∀ k, DecidableRel (G k).Adj] (chosen : ℕ → Finset (V₀ ⊕ ℕ))
    (h1 : G 1 = liftInitialGraph G₁)
    (hstep : ∀ k, 1 ≤ k → G (k + 1) = caAppendStep k (G k) (chosen k))
    (hchosen : ∀ k, 1 ≤ k → chosen k ⊆ caVertexFinset V₀ k ∧ (chosen k).card = m)
    {n : ℕ} (hn : 1 ≤ n) :
    (supportedEdgeFinset (caVertexFinset V₀ n) (G n)).card = G₁.edgeFinset.card + m * (n - 1) := by
  have hcongr : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
      (iB : DecidableRel B.Adj) (S : Finset (V₀ ⊕ ℕ)),
      (@supportedEdgeFinset _ _ S A iA).card = (@supportedEdgeFinset _ _ S B iB).card := by
    intro A B h _ _ S; subst h
    exact congrArg (fun i ↦ (@supportedEdgeFinset _ _ S _ i).card) (Subsingleton.elim _ _)
  have hsupp : ∀ k, 1 ≤ k → IsSupportedOn (caVertexFinset V₀ k) (G k) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [h1]; exact isSupportedOn_liftInitialGraph G₁
    | succ k hk ih => rw [hstep k hk]; exact isSupportedOn_caAppendStep hk ih (hchosen k hk).1
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hcongr (G 1) _ h1 _ inferInstance (caVertexFinset V₀ 1),
      card_supportedEdgeFinset_liftInitialGraph]; simp
  | succ k hk ih =>
    rw [hcongr (G (k + 1)) _ (hstep k hk) _ inferInstance (caVertexFinset V₀ (k + 1)),
      card_supportedEdgeFinset_caAppendStep hk (hsupp k hk) (hchosen k hk).1, ih, (hchosen k hk).2,
      show m * (k + 1 - 1) = m * (k - 1) + m by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.mul_succ]]
    omega

/-- Active-vertex monotonicity `Ṽ_n ⊆ Ṽ_{n + 1}` under `IsZeroAtZeroPosOnIoc f`. -/
theorem caActiveVertices_subset_caAppendStep {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] (chosen : Finset (V₀ ⊕ ℕ)) :
    caActiveVertices V₀ f n G ⊆ caActiveVertices V₀ f (n + 1) (caAppendStep n G chosen) := by
  intro v hv
  obtain ⟨s, hsub, hcard, hcl, hvs⟩ := (mem_caActiveVertices_iff_exists_triangle hf).mp hv
  exact (mem_caActiveVertices_iff_exists_triangle hf).mpr
    ⟨s, hsub.trans (caVertexFinset_subset_succ V₀ n), hcard,
      hcl.mono (show G ≤ caAppendStep n G chosen from fun _ _ h ↦ Or.inl h), hvs⟩

private lemma isClique_caAppendStep_pair_iff {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ}
    (hu : u ∈ caVertexFinset V₀ n) (hv : v ∈ caVertexFinset V₀ n) (huv : u ≠ v)
    {s : Finset (V₀ ⊕ ℕ)} :
    (s ⊆ caVertexFinset V₀ (n + 1) ∧ s.card = 3 ∧ (caAppendStep n G {u, v}).IsClique s) ↔
      (s ⊆ caVertexFinset V₀ n ∧ s.card = 3 ∧ G.IsClique s) ∨
        (G.Adj u v ∧ s = {Sum.inr (n - 1), u, v}) := by
  let w : V₀ ⊕ ℕ := Sum.inr (n - 1)
  have hw : w ∉ caVertexFinset V₀ n := inr_pred_notMem_caVertexFinset V₀ n
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu); have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
  refine ⟨fun ⟨hsub, hcard, hcl⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hws : w ∈ s
    · refine Or.inr ?_
      obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hws, hcard])
      have ha_er : a ∈ s.erase w := by rw [her]; simp
      have hb_er : b ∈ s.erase w := by rw [her]; simp
      have hmp : ∀ {z}, z ∈ s.erase w → z ∈ ({u, v} : Finset _) := fun {z} hz ↦ by
        have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
        rcases caAppendStep_adj.mp (hcl hws (Finset.mem_of_mem_erase hz) hzw.symm) with h | h | h
        · exact (hw (hG h).1).elim
        · exact h.2.1
        · exact (hzw h.1).elim
      have habG : G.Adj a b := (caAppendStep_adj_of_ne (Finset.mem_erase.mp ha_er).1
        (Finset.mem_erase.mp hb_er).1).mp
        (hcl (Finset.mem_of_mem_erase ha_er) (Finset.mem_of_mem_erase hb_er) hab)
      have ha_pair := hmp ha_er; have hb_pair := hmp hb_er
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_pair hb_pair
      have hs_eq : s = insert w {a, b} := by rw [← her, Finset.insert_erase hws]
      rcases ha_pair with h1 | h1 <;> rcases hb_pair with h2 | h2
      · exact (hab (h1.trans h2.symm)).elim
      · exact ⟨h1 ▸ h2 ▸ habG, by rw [hs_eq, h1, h2]⟩
      · exact ⟨h1 ▸ h2 ▸ habG.symm, by rw [hs_eq, h1, h2, Finset.pair_comm v u]⟩
      · exact (hab (h1.trans h2.symm)).elim
    · have hne : ∀ {x : V₀ ⊕ ℕ}, x ∈ (s : Set (V₀ ⊕ ℕ)) → x ≠ Sum.inr (n - 1) :=
        fun {x} hx h ↦ hws (by subst h; exact Finset.mem_coe.mp hx)
      refine Or.inl ⟨fun x hxs ↦ ?_, hcard, fun x hx y hy hxy ↦
        (caAppendStep_adj_of_ne (hne hx) (hne hy)).mp (hcl hx hy hxy)⟩
      have hmem : x ∈ caVertexFinset V₀ (n + 1) := hsub hxs
      rw [caVertexFinset_succ hn, Finset.mem_insert] at hmem
      rcases hmem with rfl | hx
      · exact (hws hxs).elim
      · exact hx
  · rcases h with ⟨hsub, hcard, hcl⟩ | ⟨hadj, rfl⟩
    · exact ⟨hsub.trans (caVertexFinset_subset_succ V₀ n), hcard,
        hcl.mono (show G ≤ caAppendStep n G {u, v} from fun _ _ h ↦ Or.inl h)⟩
    · have h3 : (caAppendStep n G {u, v}).IsNClique 3 {w, u, v} := is3Clique_triple_iff.mpr
        ⟨caAppendStep_adj.mpr (Or.inr (Or.inl ⟨rfl, by simp, huw⟩)),
         caAppendStep_adj.mpr (Or.inr (Or.inl ⟨rfl, by simp, hvw⟩)),
         caAppendStep_adj.mpr (Or.inl hadj)⟩
      refine ⟨fun x hx ↦ ?_, h3.card_eq, h3.isClique⟩
      rw [caVertexFinset_succ hn]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hu
      · exact Or.inr hv

/-- Connecting the new vertex to two adjacent active vertices inserts `Sum.inr (n - 1)` into
`caActiveVertices`. -/
theorem caActiveVertices_caAppendStep_pair_of_adj {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f)
    {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caActiveVertices V₀ f n G) (hv : v ∈ caActiveVertices V₀ f n G) (hadj : G.Adj u v) :
    caActiveVertices V₀ f (n + 1) (caAppendStep n G {u, v}) =
      insert (Sum.inr (n - 1)) (caActiveVertices V₀ f n G) := by
  have huV := caActiveVertices_subset_caVertexFinset V₀ f n G hu
  have hvV := caActiveVertices_subset_caVertexFinset V₀ f n G hv
  ext x; rw [mem_caActiveVertices_iff_exists_triangle hf, Finset.mem_insert,
    mem_caActiveVertices_iff_exists_triangle hf]
  refine ⟨fun ⟨s, hsub, hcard, hcl, hxs⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (isClique_caAppendStep_pair_iff hn hG huV hvV huv).mp ⟨hsub, hcard, hcl⟩ with
      ⟨h1, h2, h3⟩ | ⟨_, rfl⟩
    · exact Or.inr ⟨s, h1, h2, h3, hxs⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ((mem_caActiveVertices_iff_exists_triangle hf).mp hu)
      · exact Or.inr ((mem_caActiveVertices_iff_exists_triangle hf).mp hv)
  · rcases h with rfl | ⟨s, h1, h2, h3, hxs⟩
    · have ht := (isClique_caAppendStep_pair_iff hn hG huV hvV huv).mpr (Or.inr ⟨hadj, rfl⟩)
      exact ⟨_, ht.1, ht.2.1, ht.2.2, by simp⟩
    · have ht := (isClique_caAppendStep_pair_iff hn hG huV hvV huv).mpr (Or.inl ⟨h1, h2, h3⟩)
      exact ⟨s, ht.1, ht.2.1, ht.2.2, hxs⟩

/-- Connecting the new vertex to two adjacent vertices in `caVertexFinset V₀ n` increases
`caTriangleCount` by `1`. -/
theorem caTriangleCount_caAppendStep_pair_of_adj
    {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caVertexFinset V₀ n) (hv : v ∈ caVertexFinset V₀ n) (hadj : G.Adj u v) :
    caTriangleCount V₀ (n + 1) (caAppendStep n G {u, v}) = caTriangleCount V₀ n G + 1 := by
  classical
  have hnm : ({Sum.inr (n - 1), u, v} : Finset _) ∉
      ((caVertexFinset V₀ n).powersetCard 3).filter (fun s : Finset (V₀ ⊕ ℕ) ↦ G.IsClique s) :=
    fun hm ↦ inr_pred_notMem_caVertexFinset V₀ n
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm).1).1 (by simp))
  rw [caTriangleCount_eq_powersetCard, caTriangleCount_eq_powersetCard,
    ← Finset.card_insert_of_notMem hnm]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert]
  rw [and_assoc, and_assoc, isClique_caAppendStep_pair_iff hn hG hu hv huv]
  exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl h2.2),
    fun h ↦ h.elim (fun h2 ↦ Or.inr ⟨hadj, h2⟩) Or.inl⟩

/-- Connecting the new vertex to two adjacent active vertices increases `#(Ẽ_n ∩ E_n)` by `2`. -/
theorem card_inter_caActiveCompleteEdges_caAppendStep_pair_of_adj {f : ℝ → ℝ}
    (hf : IsZeroAtZeroPosOnIoc f) {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caActiveVertices V₀ f n G) (hv : v ∈ caActiveVertices V₀ f n G) (hadj : G.Adj u v) :
    (caActiveCompleteEdges V₀ f (n + 1) (caAppendStep n G {u, v}) ∩
        supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G {u, v})).card =
      (caActiveCompleteEdges V₀ f n G ∩ supportedEdgeFinset (caVertexFinset V₀ n) G).card + 2 := by
  let w : V₀ ⊕ ℕ := Sum.inr (n - 1)
  have hw : w ∉ caVertexFinset V₀ n := inr_pred_notMem_caVertexFinset V₀ n
  have huV := caActiveVertices_subset_caVertexFinset V₀ f n G hu
  have hvV := caActiveVertices_subset_caVertexFinset V₀ f n G hv
  have huw : u ≠ w := fun h ↦ hw (h ▸ huV); have hvw : v ≠ w := fun h ↦ hw (h ▸ hvV)
  have hA := caActiveVertices_caAppendStep_pair_of_adj hf hn hG huv hu hv hadj
  let S := caActiveCompleteEdges V₀ f n G ∩ supportedEdgeFinset (caVertexFinset V₀ n) G
  have heq : caActiveCompleteEdges V₀ f (n + 1) (caAppendStep n G {u, v}) ∩
      supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G {u, v}) =
      insert s(w, u) (insert s(w, v) S) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_inter, caActiveCompleteEdges_def, hA, mk_mem_completeEdgeFinset,
        mk_mem_supportedEdgeFinset, Finset.mem_insert, caVertexFinset_succ hn, caAppendStep_adj, S]
      refine ⟨fun ⟨⟨ha, hb, hab⟩, _, _, hadj'⟩ ↦ ?_, ?_⟩
      · rcases hadj' with hadjG | ⟨rfl, hb', _⟩ | ⟨rfl, ha', _⟩
        · have haw : a ≠ w := fun h ↦ hw (by subst h; exact (hG hadjG).1)
          have hbw : b ≠ w := fun h ↦ hw (by subst h; exact (hG hadjG).2)
          exact Or.inr (Or.inr ⟨⟨ha.elim (fun h ↦ (haw h).elim) id,
            hb.elim (fun h ↦ (hbw h).elim) id, hab⟩, (hG hadjG).1, (hG hadjG).2, hadjG⟩)
        · simp only [Finset.mem_singleton] at hb'
          exact hb'.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr (Or.inl (h ▸ rfl)))
        · simp only [Finset.mem_singleton] at ha'
          exact ha'.elim (fun h ↦ Or.inl (h ▸ Sym2.eq_swap))
            (fun h ↦ Or.inr (Or.inl (h ▸ Sym2.eq_swap)))
      · rintro (heq | heq | ⟨⟨haA, hbA, hab⟩, haV, hbV, hadjG⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨Or.inl rfl, Or.inr hu, huw.symm⟩, Or.inl rfl, Or.inr huV,
              Or.inr (Or.inl ⟨rfl, by simp, huw⟩)⟩
          · exact ⟨⟨Or.inr hu, Or.inl rfl, huw⟩, Or.inr huV, Or.inl rfl,
              Or.inr (Or.inr ⟨rfl, by simp, huw⟩)⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨Or.inl rfl, Or.inr hv, hvw.symm⟩, Or.inl rfl, Or.inr hvV,
              Or.inr (Or.inl ⟨rfl, by simp, hvw⟩)⟩
          · exact ⟨⟨Or.inr hv, Or.inl rfl, hvw⟩, Or.inr hvV, Or.inl rfl,
              Or.inr (Or.inr ⟨rfl, by simp, hvw⟩)⟩
        · exact ⟨⟨Or.inr haA, Or.inr hbA, hab⟩, Or.inr haV, Or.inr hbV, Or.inl hadjG⟩
  have hne : s(w, u) ≠ s(w, v) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, huv'⟩ | ⟨hwv', _⟩
    · exact huv huv'
    · exact hvw hwv'.symm
  have hnm : ∀ x, s(w, x) ∉ S := fun x hm ↦
    hw (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp hm).2).1
  rw [heq, Finset.card_insert_of_notMem (by simp [hne, hnm u]),
    Finset.card_insert_of_notMem (hnm v)]

/-- Connecting the new vertex to two non-adjacent active vertices leaves `caActiveVertices`
unchanged. -/
theorem caActiveVertices_caAppendStep_pair_of_not_adj {f : ℝ → ℝ} (hf : IsZeroAtZeroPosOnIoc f)
    {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caActiveVertices V₀ f n G) (hv : v ∈ caActiveVertices V₀ f n G)
    (hnadj : ¬ G.Adj u v) :
    caActiveVertices V₀ f (n + 1) (caAppendStep n G {u, v}) = caActiveVertices V₀ f n G := by
  have huV := caActiveVertices_subset_caVertexFinset V₀ f n G hu
  have hvV := caActiveVertices_subset_caVertexFinset V₀ f n G hv
  refine Finset.Subset.antisymm ?_ (caActiveVertices_subset_caAppendStep hf n G {u, v})
  intro x hx
  obtain ⟨s, hsub, hcard, hcl, hxs⟩ := (mem_caActiveVertices_iff_exists_triangle hf).mp hx
  rcases (isClique_caAppendStep_pair_iff hn hG huV hvV huv).mp ⟨hsub, hcard, hcl⟩ with
    ⟨h1, h2, h3⟩ | ⟨hadj, _⟩
  · exact (mem_caActiveVertices_iff_exists_triangle hf).mpr ⟨s, h1, h2, h3, hxs⟩
  · exact (hnadj hadj).elim

/-- Connecting the new vertex to two non-adjacent vertices in `caVertexFinset V₀ n` leaves
`caTriangleCount` unchanged. -/
theorem caTriangleCount_caAppendStep_pair_of_not_adj
    {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caVertexFinset V₀ n) (hv : v ∈ caVertexFinset V₀ n)
    (hnadj : ¬ G.Adj u v) :
    caTriangleCount V₀ (n + 1) (caAppendStep n G {u, v}) = caTriangleCount V₀ n G := by
  classical
  rw [caTriangleCount_eq_powersetCard, caTriangleCount_eq_powersetCard]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard]
  rw [and_assoc, and_assoc, isClique_caAppendStep_pair_iff hn hG hu hv huv]; simp [hnadj]

/-- Connecting the new vertex to two non-adjacent active vertices leaves `caActiveCompleteEdges`
unchanged. -/
theorem caActiveCompleteEdges_caAppendStep_pair_of_not_adj {f : ℝ → ℝ}
    (hf : IsZeroAtZeroPosOnIoc f) {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caActiveVertices V₀ f n G) (hv : v ∈ caActiveVertices V₀ f n G)
    (hnadj : ¬ G.Adj u v) :
    caActiveCompleteEdges V₀ f (n + 1) (caAppendStep n G {u, v}) =
      caActiveCompleteEdges V₀ f n G := by
  rw [caActiveCompleteEdges_def, caActiveCompleteEdges_def,
    caActiveVertices_caAppendStep_pair_of_not_adj hf hn hG huv hu hv hnadj]

/-- Connecting the new vertex to two non-adjacent active vertices leaves `Ẽ_n ∩ E_n` unchanged. -/
theorem inter_caActiveCompleteEdges_caAppendStep_pair_of_not_adj {f : ℝ → ℝ}
    (hf : IsZeroAtZeroPosOnIoc f) {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ} (huv : u ≠ v)
    (hu : u ∈ caActiveVertices V₀ f n G) (hv : v ∈ caActiveVertices V₀ f n G)
    (hnadj : ¬ G.Adj u v) :
    caActiveCompleteEdges V₀ f (n + 1) (caAppendStep n G {u, v}) ∩
        supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G {u, v}) =
      caActiveCompleteEdges V₀ f n G ∩ supportedEdgeFinset (caVertexFinset V₀ n) G := by
  rw [caActiveCompleteEdges_caAppendStep_pair_of_not_adj hf hn hG huv hu hv hnadj]
  ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_inter, caActiveCompleteEdges_def, mk_mem_completeEdgeFinset,
      mk_mem_supportedEdgeFinset]
    refine ⟨fun ⟨⟨haA, hbA, hab⟩, _, _, hadj⟩ ↦ ?_, fun ⟨⟨haA, hbA, hab⟩, haV, hbV, hadj⟩ ↦
      ⟨⟨haA, hbA, hab⟩, caVertexFinset_subset_succ V₀ n haV, caVertexFinset_subset_succ V₀ n hbV,
        caAppendStep_adj.mpr (Or.inl hadj)⟩⟩
    have haV := caActiveVertices_subset_caVertexFinset V₀ f n G haA
    have hbV := caActiveVertices_subset_caVertexFinset V₀ f n G hbA
    exact ⟨⟨haA, hbA, hab⟩, haV, hbV, (caAppendStep_adj_of_ne
      (fun h ↦ inr_pred_notMem_caVertexFinset V₀ n (h ▸ haV))
      (fun h ↦ inr_pred_notMem_caVertexFinset V₀ n (h ▸ hbV))).mp hadj⟩

end AppendStepProps

end GrowingGraph

/-! ### 4. Concrete Non-Degenerate Benchmark Initial Graphs -/

section Benchmarks

private lemma activeVertexFinset_uniform_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : activeVertexFinset G uniformAttachmentFun =
      Finset.univ.filter fun v ↦ 0 < vertexTriangleCount G v :=
  activeVertexFinset_eq_filter_vertexTriangleCount_pos G isZeroAtZeroPosOnIoc_uniformAttachmentFun

/-- The triangle initial graph `K₃` on `Fin 3`. -/
@[expose] def triangleInitialGraph : SimpleGraph (Fin 3) := ⊤
theorem triangleInitialGraph_def : triangleInitialGraph = (⊤ : SimpleGraph (Fin 3)) := rfl
/-- Decidable adjacency on `triangleInitialGraph`. -/
instance instDecidableRelTriangleInitialGraphAdj : DecidableRel triangleInitialGraph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj)
/-- `triangleInitialGraph` contains exactly `1` triangle. -/
theorem card_cliqueFinset_triangleInitialGraph :
    (triangleInitialGraph.cliqueFinset 3).card = 1 := by decide
/-- `triangleInitialGraph` has `3` active vertices under `uniformAttachmentFun`. -/
theorem card_activeVertexFinset_triangleInitialGraph :
    (activeVertexFinset triangleInitialGraph uniformAttachmentFun).card = 3 := by
  rw [activeVertexFinset_uniform_eq]; decide
/-- `triangleInitialGraph` has `3` active edges under `uniformAttachmentFun`. -/
theorem card_active_edges_triangleInitialGraph :
    (completeEdgeFinset (activeVertexFinset triangleInitialGraph uniformAttachmentFun) ∩
      triangleInitialGraph.edgeFinset).card = 3 := by rw [activeVertexFinset_uniform_eq]; decide

/-- Quadrilateral with one diagonal (`K₄` minus `s(1, 3)` on `Fin 4`). -/
@[expose] def quadDiagGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s((1 : Fin 4), 3)
  symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
  loopless.irrefl _ h := h.1 rfl
theorem quadDiagGraph_def (u v : Fin 4) :
    quadDiagGraph.Adj u v = (u ≠ v ∧ s(u, v) ≠ s((1 : Fin 4), 3)) := rfl
@[simp, grind =] theorem quadDiagGraph_adj {u v : Fin 4} :
    quadDiagGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s((1 : Fin 4), 3) := Iff.rfl
/-- Decidable adjacency on `quadDiagGraph`. -/
instance instDecidableRelQuadDiagGraphAdj : DecidableRel quadDiagGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- `quadDiagGraph` contains `2` triangles. -/
theorem card_cliqueFinset_quadDiagGraph : (quadDiagGraph.cliqueFinset 3).card = 2 := by decide
/-- `quadDiagGraph` has `4` active vertices under `uniformAttachmentFun`. -/
theorem card_activeVertexFinset_quadDiagGraph :
    (activeVertexFinset quadDiagGraph uniformAttachmentFun).card = 4 := by
  rw [activeVertexFinset_uniform_eq]; decide
/-- `quadDiagGraph` has `6` unordered pairs of distinct active vertices. -/
theorem card_completeEdgeFinset_quadDiagGraph :
    (completeEdgeFinset (activeVertexFinset quadDiagGraph uniformAttachmentFun)).card = 6 := by
  rw [card_completeEdgeFinset, card_activeVertexFinset_quadDiagGraph]
/-- `quadDiagGraph` has `5` active edges under `uniformAttachmentFun`. -/
theorem card_active_edges_quadDiagGraph :
    (completeEdgeFinset (activeVertexFinset quadDiagGraph uniformAttachmentFun) ∩
      quadDiagGraph.edgeFinset).card = 5 := by rw [activeVertexFinset_uniform_eq]; decide

/-- Disconnected union `2 K₃` of two triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6`. -/
@[expose] def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := h.1 rfl
theorem twoTrianglesGraph_def (u v : Fin 6) : twoTrianglesGraph.Adj u v =
    (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))) := rfl
@[simp, grind =] theorem twoTrianglesGraph_adj {u v : Fin 6} : twoTrianglesGraph.Adj u v ↔
    u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := Iff.rfl
/-- Decidable adjacency on `twoTrianglesGraph`. -/
instance instDecidableRelTwoTrianglesGraphAdj : DecidableRel twoTrianglesGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- `twoTrianglesGraph` contains `2` triangles. -/
theorem card_cliqueFinset_twoTrianglesGraph :
    (twoTrianglesGraph.cliqueFinset 3).card = 2 := by decide
/-- `twoTrianglesGraph` has `6` active vertices under `uniformAttachmentFun`. -/
theorem card_activeVertexFinset_twoTrianglesGraph :
    (activeVertexFinset twoTrianglesGraph uniformAttachmentFun).card = 6 := by
  rw [activeVertexFinset_uniform_eq]; decide
/-- `twoTrianglesGraph` has `15` unordered pairs of distinct active vertices. -/
theorem card_completeEdgeFinset_twoTrianglesGraph :
    (completeEdgeFinset (activeVertexFinset twoTrianglesGraph uniformAttachmentFun)).card = 15 := by
  rw [card_completeEdgeFinset, card_activeVertexFinset_twoTrianglesGraph]
/-- `twoTrianglesGraph` has `6` active edges under `uniformAttachmentFun`. -/
theorem card_active_edges_twoTrianglesGraph :
    (completeEdgeFinset (activeVertexFinset twoTrianglesGraph uniformAttachmentFun) ∩
      twoTrianglesGraph.edgeFinset).card = 6 := by rw [activeVertexFinset_uniform_eq]; decide

/-- Connected `7`-vertex graph consisting of two triangles `{0, 1, 2}` and `{3, 4, 5}` joined
through an inactive bridge vertex `6` via edges `{2, 6}` and `{3, 6}`. -/
@[expose] def connectedTwoTrianglesGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
    s(u, v) = s((2 : Fin 7), 6) ∨ s(u, v) = s((3 : Fin 7), 6))
  symm.symm _ _ h := ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3 | h4
    · exact Or.inl ⟨h1.2, h1.1⟩
    · exact Or.inr (Or.inl ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap.trans h3)))
    · exact Or.inr (Or.inr (Or.inr (Sym2.eq_swap.trans h4)))⟩
  loopless.irrefl _ h := h.1 rfl
theorem connectedTwoTrianglesGraph_def (u v : Fin 7) : connectedTwoTrianglesGraph.Adj u v =
    (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
      (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
      s(u, v) = s((2 : Fin 7), 6) ∨ s(u, v) = s((3 : Fin 7), 6))) := rfl
@[simp, grind =] theorem connectedTwoTrianglesGraph_adj {u v : Fin 7} :
    connectedTwoTrianglesGraph.Adj u v ↔ u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
      (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
      s(u, v) = s((2 : Fin 7), 6) ∨ s(u, v) = s((3 : Fin 7), 6)) := Iff.rfl
/-- Decidable adjacency on `connectedTwoTrianglesGraph`. -/
instance instDecidableRelConnectedTwoTrianglesGraphAdj :
    DecidableRel connectedTwoTrianglesGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- `connectedTwoTrianglesGraph` is connected via the bridge vertex `6`. -/
theorem connected_connectedTwoTrianglesGraph : connectedTwoTrianglesGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨6, fun w ↦ ?_⟩
  fin_cases w
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 2).reachable.trans
      (by decide : connectedTwoTrianglesGraph.Adj 2 0).reachable
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 2).reachable.trans
      (by decide : connectedTwoTrianglesGraph.Adj 2 1).reachable
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 2).reachable
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 3).reachable
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 3).reachable.trans
      (by decide : connectedTwoTrianglesGraph.Adj 3 4).reachable
  · exact (by decide : connectedTwoTrianglesGraph.Adj 6 3).reachable.trans
      (by decide : connectedTwoTrianglesGraph.Adj 3 5).reachable
  · exact Reachable.refl 6
/-- `connectedTwoTrianglesGraph` contains `2` triangles. -/
theorem card_cliqueFinset_connectedTwoTrianglesGraph :
    (connectedTwoTrianglesGraph.cliqueFinset 3).card = 2 := by decide
/-- `connectedTwoTrianglesGraph` has `6` active vertices under `uniformAttachmentFun`. -/
theorem card_activeVertexFinset_connectedTwoTrianglesGraph :
    (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun).card = 6 := by
  rw [activeVertexFinset_uniform_eq]; decide
/-- `connectedTwoTrianglesGraph` has `6` active edges under `uniformAttachmentFun`. -/
theorem card_active_edges_connectedTwoTrianglesGraph :
    (completeEdgeFinset (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun) ∩
      connectedTwoTrianglesGraph.edgeFinset).card = 6 := by
  rw [activeVertexFinset_uniform_eq]; decide

end Benchmarks

end Papers.arxiv_2401_11548
