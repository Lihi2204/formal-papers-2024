module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2408_03713.Model
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regular-Graph Profile Preservation and Consensus under Group Interaction

Formalization of common closed social neighborhoods, edge-wise opinion spread, one-step profile
preservation and contraction on `(r - 1)`-regular locally finite graphs, and asymptotic
consensus along trajectories for the mixed Hegselmann-Krause
dynamics under group interaction.

## Main declarations

- **Common closed neighborhoods and edge spread**: `commonClosedNeighbors`, `edgeOpinionSpread`,
  `minCommonClosedNeighbors`, `norm_sub_le_edgeOpinionSpread`, `edgeOpinionSpread_le_of_forall_adj`,
  `minCommonClosedNeighbors_le`, `le_minCommonClosedNeighbors`.
- **Regularity-preserving one-step contraction**: `hkProfileGraph_mixedHKStep_regular`,
  `edgeOpinionSpread_mixedHKStep_regular_le`, `edgeOpinionSpread_mixedHKStep_regular_le_self`.
- **Asymptotic consensus on regular graphs**:
  `tendsto_edgeOpinionSpread_mixedHKTrajectory_regular_of_frequently`,
  `tendsto_edgeOpinionSpread_mixedHKTrajectory_regular`,
  `tendsto_norm_sub_mixedHKTrajectory_regular_of_reachable`,
  `tendsto_norm_sub_mixedHKTrajectory_regular_of_connected`.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), lines 106–111, 239–241: consensus of edge-wise opinion spread
  and pairwise opinion differences on `(r - 1)`-regular locally finite graphs under group
  interaction when `3 |N_i^s ∩ N_j^s| > 2 r` and `\liminf_{t → ∞} α_t < 1`.
- `main.tex` (`arXiv:2408.03713v1`), lines 173–190: preservation of the profile graph `G ∩
  \mathscr{G}(t) = G` and
  one-step contraction of `\sup_{(i,j) ∈ E} ‖x_i - x_j‖` on `(r - 1)`-regular graphs.
-/

public section

namespace Papers.arxiv_2408_03713

/-! ### 1. Common closed neighborhoods and edge-wise opinion spread -/

section CommonClosedNeighbors

variable {V : Type*}

/-- Common closed social neighborhood `N_i^s ∩ N_j^s` of vertices `i` and `j` in a locally finite
simple graph `G`. -/
noncomputable def commonClosedNeighbors (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    Finset V :=
  by classical exact closedSocialNeighbors G i ∩ closedSocialNeighbors G j

/-- Explicit intersection definition of `commonClosedNeighbors`. -/
theorem commonClosedNeighbors_def (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    commonClosedNeighbors G i j =
      by classical exact closedSocialNeighbors G i ∩ closedSocialNeighbors G j := by rfl

/-- Membership characterization for `commonClosedNeighbors G i j`. -/
@[simp, grind =]
theorem mem_commonClosedNeighbors {G : SimpleGraph V} [G.LocallyFinite] {i j k : V} :
    k ∈ commonClosedNeighbors G i j ↔
      k ∈ closedSocialNeighbors G i ∧ k ∈ closedSocialNeighbors G j := by
  classical rw [commonClosedNeighbors_def, Finset.mem_inter]

/-- Symmetry of `commonClosedNeighbors G i j` in `i` and `j`. -/
theorem commonClosedNeighbors_comm (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    commonClosedNeighbors G i j = commonClosedNeighbors G j i := by
  ext k; simp [and_comm]

/-- `commonClosedNeighbors G i j` is a subset of `closedSocialNeighbors G i`. -/
theorem commonClosedNeighbors_subset_left (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    commonClosedNeighbors G i j ⊆ closedSocialNeighbors G i :=
  fun _ h ↦ (mem_commonClosedNeighbors.mp h).1

/-- `commonClosedNeighbors G i j` is a subset of `closedSocialNeighbors G j`. -/
theorem commonClosedNeighbors_subset_right (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    commonClosedNeighbors G i j ⊆ closedSocialNeighbors G j :=
  fun _ h ↦ (mem_commonClosedNeighbors.mp h).2

/-- The cardinality of `commonClosedNeighbors G i j` is at most
`(closedSocialNeighbors G i).card`. -/
theorem card_commonClosedNeighbors_le_left (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    (commonClosedNeighbors G i j).card ≤ (closedSocialNeighbors G i).card :=
  Finset.card_le_card (commonClosedNeighbors_subset_left G i j)

/-- The cardinality of `commonClosedNeighbors G i j` is at most
`(closedSocialNeighbors G j).card`. -/
theorem card_commonClosedNeighbors_le_right (G : SimpleGraph V) [G.LocallyFinite] (i j : V) :
    (commonClosedNeighbors G i j).card ≤ (closedSocialNeighbors G j).card :=
  Finset.card_le_card (commonClosedNeighbors_subset_right G i j)

/-- Along an edge `G.Adj i j`, vertex `i` belongs to `commonClosedNeighbors G i j`. -/
theorem left_mem_commonClosedNeighbors_of_adj {G : SimpleGraph V} [G.LocallyFinite] {i j : V}
    (hij : G.Adj i j) : i ∈ commonClosedNeighbors G i j :=
  mem_commonClosedNeighbors.mpr
    ⟨self_mem_closedSocialNeighbors G i, mem_closedSocialNeighbors.mpr (Or.inr hij.symm)⟩

/-- Along an edge `G.Adj i j`, vertex `j` belongs to `commonClosedNeighbors G i j`. -/
theorem right_mem_commonClosedNeighbors_of_adj {G : SimpleGraph V} [G.LocallyFinite] {i j : V}
    (hij : G.Adj i j) : j ∈ commonClosedNeighbors G i j :=
  mem_commonClosedNeighbors.mpr
    ⟨mem_closedSocialNeighbors.mpr (Or.inr hij), self_mem_closedSocialNeighbors G j⟩

/-- Along an edge `G.Adj i j`, `commonClosedNeighbors G i j` has cardinality at least `2`. -/
theorem two_le_card_commonClosedNeighbors_of_adj {G : SimpleGraph V} [G.LocallyFinite] {i j : V}
    (hij : G.Adj i j) : 2 ≤ (commonClosedNeighbors G i j).card := by
  classical
  have hsub : ({i, j} : Finset V) ⊆ commonClosedNeighbors G i j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact left_mem_commonClosedNeighbors_of_adj hij
    · rw [Finset.mem_singleton.mp hk']; exact right_mem_commonClosedNeighbors_of_adj hij
  calc
    2 = ({i, j} : Finset V).card := (Finset.card_pair (G.ne_of_adj hij)).symm
    _ ≤ (commonClosedNeighbors G i j).card := Finset.card_le_card hsub

/-- Infimum over all edges of `G` of the cardinality `|N_i^s ∩ N_j^s|`. -/
noncomputable def minCommonClosedNeighbors (G : SimpleGraph V) [G.LocallyFinite] : ℝ :=
  sInf {m : ℝ | ∃ i j, G.Adj i j ∧ m = ((commonClosedNeighbors G i j).card : ℝ)}

/-- Explicit `sInf` definition of `minCommonClosedNeighbors`. -/
theorem minCommonClosedNeighbors_def (G : SimpleGraph V) [G.LocallyFinite] :
    minCommonClosedNeighbors G =
      sInf {m : ℝ | ∃ i j, G.Adj i j ∧ m = ((commonClosedNeighbors G i j).card : ℝ)} := by
  rfl

/-- The set of common closed neighborhood cardinalities over edges of `G` is bounded below by
`0`. -/
theorem bddBelow_commonClosedCardSet (G : SimpleGraph V) [G.LocallyFinite] :
    BddBelow {m : ℝ | ∃ i j, G.Adj i j ∧ m = ((commonClosedNeighbors G i j).card : ℝ)} :=
  ⟨0, by rintro _ ⟨i, j, -, rfl⟩; exact Nat.cast_nonneg _⟩

/-- Along any edge `G.Adj i j`,
`minCommonClosedNeighbors G ≤ (commonClosedNeighbors G i j).card`. -/
theorem minCommonClosedNeighbors_le {G : SimpleGraph V} [G.LocallyFinite] {i j : V}
    (hij : G.Adj i j) : minCommonClosedNeighbors G ≤ (commonClosedNeighbors G i j).card :=
  csInf_le (bddBelow_commonClosedCardSet G) ⟨i, j, hij, rfl⟩

/-- If `G` has at least one edge and `c ≤ |N_i^s ∩ N_j^s|` for every edge `(i, j)`, then
`c ≤ minCommonClosedNeighbors G`. -/
theorem le_minCommonClosedNeighbors {G : SimpleGraph V} [G.LocallyFinite]
    (hex : ∃ i j, G.Adj i j) {c : ℝ}
    (hc : ∀ i j, G.Adj i j → c ≤ (commonClosedNeighbors G i j).card) :
    c ≤ minCommonClosedNeighbors G := by
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  refine le_csInf ⟨((commonClosedNeighbors G i₀ j₀).card : ℝ), i₀, j₀, hij₀, rfl⟩ ?_
  rintro _ ⟨i, j, hij, rfl⟩
  exact hc i j hij

/-- When `G` has an edge, `2 ≤ minCommonClosedNeighbors G`. -/
theorem two_le_minCommonClosedNeighbors_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    (hex : ∃ i j, G.Adj i j) : 2 ≤ minCommonClosedNeighbors G :=
  le_minCommonClosedNeighbors hex fun _ _ hij ↦ by
    exact_mod_cast two_le_card_commonClosedNeighbors_of_adj hij

end CommonClosedNeighbors

section EdgeOpinionSpread

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- Supremum of pairwise opinion distances `‖x i - x j‖` across all edges `G.Adj i j`. -/
noncomputable def edgeOpinionSpread (G : SimpleGraph V) (x : V → E) : ℝ :=
  sSup {d : ℝ | ∃ i j, G.Adj i j ∧ d = ‖x i - x j‖}

/-- Explicit `sSup` definition of `edgeOpinionSpread`. -/
theorem edgeOpinionSpread_def (G : SimpleGraph V) (x : V → E) :
    edgeOpinionSpread G x = sSup {d : ℝ | ∃ i j, G.Adj i j ∧ d = ‖x i - x j‖} := by rfl

/-- When `G` has no edges, `edgeOpinionSpread G x = 0`. -/
theorem edgeOpinionSpread_eq_zero_of_forall_not_adj {G : SimpleGraph V}
    (hnadj : ∀ i j, ¬ G.Adj i j) (x : V → E) : edgeOpinionSpread G x = 0 := by
  have hemp : {d : ℝ | ∃ i j, G.Adj i j ∧ d = ‖x i - x j‖} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i j hij; exact False.elim (hnadj i j hij)
  rw [edgeOpinionSpread_def, hemp, Real.sSup_empty]

/-- `edgeOpinionSpread G x` is always nonnegative. -/
theorem edgeOpinionSpread_nonneg (G : SimpleGraph V) (x : V → E) : 0 ≤ edgeOpinionSpread G x :=
  Real.sSup_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _

/-- If edge-wise opinion differences are uniformly bounded above by `C`, the edge-distance set is
bounded above. -/
theorem bddAbove_edgeOpinionSet_of_forall_adj {G : SimpleGraph V} {x : V → E} {C : ℝ}
    (hC : ∀ i j, G.Adj i j → ‖x i - x j‖ ≤ C) :
    BddAbove {d : ℝ | ∃ i j, G.Adj i j ∧ d = ‖x i - x j‖} :=
  ⟨C, by rintro _ ⟨i, j, hij, rfl⟩; exact hC i j hij⟩

/-- When `hkProfileGraph G ε x = G`, all edge distances are bounded above by `ε`. -/
theorem bddAbove_edgeOpinionSet_of_profile_eq {G : SimpleGraph V} {ε : ℝ} {x : V → E}
    (hprof : hkProfileGraph G ε x = G) :
    BddAbove {d : ℝ | ∃ i j, G.Adj i j ∧ d = ‖x i - x j‖} := by
  refine bddAbove_edgeOpinionSet_of_forall_adj (C := ε) fun i j hij ↦ ?_
  have hadj : (hkProfileGraph G ε x).Adj i j := by rw [hprof]; exact hij
  exact (hkProfileGraph_adj.mp hadj).2

/-- When `hkProfileGraph G ε x = G`, `‖x i - x j‖ ≤ edgeOpinionSpread G x` for every edge
`G.Adj i j`. -/
theorem norm_sub_le_edgeOpinionSpread {G : SimpleGraph V} {ε : ℝ} {x : V → E}
    (hprof : hkProfileGraph G ε x = G) {i j : V} (hij : G.Adj i j) :
    ‖x i - x j‖ ≤ edgeOpinionSpread G x :=
  le_csSup (bddAbove_edgeOpinionSet_of_profile_eq hprof) ⟨i, j, hij, rfl⟩

/-- If `G` has an edge and `‖x i - x j‖ ≤ C` for every edge `G.Adj i j`, then
`edgeOpinionSpread G x ≤ C`. -/
theorem edgeOpinionSpread_le_of_forall_adj {G : SimpleGraph V} (hex : ∃ i j, G.Adj i j)
    {x : V → E} {C : ℝ} (hC : ∀ i j, G.Adj i j → ‖x i - x j‖ ≤ C) :
    edgeOpinionSpread G x ≤ C := by
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  refine csSup_le ⟨‖x i₀ - x j₀‖, i₀, j₀, hij₀, rfl⟩ ?_
  rintro _ ⟨i, j, hij, rfl⟩
  exact hC i j hij

/-- If `hkProfileGraph G ε x = G` and `0 ≤ ε`, then `edgeOpinionSpread G x ≤ ε`. -/
theorem edgeOpinionSpread_le_of_profile_eq {G : SimpleGraph V} {ε : ℝ} {x : V → E}
    (hprof : hkProfileGraph G ε x = G) (hε : 0 ≤ ε) : edgeOpinionSpread G x ≤ ε :=
  Real.sSup_le (by rintro _ ⟨i, j, hij, rfl⟩; exact (hkProfileGraph_adj.mp (hprof ▸ hij)).2) hε

end EdgeOpinionSpread

/-! ### 2. Regularity-preserving one-step contraction under group interaction -/

section RegularPreserving

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem card_closedSocialNeighbors_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) (u : V) :
    (closedSocialNeighbors G u).card = r := by
  rw [card_closedSocialNeighbors_eq_degree_add_one, hreg u, Nat.sub_add_cancel hr]

private theorem two_le_of_isRegularOfDegree_adj {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {i j : V} (hij : G.Adj i j) : 2 ≤ r := by
  have hpos : 0 < G.degree i := Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hij⟩
  rw [hreg i] at hpos
  omega

omit [NormedSpace ℝ E] in
private theorem sum_closedSocialNeighbors_sub_eq_sum_equiv {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) (x : V → E) (i j : V) :
    ∃ e :
      {u // u ∈ (by classical exact closedSocialNeighbors G i \ closedSocialNeighbors G j)} ≃
      {v // v ∈ (by classical exact closedSocialNeighbors G j \ closedSocialNeighbors G i)},
      ∑ u ∈ closedSocialNeighbors G i, x u - ∑ v ∈ closedSocialNeighbors G j, x v =
        ∑ u, (x u.1 - x (e u).1) := by
  let _ : DecidableEq V := Classical.decEq V
  set Ni := closedSocialNeighbors G i
  set Nj := closedSocialNeighbors G j
  have hcard_i : (Ni \ Nj).card = r - (Ni ∩ Nj).card := by
    have h := Finset.card_sdiff_add_card_inter Ni Nj
    rw [card_closedSocialNeighbors_of_isRegularOfDegree hr hreg i] at h
    omega
  have hcard_j : (Nj \ Ni).card = r - (Ni ∩ Nj).card := by
    have h := Finset.card_sdiff_add_card_inter Nj Ni
    rw [card_closedSocialNeighbors_of_isRegularOfDegree hr hreg j, Finset.inter_comm] at h
    omega
  have heq_card : Fintype.card {u // u ∈ Ni \ Nj} = Fintype.card {v // v ∈ Nj \ Ni} := by
    simp [hcard_i, hcard_j]
  refine ⟨Fintype.equivOfCardEq heq_card, ?_⟩
  set e := Fintype.equivOfCardEq heq_card
  have hsplit_i : ∑ u ∈ Ni, x u = ∑ u ∈ Ni \ Nj, x u + ∑ u ∈ Ni ∩ Nj, x u := by
    rw [← Finset.sdiff_inter_self_left Ni Nj, Finset.sum_sdiff Finset.inter_subset_left]
  have hsplit_j : ∑ v ∈ Nj, x v = ∑ v ∈ Nj \ Ni, x v + ∑ v ∈ Ni ∩ Nj, x v := by
    rw [Finset.inter_comm Ni Nj, ← Finset.sdiff_inter_self_left Nj Ni,
      Finset.sum_sdiff Finset.inter_subset_left]
  have hsum_i : ∑ u ∈ Ni \ Nj, x u = ∑ u : {u // u ∈ Ni \ Nj}, x u.1 :=
    (Finset.sum_coe_sort (Ni \ Nj) x).symm
  have hsum_j : ∑ v ∈ Nj \ Ni, x v = ∑ u : {u // u ∈ Ni \ Nj}, x (e u).1 := by
    rw [← Finset.sum_coe_sort (Nj \ Ni) x]
    exact (Equiv.sum_comp e fun v : {v // v ∈ Nj \ Ni} ↦ x v.1).symm
  rw [hsplit_i, hsplit_j, add_sub_add_right_eq_sub, hsum_i, hsum_j, Finset.sum_sub_distrib]

omit [NormedSpace ℝ E] in
private theorem norm_sub_le_three_mul_edgeOpinionSpread_of_mem_sdiff {G : SimpleGraph V}
    [G.LocallyFinite] {ε : ℝ} {x : V → E} (hprof : hkProfileGraph G ε x = G) {i j u v : V}
    (hij : G.Adj i j)
    (hu : u ∈ (by classical exact closedSocialNeighbors G i \ closedSocialNeighbors G j))
    (hv : v ∈ (by classical exact closedSocialNeighbors G j \ closedSocialNeighbors G i)) :
    ‖x u - x v‖ ≤ 3 * edgeOpinionSpread G x := by
  let _ : DecidableEq V := Classical.decEq V
  rw [Finset.mem_sdiff, mem_closedSocialNeighbors] at hu hv
  have hi_mem_j : i ∈ closedSocialNeighbors G j := mem_closedSocialNeighbors.mpr (Or.inr hij.symm)
  have hj_mem_i : j ∈ closedSocialNeighbors G i := mem_closedSocialNeighbors.mpr (Or.inr hij)
  have hui : u ≠ i := fun h ↦ hu.2 (h ▸ hi_mem_j)
  have hvj : v ≠ j := fun h ↦ hv.2 (h ▸ hj_mem_i)
  have hGiu : G.Adj i u := hu.1.resolve_left hui
  have hGjv : G.Adj j v := hv.1.resolve_left hvj
  have h1 : ‖x u - x i‖ ≤ edgeOpinionSpread G x := by
    rw [norm_sub_rev]
    exact norm_sub_le_edgeOpinionSpread hprof hGiu
  have h2 : ‖x i - x j‖ ≤ edgeOpinionSpread G x := norm_sub_le_edgeOpinionSpread hprof hij
  have h3 : ‖x j - x v‖ ≤ edgeOpinionSpread G x := norm_sub_le_edgeOpinionSpread hprof hGjv
  calc
    ‖x u - x v‖ = ‖(x u - x i) + (x i - x j) + (x j - x v)‖ := by congr 1; abel
    _ ≤ ‖(x u - x i) + (x i - x j)‖ + ‖x j - x v‖ := norm_add_le _ _
    _ ≤ ‖x u - x i‖ + ‖x i - x j‖ + ‖x j - x v‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ edgeOpinionSpread G x + edgeOpinionSpread G x + edgeOpinionSpread G x := by gcongr
    _ = 3 * edgeOpinionSpread G x := by ring

private theorem norm_mixedHKStep_sub_le_of_adj {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α ε : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card) {x : V → E}
    (hprof : hkProfileGraph G ε x = G) {i j : V} (hij : G.Adj i j) :
    ‖mixedHKStep G G ε (fun _ ↦ α) x i - mixedHKStep G G ε (fun _ ↦ α) x j‖ ≤
      (edgeOpinionSpread G x / (r : ℝ)) *
        ((r : ℝ) - (3 * minCommonClosedNeighbors G - 2 * (r : ℝ)) * (1 - α)) ∧
    ‖mixedHKStep G G ε (fun _ ↦ α) x i - mixedHKStep G G ε (fun _ ↦ α) x j‖ ≤
      edgeOpinionSpread G x := by
  let _ : DecidableEq V := Classical.decEq V
  have hr2 : 2 ≤ r := two_le_of_isRegularOfDegree_adj hr hreg hij
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hNi_eq : hkUpdateNeighbors G G ε x i = closedSocialNeighbors G i :=
    hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq hprof i
  have hNj_eq : hkUpdateNeighbors G G ε x j = closedSocialNeighbors G j :=
    hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq hprof j
  have hcard_i : (hkUpdateNeighbors G G ε x i).card = r := by
    rw [hNi_eq]; exact card_closedSocialNeighbors_of_isRegularOfDegree hr hreg i
  have hcard_j : (hkUpdateNeighbors G G ε x j).card = r := by
    rw [hNj_eq]; exact card_closedSocialNeighbors_of_isRegularOfDegree hr hreg j
  obtain ⟨e, he_sum⟩ := sum_closedSocialNeighbors_sub_eq_sum_equiv hr hreg x i j
  have hdiff :
      mixedHKStep G G ε (fun _ ↦ α) x i - mixedHKStep G G ε (fun _ ↦ α) x j =
        α • (x i - x j) + ((1 - α) / (r : ℝ)) •
          ∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
            (x u.1 - x (e u).1) := by
    rw [mixedHKStep_apply, mixedHKStep_apply, hcard_i, hcard_j, hNi_eq, hNj_eq, ← he_sum,
      smul_sub, smul_sub]
    abel
  set C := commonClosedNeighbors G i j
  have hC_le : C.card ≤ r := by
    calc
      C.card ≤ (closedSocialNeighbors G i).card := card_commonClosedNeighbors_le_left G i j
      _ = r := card_closedSocialNeighbors_of_isRegularOfDegree hr hreg i
  have hsdiff_card :
      (closedSocialNeighbors G i \ closedSocialNeighbors G j).card = r - C.card := by
    have h := Finset.card_sdiff_add_card_inter (closedSocialNeighbors G i)
      (closedSocialNeighbors G j)
    rw [card_closedSocialNeighbors_of_isRegularOfDegree hr hreg i] at h
    have hinter : (closedSocialNeighbors G i ∩ closedSocialNeighbors G j).card = C.card := rfl
    omega
  have hsum_norm :
      ‖∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
          (x u.1 - x (e u).1)‖ ≤
        ((r : ℝ) - (C.card : ℝ)) * (3 * edgeOpinionSpread G x) := by
    calc
      ‖∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
          (x u.1 - x (e u).1)‖ ≤
          ∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
            ‖x u.1 - x (e u).1‖ := norm_sum_le _ _
      _ ≤ ∑ _u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
            (3 * edgeOpinionSpread G x) :=
          Finset.sum_le_sum fun u _ ↦
            norm_sub_le_three_mul_edgeOpinionSpread_of_mem_sdiff hprof hij u.2 (e u).2
      _ = ((r - C.card : ℕ) : ℝ) * (3 * edgeOpinionSpread G x) := by
          simp [hsdiff_card]
      _ = ((r : ℝ) - (C.card : ℝ)) * (3 * edgeOpinionSpread G x) := by
          rw [Nat.cast_sub hC_le]
  have hcoeff_nonneg : 0 ≤ (1 - α) / (r : ℝ) := div_nonneg h1mα hr_pos.le
  have hspread_nonneg : 0 ≤ edgeOpinionSpread G x := edgeOpinionSpread_nonneg G x
  have hbound_C :
      ‖mixedHKStep G G ε (fun _ ↦ α) x i - mixedHKStep G G ε (fun _ ↦ α) x j‖ ≤
        (edgeOpinionSpread G x / (r : ℝ)) *
          ((r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α)) := by
    calc
      ‖mixedHKStep G G ε (fun _ ↦ α) x i - mixedHKStep G G ε (fun _ ↦ α) x j‖
          = ‖α • (x i - x j) + ((1 - α) / (r : ℝ)) •
              ∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
                (x u.1 - x (e u).1)‖ := by rw [hdiff]
      _ ≤ ‖α • (x i - x j)‖ + ‖((1 - α) / (r : ℝ)) •
            ∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
              (x u.1 - x (e u).1)‖ := norm_add_le _ _
      _ = α * ‖x i - x j‖ + ((1 - α) / (r : ℝ)) *
            ‖∑ u : {u // u ∈ closedSocialNeighbors G i \ closedSocialNeighbors G j},
              (x u.1 - x (e u).1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα.1, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
      _ ≤ α * edgeOpinionSpread G x + ((1 - α) / (r : ℝ)) *
            (((r : ℝ) - (C.card : ℝ)) * (3 * edgeOpinionSpread G x)) := by
          gcongr
          · exact hα.1
          · exact norm_sub_le_edgeOpinionSpread hprof hij
      _ = (edgeOpinionSpread G x / (r : ℝ)) *
            ((r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α)) := by
          field_simp [hr_ne]; ring
  have hmin_le : minCommonClosedNeighbors G ≤ (C.card : ℝ) := minCommonClosedNeighbors_le hij
  have hbound_min :
      (edgeOpinionSpread G x / (r : ℝ)) *
          ((r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α)) ≤
        (edgeOpinionSpread G x / (r : ℝ)) *
          ((r : ℝ) - (3 * minCommonClosedNeighbors G - 2 * (r : ℝ)) * (1 - α)) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hspread_nonneg hr_pos.le)
    nlinarith
  have hcommon_r : 2 * (r : ℝ) ≤ 3 * (C.card : ℝ) := by exact_mod_cast hcommon i j hij
  have hbound_self :
      (edgeOpinionSpread G x / (r : ℝ)) *
          ((r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α)) ≤
        edgeOpinionSpread G x := by
    have hfac : (r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α) ≤ (r : ℝ) := by nlinarith
    calc
      (edgeOpinionSpread G x / (r : ℝ)) *
          ((r : ℝ) - (3 * (C.card : ℝ) - 2 * (r : ℝ)) * (1 - α)) ≤
          (edgeOpinionSpread G x / (r : ℝ)) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hfac (div_nonneg hspread_nonneg hr_pos.le)
      _ = edgeOpinionSpread G x := div_mul_cancel₀ _ hr_ne
  exact ⟨hbound_C.trans hbound_min, hbound_C.trans hbound_self⟩

/-- Preservation of the profile graph `G ∩ \mathscr{G}(t) = G` under one group-interaction step on
an `(r - 1)`-regular locally finite graph when `3 |N_i^s ∩ N_j^s| ≥ 2 r` along every edge. -/
theorem hkProfileGraph_mixedHKStep_regular {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α ε : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card) {x : V → E}
    (hprof : hkProfileGraph G ε x = G) :
    hkProfileGraph G ε (mixedHKStep G G ε (fun _ ↦ α) x) = G := by
  ext i j
  simp only [hkProfileGraph_adj]
  refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, ?_⟩⟩
  have hε : 0 ≤ ε := (norm_nonneg (x i - x j)).trans (hkProfileGraph_adj.mp (hprof ▸ hij)).2
  exact ((norm_mixedHKStep_sub_le_of_adj hr hreg hα hcommon hprof hij).2).trans
    (edgeOpinionSpread_le_of_profile_eq hprof hε)

/-- One-step contraction bound on `edgeOpinionSpread` for an `(r - 1)`-regular locally finite graph
under group interaction when `3 |N_i^s ∩ N_j^s| ≥ 2 r` along every edge. -/
theorem edgeOpinionSpread_mixedHKStep_regular_le {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α ε : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card) {x : V → E}
    (hprof : hkProfileGraph G ε x = G) :
    edgeOpinionSpread G (mixedHKStep G G ε (fun _ ↦ α) x) ≤
      (edgeOpinionSpread G x / (r : ℝ)) *
        ((r : ℝ) - (3 * minCommonClosedNeighbors G - 2 * (r : ℝ)) * (1 - α)) := by
  by_cases hex : ∃ i j, G.Adj i j
  · refine edgeOpinionSpread_le_of_forall_adj hex fun i j hij ↦ ?_
    exact (norm_mixedHKStep_sub_le_of_adj hr hreg hα hcommon hprof hij).1
  · push Not at hex
    rw [edgeOpinionSpread_eq_zero_of_forall_not_adj hex,
      edgeOpinionSpread_eq_zero_of_forall_not_adj hex]
    simp

/-- Nonincrease of `edgeOpinionSpread` under one group-interaction step on an `(r - 1)`-regular
locally finite graph when `3 |N_i^s ∩ N_j^s| ≥ 2 r` along every edge. -/
theorem edgeOpinionSpread_mixedHKStep_regular_le_self {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α ε : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card) {x : V → E}
    (hprof : hkProfileGraph G ε x = G) :
    edgeOpinionSpread G (mixedHKStep G G ε (fun _ ↦ α) x) ≤ edgeOpinionSpread G x := by
  by_cases hex : ∃ i j, G.Adj i j
  · refine edgeOpinionSpread_le_of_forall_adj hex fun i j hij ↦ ?_
    exact (norm_mixedHKStep_sub_le_of_adj hr hreg hα hcommon hprof hij).2
  · push Not at hex
    rw [edgeOpinionSpread_eq_zero_of_forall_not_adj hex,
      edgeOpinionSpread_eq_zero_of_forall_not_adj hex]

end RegularPreserving

/-! ### 3. Asymptotic consensus on regular graphs under group interaction -/

section RegularConsensus

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hkProfileGraph_mixedHKTrajectory_regular_add {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G)
    (k : ℕ) :
    hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) = G := by
  induction k with
  | zero => simpa using hprof_s
  | succ k ih =>
    rw [Nat.add_succ, mixedHKTrajectory_succ]
    exact hkProfileGraph_mixedHKStep_regular hr hreg (hα (s + k)) hcommon ih

private theorem edgeOpinionSpread_mixedHKTrajectory_regular_antitone {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G) :
    Antitone (fun k ↦
      edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k))) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Nat.add_succ, mixedHKTrajectory_succ]
  exact edgeOpinionSpread_mixedHKStep_regular_le_self hr hreg (hα (s + k)) hcommon
    (hkProfileGraph_mixedHKTrajectory_regular_add hr hreg hα hcommon hprof_s k)

private theorem edgeOpinionSpread_mixedHKTrajectory_regular_step_le {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r < 3 * (commonClosedNeighbors G i j).card)
    (hex : ∃ i j, G.Adj i j) {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G)
    (k : ℕ) :
    edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + (k + 1))) ≤
      (1 - (1 - α (s + k)) / (r : ℝ)) *
        edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) := by
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hr2 : 2 ≤ r := two_le_of_isRegularOfDegree_adj hr hreg hij₀
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hcommon_le : ∀ i j, G.Adj i j → 2 * r ≤ 3 * (commonClosedNeighbors G i j).card :=
    fun i j hij ↦ (hcommon i j hij).le
  have hmin : (2 * (r : ℝ) + 1) / 3 ≤ minCommonClosedNeighbors G := by
    refine le_minCommonClosedNeighbors ⟨i₀, j₀, hij₀⟩ fun i j hij ↦ ?_
    have hnat : 2 * r + 1 ≤ 3 * (commonClosedNeighbors G i j).card := hcommon i j hij
    have hreal : 2 * (r : ℝ) + 1 ≤ 3 * ((commonClosedNeighbors G i j).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hc_ge : 1 ≤ 3 * minCommonClosedNeighbors G - 2 * (r : ℝ) := by linarith
  have h1mα : 0 ≤ 1 - α (s + k) := sub_nonneg.mpr (hα (s + k)).2
  have hspread_nonneg :
      0 ≤ edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) :=
    edgeOpinionSpread_nonneg G _
  have hstep := edgeOpinionSpread_mixedHKStep_regular_le hr hreg (hα (s + k)) hcommon_le
    (hkProfileGraph_mixedHKTrajectory_regular_add hr hreg hα hcommon_le hprof_s k)
  rw [Nat.add_succ, mixedHKTrajectory_succ]
  calc
    edgeOpinionSpread G
        (mixedHKStep G G ε (fun _ ↦ α (s + k))
          (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k))) ≤
        (edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) /
          (r : ℝ)) * ((r : ℝ) - (3 * minCommonClosedNeighbors G - 2 * (r : ℝ)) * (1 - α (s + k))) :=
      hstep
    _ ≤ (edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) /
          (r : ℝ)) * ((r : ℝ) - 1 * (1 - α (s + k))) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hspread_nonneg hr_pos.le)
      nlinarith
    _ = (1 - (1 - α (s + k)) / (r : ℝ)) *
          edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k)) := by
      field_simp [hr_ne]

private theorem exists_frequently_one_sub_ge_of_liminf_lt_one {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (hliminf : Filter.liminf α Filter.atTop < 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ t in Filter.atTop, δ ≤ 1 - α t := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop α :=
    ⟨1, fun _ hb ↦ by
      rw [Filter.eventually_map] at hb
      obtain ⟨t, ht⟩ := hb.exists
      exact ht.trans (hα t).2⟩
  have hliminf_nonneg : 0 ≤ Filter.liminf α Filter.atTop :=
    Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall fun t ↦ (hα t).1)
  set c := (Filter.liminf α Filter.atTop + 1) / 2
  set δ := 1 - c
  refine ⟨δ, ⟨by dsimp [δ, c]; linarith, by dsimp [δ, c]; linarith⟩, ?_⟩
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev : ∀ᶠ t in Filter.atTop, c ≤ α t := hnot.mono fun t ht ↦ by dsimp [δ] at ht; linarith
  have hc_le : c ≤ Filter.liminf α Filter.atTop := Filter.le_liminf_of_le hcob hev
  dsimp [c] at hc_le
  linarith

private theorem exists_subseq_ge_of_frequently {P : ℕ → Prop} (hfreq : ∃ᶠ t in Filter.atTop, P t)
    (s : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ s ≤ φ 0 ∧ ∀ m, P (φ m) := by
  have hnext : ∀ N : ℕ, ∃ t ≥ N, P t := fun N ↦ Filter.frequently_atTop.mp hfreq N
  choose next hnext_ge hnext_P using hnext
  let φ : ℕ → ℕ := Nat.rec (next s) (fun _ prev ↦ next (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ ?_, hnext_ge s, fun m ↦ ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ m + 1))
  · cases m with
    | zero => exact hnext_P s
    | succ m => exact hnext_P (φ m + 1)

/-- Consensus of edge-wise opinion spread on an `(r - 1)`-regular locally finite graph under group
interaction when `1 - α t ≥ δ` holds infinitely often for some `δ ∈ (0, 1)` and
`3 |N_i^s ∩ N_j^s| > 2 r` along every edge. -/
theorem tendsto_edgeOpinionSpread_mixedHKTrajectory_regular_of_frequently {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hfreq : ∃ᶠ t in Filter.atTop, δ ≤ 1 - α t)
    (hcommon : ∀ i j, G.Adj i j → 2 * r < 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G) :
    Filter.Tendsto
      (fun t ↦ edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t))
      Filter.atTop (nhds 0) := by
  by_cases hex : ∃ i j, G.Adj i j
  · obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hr2 : 2 ≤ r := two_le_of_isRegularOfDegree_adj hr hreg hij₀
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hq_nonneg : 0 ≤ 1 - δ / (r : ℝ) := by
      rw [sub_nonneg, div_le_one hr_pos]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith [hδ.2]
    have hq_lt_one : 1 - δ / (r : ℝ) < 1 := by
      linarith [div_pos hδ.1 hr_pos]
    let A : ℕ → ℝ := fun k ↦
      edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (s + k))
    have hA_nonneg : ∀ k, 0 ≤ A k := fun k ↦ edgeOpinionSpread_nonneg G _
    have hA_anti : Antitone A :=
      edgeOpinionSpread_mixedHKTrajectory_regular_antitone hr hreg hα
        (fun i j hij ↦ (hcommon i j hij).le) hprof_s
    obtain ⟨φ, hφ_mono, hφ0, hφP⟩ := exists_subseq_ge_of_frequently hfreq s
    let k : ℕ → ℕ := fun m ↦ φ m - s
    have hk_add : ∀ m, s + k m = φ m := fun m ↦
      Nat.add_sub_of_le (hφ0.trans (hφ_mono.monotone (Nat.zero_le m)))
    have hk_mono : StrictMono k := by
      intro a b hab
      have ha : s ≤ φ a := hφ0.trans (hφ_mono.monotone (Nat.zero_le a))
      exact Nat.sub_lt_sub_right ha (hφ_mono hab)
    have hsubseq_bound : ∀ m, A (k m + 1) ≤ (1 - δ / (r : ℝ)) ^ (m + 1) * A 0 := by
      intro m
      induction m with
      | zero =>
        have hstep0 := edgeOpinionSpread_mixedHKTrajectory_regular_step_le hr hreg hα hcommon
          ⟨i₀, j₀, hij₀⟩ hprof_s (k 0)
        have hα0 : δ ≤ 1 - α (s + k 0) := by rw [hk_add 0]; exact hφP 0
        have hfac0 : 1 - (1 - α (s + k 0)) / (r : ℝ) ≤ 1 - δ / (r : ℝ) := by gcongr
        calc
          A (k 0 + 1) ≤ (1 - (1 - α (s + k 0)) / (r : ℝ)) * A (k 0) := hstep0
          _ ≤ (1 - δ / (r : ℝ)) * A (k 0) :=
            mul_le_mul_of_nonneg_right hfac0 (hA_nonneg (k 0))
          _ ≤ (1 - δ / (r : ℝ)) * A 0 :=
            mul_le_mul_of_nonneg_left (hA_anti (Nat.zero_le _)) hq_nonneg
          _ = (1 - δ / (r : ℝ)) ^ 1 * A 0 := by rw [pow_one]
      | succ m ih =>
        have hstepm := edgeOpinionSpread_mixedHKTrajectory_regular_step_le hr hreg hα hcommon
          ⟨i₀, j₀, hij₀⟩ hprof_s (k (m + 1))
        have hαm : δ ≤ 1 - α (s + k (m + 1)) := by rw [hk_add (m + 1)]; exact hφP (m + 1)
        have hfacm : 1 - (1 - α (s + k (m + 1))) / (r : ℝ) ≤ 1 - δ / (r : ℝ) := by gcongr
        have hk_le : k m + 1 ≤ k (m + 1) := hk_mono (Nat.lt_succ_self m)
        calc
          A (k (m + 1) + 1) ≤ (1 - (1 - α (s + k (m + 1))) / (r : ℝ)) * A (k (m + 1)) := hstepm
          _ ≤ (1 - δ / (r : ℝ)) * A (k (m + 1)) :=
            mul_le_mul_of_nonneg_right hfacm (hA_nonneg _)
          _ ≤ (1 - δ / (r : ℝ)) * A (k m + 1) :=
            mul_le_mul_of_nonneg_left (hA_anti hk_le) hq_nonneg
          _ ≤ (1 - δ / (r : ℝ)) * ((1 - δ / (r : ℝ)) ^ (m + 1) * A 0) :=
            mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = (1 - δ / (r : ℝ)) ^ (m + 2) * A 0 := by rw [pow_succ']; ring
    have hpow_tendsto :
        Filter.Tendsto (fun m ↦ (1 - δ / (r : ℝ)) ^ (m + 1) * A 0) Filter.atTop (nhds 0) := by
      have hbase :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using hbase.mul_const (A 0)
    have hsubseq_tendsto : Filter.Tendsto (fun m ↦ A (k m + 1)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tendsto
        (fun m ↦ hA_nonneg (k m + 1)) hsubseq_bound
    have hA_tendsto : Filter.Tendsto A Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hsubseq_tendsto ⊢
      intro η hη
      obtain ⟨M, hM⟩ := hsubseq_tendsto η hη
      refine ⟨k M + 1, fun n hn ↦ ?_⟩
      have hM0 := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA_nonneg _)] at hM0 ⊢
      exact (hA_anti hn).trans_lt hM0
    have hA_tendsto' :
        Filter.Tendsto
          (fun n ↦
            edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ (n + s)))
          Filter.atTop (nhds 0) := by
      simpa [Nat.add_comm] using hA_tendsto
    exact (Filter.tendsto_add_atTop_iff_nat s).mp hA_tendsto'
  · push Not at hex
    have hzero :
        (fun t ↦ edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t)) =
          fun _ ↦ 0 := by
      ext t; exact edgeOpinionSpread_eq_zero_of_forall_not_adj hex _
    rw [hzero]
    exact tendsto_const_nhds

/-- Theorem `\label{Thm: consensus of mHK under group interaction}`: on an `(r - 1)`-regular locally
finite graph `G` with `r ≥ 1`, if `α t ∈ [0, 1]`, `\liminf_{t → ∞} α t < 1`,
`3 |N_i^s ∩ N_j^s| > 2 r` for every edge `(i, j)` of `G`, and the profile equals `G` at some time
`s`, then `\sup_{(i,j) ∈ E} ‖x_i(t) - x_j(t)‖ → 0` as `t → ∞`. -/
theorem tendsto_edgeOpinionSpread_mixedHKTrajectory_regular {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (hliminf : Filter.liminf α Filter.atTop < 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r < 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G) :
    Filter.Tendsto
      (fun t ↦ edgeOpinionSpread G (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t))
      Filter.atTop (nhds 0) := by
  obtain ⟨δ, hδ, hfreq⟩ := exists_frequently_one_sub_ge_of_liminf_lt_one hα hliminf
  exact tendsto_edgeOpinionSpread_mixedHKTrajectory_regular_of_frequently hr hreg hα hδ hfreq
    hcommon hprof_s

/-- Under the hypotheses of `tendsto_edgeOpinionSpread_mixedHKTrajectory_regular`, any two vertices
`i` and `j` in the same connected component of `G` satisfy `‖x_i(t) - x_j(t)‖ → 0` as `t → ∞`. -/
theorem tendsto_norm_sub_mixedHKTrajectory_regular_of_reachable {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (hliminf : Filter.liminf α Filter.atTop < 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r < 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G)
    {i j : V} (hreach : G.Reachable i j) :
    Filter.Tendsto
      (fun t ↦
        ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t i -
          mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t j‖)
      Filter.atTop (nhds 0) := by
  have hspread := tendsto_edgeOpinionSpread_mixedHKTrajectory_regular hr hreg hα hliminf hcommon
    hprof_s
  have hcommon_le : ∀ u v, G.Adj u v → 2 * r ≤ 3 * (commonClosedNeighbors G u v).card :=
    fun u v huv ↦ (hcommon u v huv).le
  refine hreach.elim fun p ↦ ?_
  clear hreach
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have hadj_tendsto :
        Filter.Tendsto
          (fun t ↦
            ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t u -
              mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t v‖)
          Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hspread
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      rw [Filter.eventually_atTop]
      refine ⟨s, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact norm_sub_le_edgeOpinionSpread
        (hkProfileGraph_mixedHKTrajectory_regular_add hr hreg hα hcommon_le hprof_s k) huv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hadj_tendsto.add ih) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    calc
      ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t u -
          mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t w‖
          = ‖(mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t u -
              mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t v) +
            (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t v -
              mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t w)‖ := by
          congr 1; abel
      _ ≤ ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t u -
            mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t v‖ +
          ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t v -
            mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t w‖ :=
          norm_add_le _ _

/-- Consensus on connected `(r - 1)`-regular locally finite graphs under group interaction:
under the hypotheses of `tendsto_edgeOpinionSpread_mixedHKTrajectory_regular`, if `G` is connected,
then `‖x_i(t) - x_j(t)‖ → 0` as `t → ∞` for all vertices `i, j : V`. -/
theorem tendsto_norm_sub_mixedHKTrajectory_regular_of_connected {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {r : ℕ} (hr : 1 ≤ r)
    (hreg : G.IsRegularOfDegree (r - 1)) {α : ℕ → ℝ}
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (hliminf : Filter.liminf α Filter.atTop < 1)
    (hcommon : ∀ i j, G.Adj i j → 2 * r < 3 * (commonClosedNeighbors G i j).card)
    {ε : ℝ} {x₀ : V → E} {s : ℕ}
    (hprof_s : hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ s) = G)
    (i j : V) :
    Filter.Tendsto
      (fun t ↦
        ‖mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t i -
          mixedHKTrajectory G (fun _ ↦ G) ε (fun t _ ↦ α t) x₀ t j‖)
      Filter.atTop (nhds 0) :=
  tendsto_norm_sub_mixedHKTrajectory_regular_of_reachable hr hreg hα hliminf hcommon hprof_s
    (hconn.preconnected i j)

end RegularConsensus

end Papers.arxiv_2408_03713
