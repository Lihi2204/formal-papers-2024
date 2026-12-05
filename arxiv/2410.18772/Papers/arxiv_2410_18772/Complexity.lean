module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Melent'ev, "Search for shortest paths
   based on a projective description of unweighted graphs", arXiv:2410.18772,
   https://arxiv.org/abs/2410.18772, DOI: https://doi.org/10.1134/S1995080225610161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2410_18772.Algorithm

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Complexity Analysis: Stage-2 Bounds, Stage-1 Cost Models, and Refutations

This module formalizes Section 4 ("Complexity estimate", `paper.md:203-225`) of `arXiv:2410.18772`:

* **Verified Stage-2 & diameter results (§4, `paper.md:210-212,222`)**:
  - `stage2_spsp_steps_le_diameter`: single-path sampling from a precomputed row $B(u)$ takes exact
    steps `dist G u v ≤ eccentricity G u ≤ diameter G`.
  - `diameter_completeGraph` ($D(K_n) = 1$), `diameter_pathGraph` ($D(P_n) = n - 1$),
    `diameter_le_card_sub_one` ($D(G) \le n - 1$), `one_lt_diameter_lt_card_of_not_complete`
    ($1 < D(G) < n$ for connected non-complete graphs), and `stage2_antitone_in_edges` (adding
    edges monotonically decreases distances, eccentricities, and diameter).
  - `ssspSampleCost_bounds`, `ssspSampleCost_completeGraph` ($n - 1 = \Theta(n)$), and
    `ssspSampleCost_pathGraph_zero` ($n(n-1)/2 = \Theta(n^2)$).
* **True Stage-1 upper bounds and special case $K_n$**:
  - `stage1MatrixReads_le` ($O(n^2)$), `stage1ListScans_le` ($O(m)$), and
    `stage1_completeGraph_linear` ($T_1(K_n) = n - 1 = O(n)$).
* **Formal Refutations (§4, `paper.md:206,208,212,214,224`)**:
  - `refute_pathGraph_diameter_eq_card`: $D(P_n) = n - 1 \ne n$.
  - `refute_space_S2_linear_predRow` & `refute_space_S2_quadratic_spm`: on $K_{k,k}$ ($n = 2k$),
    full row $B(u)$ stores $k^2 = n^2/4$ entries and full SPM stores $2k^3 = n^3/4$ entries.
  - `refute_stage1_linear_matrix_pathGraph`, `not_isBigO_pathGraphStage1MatrixReads_linear`,
    `refute_stage1_linear_time_matrix_and_list`, and `refute_stage1_apsp_quadratic_time`:
    disproving $T_1 = O(n)$ and $T_1^{\mathrm{APSP}} = O(n^2)$ in both matrix and list models.
-/

public section

namespace Papers.arxiv_2410_18772

open scoped BigOperators
open Asymptotics Filter

private theorem sum_Icc_sub_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (n - k) = n * (n - 1) / 2 := by
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), (n - k) = ∑ i ∈ Finset.range n, i := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), zero_add]
      refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _
        rfl
  rw [hsum, Finset.sum_range_id]

section DiameterAndStage2

variable {V : Type*}

/-- Every finite strongly connected digraph has extended diameter at most `|V| - 1`. -/
theorem ediameter_le_card_sub_one [Fintype V] {G : Digraph V} (hG : IsStronglyConnected G) :
    ediameter G ≤ (Fintype.card V - 1 : ℕ) := by
  rw [ediameter_eq_iSup]
  refine iSup_le fun u ↦ ?_
  rw [outEccentricity_eq_iSup]
  exact iSup_le fun v ↦ edist_le_card_sub_one (isStronglyConnected_iff.mp hG u v)

/-- Every finite strongly connected digraph has finite diameter at most `|V| - 1`
(§4, `paper.md:212`). -/
theorem diameter_le_card_sub_one [Fintype V] {G : Digraph V} (hG : IsStronglyConnected G) :
    diameter G ≤ Fintype.card V - 1 := by
  have hle := ediameter_le_card_sub_one hG
  have hne : ediameter G ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [diameter_eq_toNat]
  have hcoe : ((ediameter G).toNat : ℕ∞) ≤ (Fintype.card V - 1 : ℕ) := by
    rwa [ENat.natCast_toNat hne]
  exact_mod_cast hcoe

/-- Finite coercion of `outEccentricity` when `OutReachableAll G u`. -/
theorem coe_eccentricity_eq_outEccentricity [Finite V] {G : Digraph V} {u : V}
    (hu : OutReachableAll G u) : (eccentricity G u : ℕ∞) = outEccentricity G u := by
  have := Fintype.ofFinite V
  have hle : outEccentricity G u ≤ (Fintype.card V - 1 : ℕ) := by
    rw [outEccentricity_eq_iSup]
    exact iSup_le fun v ↦ edist_le_card_sub_one (outReachableAll_iff.mp hu v)
  rw [eccentricity_eq_toNat, ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)]

/-- Finite coercion of `ediameter` when `IsStronglyConnected G`. -/
theorem coe_diameter_eq_ediameter [Finite V] {G : Digraph V} (hG : IsStronglyConnected G) :
    (diameter G : ℕ∞) = ediameter G := by
  have := Fintype.ofFinite V
  have hle := ediameter_le_card_sub_one hG
  rw [diameter_eq_toNat, ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)]

/-- In a strongly connected finite digraph, `dist G u v ≤ eccentricity G u ≤ diameter G`. -/
theorem dist_le_eccentricity_le_diameter [Finite V] {G : Digraph V} (hG : IsStronglyConnected G)
    (u v : V) : dist G u v ≤ eccentricity G u ∧ eccentricity G u ≤ diameter G := by
  have hreach : edist G u v ≠ ⊤ :=
    edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG u v)
  have h1 : (dist G u v : ℕ∞) ≤ (eccentricity G u : ℕ∞) := by
    rw [coe_dist_eq_edist hreach, coe_eccentricity_eq_outEccentricity (hG.outReachableAll u)]
    exact edist_le_outEccentricity G u v
  have h2 : (eccentricity G u : ℕ∞) ≤ (diameter G : ℕ∞) := by
    rw [coe_eccentricity_eq_outEccentricity (hG.outReachableAll u),
      coe_diameter_eq_ediameter hG, ediameter_eq_iSup]
    exact le_iSup (fun w ↦ outEccentricity G w) u
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Stage-2 SPSP step-count bound (§4, `paper.md:210`)**:
sampling one shortest path from a precomputed refined projection row takes exact steps
`dist G u v ≤ eccentricity G u ≤ diameter G`. -/
theorem stage2_spsp_steps_le_diameter [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : IsStronglyConnected G) {u v : V} {pred : V → Option V}
    (hpred : IsSinglePredSelector (refinedPredRow G u) u pred) :
    extractShortestPathSteps pred v = dist G u v ∧
      extractShortestPathSteps pred v ≤ eccentricity G u ∧
      eccentricity G u ≤ diameter G := by
  have hreach : edist G u v ≠ ⊤ :=
    edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG u v)
  have hsteps := (extractShortestPath_correct G hpred hreach).2
  have hbd := dist_le_eccentricity_le_diameter hG u v
  exact ⟨hsteps, hsteps ▸ hbd.1, hbd.2⟩

/-- **Inverse density monotonicity of Stage-2 sampling (§4, `paper.md:212`)**:
adding edges or arcs to a strongly connected graph cannot increase pairwise distances,
eccentricities, or diameter. -/
theorem stage2_antitone_in_edges [Finite V] {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂)
    (hG₁ : IsStronglyConnected G₁) (u v : V) :
    dist G₂ u v ≤ dist G₁ u v ∧
      eccentricity G₂ u ≤ eccentricity G₁ u ∧
      diameter G₂ ≤ diameter G₁ := by
  have hG₂ : IsStronglyConnected G₂ := by
    refine isStronglyConnected_iff.mpr fun a b ↦ ?_
    have h1 : edist G₁ a b ≠ ⊤ :=
      edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG₁ a b)
    exact edist_ne_top_iff_nonempty.mp (ne_top_of_le_ne_top h1 (edist_anti hle a b))
  have hd : (dist G₂ u v : ℕ∞) ≤ (dist G₁ u v : ℕ∞) := by
    rw [coe_dist_eq_edist (edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG₂ u v)),
      coe_dist_eq_edist (edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG₁ u v))]
    exact edist_anti hle u v
  have he : (eccentricity G₂ u : ℕ∞) ≤ (eccentricity G₁ u : ℕ∞) := by
    rw [coe_eccentricity_eq_outEccentricity (hG₂.outReachableAll u),
      coe_eccentricity_eq_outEccentricity (hG₁.outReachableAll u)]
    exact outEccentricity_anti hle u
  have hD : (diameter G₂ : ℕ∞) ≤ (diameter G₁ : ℕ∞) := by
    rw [coe_diameter_eq_ediameter hG₂, coe_diameter_eq_ediameter hG₁]
    exact ediameter_anti hle
  exact ⟨by exact_mod_cast hd, by exact_mod_cast he, by exact_mod_cast hD⟩

/-- Every nontrivial finite strongly connected digraph has diameter at least `1`
(§4, `D(G) = Ω(1)`, `paper.md:212`). -/
theorem one_le_diameter_of_nontrivial [Finite V] [Nontrivial V] {G : Digraph V}
    (hG : IsStronglyConnected G) : 1 ≤ diameter G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hreach : edist G u v ≠ ⊤ :=
    edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hG u v)
  have hpos : 0 < dist G u v := by
    by_contra h0
    have hz : dist G u v = 0 := Nat.eq_zero_of_not_pos h0
    have hcoe := coe_dist_eq_edist hreach
    rw [hz, Nat.cast_zero] at hcoe
    exact huv (edist_eq_zero_iff.mp hcoe.symm)
  have hbd := dist_le_eccentricity_le_diameter hG u v
  omega

/-- **Complete graph diameter (§4, `paper.md:212`)**: for `n ≥ 2`, the complete graph $K_n$ has
diameter `1`. -/
theorem diameter_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    diameter (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : IsStronglyConnected (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) := by
    refine isStronglyConnected_iff.mpr fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨TauCeti.ArrowWalk.nil u⟩
    · exact ⟨(TauCeti.ArrowWalk.nil u).cons ⟨huv⟩⟩
  have hle : ediameter (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ≤ (1 : ℕ) := by
    rw [ediameter_eq_iSup]
    refine iSup_le fun u ↦ ?_
    rw [outEccentricity_eq_iSup]
    refine iSup_le fun v ↦ ?_
    rw [edist_ofSimpleGraph]
    by_cases huv : u = v
    · subst huv; simp
    · rw [SimpleGraph.edist_top_of_ne huv]; rfl
  have hle_nat : diameter (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ≤ 1 := by
    have hcoe := coe_diameter_eq_ediameter hconn
    rw [← hcoe] at hle
    exact_mod_cast hle
  exact le_antisymm hle_nat (one_le_diameter_of_nontrivial hconn)

/-- **Path graph diameter (§4, `paper.md:212`)**: for `n ≥ 1`, the path graph $P_n$ (on `n`
vertices with `m = n - 1` edges) is strongly connected and has exact diameter `n - 1`. -/
theorem diameter_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    IsStronglyConnected (ofSimpleGraph (SimpleGraph.pathGraph n)) ∧
      diameter (ofSimpleGraph (SimpleGraph.pathGraph n)) = n - 1 := by
  have hconn : IsStronglyConnected (ofSimpleGraph (SimpleGraph.pathGraph n)) := by
    refine isStronglyConnected_iff.mpr fun u v ↦ ?_
    rw [← edist_ne_top_iff_nonempty, edist_ofSimpleGraph, SimpleGraph.edist_pathGraph]
    exact ENat.natCast_ne_top _
  refine ⟨hconn, le_antisymm (diameter_le_card_sub_one hconn |>.trans (by simp)) ?_⟩
  have h0n : edist (ofSimpleGraph (SimpleGraph.pathGraph n)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      (n - 1 : ℕ) := by
    rw [edist_ofSimpleGraph, SimpleGraph.edist_pathGraph]
    simp
  have hle : ((n - 1 : ℕ) : ℕ∞) ≤ ediameter (ofSimpleGraph (SimpleGraph.pathGraph n)) := by
    rw [← h0n, ediameter_eq_iSup]
    exact (edist_le_outEccentricity _ _ _).trans (le_iSup _ _)
  rw [← coe_diameter_eq_ediameter hconn] at hle
  exact_mod_cast hle

/-- **Formalization note / off-by-one refutation (§4, `paper.md:212`)**:
Section 4 states `$D(n, m) = n$` for linear graphs ($P_n$ with $n \ge 3, m = n - 1$), whereas
the exact diameter is `n - 1 ≠ n`. -/
theorem refute_pathGraph_diameter_eq_card {n : ℕ} (hn : 3 ≤ n) :
    diameter (ofSimpleGraph (SimpleGraph.pathGraph n)) = n - 1 ∧
      diameter (ofSimpleGraph (SimpleGraph.pathGraph n)) ≠ n := by
  have hd := (diameter_pathGraph (by omega : 1 ≤ n)).2
  exact ⟨hd, by omega⟩

/-- **Intermediate-density diameter bounds (§4, `paper.md:212`)**:
any connected non-complete simple graph on `n` vertices satisfies `1 < D(G) ≤ n - 1 < n`. -/
theorem one_lt_diameter_lt_card_of_not_complete [Fintype V] {S : SimpleGraph V}
    (hconn : S.Connected) (hnot : S ≠ ⊤) :
    1 < diameter (ofSimpleGraph S) ∧ diameter (ofSimpleGraph S) < Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  have hsc : IsStronglyConnected (ofSimpleGraph S) := by
    refine isStronglyConnected_iff.mpr fun u v ↦ ?_
    rw [← edist_ne_top_iff_nonempty, edist_ofSimpleGraph]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn u v)
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hlt : diameter (ofSimpleGraph S) < Fintype.card V := by
    have hle := diameter_le_card_sub_one hsc
    omega
  refine ⟨?_, hlt⟩
  have hex : ∃ u v : V, u ≠ v ∧ ¬ S.Adj u v := by
    by_contra hall
    push Not at hall
    apply hnot
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.ne, fun hne ↦ hall u v hne⟩
  obtain ⟨u, v, huv, hnadj⟩ := hex
  have h2 : 1 < S.dist u v := (hconn u v).one_lt_dist_of_ne_of_not_adj huv hnadj
  have hdist : dist (ofSimpleGraph S) u v = S.dist u v := dist_ofSimpleGraph S u v
  have hbd := dist_le_eccentricity_le_diameter hsc u v
  omega

/-- Total Stage-2 step count to extract one explicit shortest path from `u` to each of the `n`
vertices of `G` (SSSP Stage-2 complexity, §4, `paper.md:222`). -/
noncomputable def ssspSampleCost [Fintype V] (G : Digraph V) (u : V) : ℕ :=
  ∑ v : V, dist G u v

theorem ssspSampleCost_eq_sum_dist [Fintype V] (G : Digraph V) (u : V) :
    ssspSampleCost G u = ∑ v : V, dist G u v := by
  rfl

/-- `ssspSampleCost G u` equals the sum of Stage-2 extraction steps over all targets `v : V`. -/
theorem ssspSampleCost_eq_sum_extractSteps [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {u : V} (hu : OutReachableAll G u) {pred : V → Option V}
    (hpred : IsSinglePredSelector (refinedPredRow G u) u pred) :
    ssspSampleCost G u = ∑ v : V, extractShortestPathSteps pred v := by
  rw [ssspSampleCost_eq_sum_dist]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hreach : edist G u v ≠ ⊤ := edist_ne_top_iff_nonempty.mpr (outReachableAll_iff.mp hu v)
  exact (extractShortestPath_correct G hpred hreach).2.symm

/-- **Stage-2 SSSP sampling on $K_n$ (§4, `paper.md:222`)**: equals `n - 1` (`Θ(n)`). -/
theorem ssspSampleCost_completeGraph {n : ℕ} (u : Fin n) :
    ssspSampleCost (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) u = n - 1 := by
  rw [ssspSampleCost_eq_sum_dist]
  have hterm : ∀ v : Fin n,
      dist (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) u v = if u = v then 0 else 1 := by
    intro v
    rw [dist_ofSimpleGraph]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, SimpleGraph.dist_top_of_ne huv]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hcompl : (Finset.univ.filter fun v : Fin n ↦ ¬ u = v) = Finset.univ.erase u := by
    ext v
    simp [eq_comm]
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- **Stage-2 SSSP sampling on $P_n$ from endpoint `0` (§4, `paper.md:222`)**:
equals `n * (n - 1) / 2` (`Θ(n^2)`). -/
theorem ssspSampleCost_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    ssspSampleCost (ofSimpleGraph (SimpleGraph.pathGraph n)) ⟨0, hn⟩ = n * (n - 1) / 2 := by
  rw [ssspSampleCost_eq_sum_dist]
  have hterm : ∀ v : Fin n,
      dist (ofSimpleGraph (SimpleGraph.pathGraph n)) ⟨0, hn⟩ v = v.val := by
    intro v
    rw [dist_eq_toNat_edist, edist_ofSimpleGraph, SimpleGraph.edist_pathGraph]
    simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id]

/-- **Universal Stage-2 SSSP sampling bounds (§4, `paper.md:222`)**:
for any finite `u`-out-reachable digraph on `n` vertices,
`n - 1 ≤ ssspSampleCost G u ≤ n * (n - 1) / 2`. -/
theorem ssspSampleCost_bounds [Fintype V] {G : Digraph V} {u : V} (hu : OutReachableAll G u) :
    Fintype.card V - 1 ≤ ssspSampleCost G u ∧
      ssspSampleCost G u ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have hreach : ∀ v : V, edist G u v ≠ ⊤ := fun v ↦
    edist_ne_top_iff_nonempty.mpr (outReachableAll_iff.mp hu v)
  have hle_n : ∀ v : V, dist G u v ≤ Fintype.card V - 1 := by
    intro v
    have h1 := edist_le_card_sub_one (outReachableAll_iff.mp hu v)
    rw [← coe_dist_eq_edist (hreach v)] at h1
    exact_mod_cast h1
  constructor
  · rw [ssspSampleCost_eq_sum_dist]
    have hge1 : ∀ v ∈ Finset.univ.erase u, 1 ≤ dist G u v := by
      intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      by_contra h0
      have hz : dist G u v = 0 := by omega
      have hcoe := coe_dist_eq_edist (hreach v)
      rw [hz, Nat.cast_zero] at hcoe
      exact hvu (edist_eq_zero_iff.mp hcoe.symm).symm
    calc
      Fintype.card V - 1 = (Finset.univ.erase u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      _ = ∑ _v ∈ Finset.univ.erase u, 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.erase u, dist G u v := Finset.sum_le_sum hge1
      _ ≤ ∑ v : V, dist G u v :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset u Finset.univ)
  · rw [ssspSampleCost_eq_sum_dist]
    have htail : ∀ v : V,
        dist G u v = ∑ k ∈ Finset.Icc 1 (Fintype.card V - 1), if k ≤ dist G u v then 1 else 0 := by
      intro v
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.Icc 1 (Fintype.card V - 1)).filter (fun k ↦ k ≤ dist G u v) =
          Finset.Icc 1 (dist G u v) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have := hle_n v
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl fun v _ ↦ htail v]
    rw [Finset.sum_comm]
    have hlevel_card : ∀ k ∈ Finset.Icc 1 (Fintype.card V - 1),
        (∑ v : V, if k ≤ dist G u v then 1 else 0) ≤ Fintype.card V - k := by
      intro k hk
      rw [Finset.sum_boole, Nat.cast_id]
      by_cases hex : ∃ v : V, k ≤ dist G u v
      · obtain ⟨v, hv⟩ := hex
        obtain ⟨l, hshort⟩ := exists_isShortestPath_of_nonempty (outReachableAll_iff.mp hu v)
        have hlen : l.length - 1 = dist G u v := by
          have := hshort.edist_eq
          rw [← coe_dist_eq_edist (hreach v)] at this
          exact_mod_cast this
        have hex_dist : ∀ j : Fin k, ∃ w : V, dist G u w = j.val := by
          intro j
          have hj : j.val < l.length := by omega
          have hed := (bellman_dijkstra_prefix hshort hj).1
          refine ⟨l[j.val], ?_⟩
          rw [dist_eq_toNat_edist, hed, ENat.toNat_natCast]
        let f : Fin k → V := fun j ↦ (hex_dist j).choose
        have hf_dist : ∀ j : Fin k, dist G u (f j) = j.val := fun j ↦ (hex_dist j).choose_spec
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ heq
          apply Fin.ext
          have := congrArg (dist G u) heq
          rwa [hf_dist, hf_dist] at this
        have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun w : V ↦ ¬ k ≤ dist G u w) := by
          intro w hw
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hf_dist]
          exact Nat.not_le.mpr j.isLt
        have hsmall : k ≤ (Finset.univ.filter (fun w : V ↦ ¬ k ≤ dist G u w)).card := by
          calc
            k = (Finset.univ : Finset (Fin k)).card := by simp
            _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (Finset.univ.filter (fun w : V ↦ ¬ k ≤ dist G u w)).card :=
              Finset.card_le_card hsub
        have hpart : (Finset.univ.filter fun w : V ↦ k ≤ dist G u w).card +
            (Finset.univ.filter fun w : V ↦ ¬ k ≤ dist G u w).card = Fintype.card V := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁)]
          have hun : (Finset.univ.filter fun w : V ↦ k ≤ dist G u w) ∪
              (Finset.univ.filter fun w : V ↦ ¬ k ≤ dist G u w) = Finset.univ := by
            ext w; simp; omega
          rw [hun, Finset.card_univ]
        omega
      · push Not at hex
        have hemp : (Finset.univ.filter fun v : V ↦ k ≤ dist G u v) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact Nat.not_le.mpr (hex v)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    calc
      ∑ k ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ v : V, (if k ≤ dist G u v then 1 else 0)
        ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V - 1), (Fintype.card V - k) :=
          Finset.sum_le_sum hlevel_card
      _ = Fintype.card V * (Fintype.card V - 1) / 2 := sum_Icc_sub_eq (Fintype.card V)

end DiameterAndStage2

section Stage1CostModels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total number of predecessor entries stored across all cells of row $B(u)$
(exact output size / Stage-2 row space $S_2$, §3.1 & §4, `paper.md:206`). -/
@[expose]
def predRowTotalEntries (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ v : V, (refinedPredRow G u v).card

/-- Total number of predecessor entries stored across all `n` rows of the Shortest Path Matrix
(exact APSP Stage-2 space $S_2$, §3.1 Table 5 & §4, `paper.md:206`). -/
@[expose]
def spmTotalEntries (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u : V, predRowTotalEntries G u

/-- Exact number of unblocked adjacency-matrix cells inspected by the §3.1 algorithm for source `u`
(giving free early stopping once `|V_A| = |V|` or `V_k = ∅`, and free skipping of blocked columns
$V_A$, §3.1 & §4, `paper.md:161-162,208`). -/
@[expose]
def stage1MatrixReads (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V - 1),
    (refineIter G u k).frontier.card * (Fintype.card V - (refineIter G u k).visited.card)

/-- Exact number of adjacency-list entries scanned by the §3.1 algorithm for source `u`
(giving free early stopping once `|V_A| = |V|`, §3.1 & §4, `paper.md:161-162,208`). -/
@[expose]
def stage1ListScans (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V - 1),
    if (refineIter G u k).visited.card = Fintype.card V then 0
    else ∑ x ∈ (refineIter G u k).frontier, (outNeighbors G x).card

/-- Distinct levels of `refineIter` have disjoint frontiers (each vertex has a unique distance). -/
theorem refineIter_frontier_pairwiseDisjoint (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    Set.PairwiseDisjoint (Finset.range (Fintype.card V - 1) : Set ℕ)
      (fun k ↦ (refineIter G u k).frontier) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_refineIter_frontier_iff] at hv₁ hv₂
  have heq : (k₁ : ℕ∞) = (k₂ : ℕ∞) := hv₁.symm.trans hv₂
  exact hne (by exact_mod_cast heq)

/-- **True Stage-1 upper bound (adjacency-matrix model)**:
at most `n * (n - 1) = O(n^2)` matrix reads for every graph on `n` vertices. -/
theorem stage1MatrixReads_le (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    stage1MatrixReads G u ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hvis_pos : ∀ k : ℕ, 1 ≤ (refineIter G u k).visited.card := by
    intro k
    refine Finset.card_pos.mpr ⟨u, ?_⟩
    rw [mem_refineIter_visited_iff, edist_self]
    exact bot_le
  have hsum_front : (∑ k ∈ Finset.range (Fintype.card V - 1), (refineIter G u k).frontier.card) ≤
      Fintype.card V := by
    rw [← Finset.card_biUnion (refineIter_frontier_pairwiseDisjoint G u)]
    exact Finset.card_le_univ _
  calc
    stage1MatrixReads G u
      ≤ ∑ k ∈ Finset.range (Fintype.card V - 1),
          (refineIter G u k).frontier.card * (Fintype.card V - 1) := by
        refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ ?_
        have := hvis_pos k
        omega
    _ = (∑ k ∈ Finset.range (Fintype.card V - 1), (refineIter G u k).frontier.card) *
          (Fintype.card V - 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ Fintype.card V * (Fintype.card V - 1) := Nat.mul_le_mul_right _ hsum_front

/-- **True Stage-1 upper bound (adjacency-list model)**:
at most `∑ v, |N(v)|` (= number of directed arcs / twice number of undirected edges, matching
standard BFS $O(n + m)$). -/
theorem stage1ListScans_le (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    stage1ListScans G u ≤ ∑ v : V, (outNeighbors G v).card := by
  calc
    stage1ListScans G u
      ≤ ∑ k ∈ Finset.range (Fintype.card V - 1),
          ∑ x ∈ (refineIter G u k).frontier, (outNeighbors G x).card := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
    _ = ∑ x ∈ (Finset.range (Fintype.card V - 1)).biUnion (fun k ↦ (refineIter G u k).frontier),
          (outNeighbors G x).card :=
        (Finset.sum_biUnion (refineIter_frontier_pairwiseDisjoint G u)).symm
    _ ≤ ∑ v : V, (outNeighbors G v).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Computable complete loopless digraph $K_n$ on `Fin n`, equal to `ofSimpleGraph ⊤`. -/
abbrev completeSimpleDigraph (n : ℕ) : Digraph (Fin n) :=
  Digraph.mk' fun i j : Fin n ↦ i != j

theorem completeSimpleDigraph_eq (n : ℕ) :
    completeSimpleDigraph n = ofSimpleGraph (⊤ : SimpleGraph (Fin n)) := by
  ext i j
  change (i != j) = true ↔ i ≠ j
  simp

/-- **Special case $K_n$**: on the complete graph $K_n$ (`n ≥ 2`), Stage 1 stops immediately at
`k = 1` in `n - 1` matrix reads and `n - 1` adjacency-list scans (explaining why the paper
observed linear work at the extreme $K_n$). -/
theorem stage1_completeGraph_linear {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    stage1MatrixReads (completeSimpleDigraph n) u = n - 1 ∧
      stage1ListScans (completeSimpleDigraph n) u = n - 1 := by
  have hvis_ge1 : ∀ k, 1 ≤ k →
      (refineIter (completeSimpleDigraph n) u k).visited.card = Fintype.card (Fin n) := by
    intro k hk
    rw [refineIter_visited_card_eq_iff, completeSimpleDigraph_eq, outEccentricity_eq_iSup]
    refine iSup_le fun v ↦ ?_
    rw [edist_ofSimpleGraph]
    by_cases huv : u = v
    · subst huv; simp
    · rw [SimpleGraph.edist_top_of_ne huv]
      exact_mod_cast hk
  have hcard_eq : Fintype.card (Fin n) - 1 = (Fintype.card (Fin n) - 2) + 1 := by simp; omega
  constructor
  · unfold stage1MatrixReads
    rw [hcard_eq, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (Fintype.card (Fin n) - 2),
        (refineIter (completeSimpleDigraph n) u (k + 1)).frontier.card *
          (Fintype.card (Fin n) -
            (refineIter (completeSimpleDigraph n) u (k + 1)).visited.card) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hvis_ge1 (k + 1) (Nat.succ_pos k), Nat.sub_self, mul_zero]
    rw [hrest, zero_add]
    simp [refineIter_zero, refineInit_frontier, refineInit_visited]
  · unfold stage1ListScans
    rw [hcard_eq, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (Fintype.card (Fin n) - 2),
        (if (refineIter (completeSimpleDigraph n) u (k + 1)).visited.card = Fintype.card (Fin n)
          then 0
          else ∑ x ∈ (refineIter (completeSimpleDigraph n) u (k + 1)).frontier,
            (outNeighbors (completeSimpleDigraph n) x).card) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [hvis_ge1 (k + 1) (Nat.succ_pos k), ↓reduceIte]
    rw [hrest, zero_add]
    have hne : (refineIter (completeSimpleDigraph n) u 0).visited.card ≠
        Fintype.card (Fin n) := by
      simp [refineIter_zero, refineInit_visited]
      omega
    simp only [hne, ↓reduceIte]
    rw [refineIter_zero, refineInit_frontier, Finset.sum_singleton]
    have hneigh : outNeighbors (completeSimpleDigraph n) u = Finset.univ.erase u := by
      ext v
      rw [mem_outNeighbors, completeSimpleDigraph_eq, ofSimpleGraph_adj, SimpleGraph.top_adj,
        Finset.mem_erase, and_iff_left (Finset.mem_univ v), ne_comm]
    rw [hneigh, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

end Stage1CostModels

section Case2AlgorithmRefutations

/-- Computable path digraph $P_n$ on `Fin n`, equal to `ofSimpleGraph (SimpleGraph.pathGraph n)`.
-/
abbrev pathSimpleDigraph (n : ℕ) : Digraph (Fin n) :=
  Digraph.mk' fun i j : Fin n ↦ decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

theorem pathSimpleDigraph_eq (n : ℕ) :
    pathSimpleDigraph n = ofSimpleGraph (SimpleGraph.pathGraph n) := by
  ext i j
  change decide (i.val + 1 = j.val ∨ j.val + 1 = i.val) = true ↔ (SimpleGraph.pathGraph n).Adj i j
  rw [decide_eq_true_eq, SimpleGraph.pathGraph_adj]

/-- Helper wrapper for the path-graph Stage-1 matrix read count on `Fin n`. -/
def pathGraphStage1MatrixReads (n : ℕ) : ℕ :=
  if hn : 0 < n then stage1MatrixReads (pathSimpleDigraph n) ⟨0, hn⟩ else 0

/-- Exact Stage-1 matrix-read count on the path graph $P_n$ from vertex `0`: `n * (n - 1) / 2`. -/
theorem pathGraphStage1MatrixReads_eq (n : ℕ) :
    pathGraphStage1MatrixReads n = n * (n - 1) / 2 := by
  by_cases hn : 0 < n
  · unfold pathGraphStage1MatrixReads
    simp only [hn, ↓reduceDIte]
    have hdist : ∀ v : Fin n, edist (pathSimpleDigraph n) ⟨0, hn⟩ v = (v.val : ℕ∞) := by
      intro v
      rw [pathSimpleDigraph_eq, edist_ofSimpleGraph, SimpleGraph.edist_pathGraph]
      simp
    have hfront : ∀ k < n - 1,
        (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).frontier.card = 1 := by
      intro k hk
      have heq : (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).frontier = {⟨k, by omega⟩} := by
        ext v
        rw [mem_refineIter_frontier_iff, hdist, Finset.mem_singleton]
        constructor
        · intro h
          have hv : v.val = k := by exact_mod_cast h
          exact Fin.ext hv
        · rintro rfl; rfl
      rw [heq, Finset.card_singleton]
    have hvis : ∀ k < n - 1,
        (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).visited.card = k + 1 := by
      intro k hk
      have heq : (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).visited =
          (Finset.range (k + 1)).attach.image fun j ↦ ⟨j.1, by
            have := Finset.mem_range.mp j.2; omega⟩ := by
        ext v
        rw [mem_refineIter_visited_iff, hdist, Finset.mem_image]
        constructor
        · intro hle
          have hv : v.val ≤ k := by exact_mod_cast hle
          exact ⟨⟨v.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
        · rintro ⟨⟨j, hj⟩, -, rfl⟩
          have hj' := Finset.mem_range.mp hj
          exact_mod_cast (show j ≤ k by omega)
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro ⟨a, _⟩ ⟨b, _⟩ hab
        exact Subtype.ext (congrArg Fin.val hab)
    unfold stage1MatrixReads
    rw [Fintype.card_fin]
    have hsum : ∑ k ∈ Finset.range (n - 1),
        (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).frontier.card *
          (n - (refineIter (pathSimpleDigraph n) ⟨0, hn⟩ k).visited.card) =
        ∑ k ∈ Finset.range (n - 1), (n - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [hfront k hk', hvis k hk', one_mul]
    rw [hsum]
    have hshift : ∑ k ∈ Finset.range (n - 1), (n - (k + 1)) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (n - k) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hshift, sum_Icc_sub_eq]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [pathGraphStage1MatrixReads]

/-- **Refutation (Stage-1 linear time in matrix model on $P_n$, §4, `paper.md:208,212`)**:
even on the sparsest connected graphs (path graphs $P_n$, $m = n - 1$), Stage 1 performs
`n * (n - 1) / 2` unblocked matrix reads, which is NOT `O(n)`. -/
theorem refute_stage1_linear_matrix_pathGraph :
    ¬ ∃ C : ℕ, ∀ n ≥ 3, pathGraphStage1MatrixReads n ≤ C * n := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 3) (by omega)
  rw [pathGraphStage1MatrixReads_eq] at h
  have hsub : 2 * C + 3 - 1 = 2 * C + 2 := by omega
  rw [hsub] at h
  have hgt : C * (2 * C + 3) < (2 * C + 3) * (2 * C + 2) / 2 := by
    have hmul : (2 * C + 3) * (2 * C + 2) = 2 * ((2 * C + 3) * (C + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega : 0 < 2)]
    nlinarith
  omega

/-- Asymptotic (`Asymptotics.IsBigO`) refutation of $T_1 = O(n)$ on path graphs in the
adjacency-matrix model. -/
theorem not_isBigO_pathGraphStage1MatrixReads_linear :
    ¬ (fun n : ℕ ↦ (pathGraphStage1MatrixReads n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  obtain ⟨C, hC⟩ := exists_nat_gt c
  let n := max N (2 * C + 3)
  have hnN : N ≤ n := le_max_left _ _
  have hnC : 2 * C + 3 ≤ n := le_max_right _ _
  have hbound := hN n hnN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    pathGraphStage1MatrixReads_eq] at hbound
  have hnat : (C + 1) * n ≤ n * (n - 1) / 2 := by
    have hmul : 2 * ((C + 1) * n) ≤ n * (n - 1) := by
      have : 2 * (C + 1) ≤ n - 1 := by omega
      calc
        2 * ((C + 1) * n) = n * (2 * (C + 1)) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n this
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
  have hreal : ((C + 1 : ℕ) : ℝ) * (n : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : c * (n : ℝ) < ((C + 1 : ℕ) : ℝ) * (n : ℝ) := by
    apply mul_lt_mul_of_pos_right _ hn_pos
    push_cast
    linarith
  linarith

/-- Balanced complete bipartite graph $K_{k,k}$ on `Fin k ⊕ Fin k` (`2k` vertices, `k^2` undirected
edges), equal to Mathlib's `Digraph.completeBipartiteGraph (Fin k) (Fin k)`. -/
abbrev completeBipartite (k : ℕ) : Digraph (Fin k ⊕ Fin k) :=
  Digraph.mk' fun u v : Fin k ⊕ Fin k ↦ (u.isLeft && v.isRight) || (u.isRight && v.isLeft)

theorem completeBipartite_eq_mathlib (k : ℕ) :
    completeBipartite k = Digraph.completeBipartiteGraph (Fin k) (Fin k) := by
  ext u v
  change ((u.isLeft && v.isRight) || (u.isRight && v.isLeft)) = true ↔ _
  simp [Digraph.completeBipartiteGraph]

/-- `completeBipartite k` is a simple (loopless) mixed graph. -/
theorem completeBipartite_isSimpleMixedGraph (k : ℕ) :
    IsSimpleMixedGraph (completeBipartite k) := by
  refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
  rw [completeBipartite_eq_mathlib] at hv
  cases v <;> simp [Digraph.completeBipartiteGraph] at hv

/-- For every `k ≥ 1`, `completeBipartite k` is strongly connected (and symmetric/undirected). -/
theorem completeBipartite_stronglyConnected {k : ℕ} (hk : 1 ≤ k) :
    IsStronglyConnected (completeBipartite k) := by
  refine isStronglyConnected_iff.mpr fun u v ↦ ?_
  let z : Fin k := ⟨0, hk⟩
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have h1 : (completeBipartite k).Adj (Sum.inl a) (Sum.inr z) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      have h2 : (completeBipartite k).Adj (Sum.inr z) (Sum.inl b) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      exact ⟨((TauCeti.ArrowWalk.nil (Sum.inl a)).cons ⟨h1⟩).cons ⟨h2⟩⟩
    | inr b =>
      have h1 : (completeBipartite k).Adj (Sum.inl a) (Sum.inr b) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      exact ⟨(TauCeti.ArrowWalk.nil (Sum.inl a)).cons ⟨h1⟩⟩
  | inr a =>
    cases v with
    | inl b =>
      have h1 : (completeBipartite k).Adj (Sum.inr a) (Sum.inl b) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      exact ⟨(TauCeti.ArrowWalk.nil (Sum.inr a)).cons ⟨h1⟩⟩
    | inr b =>
      have h1 : (completeBipartite k).Adj (Sum.inr a) (Sum.inl z) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      have h2 : (completeBipartite k).Adj (Sum.inl z) (Sum.inr b) := by
        rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
      exact ⟨((TauCeti.ArrowWalk.nil (Sum.inr a)).cons ⟨h1⟩).cons ⟨h2⟩⟩

/-- Exact distances in `completeBipartite k` (`k ≥ 1`): `0` to self, `1` across parts, `2` within
the same part for distinct vertices. -/
theorem edist_completeBipartite {k : ℕ} (hk : 1 ≤ k) (u v : Fin k ⊕ Fin k) :
    edist (completeBipartite k) u v =
      if u = v then 0 else if (completeBipartite k).Adj u v then 1 else 2 := by
  let z : Fin k := ⟨0, hk⟩
  have hsimp := completeBipartite_isSimpleMixedGraph k
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : (completeBipartite k).Adj u v
    · simp only [hadj, ↓reduceIte]
      exact edist_eq_one_of_adj_of_ne hadj huv
    · simp only [hadj, ↓reduceIte]
      have hle2 : edist (completeBipartite k) u v ≤ (2 : ℕ) := by
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            have h1 : (completeBipartite k).Adj (Sum.inl a) (Sum.inr z) := by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
            have h2 : (completeBipartite k).Adj (Sum.inr z) (Sum.inl b) := by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
            exact edist_le_length (((TauCeti.ArrowWalk.nil (Sum.inl a)).cons ⟨h1⟩).cons ⟨h2⟩)
          | inr b =>
            exact False.elim (hadj (by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]))
        | inr a =>
          cases v with
          | inl b =>
            exact False.elim (hadj (by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]))
          | inr b =>
            have h1 : (completeBipartite k).Adj (Sum.inr a) (Sum.inl z) := by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
            have h2 : (completeBipartite k).Adj (Sum.inl z) (Sum.inr b) := by
              rw [completeBipartite_eq_mathlib]; simp [Digraph.completeBipartiteGraph]
            exact edist_le_length (((TauCeti.ArrowWalk.nil (Sum.inr a)).cons ⟨h1⟩).cons ⟨h2⟩)
      have hne0 : edist (completeBipartite k) u v ≠ 0 := fun h0 ↦ huv (edist_eq_zero_iff.mp h0)
      have hne1 : edist (completeBipartite k) u v ≠ 1 :=
        fun h1 ↦ hadj ((edist_eq_one_iff_adj hsimp).mp h1)
      cases hd : edist (completeBipartite k) u v with
      | top =>
        rw [hd] at hle2
        exact False.elim (ENat.natCast_ne_top 2 (top_unique hle2))
      | coe d =>
        rw [hd] at hle2 hne0 hne1
        have hdle : d ≤ 2 := by exact_mod_cast hle2
        have hd0 : d ≠ 0 := fun h ↦ hne0 (by exact_mod_cast h)
        have hd1 : d ≠ 1 := fun h ↦ hne1 (by exact_mod_cast h)
        exact_mod_cast (show d = 2 by omega)

/-- Exact predecessor-row size and Stage-1 operation counts on $K_{k,k}$ (`k ≥ 2`, `n = 2k`):
- Every row $B(u)$ stores `k^2` predecessor entries (`n^2 / 4`).
- Stage 1 performs `k^2 + k - 1` unblocked matrix reads and `k^2 + k` adjacency-list scans per
  source. -/
theorem completeBipartite_exact_costs {k : ℕ} (hk : 2 ≤ k) (u : Fin k ⊕ Fin k) :
    predRowTotalEntries (completeBipartite k) u = k ^ 2 ∧
      stage1MatrixReads (completeBipartite k) u = k ^ 2 + k - 1 ∧
      stage1ListScans (completeBipartite k) u = k ^ 2 + k := by
  have hk1 : 1 ≤ k := by omega
  have hsimp := completeBipartite_isSimpleMixedGraph k
  have hdist := edist_completeBipartite hk1 u
  have hout_card : ∀ x : Fin k ⊕ Fin k, (outNeighbors (completeBipartite k) x).card = k := by
    intro x
    cases x with
    | inl a =>
      have heq : outNeighbors (completeBipartite k) (Sum.inl a) = Finset.univ.image Sum.inr := by
        ext v
        rw [mem_outNeighbors, completeBipartite_eq_mathlib]
        cases v <;> simp [Digraph.completeBipartiteGraph]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    | inr a =>
      have heq : outNeighbors (completeBipartite k) (Sum.inr a) = Finset.univ.image Sum.inl := by
        ext v
        rw [mem_outNeighbors, completeBipartite_eq_mathlib]
        cases v <;> simp [Digraph.completeBipartiteGraph]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  have hcard_opp :
      (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦ (completeBipartite k).Adj u v).card = k :=
    hout_card u
  have hcard_v : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hpred_card : ∀ v : Fin k ⊕ Fin k,
      (refinedPredRow (completeBipartite k) u v).card =
        if u = v then 0 else if (completeBipartite k).Adj u v then 1 else k := by
    intro v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      by_cases hadj : (completeBipartite k).Adj u v
      · simp only [hadj, ↓reduceIte]
        have heq : refinedPredRow (completeBipartite k) u v = {u} := by
          ext x
          rw [mem_refinedPredRow_iff, Finset.mem_singleton, hdist v, hdist x]
          simp only [huv, hadj, ↓reduceIte]
          constructor
          · rintro ⟨_, _, hsum⟩
            by_contra hux
            have hne' : u ≠ x := fun h ↦ hux h.symm
            simp only [hne', ↓reduceIte] at hsum
            by_cases hax : (completeBipartite k).Adj u x
            · simp only [hax, ↓reduceIte] at hsum
              exact absurd hsum (by decide)
            · simp only [hax, ↓reduceIte] at hsum
              exact absurd hsum (by decide)
          · rintro rfl
            exact ⟨by decide, hadj, by simp⟩
        rw [heq, Finset.card_singleton]
      · simp only [hadj, ↓reduceIte]
        have heq : refinedPredRow (completeBipartite k) u v =
            outNeighbors (completeBipartite k) u := by
          ext x
          rw [mem_refinedPredRow_iff, mem_outNeighbors, hdist v, hdist x]
          simp only [huv, hadj, ↓reduceIte]
          constructor
          · rintro ⟨_, hxv, hsum⟩
            by_cases hux : u = x
            · subst hux; exact False.elim (hadj hxv)
            · simp only [hux, ↓reduceIte] at hsum
              by_cases hax : (completeBipartite k).Adj u x
              · exact hax
              · simp only [hax, ↓reduceIte] at hsum
                exact absurd hsum (by decide)
          · intro hax
            have hux : u ≠ x := hsimp.ne_of_adj hax
            have hxv : (completeBipartite k).Adj x v := by
              rw [completeBipartite_eq_mathlib] at hadj hax ⊢
              cases u <;> cases v <;> cases x <;>
                simp [Digraph.completeBipartiteGraph] at hadj hax ⊢
            refine ⟨by decide, hxv, ?_⟩
            simp [hux, hax]
            rfl
        rw [heq, hout_card u]
  have hpred_total : predRowTotalEntries (completeBipartite k) u = k ^ 2 := by
    unfold predRowTotalEntries
    simp_rw [hpred_card]
    have hsum_split :
        (∑ v : Fin k ⊕ Fin k, if u = v then 0 else if (completeBipartite k).Adj u v then 1 else k) =
          (Finset.univ.filter fun v ↦ (completeBipartite k).Adj u v).card * 1 +
          (Finset.univ.filter fun v ↦ u ≠ v ∧ ¬ (completeBipartite k).Adj u v).card * k := by
      have hrewrite : ∀ v : Fin k ⊕ Fin k,
          (if u = v then 0 else if (completeBipartite k).Adj u v then 1 else k) =
            (if (completeBipartite k).Adj u v then 1 else 0) +
              (if u ≠ v ∧ ¬ (completeBipartite k).Adj u v then k else 0) := by
        intro v
        by_cases huv : u = v
        · subst huv
          simp [hsimp.loopless u]
        · by_cases hadj : (completeBipartite k).Adj u v <;> simp [huv, hadj]
      simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
    have hcard_same :
        (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦ u ≠ v ∧ ¬ (completeBipartite k).Adj u v).card =
        k - 1 := by
      have hdisj :
          Disjoint (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦ (completeBipartite k).Adj u v)
            (insert u (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦
              u ≠ v ∧ ¬ (completeBipartite k).Adj u v)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1
        rw [Finset.mem_insert, Finset.mem_filter] at hv2
        rcases hv2 with rfl | ⟨_, _, hna⟩
        · exact hsimp.loopless v hv1.2
        · exact hna hv1.2
      have hunion : (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦ (completeBipartite k).Adj u v) ∪
          insert u (Finset.univ.filter fun v : Fin k ⊕ Fin k ↦
            u ≠ v ∧ ¬ (completeBipartite k).Adj u v) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ,
          true_and, iff_true]
        by_cases hadj : (completeBipartite k).Adj u v
        · exact Or.inl hadj
        · by_cases huv : u = v
          · exact Or.inr (Or.inl huv.symm)
          · exact Or.inr (Or.inr ⟨huv, hadj⟩)
      have hu_not : u ∉ Finset.univ.filter (fun v : Fin k ⊕ Fin k ↦
          u ≠ v ∧ ¬ (completeBipartite k).Adj u v) := by
        simp
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hu_not,
        Finset.card_univ, hcard_v, hcard_opp] at htot
      omega
    rw [hsum_split, hcard_opp, hcard_same]
    have hk_eq : k + (k - 1) * k = k ^ 2 := by
      zify [hk1]
      ring
    simpa [mul_one] using hk_eq
  have hfront1 : (refineIter (completeBipartite k) u 1).frontier =
      outNeighbors (completeBipartite k) u := by
    ext v
    rw [mem_refineIter_frontier_iff, mem_outNeighbors, hdist v]
    by_cases huv : u = v
    · subst huv; simp [hsimp.loopless u]
    · by_cases hadj : (completeBipartite k).Adj u v <;> simp [huv, hadj]
  have hvis1 : (refineIter (completeBipartite k) u 1).visited =
      insert u (outNeighbors (completeBipartite k) u) := by
    ext v
    rw [mem_refineIter_visited_iff, Finset.mem_insert, mem_outNeighbors, hdist v]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : (completeBipartite k).Adj u v
      · simp [huv, hadj]
      · simp only [huv, hadj, ↓reduceIte, Nat.cast_one, or_false]
        constructor
        · intro hle
          exact absurd (show (2 : ℕ) ≤ 1 by exact_mod_cast hle) (by omega)
        · intro hvu
          exact False.elim (huv hvu.symm)
  have hvis1_card : (refineIter (completeBipartite k) u 1).visited.card = k + 1 := by
    rw [hvis1, Finset.card_insert_of_notMem (by simp [mem_outNeighbors, hsimp.loopless u]),
      hout_card u]
  have hvis_ge2 : ∀ t, 2 ≤ t → (refineIter (completeBipartite k) u t).visited.card = 2 * k := by
    intro t ht
    rw [← hcard_v, refineIter_visited_card_eq_iff, outEccentricity_eq_iSup]
    refine iSup_le fun v ↦ ?_
    rw [hdist v]
    split_ifs
    · exact bot_le
    · exact_mod_cast (show 1 ≤ t by omega)
    · exact_mod_cast ht
  have hsplit_range : Fintype.card (Fin k ⊕ Fin k) - 1 = (2 * k - 3) + 2 := by
    rw [hcard_v]; omega
  refine ⟨hpred_total, ?_, ?_⟩
  · unfold stage1MatrixReads
    rw [hsplit_range, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ t ∈ Finset.range (2 * k - 3),
        (refineIter (completeBipartite k) u (t + 2)).frontier.card *
          (Fintype.card (Fin k ⊕ Fin k) -
            (refineIter (completeBipartite k) u (t + 2)).visited.card) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hcard_v, hvis_ge2 (t + 2) (by omega), Nat.sub_self, mul_zero]
    rw [hrest, zero_add, hfront1, hout_card u, hvis1_card, hcard_v]
    simp only [refineIter_zero, refineInit_frontier, refineInit_visited, Finset.card_singleton,
      one_mul]
    zify [hk1, show 1 ≤ 2 * k by omega, show k + 1 ≤ 2 * k by omega,
      show 1 ≤ k ^ 2 + k by nlinarith]
    ring
  · unfold stage1ListScans
    rw [hsplit_range, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ t ∈ Finset.range (2 * k - 3),
        (if (refineIter (completeBipartite k) u (t + 2)).visited.card =
            Fintype.card (Fin k ⊕ Fin k) then 0
          else ∑ x ∈ (refineIter (completeBipartite k) u (t + 2)).frontier,
            (outNeighbors (completeBipartite k) x).card) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hcard_v]
      simp only [hvis_ge2 (t + 2) (by omega), ↓reduceIte]
    rw [hrest, zero_add, hcard_v]
    have hne1 : (refineIter (completeBipartite k) u 1).visited.card ≠ 2 * k := by
      rw [hvis1_card]; omega
    have hne0 : (refineIter (completeBipartite k) u 0).visited.card ≠ 2 * k := by
      simp [refineIter_zero, refineInit_visited]; omega
    simp only [hne1, hne0, ↓reduceIte]
    rw [hfront1, refineIter_zero, refineInit_frontier, Finset.sum_singleton]
    simp_rw [hout_card]
    rw [Finset.sum_const, hout_card u, smul_eq_mul]
    ring

/-- Exact APSP predecessor-matrix size on $K_{k,k}$ (`k ≥ 2`): `2 * k^3 = n^3 / 4`. -/
theorem completeBipartite_spmTotalEntries {k : ℕ} (hk : 2 ≤ k) :
    spmTotalEntries (completeBipartite k) = 2 * k ^ 3 := by
  unfold spmTotalEntries
  have hrow : ∀ u : Fin k ⊕ Fin k, predRowTotalEntries (completeBipartite k) u = k ^ 2 :=
    fun u ↦ (completeBipartite_exact_costs hk u).1
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **Refutation (Space $S_2 = O(n)$ for full row $B(u)$, §4, `paper.md:206`)**:
on connected simple mixed (undirected) graphs $K_{k,k}$ ($n = 2k$), the full predecessor row $B(u)$
constructed in §3.1 contains `k^2 = n^2 / 4` entries, disproving $S_2 = O(n)$. -/
theorem refute_space_S2_linear_predRow :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (hk : 2 ≤ k),
      predRowTotalEntries (completeBipartite k) (Sum.inl ⟨0, by omega⟩) ≤ C * (2 * k) := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 2) (by omega)
  rw [(completeBipartite_exact_costs (by omega : 2 ≤ 2 * C + 2) _).1] at h
  nlinarith

/-- **Refutation (APSP Space $S_2 = O(n^2)$ for full SPM, §4, `paper.md:206`)**:
on $K_{k,k}$ ($n = 2k$), the full SPM contains `2 * k^3 = n^3 / 4` entries, disproving
$S_2^{\mathrm{APSP}} = O(n^2)$. -/
theorem refute_space_S2_quadratic_spm :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (_ : 2 ≤ k),
      spmTotalEntries (completeBipartite k) ≤ C * (2 * k) ^ 2 := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 2) (by omega)
  rw [completeBipartite_spmTotalEntries (by omega : 2 ≤ 2 * C + 2)] at h
  nlinarith

/-- **Refutation (Stage-1 time $T_1 = O(n)$ in BOTH matrix & list models, §4,
`paper.md:208,212,214`)**: on $K_{k,k}$ ($n = 2k$), Stage 1 performs `k^2 + k - 1` matrix reads
and `k^2 + k` list scans, neither bounded by `C * (2k)`. -/
theorem refute_stage1_linear_time_matrix_and_list :
    (¬ ∃ C : ℕ, ∀ (k : ℕ) (hk : 2 ≤ k),
      stage1MatrixReads (completeBipartite k) (Sum.inl ⟨0, by omega⟩) ≤ C * (2 * k)) ∧
    (¬ ∃ C : ℕ, ∀ (k : ℕ) (hk : 2 ≤ k),
      stage1ListScans (completeBipartite k) (Sum.inl ⟨0, by omega⟩) ≤ C * (2 * k)) := by
  constructor
  · rintro ⟨C, hC⟩
    have h := hC (2 * C + 2) (by omega)
    rw [(completeBipartite_exact_costs (by omega : 2 ≤ 2 * C + 2) _).2.1] at h
    have h1 : 1 ≤ (2 * C + 2) ^ 2 + (2 * C + 2) := by nlinarith
    zify [h1] at h
    nlinarith
  · rintro ⟨C, hC⟩
    have h := hC (2 * C + 2) (by omega)
    rw [(completeBipartite_exact_costs (by omega : 2 ≤ 2 * C + 2) _).2.2] at h
    nlinarith

/-- **Refutation (APSP Stage-1 time $T_1^{\mathrm{APSP}} = O(n^2)$ in BOTH matrix & list
models, §4, `paper.md:208,224`)**: constructing all `2k` rows of $\mathrm{SPM}(K_{k,k})$ requires
`2k(k^2 + k - 1) = Θ(n^3)` matrix reads and `2k(k^2 + k) = Θ(n^3)` list scans. -/
theorem refute_stage1_apsp_quadratic_time :
    (¬ ∃ C : ℕ, ∀ (k : ℕ) (_ : 2 ≤ k),
      (∑ u : Fin k ⊕ Fin k, stage1MatrixReads (completeBipartite k) u) ≤ C * (2 * k) ^ 2) ∧
    (¬ ∃ C : ℕ, ∀ (k : ℕ) (_ : 2 ≤ k),
      (∑ u : Fin k ⊕ Fin k, stage1ListScans (completeBipartite k) u) ≤ C * (2 * k) ^ 2) := by
  constructor
  · rintro ⟨C, hC⟩
    have h := hC (2 * C + 2) (by omega)
    have hsum : (∑ u : Fin (2 * C + 2) ⊕ Fin (2 * C + 2),
        stage1MatrixReads (completeBipartite (2 * C + 2)) u) =
        2 * (2 * C + 2) * ((2 * C + 2) ^ 2 + (2 * C + 2) - 1) := by
      have hterm : ∀ u, stage1MatrixReads (completeBipartite (2 * C + 2)) u =
          (2 * C + 2) ^ 2 + (2 * C + 2) - 1 :=
        fun u ↦ (completeBipartite_exact_costs (by omega) u).2.1
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [hsum] at h
    have h1 : 1 ≤ (2 * C + 2) ^ 2 + (2 * C + 2) := by nlinarith
    zify [h1] at h
    nlinarith
  · rintro ⟨C, hC⟩
    have h := hC (2 * C + 2) (by omega)
    have hsum : (∑ u : Fin (2 * C + 2) ⊕ Fin (2 * C + 2),
        stage1ListScans (completeBipartite (2 * C + 2)) u) =
        2 * (2 * C + 2) * ((2 * C + 2) ^ 2 + (2 * C + 2)) := by
      have hterm : ∀ u, stage1ListScans (completeBipartite (2 * C + 2)) u =
          (2 * C + 2) ^ 2 + (2 * C + 2) :=
        fun u ↦ (completeBipartite_exact_costs (by omega) u).2.2
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [hsum] at h
    nlinarith

end Case2AlgorithmRefutations

end Papers.arxiv_2410_18772
