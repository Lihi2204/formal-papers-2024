module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Paz, Camilo Rocha, Luis Tobòn, Frank
   Valencia, "Consensus in Models for Opinion Dynamics with Generalized-Bias", arXiv:2409.10809
   (v1), https://arxiv.org/abs/2409.10809. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10809.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Consensus Theorems and Matrix/Dynamical-System Preliminaries

Formalization of the consensus results for generalized-bias and DeGroot opinion models together
with the matrix and discrete dynamical-system preliminaries from Paz, Rocha, Tobón, and Valencia
(`arXiv:2409.10809v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.10809».InfluenceGraph.updateMatrix_mem_rowStochastic`: row-stochasticity of
  the generalized-bias update matrix `A(x)` (`consensus.tex:20-26`).
* `Papers.«arxiv-2409.10809».InfluenceGraph.generalizedBiasUpdate_const`: invariance of consensual
  opinion vectors under generalized-bias updates (`consensus.tex:30-34`).
* `Papers.«arxiv-2409.10809».InfluenceGraph.isIrreducible_updateMatrix_of_pos`,
  `Papers.«arxiv-2409.10809».InfluenceGraph.pow_updateMatrix_pos_of_path`,
  `Papers.«arxiv-2409.10809».InfluenceGraph.pow_updateMatrix_card_pos`, and
  `Papers.«arxiv-2409.10809».InfluenceGraph.isPrimitive_updateMatrix_of_pos`: irreducibility,
  path-power positivity, and primitivity of `A(x)` when bias factors are positive on edges
  (`consensus.tex:36-42`, `Proofs.tex:40-90`).
* `Papers.«arxiv-2409.10809».consensus_of_rowStochastic_update`: convergence to consensus for
  continuous row-stochastic opinion updates with positive diagonal and extreme-opinion contraction.
* `Papers.«arxiv-2409.10809».consensus_of_isGeneralizedBiasModel`: main consensus theorem for
  generalized-bias opinion models on strongly connected influence graphs (`consensus.tex:54-60`).
* `Papers.«arxiv-2409.10809».degroot_consensus`: consensus theorem for the DeGroot update on
  strongly connected influence graphs with positive self-influence (`model.tex:137-146`).
* `Papers.«arxiv-2409.10809».isIrreducible_iff_stronglyConnected_adjMatQuiver`,
  `Papers.«arxiv-2409.10809».twoByTwoStochasticMatrix_spec`, and
  `Papers.«arxiv-2409.10809».logisticMap_twoCycle_spec`: Appendix A results
  (`prelimapp.tex:24-27, 104-128, 162-181`).
-/

public section

namespace Papers.arxiv_2409_10809

open Filter Finset Set
open scoped Matrix Topology

/-! ### Lemma `lem.consensus.right`: row-stochasticity and consensual fixed points -/

private lemma exists_short_path_of_ne {V : Type*} [Fintype V] {Q : Quiver V}
    (hQ : @Quiver.IsSStronglyConnected V Q) {i j : V} (hij : i ≠ j) :
    ∃ p : @Quiver.Path V Q i j, 0 < p.length ∧ p.length ≤ Fintype.card V := by
  classical
  let _ : Quiver V := Q
  have hex : ∃ n : ℕ, ∃ p : Quiver.Path i j, p.length = n := by
    obtain ⟨p, _⟩ := hQ i j
    exact ⟨p.length, p, rfl⟩
  let m := Nat.find hex
  obtain ⟨p, hp_len⟩ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    have hne0 : p.length ≠ 0 := fun h0 ↦ hij (Quiver.Path.eq_of_length_zero p h0)
    omega
  refine ⟨p, hp_len ▸ hm_pos, ?_⟩
  rw [hp_len]
  by_contra! hgt
  have hlen_p : p.vertices.length = p.length + 1 := Quiver.Path.vertices_length p
  have hlen : Fintype.card V < p.vertices.length := by omega
  obtain ⟨idx₁, idx₂, hne_idx, hv_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin p.vertices.length ↦ p.vertices[k])
      (by simpa using hlen)
  suffices hcontract : ∀ a b : Fin p.vertices.length, a.1 < b.1 → p.vertices[a] = p.vertices[b] →
      False by
    rcases lt_trichotomy idx₁.1 idx₂.1 with hlt | heq | hgt'
    · exact hcontract idx₁ idx₂ hlt hv_eq
    · exact hne_idx (Fin.ext heq)
    · exact hcontract idx₂ idx₁ hgt' hv_eq.symm
  intro a b hab hv_ab
  obtain ⟨v, p₁, p₂, hp_eq, hp₁_len, hv₁⟩ :=
    p.exists_eq_comp_and_length_eq_of_lt_length a.1 a.2
  have hlen₂ : p₂.vertices.length = p₂.length + 1 := Quiver.Path.vertices_length p₂
  have hb_lt : b.1 < p.length + 1 := hlen_p ▸ b.2
  have hp₂_len : p₁.length + p₂.length = p.length := by
    rw [← Quiver.Path.length_comp, ← hp_eq]
  have hb_sub : b.1 - a.1 < p₂.vertices.length := by omega
  obtain ⟨w, p₂', p₃, hp₂_eq, hp₂'_len, hw⟩ :=
    p₂.exists_eq_comp_and_length_eq_of_lt_length (b.1 - a.1) hb_sub
  have hvw : v = w := by
    have hp_v : p.vertices[b.1] =
        (p₁.comp p₂).vertices[b.1]'(by simpa [hp_eq] using b.2) := by
      simp [hp_eq]
    have hget : (p₁.comp p₂).vertices[b.1]'(by simpa [hp_eq] using b.2) =
        p₂.vertices[b.1 - a.1] := by
      simp only [Quiver.Path.vertices_comp]
      rw [List.getElem_append_right]
      · simp [hp₁_len]
      · rw [List.length_dropLast, Quiver.Path.vertices_length, hp₁_len]
        omega
    calc
      v = p.vertices[a.1] := hv₁
      _ = p.vertices[b.1] := hv_ab
      _ = (p₁.comp p₂).vertices[b.1]'(by simpa [hp_eq] using b.2) := hp_v
      _ = p₂.vertices[b.1 - a.1] := hget
      _ = w := hw.symm
  subst hvw
  have hshort : (p₁.comp p₃).length < m := by
    have h1 : p.length = p₁.length + p₂.length := by rw [hp_eq, Quiver.Path.length_comp]
    have h2 : p₂.length = p₂'.length + p₃.length := by rw [hp₂_eq, Quiver.Path.length_comp]
    rw [Quiver.Path.length_comp]
    omega
  exact Nat.find_min hex hshort ⟨p₁.comp p₃, rfl⟩

namespace InfluenceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : InfluenceGraph V)

private lemma sum_erase_normWeight_mul_eq_inNeighbors (α : V → V → OpinionState V → ℝ)
    (x : OpinionState V) (i : V) :
    ∑ j ∈ Finset.univ.erase i, G.normWeight j i * α i j x =
      ∑ j ∈ (G.inNeighbors i).erase i, G.normWeight j i * α i j x := by
  symm
  rw [← Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _))]
  intro j hj hnotmem
  have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj
  have hj_not_in : j ∉ G.inNeighbors i :=
    fun hmem ↦ hnotmem (Finset.mem_erase.mpr ⟨hj_ne, hmem⟩)
  have h0 : G.weight j i = 0 := by
    rw [G.weight_eq_zero_iff]
    intro hji
    exact hj_not_in ((G.mem_inNeighbors_iff i j).mpr ((G.mem_edges_iff_weight_pos j i).mp hji))
  rw [G.normWeight_def, h0, zero_div, zero_mul]

/-- The generalized-bias update matrix `A(x)` is row-stochastic whenever every agent has at least
one inbound neighbor and `α_{i,j}(x) ∈ [0, 1]`. -/
theorem updateMatrix_mem_rowStochastic (hne : ∀ i, (G.inNeighbors i).Nonempty)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (x : OpinionState V) :
    G.updateMatrix α x ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [G.updateMatrix_diag, sub_nonneg]
      calc
        ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * α i k x
          ≤ ∑ k ∈ G.inNeighbors i, G.normWeight k i * α i k x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ ↦
              mul_nonneg (G.normWeight_nonneg k i) (hα i k x).1
        _ ≤ ∑ k ∈ G.inNeighbors i, G.normWeight k i * 1 :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hα i k x).2 (G.normWeight_nonneg k i)
        _ = 1 := by simp [G.sum_normWeight_inNeighbors (hne i)]
    · rw [G.updateMatrix_offDiag α x hij]
      exact mul_nonneg (G.normWeight_nonneg j i) (hα i j x).1
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), G.updateMatrix_diag]
    have hoff :
        ∑ j ∈ Finset.univ.erase i, G.updateMatrix α x i j =
          ∑ j ∈ Finset.univ.erase i, G.normWeight j i * α i j x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact G.updateMatrix_offDiag α x (Finset.ne_of_mem_erase hj).symm
    rw [hoff, G.sum_erase_normWeight_mul_eq_inNeighbors]
    ring

/-- Every diagonal entry `A_{i,i}(x)` is strictly positive when each agent has a non-saturated
inbound neighbor `j ∈ A_i` with `α_{i,j}(x) < 1`. -/
theorem updateMatrix_diag_pos {α : V → V → OpinionState V → ℝ}
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1) (i : V) (x : OpinionState V) :
    0 < G.updateMatrix α x i i := by
  obtain ⟨j₀, hj₀, hαj₀⟩ := hlt i x
  have hne : (G.inNeighbors i).Nonempty := ⟨j₀, hj₀⟩
  rw [G.updateMatrix_diag, sub_pos]
  calc
    ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * α i k x
      ≤ ∑ k ∈ G.inNeighbors i, G.normWeight k i * α i k x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ ↦
          mul_nonneg (G.normWeight_nonneg k i) (hα i k x).1
    _ < ∑ k ∈ G.inNeighbors i, G.normWeight k i * 1 := by
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨j₀, hj₀, ?_⟩
        · exact mul_le_mul_of_nonneg_left (hα i k x).2 (G.normWeight_nonneg k i)
        · exact mul_lt_mul_of_pos_left hαj₀ ((G.normWeight_pos_iff hne j₀).mpr hj₀)
    _ = 1 := by simp [G.sum_normWeight_inNeighbors hne]

/-- Every consensual opinion vector `c • 1` is a fixed point of the generalized-bias update. -/
theorem generalizedBiasUpdate_const (α : V → V → OpinionState V → ℝ)
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1) (c : Set.Icc (0 : ℝ) 1) :
    G.generalizedBiasUpdate α hα (OpinionState.const V c) = OpinionState.const V c := by
  ext i
  simp [generalizedBiasUpdate_apply]

/-! ### Lemma `lem.consensus.primmat`: irreducibility and primitivity of `A(x)` -/

private lemma updateMatrix_pos_of_mem_edges {α : V → V → OpinionState V → ℝ}
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1)
    (hpos : ∀ i j x, (j, i) ∈ G.edges → 0 < α i j x) (x : OpinionState V)
    {i j : V} (hji : (j, i) ∈ G.edges) :
    0 < G.updateMatrix α x i j := by
  by_cases hij : i = j
  · subst hij
    exact G.updateMatrix_diag_pos hα hlt i x
  · rw [G.updateMatrix_offDiag α x hij]
    have hj_in : j ∈ G.inNeighbors i :=
      (G.mem_inNeighbors_iff i j).mpr ((G.mem_edges_iff_weight_pos j i).mp hji)
    exact mul_pos ((G.normWeight_pos_iff ⟨j, hj_in⟩ j).mpr hj_in) (hpos i j x hji)

private noncomputable def reversePathToUpdateQuiver {α : V → V → OpinionState V → ℝ}
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1)
    (hpos : ∀ i j x, (j, i) ∈ G.edges → 0 < α i j x) (x : OpinionState V)
    {a b : V} (p : @Quiver.Path V G.toQuiver a b) :
    @Quiver.Path V (G.updateMatrix α x).toQuiver b a :=
  @Quiver.Path.rec V G.toQuiver a
    (fun b _ ↦ @Quiver.Path V (G.updateMatrix α x).toQuiver b a)
    (@Quiver.Path.nil V (G.updateMatrix α x).toQuiver a)
    (fun {u v} _ e ih ↦
      have he : 0 < G.updateMatrix α x v u :=
        G.updateMatrix_pos_of_mem_edges hα hlt hpos x e.down
      let _ : Quiver V := (G.updateMatrix α x).toQuiver
      (Quiver.Hom.toPath (PLift.up he)).comp ih)
    b p

/-- When `G` is strongly connected and `α_{i,j}(x) > 0` on every edge `(j, i) ∈ E`, the update
matrix `A(x)` is irreducible. -/
theorem isIrreducible_updateMatrix_of_pos (hG : G.IsStronglyConnected)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1)
    (hpos : ∀ i j x, (j, i) ∈ G.edges → 0 < α i j x) (x : OpinionState V) :
    (G.updateMatrix α x).IsIrreducible := by
  refine ⟨(G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα x).1, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    let _ : Quiver V := (G.updateMatrix α x).toQuiver
    refine ⟨Quiver.Hom.toPath (PLift.up (G.updateMatrix_diag_pos hα hlt i x)), ?_⟩
    rw [Quiver.Path.length_toPath]
    exact Nat.zero_lt_one
  · obtain ⟨p, _⟩ := hG j i
    let q := G.reversePathToUpdateQuiver hα hlt hpos x p
    refine ⟨q, ?_⟩
    have hlen : @Quiver.Path.length V (G.updateMatrix α x).toQuiver i j q ≠ 0 :=
      fun h0 ↦ hij (@Quiver.Path.eq_of_length_zero V (G.updateMatrix α x).toQuiver i j q h0)
    exact Nat.pos_of_ne_zero hlen

/-- Claim 1 of `Proofs.tex:61-75`: a directed path of length `l` from `i` to `j` in the quiver of
`A(x)` yields `(A(x)^l)_{i,j} > 0`. -/
theorem pow_updateMatrix_pos_of_path (hG : G.IsStronglyConnected)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (x : OpinionState V) {i j : V}
    (p : @Quiver.Path V (G.updateMatrix α x).toQuiver i j) :
    0 < ((G.updateMatrix α x) ^
      (@Quiver.Path.length V (G.updateMatrix α x).toQuiver i j p)) i j := by
  have hnn : ∀ a b, 0 ≤ G.updateMatrix α x a b :=
    (G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα x).1
  let _ : Quiver V := (G.updateMatrix α x).toQuiver
  exact (Matrix.pow_apply_pos_iff_nonempty_path hnn p.length i j).mpr ⟨⟨p, rfl⟩⟩

/-- Claim 2 of `Proofs.tex:77-86`: because every diagonal entry of `A(x)` is strictly positive,
`(A(x)^m)_{i,j} > 0` implies `(A(x)^n)_{i,j} > 0` for all `n ≥ m`. -/
theorem pow_updateMatrix_pos_of_le (hG : G.IsStronglyConnected)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1) (x : OpinionState V)
    {i j : V} {m n : ℕ} (hmn : m ≤ n) (hm : 0 < ((G.updateMatrix α x) ^ m) i j) :
    0 < ((G.updateMatrix α x) ^ n) i j := by
  have hnn : ∀ a b, 0 ≤ G.updateMatrix α x a b :=
    (G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα x).1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn _ i k) (hnn k j)) ?_
    exact ⟨j, Finset.mem_univ j, mul_pos ih (G.updateMatrix_diag_pos hα hlt j x)⟩

/-- Frobenius power positivity at `m = |V|`: `A(x)^|V|` has strictly positive entries everywhere
(`Proofs.tex:89`). -/
theorem pow_updateMatrix_card_pos (hG : G.IsStronglyConnected)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1)
    (hpos : ∀ i j x, (j, i) ∈ G.edges → 0 < α i j x) (x : OpinionState V) (i j : V) :
    0 < ((G.updateMatrix α x) ^ Fintype.card V) i j := by
  have hIrr := G.isIrreducible_updateMatrix_of_pos hG hα hlt hpos x
  by_cases hij : i = j
  · subst hij
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hm1 : 0 < ((G.updateMatrix α x) ^ 1) i i := by
      simpa using G.updateMatrix_diag_pos hα hlt i x
    exact G.pow_updateMatrix_pos_of_le hG hα hlt x h1 hm1
  · obtain ⟨p, _, hp_le⟩ := exists_short_path_of_ne hIrr.connected hij
    exact G.pow_updateMatrix_pos_of_le hG hα hlt x hp_le
      (G.pow_updateMatrix_pos_of_path hG hα x p)

/-- Lemma `lem.consensus.primmat` (`consensus.tex:36-42`, `Proofs.tex:40-90`): for a strongly
connected influence graph with edge-positive bias factors, `A(x)` is primitive. -/
theorem isPrimitive_updateMatrix_of_pos (hG : G.IsStronglyConnected)
    {α : V → V → OpinionState V → ℝ} (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1)
    (hpos : ∀ i j x, (j, i) ∈ G.edges → 0 < α i j x) (x : OpinionState V) :
    (G.updateMatrix α x).IsPrimitive := by
  constructor
  · exact (G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα x).1
  · rcases isEmpty_or_nonempty V with hemp | hne
    · exact ⟨1, by omega, fun i _ ↦ (hemp.false i).elim⟩
    · have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
      exact ⟨Fintype.card V, by omega, fun i j ↦ G.pow_updateMatrix_card_pos hG hα hlt hpos x i j⟩

end InfluenceGraph

/-! ### Theorem `thm.consensus.generalized` and Theorem `consensus-degroot` -/

private lemma exists_edge_into_of_stronglyConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : InfluenceGraph V} (hG : G.IsStronglyConnected)
    {S : Set V} (hSne : S.Nonempty) (hSuniv : S ≠ Set.univ) :
    ∃ j i : V, j ∉ S ∧ i ∈ S ∧ (j, i) ∈ G.edges := by
  obtain ⟨b, hb⟩ := hSne
  have hnot_all : ¬ ∀ a : V, a ∈ S := fun hall ↦ hSuniv (Set.eq_univ_of_forall hall)
  push Not at hnot_all
  obtain ⟨a, ha⟩ := hnot_all
  obtain ⟨p, hp⟩ := hG a b
  clear hp
  let _ : Quiver V := G.toQuiver
  induction p with
  | nil => exact absurd hb ha
  | @cons u w q e ih =>
    by_cases hu : u ∈ S
    · exact ih hu
    · exact ⟨u, w, hu, hb, e.down⟩

section ConsensusConvergence

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Maximum opinion across all agents at state `x`. -/
@[expose] noncomputable def maxOpinion (x : OpinionState V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x.toVec

/-- Minimum opinion across all agents at state `x`. -/
@[expose] noncomputable def minOpinion (x : OpinionState V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x.toVec

/-- Opinion spread `max_i x_i - min_i x_i` measuring distance from consensus. -/
@[expose] noncomputable def opinionSpread (x : OpinionState V) : ℝ :=
  maxOpinion x - minOpinion x

private lemma minOpinion_le (x : OpinionState V) (i : V) : minOpinion x ≤ (x i : ℝ) :=
  Finset.inf'_le (f := x.toVec) (Finset.mem_univ i)

private lemma le_maxOpinion (x : OpinionState V) (i : V) : (x i : ℝ) ≤ maxOpinion x :=
  Finset.le_sup' (f := x.toVec) (Finset.mem_univ i)

private lemma minOpinion_le_maxOpinion (x : OpinionState V) : minOpinion x ≤ maxOpinion x :=
  let i₀ : V := Classical.arbitrary V
  (minOpinion_le x i₀).trans (le_maxOpinion x i₀)

private lemma opinionSpread_nonneg (x : OpinionState V) : 0 ≤ opinionSpread x :=
  sub_nonneg.mpr (minOpinion_le_maxOpinion x)

private lemma exists_eq_maxOpinion (x : OpinionState V) : ∃ i : V, (x i : ℝ) = maxOpinion x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.toVec
  exact ⟨i, hi.symm⟩

private lemma exists_eq_minOpinion (x : OpinionState V) : ∃ i : V, (x i : ℝ) = minOpinion x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.toVec
  exact ⟨i, hi.symm⟩

private lemma continuous_maxOpinion : Continuous (maxOpinion (V := V)) := by
  have h : ∀ (s : Finset V) (hs : s.Nonempty),
      Continuous fun x : OpinionState V ↦ s.sup' hs x.toVec := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact continuous_subtype_val.comp (continuous_apply a)
    | cons a s ha hs ih =>
      simp_rw [Finset.sup'_cons (H := hs)]
      exact (continuous_subtype_val.comp (continuous_apply a)).max ih
  exact h Finset.univ Finset.univ_nonempty

private lemma continuous_minOpinion : Continuous (minOpinion (V := V)) := by
  have h : ∀ (s : Finset V) (hs : s.Nonempty),
      Continuous fun x : OpinionState V ↦ s.inf' hs x.toVec := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact continuous_subtype_val.comp (continuous_apply a)
    | cons a s ha hs ih =>
      simp_rw [Finset.inf'_cons (H := hs)]
      exact (continuous_subtype_val.comp (continuous_apply a)).min ih
  exact h Finset.univ Finset.univ_nonempty

private lemma continuous_opinionSpread : Continuous (opinionSpread (V := V)) :=
  continuous_maxOpinion.sub continuous_minOpinion

private lemma rowStochastic_apply_le_maxOpinion [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ V) (x : OpinionState V) (i : V) :
    (A *ᵥ x.toVec) i ≤ maxOpinion x := by
  calc
    (A *ᵥ x.toVec) i = ∑ j : V, A i j * (x j : ℝ) := rfl
    _ ≤ ∑ j : V, A i j * maxOpinion x :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_maxOpinion x j) (hA.1 i j)
    _ = (∑ j : V, A i j) * maxOpinion x := (Finset.sum_mul _ _ _).symm
    _ = maxOpinion x := by rw [Matrix.sum_row_of_mem_rowStochastic hA i, one_mul]

private lemma minOpinion_le_rowStochastic_apply [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ V) (x : OpinionState V) (i : V) :
    minOpinion x ≤ (A *ᵥ x.toVec) i := by
  calc
    minOpinion x = (∑ j : V, A i j) * minOpinion x := by
        rw [Matrix.sum_row_of_mem_rowStochastic hA i, one_mul]
    _ = ∑ j : V, A i j * minOpinion x := Finset.sum_mul _ _ _
    _ ≤ ∑ j : V, A i j * (x j : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (minOpinion_le x j) (hA.1 i j)
    _ = (A *ᵥ x.toVec) i := rfl

private lemma rowStochastic_apply_lt_maxOpinion [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ V) (x : OpinionState V) {i j : V}
    (hAij : 0 < A i j) (hxj : (x j : ℝ) < maxOpinion x) :
    (A *ᵥ x.toVec) i < maxOpinion x := by
  calc
    (A *ᵥ x.toVec) i = ∑ k : V, A i k * (x k : ℝ) := rfl
    _ < ∑ k : V, A i k * maxOpinion x := by
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · exact mul_le_mul_of_nonneg_left (le_maxOpinion x k) (hA.1 i k)
        · exact mul_lt_mul_of_pos_left hxj hAij
    _ = (∑ k : V, A i k) * maxOpinion x := (Finset.sum_mul _ _ _).symm
    _ = maxOpinion x := by rw [Matrix.sum_row_of_mem_rowStochastic hA i, one_mul]

private noncomputable def maxAgents (x : OpinionState V) : Finset V :=
  Finset.univ.filter fun i ↦ (x i : ℝ) = maxOpinion x

private lemma maxAgents_nonempty (x : OpinionState V) :
    (maxAgents x).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_maxOpinion x
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma opinionSpread_iterate_card_lt [DecidableEq V]
    {μ : OpinionState V → OpinionState V} {A : OpinionState V → Matrix V V ℝ}
    (hA_stoch : ∀ x, A x ∈ Matrix.rowStochastic ℝ V)
    (hA_diag : ∀ x i, 0 < A x i i)
    (hμ_vec : ∀ x i, (μ x i : ℝ) = (A x *ᵥ x.toVec) i)
    (hcontract : ∀ x : OpinionState V, (∃ a b : V, (x a : ℝ) ≠ (x b : ℝ)) →
      ∃ i j : V, (x i : ℝ) = maxOpinion x ∧ 0 < A x i j ∧ (x j : ℝ) < (x i : ℝ)) :
    (∀ x, maxOpinion (μ x) ≤ maxOpinion x) ∧
    (∀ x, minOpinion x ≤ minOpinion (μ x)) ∧
    (∀ x, opinionSpread (μ x) ≤ opinionSpread x) ∧
    (∀ x, 0 < opinionSpread x → opinionSpread (μ^[Fintype.card V] x) < opinionSpread x) := by
  have hmax : ∀ x, maxOpinion (μ x) ≤ maxOpinion x := fun x ↦ by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [OpinionState.toVec_apply, hμ_vec x i]
    exact rowStochastic_apply_le_maxOpinion (hA_stoch x) x i
  have hmin : ∀ x, minOpinion x ≤ minOpinion (μ x) := fun x ↦ by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [OpinionState.toVec_apply, hμ_vec x i]
    exact minOpinion_le_rowStochastic_apply (hA_stoch x) x i
  have hspread : ∀ x, opinionSpread (μ x) ≤ opinionSpread x := fun x ↦
    sub_le_sub (hmax x) (hmin x)
  have hmax_iter : ∀ k x, maxOpinion (μ^[k] x) ≤ maxOpinion x := fun k ↦ by
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (hmax _).trans (ih x)
  have hmin_iter : ∀ k x, minOpinion x ≤ minOpinion (μ^[k] x) := fun k ↦ by
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans (hmin _)
  have hspread_iter : ∀ k x, opinionSpread (μ^[k] x) ≤ opinionSpread x := fun k x ↦
    sub_le_sub (hmax_iter k x) (hmin_iter k x)
  refine ⟨hmax, hmin, hspread, fun x hx_pos ↦ ?_⟩
  by_contra! hge
  have hmax_eq : ∀ k ≤ Fintype.card V, maxOpinion (μ^[k] x) = maxOpinion x := by
    intro k hk
    have hsp_eq : opinionSpread (μ^[k] x) = opinionSpread x := by
      have h1 : opinionSpread (μ^[Fintype.card V] x) ≤ opinionSpread (μ^[k] x) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        rw [hd, Nat.add_comm, Function.iterate_add_apply]
        exact hspread_iter d (μ^[k] x)
      linarith [hspread_iter k x]
    have hmax_k := hmax_iter k x
    have hmin_k := hmin_iter k x
    unfold opinionSpread at hsp_eq
    linarith
  have hcard_drop : ∀ k ≤ Fintype.card V,
      (maxAgents (μ^[k] x)).card + k ≤ (maxAgents x).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ Fintype.card V := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      have hmax_k : maxOpinion (μ^[k] x) = maxOpinion x := hmax_eq k hk_le
      have hmax_k1 : maxOpinion (μ^[k + 1] x) = maxOpinion x := hmax_eq (k + 1) hk
      have hnot_cons : ∃ a b : V, (μ^[k] x a : ℝ) ≠ (μ^[k] x b : ℝ) := by
        obtain ⟨a, ha⟩ := exists_eq_maxOpinion (μ^[k] x)
        obtain ⟨b, hb⟩ := exists_eq_minOpinion (μ^[k] x)
        refine ⟨a, b, ?_⟩
        have hsp_k : 0 < opinionSpread (μ^[k] x) := by
          have h1 : opinionSpread (μ^[Fintype.card V] x) ≤ opinionSpread (μ^[k] x) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le
            rw [hd, Nat.add_comm, Function.iterate_add_apply]
            exact hspread_iter d (μ^[k] x)
          linarith
        unfold opinionSpread at hsp_k
        linarith
      obtain ⟨i₀, j₀, hi₀, hAij₀, hj₀⟩ := hcontract (μ^[k] x) hnot_cons
      have hsub : maxAgents (μ^[k + 1] x) ⊂ maxAgents (μ^[k] x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · rw [maxAgents, Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, ?_⟩
          by_contra! hne_max
          have hlt_max : (μ^[k] x i : ℝ) < maxOpinion (μ^[k] x) :=
            lt_of_le_of_ne (le_maxOpinion (μ^[k] x) i) hne_max
          have hlt_next : (μ^[k + 1] x i : ℝ) < maxOpinion (μ^[k] x) := by
            rw [Function.iterate_succ_apply', hμ_vec]
            exact rowStochastic_apply_lt_maxOpinion (hA_stoch _) (μ^[k] x) (hA_diag _ i) hlt_max
          linarith [hi.2]
        · have hi₀_mem : i₀ ∈ maxAgents (μ^[k] x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
          rw [← heq, maxAgents, Finset.mem_filter] at hi₀_mem
          have hlt_next : (μ^[k + 1] x i₀ : ℝ) < maxOpinion (μ^[k] x) := by
            rw [Function.iterate_succ_apply', hμ_vec]
            exact rowStochastic_apply_lt_maxOpinion (hA_stoch _) (μ^[k] x) hAij₀ (hi₀ ▸ hj₀)
          linarith [hi₀_mem.2]
      have hlt_card : (maxAgents (μ^[k + 1] x)).card < (maxAgents (μ^[k] x)).card :=
        Finset.card_lt_card hsub
      omega
  have hfinal := hcard_drop (Fintype.card V) le_rfl
  have hpos_card : 1 ≤ (maxAgents (μ^[Fintype.card V] x)).card :=
    Finset.card_pos.mpr (maxAgents_nonempty _)
  have hle_univ : (maxAgents x).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- General consensus convergence theorem for continuous row-stochastic opinion updates with
strictly positive diagonal entries and strict extreme-opinion contraction on non-consensual
states (`Proofs.tex:91-147`). -/
theorem consensus_of_rowStochastic_update [DecidableEq V]
    (G : InfluenceGraph V) (x₀ : OpinionState V) {μ : OpinionState V → OpinionState V}
    (hμ_cont : Continuous μ) {A : OpinionState V → Matrix V V ℝ}
    (hA_stoch : ∀ x, A x ∈ Matrix.rowStochastic ℝ V)
    (hA_diag : ∀ x i, 0 < A x i i)
    (hμ_vec : ∀ x i, (μ x i : ℝ) = (A x *ᵥ x.toVec) i)
    (hcontract : ∀ x : OpinionState V, (∃ a b : V, (x a : ℝ) ≠ (x b : ℝ)) →
      ∃ i j : V, (x i : ℝ) = maxOpinion x ∧ 0 < A x i j ∧ (x j : ℝ) < (x i : ℝ)) :
    OpinionModel.ConvergesToConsensus ⟨G, x₀, μ⟩ Set.univ := by
  obtain ⟨hmax_step, _, hspread_step, hspread_card⟩ :=
    opinionSpread_iterate_card_lt hA_stoch hA_diag hμ_vec hcontract
  have hmax_anti : Antitone fun t : ℕ ↦ maxOpinion (μ^[t] x₀) :=
    antitone_nat_of_succ_le fun t ↦ by rw [Function.iterate_succ_apply']; exact hmax_step _
  have hspread_anti : Antitone fun t : ℕ ↦ opinionSpread (μ^[t] x₀) :=
    antitone_nat_of_succ_le fun t ↦ by rw [Function.iterate_succ_apply']; exact hspread_step _
  let L : ℝ := ⨅ t : ℕ, opinionSpread (μ^[t] x₀)
  have hspread_bdd : BddBelow (Set.range fun t : ℕ ↦ opinionSpread (μ^[t] x₀)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact opinionSpread_nonneg _⟩
  have hL_tendsto : Tendsto (fun t : ℕ ↦ opinionSpread (μ^[t] x₀)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hspread_anti hspread_bdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun t ↦ opinionSpread_nonneg _
  let φ : Flow ℕ (OpinionState V) := Flow.fromIter hμ_cont
  let Ω : Set (OpinionState V) := omegaLimit atTop φ {x₀}
  have hΩ_ne : Ω.Nonempty :=
    nonempty_omegaLimit (f := atTop) (ϕ := φ.toFun) (s := {x₀}) (Set.singleton_nonempty x₀)
  have hΩ_inv := Flow.isInvariant_omegaLimit atTop φ {x₀} fun t ↦
    (tendsto_add_atTop_nat t).congr fun s ↦ Nat.add_comm s t
  have hΩ_spread : ∀ y ∈ Ω, opinionSpread y = L := by
    intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    have hcl : MapClusterPt (opinionSpread y) atTop fun t : ℕ ↦ opinionSpread (μ^[t] x₀) := by
      change ClusterPt (opinionSpread y) (Filter.map (opinionSpread ∘ fun t ↦ μ^[t] x₀) atTop)
      exact hy.map continuous_opinionSpread.continuousAt tendsto_map
    obtain ⟨ψ, hψ_mono, hψ_tendsto⟩ := hcl.tendsto_subseq
    exact tendsto_nhds_unique hψ_tendsto (hL_tendsto.comp hψ_mono.tendsto_atTop)
  have hL_zero : L = 0 := by
    by_contra! hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg hL_ne.symm
    obtain ⟨y, hy⟩ := hΩ_ne
    have hy_spread : 0 < opinionSpread y := by rw [hΩ_spread y hy]; exact hL_pos
    have hlt := hspread_card y hy_spread
    have hy_iter : μ^[Fintype.card V] y ∈ Ω := hΩ_inv (Fintype.card V) hy
    linarith [hΩ_spread y hy, hΩ_spread (μ^[Fintype.card V] y) hy_iter]
  have hspread_zero : Tendsto (fun t : ℕ ↦ opinionSpread (μ^[t] x₀)) atTop (𝓝 0) :=
    hL_zero ▸ hL_tendsto
  let v : ℝ := ⨅ t : ℕ, maxOpinion (μ^[t] x₀)
  have hmax_bdd : BddBelow (Set.range fun t : ℕ ↦ maxOpinion (μ^[t] x₀)) :=
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact (μ^[t] x₀ (Classical.arbitrary V)).2.1.trans (le_maxOpinion _ _)⟩
  have hv_max : Tendsto (fun t : ℕ ↦ maxOpinion (μ^[t] x₀)) atTop (𝓝 v) :=
    tendsto_atTop_ciInf hmax_anti hmax_bdd
  have hv_min : Tendsto (fun t : ℕ ↦ minOpinion (μ^[t] x₀)) atTop (𝓝 v) := by
    have heq : (fun t : ℕ ↦ minOpinion (μ^[t] x₀)) =
        fun t : ℕ ↦ maxOpinion (μ^[t] x₀) - opinionSpread (μ^[t] x₀) := by
      funext t
      simp [opinionSpread]
    rw [heq]
    simpa using hv_max.sub hspread_zero
  refine ⟨v, fun i _ ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv_min hv_max
    (fun t ↦ minOpinion_le _ i) (fun t ↦ le_maxOpinion _ i)

private lemma continuous_finset_sum_fun {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous fun x ↦ ∑ j ∈ s, f j x := by
  have h : Continuous (∑ j ∈ s, f j) :=
    Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
      (continuous_const : Continuous fun _ : α ↦ (0 : ℝ)) hf
  convert h using 1
  ext x
  simp [Finset.sum_apply]

/-- Theorem `thm.consensus.generalized` (`consensus.tex:54-60`, `Proofs.tex:91-147`): every
generalized-bias opinion model on a strongly connected influence graph converges to consensus. -/
theorem consensus_of_isGeneralizedBiasModel [DecidableEq V]
    (M : OpinionModel V) (hG : M.graph.IsStronglyConnected) (hM : M.IsGeneralizedBiasModel) :
    M.ConvergesToConsensus Set.univ := by
  obtain ⟨α, hα, hupd⟩ := hM
  have hμ_cont : Continuous (M.graph.generalizedBiasUpdate α hα.mem_Icc) := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp (continuous_apply i)).add ?_
    refine continuous_finset_sum_fun _ _ fun j _ ↦ ?_
    exact (continuous_const.mul (hα.continuous i j)).mul
      ((continuous_subtype_val.comp (continuous_apply j)).sub
        (continuous_subtype_val.comp (continuous_apply i)))
  have hconv := consensus_of_rowStochastic_update M.graph M.init hμ_cont
    (M.graph.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα.mem_Icc)
    (fun x i ↦ M.graph.updateMatrix_diag_pos hα.mem_Icc hα.exists_lt_one i x)
    (M.graph.generalizedBiasUpdate_eq_mulVec α hα.mem_Icc)
    (fun x hne ↦ by
      let S : Set V := {i | (x i : ℝ) = maxOpinion x}
      have hSne : S.Nonempty := exists_eq_maxOpinion x
      have hSuniv : S ≠ Set.univ := by
        intro huniv
        obtain ⟨a, b, hab⟩ := hne
        have ha : (x a : ℝ) = maxOpinion x := show a ∈ S by rw [huniv]; trivial
        have hb : (x b : ℝ) = maxOpinion x := show b ∈ S by rw [huniv]; trivial
        exact hab (ha.trans hb.symm)
      obtain ⟨j, i, hjS, hiS, hji⟩ := exists_edge_into_of_stronglyConnected hG hSne hSuniv
      have hi_eq : (x i : ℝ) = maxOpinion x := hiS
      have hj_lt : (x j : ℝ) < (x i : ℝ) := by
        rw [hi_eq]
        exact lt_of_le_of_ne (le_maxOpinion x j) hjS
      have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hj_lt
      have hj_in : j ∈ M.graph.inNeighbors i :=
        (M.graph.mem_inNeighbors_iff i j).mpr ((M.graph.mem_edges_iff_weight_pos j i).mp hji)
      refine ⟨i, j, hi_eq, ?_, hj_lt⟩
      rw [M.graph.updateMatrix_offDiag α x hij]
      exact mul_pos ((M.graph.normWeight_pos_iff ⟨j, hj_in⟩ j).mpr hj_in)
        (hα.pos_of_ne i j x (ne_of_gt hj_lt)))
  have hM_eq :
      (⟨M.graph, M.init, M.graph.generalizedBiasUpdate α hα.mem_Icc⟩ : OpinionModel V) = M := by
    ext <;> simp [hupd]
  rwa [← hM_eq]

/-- Theorem `consensus-degroot` (`model.tex:137-146`): the DeGroot model on a strongly connected
influence graph where every agent has positive self-influence (`I_{i,i} > 0`) converges to
consensus. -/
theorem degroot_consensus [DecidableEq V]
    (G : InfluenceGraph V) (x₀ : OpinionState V) (hG : G.IsStronglyConnected)
    (hself : ∀ i, 0 < G.weight i i) :
    OpinionModel.ConvergesToConsensus ⟨G, x₀, G.degrootUpdate⟩ Set.univ := by
  let α : V → V → OpinionState V → ℝ := fun _ _ _ ↦ 1
  have hα_Icc : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hdeg_eq : G.degrootUpdate = G.generalizedBiasUpdate α hα_Icc := by
    ext x i
    simp [α]
  have hμ_cont : Continuous G.degrootUpdate := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp (continuous_apply i)).add ?_
    refine continuous_finset_sum_fun _ _ fun j _ ↦ ?_
    exact continuous_const.mul
      ((continuous_subtype_val.comp (continuous_apply j)).sub
        (continuous_subtype_val.comp (continuous_apply i)))
  have hdiag : ∀ x i, 0 < G.updateMatrix α x i i := by
    intro x i
    have hi_in : i ∈ G.inNeighbors i := (G.mem_inNeighbors_iff i i).mpr (hself i)
    have hi_pos : 0 < G.normWeight i i := (G.normWeight_pos_iff ⟨i, hi_in⟩ i).mpr hi_in
    have hsum_univ : G.normWeight i i + ∑ k ∈ Finset.univ.erase i, G.normWeight k i = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ G.normWeight k i) (Finset.mem_univ i)]
      exact G.sum_normWeight_univ ⟨i, hi_in⟩
    have hsum_in : ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i =
        ∑ k ∈ Finset.univ.erase i, G.normWeight k i := by
      simpa [α] using (G.sum_erase_normWeight_mul_eq_inNeighbors α x i).symm
    rw [G.updateMatrix_diag]
    simp only [α, mul_one]
    linarith
  rw [hdeg_eq]
  exact consensus_of_rowStochastic_update G x₀ (hdeg_eq ▸ hμ_cont)
    (G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty hα_Icc)
    hdiag
    (G.generalizedBiasUpdate_eq_mulVec α hα_Icc)
    (fun x hne ↦ by
      let S : Set V := {i | (x i : ℝ) = maxOpinion x}
      have hSne : S.Nonempty := exists_eq_maxOpinion x
      have hSuniv : S ≠ Set.univ := by
        intro huniv
        obtain ⟨a, b, hab⟩ := hne
        have ha : (x a : ℝ) = maxOpinion x := show a ∈ S by rw [huniv]; trivial
        have hb : (x b : ℝ) = maxOpinion x := show b ∈ S by rw [huniv]; trivial
        exact hab (ha.trans hb.symm)
      obtain ⟨j, i, hjS, hiS, hji⟩ := exists_edge_into_of_stronglyConnected hG hSne hSuniv
      have hi_eq : (x i : ℝ) = maxOpinion x := hiS
      have hj_lt : (x j : ℝ) < (x i : ℝ) := by
        rw [hi_eq]
        exact lt_of_le_of_ne (le_maxOpinion x j) hjS
      have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hj_lt
      have hj_in : j ∈ G.inNeighbors i :=
        (G.mem_inNeighbors_iff i j).mpr ((G.mem_edges_iff_weight_pos j i).mp hji)
      refine ⟨i, j, hi_eq, ?_, hj_lt⟩
      rw [G.updateMatrix_offDiag α x hij]
      simp only [α, mul_one]
      exact (G.normWeight_pos_iff ⟨j, hj_in⟩ j).mpr hj_in)

end ConsensusConvergence

/-! ### Appendix A results: matrix irreducibility, 2×2 stochastic system, and logistic orbit -/

private def mapPLiftPath {V : Type*} {R₁ R₂ : V → V → Prop}
    (h : ∀ {a b : V}, R₁ a b → R₂ a b)
    {a b : V} (p : @Quiver.Path V ⟨fun i j ↦ PLift (R₁ i j)⟩ a b) :
    @Quiver.Path V ⟨fun i j ↦ PLift (R₂ i j)⟩ a b :=
  @Quiver.Path.rec V ⟨fun i j ↦ PLift (R₁ i j)⟩ a
    (fun b _ ↦ @Quiver.Path V ⟨fun i j ↦ PLift (R₂ i j)⟩ a b)
    (@Quiver.Path.nil V ⟨fun i j ↦ PLift (R₂ i j)⟩ a)
    (fun _ e ih ↦ @Quiver.Path.cons V ⟨fun i j ↦ PLift (R₂ i j)⟩ _ _ _ ih (PLift.up (h e.down)))
    b p

private lemma mapPLiftPath_length {V : Type*} {R₁ R₂ : V → V → Prop}
    (h : ∀ {a b : V}, R₁ a b → R₂ a b)
    {a b : V} (p : @Quiver.Path V ⟨fun i j ↦ PLift (R₁ i j)⟩ a b) :
    (@Quiver.Path.length V ⟨fun i j ↦ PLift (R₂ i j)⟩ a b (mapPLiftPath h p)) =
      @Quiver.Path.length V ⟨fun i j ↦ PLift (R₁ i j)⟩ a b p :=
  @Quiver.Path.rec V ⟨fun i j ↦ PLift (R₁ i j)⟩ a
    (fun b p ↦
      (@Quiver.Path.length V ⟨fun i j ↦ PLift (R₂ i j)⟩ a b (mapPLiftPath h p)) =
        @Quiver.Path.length V ⟨fun i j ↦ PLift (R₁ i j)⟩ a b p)
    rfl
    (fun _ _ ih ↦ congrArg Nat.succ ih)
    b p

/-- Theorem `thm.prelim.redstcon` (`prelimapp.tex:24-27`): a nonnegative matrix `A` is irreducible
if and only if its directed graph `G_A` with edges `{(i, j) | A_{i,j} ≠ 0}` is strongly
connected. -/
theorem isIrreducible_iff_stronglyConnected_adjMatQuiver {V : Type*} (A : Matrix V V ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ @Quiver.IsSStronglyConnected V (adjMatQuiver A) := by
  rw [Matrix.isIrreducible_iff]
  refine ⟨fun ⟨_, hconn⟩ i j ↦ ?_, fun hconn ↦ ⟨hnn, fun i j ↦ ?_⟩⟩
  · obtain ⟨p, hp⟩ := hconn i j
    refine ⟨mapPLiftPath (fun hlt ↦ hlt.ne') p, ?_⟩
    rw [mapPLiftPath_length]
    exact hp
  · obtain ⟨p, hp⟩ := hconn i j
    refine ⟨mapPLiftPath (fun hne ↦ (hnn _ _).lt_of_ne' hne) p, ?_⟩
    rw [mapPLiftPath_length]
    exact hp

/-- The `2 × 2` row-stochastic matrix from `exa.prelim.dynsys` (`prelimapp.tex:112-117`). -/
@[expose] def twoByTwoStochasticMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0.5 : ℝ), 0.5; 0.2, 0.8]

/-- The discrete-time linear dynamical system `x ↦ A^n x` on `ℝ^2` (`prelimapp.tex:105-119`). -/
@[expose] def twoByTwoLinearSystem : DiscreteDynamicalSystem (Fin 2 → ℝ) ℕ where
  evol n x := (twoByTwoStochasticMatrix ^ n) *ᵥ x
  evol_zero x := by simp
  evol_add m n x := by rw [pow_add, Matrix.mulVec_mulVec]

/-- Example `exa.prelim.dynsys` (`prelimapp.tex:104-128`): the matrix `![[0.5, 0.5], [0.2, 0.8]]` is
row-stochastic and irreducible, and the diagonal consensus line `{x : ℝ^2 | x 0 = x 1}` is
invariant under its discrete linear dynamical system. -/
theorem twoByTwoStochasticMatrix_spec :
    twoByTwoStochasticMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    twoByTwoStochasticMatrix.IsIrreducible ∧
    IsInvariantSet twoByTwoLinearSystem {x : Fin 2 → ℝ | x 0 = x 1} := by
  have hpos : ∀ i j : Fin 2, 0 < twoByTwoStochasticMatrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoByTwoStochasticMatrix]
  have hstoch : twoByTwoStochasticMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hpos i j).le, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [twoByTwoStochasticMatrix, Fin.sum_univ_two]
  have hirr : twoByTwoStochasticMatrix.IsIrreducible := by
    let _ : Quiver (Fin 2) := twoByTwoStochasticMatrix.toQuiver
    refine ⟨fun i j ↦ (hpos i j).le, fun i j ↦ ?_⟩
    refine ⟨@Quiver.Hom.toPath (Fin 2) twoByTwoStochasticMatrix.toQuiver i j
      (PLift.up (hpos i j)), ?_⟩
    rw [Quiver.Path.length_toPath]
    exact Nat.zero_lt_one
  have hinv : IsInvariantSet twoByTwoLinearSystem {x : Fin 2 → ℝ | x 0 = x 1} := by
    intro x hx t
    change ((twoByTwoStochasticMatrix ^ t) *ᵥ x) 0 = ((twoByTwoStochasticMatrix ^ t) *ᵥ x) 1
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      set y := (twoByTwoStochasticMatrix ^ t) *ᵥ x
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoByTwoStochasticMatrix,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      norm_num at *
      linarith
  exact ⟨hstoch, hirr, hinv⟩

/-- The logistic map `f(x) = μ x (1 - x)` (`prelimapp.tex:165`). -/
@[expose] def logisticMap (μ x : ℝ) : ℝ :=
  μ * x * (1 - x)

/-- The discrete dynamical system generated by iterating `logisticMap μ` (`prelimapp.tex:163`). -/
@[expose] def logisticSystem (μ : ℝ) : DiscreteDynamicalSystem ℝ ℕ where
  evol n x := (logisticMap μ)^[n] x
  evol_zero _ := rfl
  evol_add m n x := (Function.iterate_add_apply (logisticMap μ) m n x).symm

/-- The lower point `(2.2 - √0.44) / 3.4 ≈ 0.4519` of the period-2 orbit at `μ = 3.4`. -/
@[expose] noncomputable def logisticPeriodTwoLow : ℝ :=
  (2.2 - Real.sqrt 0.44) / 3.4

/-- The upper point `(2.2 + √0.44) / 3.4 ≈ 0.8421` of the period-2 orbit at `μ = 3.4`. -/
@[expose] noncomputable def logisticPeriodTwoHigh : ℝ :=
  (2.2 + Real.sqrt 0.44) / 3.4

/-- Figure `fig.prelim.orbit` (`prelimapp.tex:162-181`): for `μ = 3.4`, the explicit period-2
points `p₁ = (2.2 - √0.44) / 3.4` and `p₂ = (2.2 + √0.44) / 3.4` lie in `[0, 1]`, swap under
`f(x) = 3.4 x (1 - x)`, and belong to the discrete `ω`-limit set `ω(p₁)`. -/
theorem logisticMap_twoCycle_spec :
    logisticPeriodTwoLow ∈ Set.Icc (0 : ℝ) 1 ∧
    logisticPeriodTwoHigh ∈ Set.Icc (0 : ℝ) 1 ∧
    logisticMap 3.4 logisticPeriodTwoLow = logisticPeriodTwoHigh ∧
    logisticMap 3.4 logisticPeriodTwoHigh = logisticPeriodTwoLow ∧
    ({logisticPeriodTwoLow, logisticPeriodTwoHigh} : Set ℝ) ⊆
      discreteOmegaLimitSet (logisticSystem 3.4) logisticPeriodTwoLow := by
  have hsq : Real.sqrt 0.44 ^ 2 = 0.44 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 0.44 := Real.sqrt_nonneg 0.44
  have hp1_mem : logisticPeriodTwoLow ∈ Set.Icc (0 : ℝ) 1 := by
    unfold logisticPeriodTwoLow
    refine ⟨div_nonneg ?_ (by norm_num), (div_le_one (by norm_num)).mpr ?_⟩ <;> nlinarith
  have hp2_mem : logisticPeriodTwoHigh ∈ Set.Icc (0 : ℝ) 1 := by
    unfold logisticPeriodTwoHigh
    refine ⟨div_nonneg ?_ (by norm_num), (div_le_one (by norm_num)).mpr ?_⟩ <;> nlinarith
  have hf12 : logisticMap 3.4 logisticPeriodTwoLow = logisticPeriodTwoHigh := by
    unfold logisticMap logisticPeriodTwoLow logisticPeriodTwoHigh
    linear_combination (-1 / 3.4 : ℝ) * hsq
  have hf21 : logisticMap 3.4 logisticPeriodTwoHigh = logisticPeriodTwoLow := by
    unfold logisticMap logisticPeriodTwoLow logisticPeriodTwoHigh
    linear_combination (-1 / 3.4 : ℝ) * hsq
  have heven : ∀ k : ℕ, (logisticMap 3.4)^[2 * k] logisticPeriodTwoLow = logisticPeriodTwoLow := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, hf12, hf21]
  have hodd : ∀ k : ℕ,
      (logisticMap 3.4)^[2 * k + 1] logisticPeriodTwoLow = logisticPeriodTwoHigh := by
    intro k
    rw [Function.iterate_succ_apply', heven k, hf12]
  have hsub : ({logisticPeriodTwoLow, logisticPeriodTwoHigh} : Set ℝ) ⊆
      discreteOmegaLimitSet (logisticSystem 3.4) logisticPeriodTwoLow := by
    intro y hy
    rcases hy with rfl | rfl
    · refine ⟨fun k ↦ 2 * k, fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab (by decide), ?_⟩
      simp [logisticSystem, heven]
    · refine ⟨fun k ↦ 2 * k + 1, fun a b hab ↦ by
        exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab (by decide)) 1, ?_⟩
      simp [logisticSystem, hodd]
  exact ⟨hp1_mem, hp2_mem, hf12, hf21, hsub⟩

end Papers.arxiv_2409_10809
