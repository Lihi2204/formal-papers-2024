module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2406_06922.PosSemidef

import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Chromatic Upper Bounds and Extremal Characterizations for the Smallest $B_\alpha$-Eigenvalue

This module formalizes Subsection 4.3 (`main.tex` lines 753–938) of `arXiv:2406.06922v1`:
chromatic upper bounds on $\lambda_n(B_\alpha)$ (for all $\alpha : \mathbb{R}$), the bipartite
upper bound and `G.edgeFinset.Nonempty`-guarded equality characterization, the equitable regular
$\chi$-partite class `IsInLambdaClass` ($\Lambda$) with a $K_3$ witness, the three-part extremal
equality characterization, the multiplicity lower bound $\chi - 1 \le \mathrm{count}(\mu)$ for
$G \in \Lambda$, and the signless Laplacian and $\beta_o(G)$ corollaries.

## Main declarations

- `bAlphaEigenvalues_last_le_chromatic_bound`, `bAlphaEigenvalues_last_le_of_isBipartite`,
  `bAlphaEigenvalues_last_eq_of_isBipartite_iff`, `IsInLambdaClass`, `isInLambdaClass_def`,
  `isInLambdaClass_iff`, `isInLambdaClass_top_fin_three`.
- `bAlphaEigenvalues_last_eq_chromatic_bound_half_imp_isRegular`,
  `bAlphaEigenvalues_last_eq_chromatic_bound_of_chromaticNumber_eq_two`,
  `bAlphaEigenvalues_last_eq_chromatic_bound_imp_isInLambdaClass`,
  `finrank_ker_bAlphaMatrix_sub_eq_count`, `isInLambdaClass_eigenvalue_multiplicity_ge`.
- `signlessLapEigenvalues_last_le_chromatic_bound`,
  `signlessLapEigenvalues_last_eq_chromatic_bound_imp`,
  `betaZero_div_one_sub_betaZero_le_chromaticNumber`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Subsection 4.3 (`main.tex` lines 753–938):
- `\label{Th4.4}`: `bAlphaEigenvalues_last_le_chromatic_bound`.
- `\label{Th4.6}`: `bAlphaEigenvalues_last_le_of_isBipartite`,
  `bAlphaEigenvalues_last_eq_of_isBipartite_iff`.
- Class $\Lambda$ & `\label{Th4.7}`: `IsInLambdaClass`, `isInLambdaClass_def`,
  `isInLambdaClass_iff`, `isInLambdaClass_top_fin_three`,
  `bAlphaEigenvalues_last_eq_chromatic_bound_half_imp_isRegular`,
  `bAlphaEigenvalues_last_eq_chromatic_bound_of_chromaticNumber_eq_two`,
  `bAlphaEigenvalues_last_eq_chromatic_bound_imp_isInLambdaClass`.
- Multiplicity (`main.tex` lines 909–911) & corollaries (`main.tex` lines 917–937):
  `finrank_ker_bAlphaMatrix_sub_eq_count`, `isInLambdaClass_eigenvalue_multiplicity_ge`,
  `signlessLapEigenvalues_last_le_chromatic_bound`,
  `signlessLapEigenvalues_last_eq_chromatic_bound_imp`,
  `betaZero_div_one_sub_betaZero_le_chromaticNumber`.

## Formalization Notes

Two statement discrepancies in Subsection 4.3 of `arXiv:2406.06922v1` are repaired here (see
`README.md#formalization-notes`): `\label{Th4.6}` equality requires `he : G.edgeFinset.Nonempty`
(`G = ⊥` at `α = 0`
gives `0 = 0` with `α < 1 / 2`), and in `main.tex` lines 909–911 the chromatic ratio `μ` for
`G ∈ Λ` satisfies `χ - 1 ≤ count μ` rather than `= χ - 1` ($K_3 \square K_3$ has `χ = 3` and
multiplicity `4`).
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Finset Matrix Polynomial

/-! ### 1. Coloring Partition and Test-Vector Helpers -/

private lemma nonempty_of_edgeFinset_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ => exact ⟨u⟩

private lemma nonempty_of_one_le_chromaticNumber {V : Type*} (G : SimpleGraph V)
    (h : 1 ≤ G.chromaticNumber) : Nonempty V := by
  by_contra hE; rw [not_nonempty_iff] at hE
  rw [G.chromaticNumber_eq_zero_of_isEmpty] at h; exact absurd h (by decide)

private lemma chromaticNumber_eq_natCast_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) := by
  cases nonempty_fintype V
  exact (ENat.natCast_toNat
    (G.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩)).symm

private lemma two_le_chromaticNumber_toNat_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    2 ≤ G.chromaticNumber.toNat := by
  have hbot : G ≠ ⊥ := by rintro rfl; simp at he
  have h2 : (2 : ℕ∞) ≤ G.chromaticNumber := G.two_le_chromaticNumber_iff_ne_bot.mpr hbot
  rw [chromaticNumber_eq_natCast_toNat G] at h2; exact Nat.cast_le.mp h2

private def colorTestVec {V : Type*} {G : SimpleGraph V} {χ : ℕ} (c : G.Coloring (Fin χ))
    (k : Fin χ) (v : V) : ℝ :=
  if c v = k then (χ : ℝ) - 1 else -1

private lemma sum_ite_color_eq {V : Type*} {χ : ℕ} (s : Finset V) (c : V → Fin χ) (k : Fin χ)
    (a b : ℝ) :
    (∑ v ∈ s, if c v = k then a else b) = (a - b) * (#{v ∈ s | c v = k} : ℝ) + b * (#s : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v ↦ c v = k)]
  have h1 : (∑ v ∈ s with c v = k, if c v = k then a else b) = a * (#{v ∈ s | c v = k} : ℝ) := by
    have hc : (∑ v ∈ s with c v = k, if c v = k then a else b) = ∑ _v ∈ s with c _v = k, a :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : (∑ v ∈ s with ¬ c v = k, if c v = k then a else b) =
      b * (#{v ∈ s | ¬ c v = k} : ℝ) := by
    have hc : (∑ v ∈ s with ¬ c v = k, if c v = k then a else b) = ∑ _v ∈ s with ¬ c _v = k, b :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (#{v ∈ s | c v = k} : ℝ) + (#{v ∈ s | ¬ c v = k} : ℝ) = (#s : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (p := fun v ↦ c v = k)
  rw [h1, h2]; linear_combination b * hcard

private lemma colorTestVec_dotProduct_self {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : ℕ}
    (c : G.Coloring (Fin χ)) (k : Fin χ) :
    colorTestVec c k ⬝ᵥ colorTestVec c k =
      (χ : ℝ) * ((χ : ℝ) - 2) * (#{v : V | c v = k} : ℝ) + (Fintype.card V : ℝ) := by
  classical
  simp only [dotProduct, colorTestVec]
  have hsq : ∀ v : V, (if c v = k then (χ : ℝ) - 1 else -1) *
      (if c v = k then (χ : ℝ) - 1 else -1) = if c v = k then ((χ : ℝ) - 1) ^ 2 else 1 :=
    fun v ↦ by split_ifs <;> ring
  simp_rw [hsq, sum_ite_color_eq Finset.univ c k (((χ : ℝ) - 1) ^ 2) 1, Finset.card_univ]; ring

private lemma colorTestVec_sum_neighborFinset_of_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (c : G.Coloring (Fin χ)) {k : Fin χ}
    {u : V} (hu : c u = k) :
    ∑ w ∈ G.neighborFinset u, colorTestVec c k w = -(G.degree u : ℝ) := by
  have hcongr : ∑ w ∈ G.neighborFinset u, colorTestVec c k w =
      ∑ _w ∈ G.neighborFinset u, (-1 : ℝ) := Finset.sum_congr rfl fun w hw ↦ by
    have hne : c w ≠ k := fun hwk ↦
      c.valid ((G.mem_neighborFinset u w).mp hw) (hu.trans hwk.symm)
    simp [colorTestVec, hne]
  rw [hcongr, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring

private lemma colorTestVec_sum_neighborFinset_of_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (c : G.Coloring (Fin χ)) {k : Fin χ}
    {u : V} :
    ∑ w ∈ G.neighborFinset u, colorTestVec c k w =
      (χ : ℝ) * (#{w ∈ G.neighborFinset u | c w = k} : ℝ) - (G.degree u : ℝ) := by
  simp only [colorTestVec]
  rw [sum_ite_color_eq (G.neighborFinset u) c k ((χ : ℝ) - 1) (-1),
    G.card_neighborFinset_eq_degree]; ring

private lemma sum_not_color_card_neighbor_filter {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (c : G.Coloring (Fin χ)) (k : Fin χ) :
    (∑ u : V with ¬ c u = k, #{w ∈ G.neighborFinset u | c w = k}) =
      ∑ w : V with c w = k, G.degree w := by
  classical
  calc
    (∑ u : V with ¬ c u = k, #{w ∈ G.neighborFinset u | c w = k})
        = ∑ u : V with ¬ c u = k, ∑ w : V with c w = k, if G.Adj u w then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _)]
          · refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hadj := (G.mem_neighborFinset u w).mp hw
            by_cases hcw : c w = k <;> simp [hcw, hadj]
          · intro w _ hwn
            have hnadj : ¬ G.Adj u w := fun h ↦ hwn ((G.mem_neighborFinset u w).mpr h)
            simp [hnadj]
    _ = ∑ w : V with c w = k, ∑ u : V with ¬ c u = k, if G.Adj u w then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ w : V with c w = k, G.degree w := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwk := (Finset.mem_filter.mp hw).2
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Finset.sum_filter,
            ← Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _)]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hadj := (G.mem_neighborFinset w u).mp hu
            have huk : ¬ c u = k := fun hcu ↦ c.valid hadj (hwk.trans hcu.symm)
            simp [hadj.symm, huk]
          · intro u _ hun
            have hnadj : ¬ G.Adj u w := fun h ↦ hun ((G.mem_neighborFinset w u).mpr h.symm)
            simp [hnadj]

private lemma colorTestVec_dotProduct_bAlphaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (c : G.Coloring (Fin χ)) (α : ℝ)
    (k : Fin χ) :
    colorTestVec c k ⬝ᵥ (bAlphaMatrix G α *ᵥ colorTestVec c k) =
      2 * (#G.edgeFinset : ℝ) * α +
        ((χ : ℝ) - α * ((χ : ℝ) + 2)) * (χ : ℝ) *
          (∑ v : V with c v = k, (G.degree v : ℝ)) := by
  classical
  have htot : (∑ v : V with c v = k, (G.degree v : ℝ)) +
      (∑ v : V with ¬ c v = k, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not, ← Nat.cast_sum,
      G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hdeg : colorTestVec c k ⬝ᵥ (G.degMatrix ℝ *ᵥ colorTestVec c k) =
      (χ : ℝ) * ((χ : ℝ) - 2) * (∑ v : V with c v = k, (G.degree v : ℝ)) +
        2 * (#G.edgeFinset : ℝ) := by
    rw [G.dotProduct_mulVec_degMatrix]
    have hsplit : (∑ v : V, (G.degree v : ℝ) * colorTestVec c k v * colorTestVec c k v) =
        ((χ : ℝ) - 1) ^ 2 * (∑ v : V with c v = k, (G.degree v : ℝ)) +
          ∑ v : V with ¬ c v = k, (G.degree v : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ c v = k),
        Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun v hv ↦ by
          simp only [colorTestVec, (Finset.mem_filter.mp hv).2, ↓reduceIte]; ring)
        (Finset.sum_congr rfl fun v hv ↦ by
          simp only [colorTestVec, (Finset.mem_filter.mp hv).2, ↓reduceIte]; ring)
    rw [hsplit]; linear_combination htot
  have hadj : colorTestVec c k ⬝ᵥ (G.adjMatrix ℝ *ᵥ colorTestVec c k) =
      2 * (1 - (χ : ℝ)) * (∑ v : V with c v = k, (G.degree v : ℝ)) +
        2 * ((#G.edgeFinset : ℝ) - ∑ v : V with c v = k, (G.degree v : ℝ)) := by
    rw [show G.adjMatrix ℝ *ᵥ colorTestVec c k =
        fun u ↦ ∑ w ∈ G.neighborFinset u, colorTestVec c k w by
      ext u; exact G.adjMatrix_mulVec_apply _ _]
    simp only [dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V ↦ c u = k)]
    have h1 : (∑ u : V with c u = k,
          colorTestVec c k u * ∑ w ∈ G.neighborFinset u, colorTestVec c k w) =
        -((χ : ℝ) - 1) * ∑ u : V with c u = k, (G.degree u : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huk := (Finset.mem_filter.mp hu).2
      rw [colorTestVec_sum_neighborFinset_of_eq c huk]
      simp only [colorTestVec, huk, ↓reduceIte]; ring
    have h2 : (∑ u : V with ¬ c u = k,
          colorTestVec c k u * ∑ w ∈ G.neighborFinset u, colorTestVec c k w) =
        -(χ : ℝ) * (∑ u : V with ¬ c u = k, (#{w ∈ G.neighborFinset u | c w = k} : ℝ)) +
          ∑ u : V with ¬ c u = k, (G.degree u : ℝ) := by
      have hc : (∑ u : V with ¬ c u = k,
            colorTestVec c k u * ∑ w ∈ G.neighborFinset u, colorTestVec c k w) =
          ∑ u : V with ¬ c u = k,
            (-(χ : ℝ) * (#{w ∈ G.neighborFinset u | c w = k} : ℝ) + (G.degree u : ℝ)) :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [colorTestVec_sum_neighborFinset_of_ne c]
          simp only [colorTestVec, (Finset.mem_filter.mp hu).2, ↓reduceIte]; ring
      rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : (∑ u : V with ¬ c u = k, (#{w ∈ G.neighborFinset u | c w = k} : ℝ)) =
        ∑ v : V with c v = k, (G.degree v : ℝ) := by
      exact_mod_cast sum_not_color_card_neighbor_filter c k
    rw [h1, h2, hcross]; linear_combination htot
  rw [bAlphaMatrix_eq_adj_add_deg G α, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hadj, hdeg]
  ring

private lemma sum_colorTestVec_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (c : G.Coloring (Fin χ)) (α μ : ℝ) :
    (∑ k : Fin χ, μ * (colorTestVec c k ⬝ᵥ colorTestVec c k)) =
        μ * ((Fintype.card V : ℝ) * (χ : ℝ) * ((χ : ℝ) - 1)) ∧
      (∑ k : Fin χ, colorTestVec c k ⬝ᵥ (bAlphaMatrix G α *ᵥ colorTestVec c k)) =
        2 * (#G.edgeFinset : ℝ) * (χ : ℝ) * ((χ : ℝ) * (1 - α) - α) := by
  classical
  have hfib : (∑ k : Fin χ, (#{v : V | c v = k} : ℝ)) = (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := c) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hdeg_fib : (∑ k : Fin χ, ∑ v : V with c v = k, (G.degree v : ℝ)) =
      2 * (#G.edgeFinset : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin χ))) (g := c) (f := fun v : V ↦ (G.degree v : ℝ))
      (fun _ _ ↦ Finset.mem_univ _), ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · simp_rw [colorTestVec_dotProduct_self c]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfib]; ring
  · simp_rw [colorTestVec_dotProduct_bAlphaMatrix c α]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hdeg_fib]; ring

/-! ### 2. Chromatic Upper Bound on the Smallest $B_\alpha$-Eigenvalue -/

/-- For any finite simple graph `G` with at least one edge (`he : G.edgeFinset.Nonempty`) and any
`α : ℝ`, the smallest $B_\alpha$-eigenvalue is bounded above in terms of the edge count, vertex
count, and chromatic number `χ = G.chromaticNumber.toNat` by
`(2 * m / n) * (χ * (1 - α) - α) / (χ - 1)`. -/
theorem bAlphaEigenvalues_last_le_chromatic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) (α : ℝ) :
    bAlphaEigenvalues G α
        ⟨Fintype.card V - 1, Nat.sub_lt
          (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
                exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ ≤
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((G.chromaticNumber.toNat : ℝ) * (1 - α) - α) /
        ((G.chromaticNumber.toNat : ℝ) - 1) := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  let χ : ℕ := G.chromaticNumber.toNat
  have hχ2 : 2 ≤ χ := two_le_chromaticNumber_toNat_of_edgeFinset_nonempty he
  obtain ⟨c⟩ : G.Colorable χ := G.colorable_chromaticNumber_of_fintype
  let μ := bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin χ))) fun k _ ↦
    bAlphaEigenvalues_last_mul_dotProduct_le G α (colorTestVec c k)
  obtain ⟨hlhs, hrhs⟩ := sum_colorTestVec_rayleigh c α μ
  rw [hlhs, hrhs] at hsum
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  have hχ1_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ2
    linarith
  rw [le_div_iff₀ hχ1_pos, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  exact le_of_mul_le_mul_right (by linarith :
    (μ * ((χ : ℝ) - 1) * (Fintype.card V : ℝ)) * (χ : ℝ) ≤
      (2 * (#G.edgeFinset : ℝ) * ((χ : ℝ) * (1 - α) - α)) * (χ : ℝ)) hχ_pos

/-! ### 3. Bipartite Upper Bound and Equality Characterization -/

private lemma two_coloring_bAlphaMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) (α : ℝ) (v : V) :
    (bAlphaMatrix G α *ᵥ colorTestVec c 0) v =
      (2 - 3 * α) * (G.degree v : ℝ) * colorTestVec c 0 v := by
  rw [bAlphaMatrix_mulVec_apply]
  by_cases hv : c v = 0
  · rw [colorTestVec_sum_neighborFinset_of_eq c hv]
    simp only [colorTestVec, hv, ↓reduceIte, Nat.cast_ofNat]; ring
  · have hv1 : c v = 1 := Fin.ext (by
      have := (c v).isLt; have : (c v).val ≠ 0 := fun h ↦ hv (Fin.ext h); omega)
    rw [colorTestVec_sum_neighborFinset_of_ne c]
    have hfilt : {w ∈ G.neighborFinset v | c w = 0} = G.neighborFinset v :=
      Finset.filter_true_of_mem fun w hw ↦ by
        have hne1 : c w ≠ 1 := fun hcw ↦ c.valid ((G.mem_neighborFinset v w).mp hw)
          (hv1.trans hcw.symm)
        exact Fin.ext (by
          have := (c w).isLt; have : (c w).val ≠ 1 := fun h ↦ hne1 (Fin.ext h); omega)
    rw [hfilt, G.card_neighborFinset_eq_degree]
    simp only [colorTestVec, hv, ↓reduceIte, Nat.cast_ofNat]; ring

private lemma two_coloring_dotProduct_bAlphaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) (α : ℝ) :
    colorTestVec c 0 ⬝ᵥ colorTestVec c 0 = (Fintype.card V : ℝ) ∧
      colorTestVec c 0 ⬝ᵥ (bAlphaMatrix G α *ᵥ colorTestVec c 0) =
        2 * (#G.edgeFinset : ℝ) * (2 - 3 * α) := by
  refine ⟨by rw [colorTestVec_dotProduct_self c 0]; norm_num, ?_⟩
  rw [show bAlphaMatrix G α *ᵥ colorTestVec c 0 =
      fun v ↦ (2 - 3 * α) * (G.degree v : ℝ) * colorTestVec c 0 v by
    ext v; exact two_coloring_bAlphaMatrix_mulVec_apply c α v]
  simp only [dotProduct]
  have hsq : ∀ v : V, colorTestVec c 0 v * ((2 - 3 * α) * (G.degree v : ℝ) * colorTestVec c 0 v) =
      (2 - 3 * α) * (G.degree v : ℝ) := fun v ↦ by
    simp only [colorTestVec, Nat.cast_ofNat]; split_ifs <;> ring
  simp_rw [hsq, ← Finset.mul_sum, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
    Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma isRegularOfDegree_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
  have hsum : ∑ v : V, G.degree v = Fintype.card V * r := by simp [hreg.degree_eq]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm.trans hsum

private lemma dotProduct_natCast_matrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (v : V → ℝ) : v ⬝ᵥ (((r : ℕ) : Matrix V V ℝ) *ᵥ v) = (r : ℝ) * (v ⬝ᵥ v) := by
  have hnat : ((r : ℕ) : Matrix V V ℝ) = (r : ℝ) • (1 : Matrix V V ℝ) := by
    ext a b; by_cases hab : a = b <;> simp [Matrix.natCast_apply, hab]
  rw [hnat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

private lemma isRegularOfDegree_adjEigenvalues_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_dot, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀_zero G.isHermitian_adjMatrix_real
    rw [← adjEigenvalues_def] at hv_eig
    have hlap : 0 ≤ v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg v
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub, hreg.degMatrix_eq ℝ,
      dotProduct_natCast_matrix_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, hv_dot] at hlap
    linarith
  · have hray := dotProduct_mulVec_le_eigenvalues₀_zero G.isHermitian_adjMatrix_real (1 : V → ℝ)
    rw [← adjEigenvalues_def] at hray
    have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
    have hquad :
        (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) = (Fintype.card V : ℝ) * (r : ℝ) := by
      simp [dotProduct, G.adjMatrix_mulVec_apply, G.card_neighborFinset_eq_degree, hreg.degree_eq]
    rw [h11, hquad, mul_comm _ (Fintype.card V : ℝ)] at hray
    exact le_of_mul_le_mul_left hray hn_pos

private lemma isBipartite_isRegularOfDegree_adjEigenvalues_last {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      -(r : ℝ) := by
  refine le_antisymm ?_ ?_
  · have hmul : 0 < G.eigenvalueMultiplicity (-(r : ℝ)) := by
      rw [hbip.eigenvalueMultiplicity_neg (r : ℝ),
        ← G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
        G.spectrumMultiset_eq_map_adjEigenvalues]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _),
          isRegularOfDegree_adjEigenvalues_zero hreg⟩
    have hmem := (G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _).mpr hmul
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have hle := G.adjEigenvalues_antitone (a := i)
      (b := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
    linarith
  · obtain ⟨v, hv_dot, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀_last G.isHermitian_adjMatrix_real
    rw [← adjEigenvalues_def] at hv_eig
    have hq := G.dotProduct_signlessLapMatrix_mulVec_nonneg v
    rw [G.signlessLapMatrix_def ℝ, Matrix.add_mulVec, dotProduct_add, hreg.degMatrix_eq ℝ,
      dotProduct_natCast_matrix_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, hv_dot] at hq
    linarith

/-- For any bipartite finite simple graph `G` on a nonempty vertex set and any `α : ℝ`, the
smallest $B_\alpha$-eigenvalue is at most `(2 * m / n) * (2 - 3 * α)`. -/
theorem bAlphaEigenvalues_last_le_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (α : ℝ) :
    bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (2 - 3 * α) := by
  obtain ⟨c⟩ := hbip
  obtain ⟨hself, hquad⟩ := two_coloring_dotProduct_bAlphaMatrix c α
  have hray := bAlphaEigenvalues_last_mul_dotProduct_le G α (colorTestVec c 0)
  rw [hself, hquad] at hray
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]; linarith

/-- For a bipartite finite simple graph `G` with at least one edge (`he : G.edgeFinset.Nonempty`)
and any `α : ℝ`, equality `λ_n(B_α(G)) = (2 * m / n) * (2 - 3 * α)` holds if and only if
`α = 2 / 3` or `G` is regular and `1 / 2 ≤ α`. -/
theorem bAlphaEigenvalues_last_eq_of_isBipartite_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) (hbip : G.IsBipartite)
    {α : ℝ} :
    bAlphaEigenvalues G α
        ⟨Fintype.card V - 1, Nat.sub_lt
          (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
                exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (2 - 3 * α) ↔
      α = 2 / 3 ∨ ((∃ r : ℕ, G.IsRegularOfDegree r) ∧ 1 / 2 ≤ α) := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  constructor
  · intro heq
    by_cases hα23 : α = 2 / 3
    · exact Or.inl hα23
    · right
      have h23_ne : 2 - 3 * α ≠ 0 := fun h0 ↦ hα23 (by linarith)
      obtain ⟨c⟩ := hbip
      obtain ⟨hself, hquad⟩ := two_coloring_dotProduct_bAlphaMatrix c α
      have heig := bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_last G α (by
        rw [hself, hquad, show bAlphaEigenvalues G α lastIdx = _ from heq]
        field_simp [hn_pos.ne'])
      have hdeg_eq : ∀ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) :=
        fun v ↦ by
          have hv := congrFun heig v
          rw [two_coloring_bAlphaMatrix_mulVec_apply c α v, Pi.smul_apply, smul_eq_mul,
            show bAlphaEigenvalues G α lastIdx = _ from heq] at hv
          have hxv : colorTestVec c 0 v ≠ 0 := by
            simp only [colorTestVec, Nat.cast_ofNat]; split_ifs <;> norm_num
          exact mul_right_cancel₀ h23_ne (mul_right_cancel₀ hxv (by linear_combination hv :
            ((G.degree v : ℝ) * (2 - 3 * α)) * colorTestVec c 0 v =
              ((2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (2 - 3 * α)) *
                colorTestVec c 0 v))
      let v₀ : V := Classical.arbitrary V
      have hreg : G.IsRegularOfDegree (G.degree v₀) := fun v ↦ by
        exact_mod_cast (hdeg_eq v).trans (hdeg_eq v₀).symm
      refine ⟨⟨G.degree v₀, hreg⟩, ?_⟩
      by_contra hlt; push Not at hlt
      have hrev : lastIdx.rev = ⟨0, Fintype.card_pos⟩ := by
        ext; simp only [lastIdx, Fin.rev]; omega
      have hval := IsRegularOfDegree.bAlphaEigenvalues_eq_of_le_half hreg hlt.le lastIdx
      rw [hrev, isRegularOfDegree_adjEigenvalues_zero hreg] at hval
      have hr_ratio : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) = (G.degree v₀ : ℝ) := by
        rw [isRegularOfDegree_two_mul_card_edgeFinset hreg, mul_div_cancel_left₀ _ hn_pos.ne']
      have heq' : bAlphaEigenvalues G α lastIdx = (G.degree v₀ : ℝ) * (2 - 3 * α) := by
        simpa [lastIdx, hr_ratio] using heq
      have hr_pos : 0 < G.degree v₀ := by
        obtain ⟨e, he_mem⟩ := he
        induction e using Sym2.ind with | _ u w =>
          have hdu : 0 < G.degree u :=
            Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr (G.mem_edgeFinset.mp he_mem)⟩
          rwa [hreg u] at hdu
      have hrR_pos : (0 : ℝ) < (G.degree v₀ : ℝ) := Nat.cast_pos.mpr hr_pos
      nlinarith
  · rintro (rfl | ⟨⟨r, hreg⟩, hα_half⟩)
    · have hrhs0 : (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (2 - 3 * (2 / 3 : ℝ)) =
          0 := by ring
      rw [hrhs0]
      have hle := bAlphaEigenvalues_last_le_of_isBipartite hbip (2 / 3)
      rw [hrhs0] at hle
      have h3 := three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues G lastIdx
      have hnn := signlessLapEigenvalues_nonneg G lastIdx
      change bAlphaEigenvalues G (2 / 3) lastIdx = 0; linarith
    · have hval := IsRegularOfDegree.bAlphaEigenvalues_eq_of_half_le hreg hα_half lastIdx
      rw [isBipartite_isRegularOfDegree_adjEigenvalues_last hbip hreg] at hval
      have hr_ratio : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) = (r : ℝ) := by
        rw [isRegularOfDegree_two_mul_card_edgeFinset hreg, mul_div_cancel_left₀ _ hn_pos.ne']
      change bAlphaEigenvalues G α lastIdx = _
      rw [hval, hr_ratio]; ring

/-! ### 4. The Equitable Regular $\chi$-Partite Class $\Lambda$ and Extremal Equality -/

/-- A finite simple graph `G` belongs to the class $\Lambda$ (`IsInLambdaClass G`) if its
chromatic number is `χ ≥ 3`, `G` is `d`-regular, and `G` admits a `χ`-coloring into equal-sized
color classes (`χ * partSize = Fintype.card V`) in which every vertex has `neighborCount`
neighbors in every other color class (`(χ - 1) * neighborCount = d`). -/
def IsInLambdaClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (χ partSize d neighborCount : ℕ) (c : G.Coloring (Fin χ)),
    G.chromaticNumber = χ ∧ 3 ≤ χ ∧ G.IsRegularOfDegree d ∧
      χ * partSize = Fintype.card V ∧ (χ - 1) * neighborCount = d ∧
      (∀ k : Fin χ, #{v : V | c v = k} = partSize) ∧
      (∀ (v : V) (k : Fin χ), c v ≠ k → #{w ∈ G.neighborFinset v | c w = k} = neighborCount)

/-- Definitional expansion of `IsInLambdaClass`. -/
theorem isInLambdaClass_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsInLambdaClass G ↔
      ∃ (χ partSize d neighborCount : ℕ) (c : G.Coloring (Fin χ)),
        G.chromaticNumber = χ ∧ 3 ≤ χ ∧ G.IsRegularOfDegree d ∧
          χ * partSize = Fintype.card V ∧ (χ - 1) * neighborCount = d ∧
          (∀ k : Fin χ, #{v : V | c v = k} = partSize) ∧
          (∀ (v : V) (k : Fin χ), c v ≠ k →
            #{w ∈ G.neighborFinset v | c w = k} = neighborCount) := by
  exact Iff.rfl

@[simp, grind =]
theorem isInLambdaClass_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsInLambdaClass G ↔
      ∃ (χ partSize d neighborCount : ℕ) (c : G.Coloring (Fin χ)),
        G.chromaticNumber = χ ∧ 3 ≤ χ ∧ G.IsRegularOfDegree d ∧
          χ * partSize = Fintype.card V ∧ (χ - 1) * neighborCount = d ∧
          (∀ k : Fin χ, #{v : V | c v = k} = partSize) ∧
          (∀ (v : V) (k : Fin χ), c v ≠ k →
            #{w ∈ G.neighborFinset v | c w = k} = neighborCount) := by
  exact Iff.rfl

/-- Concrete non-vacuity witness: the complete graph $K_3$ on `Fin 3` belongs to
`IsInLambdaClass` with `χ = 3`, `partSize = 1`, `d = 2`, and `neighborCount = 1`. -/
theorem isInLambdaClass_top_fin_three : IsInLambdaClass (⊤ : SimpleGraph (Fin 3)) :=
  ⟨3, 1, 2, 1, Coloring.mk id (fun {_ _} h ↦ h), by simp [chromaticNumber_top], by decide,
    fun v ↦ by decide +revert, by decide, by decide, fun k ↦ by decide +revert,
    fun v k ↦ by decide +revert⟩

private lemma bAlphaEigenvalues_half_last_eq_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaEigenvalues G (1 / 2) ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (G.minDegree : ℝ) / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    have hray := bAlphaEigenvalues_last_mul_dotProduct_le G (1 / 2) (Pi.single u (1 : ℝ))
    have h11 : Pi.single u (1 : ℝ) ⬝ᵥ Pi.single u (1 : ℝ) = 1 := by simp
    have hquad : Pi.single u (1 : ℝ) ⬝ᵥ (bAlphaMatrix G (1 / 2) *ᵥ Pi.single u (1 : ℝ)) =
        (G.degree u : ℝ) / 2 := by
      rw [bAlphaMatrix_half G, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        G.dotProduct_mulVec_degMatrix]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; ring
    rw [h11, mul_one, hquad, ← hu] at hray; exact hray
  · obtain ⟨v, hv_dot, hv_eig⟩ := exists_unit_eigenvector_bAlphaEigenvalues_last G (1 / 2)
    have hquad : v ⬝ᵥ (bAlphaMatrix G (1 / 2) *ᵥ v) = bAlphaEigenvalues G (1 / 2)
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    rw [← hquad, bAlphaMatrix_half G, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      G.dotProduct_mulVec_degMatrix]
    have hsum : (G.minDegree : ℝ) ≤ ∑ w : V, (G.degree w : ℝ) * v w * v w := by
      calc (G.minDegree : ℝ) = ∑ w : V, (G.minDegree : ℝ) * (v w * v w) := by
            rw [← Finset.mul_sum]; simpa [dotProduct] using (mul_one (G.minDegree : ℝ)).symm.trans
              (congrArg ((G.minDegree : ℝ) * ·) hv_dot.symm)
        _ ≤ ∑ w : V, (G.degree w : ℝ) * v w * v w := Finset.sum_le_sum fun w _ ↦ by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree w))
              (mul_self_nonneg _)
    linarith

/-- If a finite simple graph `G` with at least one edge attains equality in the chromatic upper
bound on `λ_n(B_α(G))` at `α = 1 / 2`, then `G` is regular. -/
theorem bAlphaEigenvalues_last_eq_chromatic_bound_half_imp_isRegular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty)
    (heq : bAlphaEigenvalues G (1 / 2)
        ⟨Fintype.card V - 1, Nat.sub_lt
          (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
                exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((G.chromaticNumber.toNat : ℝ) * (1 - 1 / 2) - 1 / 2) /
        ((G.chromaticNumber.toNat : ℝ) - 1)) :
    ∃ r : ℕ, G.IsRegularOfDegree r := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  have hχ2 : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_edgeFinset_nonempty he
  have hχ1_ne : (G.chromaticNumber.toNat : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast hχ2
    linarith
  have hrhs : (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((G.chromaticNumber.toNat : ℝ) * (1 - 1 / 2) - 1 / 2) /
        ((G.chromaticNumber.toNat : ℝ) - 1) =
      (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by field_simp [hχ1_ne]; ring
  have hlhs : bAlphaEigenvalues G (1 / 2)
      ⟨Fintype.card V - 1, Nat.sub_lt
        (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
              exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ = (G.minDegree : ℝ) / 2 :=
    bAlphaEigenvalues_half_last_eq_minDegree G
  rw [hlhs, hrhs] at heq
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2m_real : (Fintype.card V : ℝ) * (G.minDegree : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    field_simp [hn_pos.ne'] at heq; linarith
  have hsum_eq : ∑ v : V, G.degree v = ∑ _v : V, G.minDegree := by
    rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast h2m_real.symm
  exact ⟨G.minDegree, fun v ↦ ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun w _ ↦ G.minDegree_le_degree w)).mp hsum_eq.symm v (Finset.mem_univ v)).symm⟩

/-- If a finite simple graph `G` has chromatic number `2` and attains equality in the chromatic
upper bound on `λ_n(B_α(G))` for `α : ℝ`, then `G` is bipartite and either `α = 2 / 3` or `G` is
regular with `1 / 2 ≤ α`. -/
theorem bAlphaEigenvalues_last_eq_chromatic_bound_of_chromaticNumber_eq_two {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hχ : G.chromaticNumber = 2) {α : ℝ}
    (heq : bAlphaEigenvalues G α
        ⟨Fintype.card V - 1, Nat.sub_lt (by
          by_contra h0
          have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
          rw [G.chromaticNumber_eq_zero_of_isEmpty] at hχ
          exact absurd hχ (by decide)) Nat.one_pos⟩ =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((G.chromaticNumber.toNat : ℝ) * (1 - α) - α) /
        ((G.chromaticNumber.toNat : ℝ) - 1)) :
    G.IsBipartite ∧ (α = 2 / 3 ∨ ((∃ r : ℕ, G.IsRegularOfDegree r) ∧ 1 / 2 ≤ α)) := by
  obtain ⟨hbip, hne_bot⟩ := G.chromaticNumber_eq_two_iff.mp hχ
  obtain ⟨u, w, hadj⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne_bot
  have htoNat : G.chromaticNumber.toNat = 2 := by rw [hχ]; rfl
  rw [htoNat] at heq
  have hrhs : (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        (((2 : ℕ) : ℝ) * (1 - α) - α) / (((2 : ℕ) : ℝ) - 1) =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (2 - 3 * α) := by push_cast; ring
  rw [hrhs] at heq
  exact ⟨hbip, (bAlphaEigenvalues_last_eq_of_isBipartite_iff
    ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩ hbip).mp heq⟩

/-- If a finite simple graph `G` has chromatic number `χ ≥ 3` (`G.chromaticNumber = χ`) and
attains equality in the chromatic upper bound on `λ_n(B_α(G))` at `α ≠ 1 / 2` with
`α ≠ χ / (χ + 1)`, then `G` belongs to `IsInLambdaClass`. -/
theorem bAlphaEigenvalues_last_eq_chromatic_bound_imp_isInLambdaClass {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ}
    (hχ : G.chromaticNumber = χ) (hχ3 : 3 ≤ χ) {α : ℝ} (hα_half : α ≠ 1 / 2)
    (hα_crit : α ≠ (χ : ℝ) / ((χ : ℝ) + 1))
    (heq_μ : bAlphaEigenvalues G α
        ⟨Fintype.card V - 1, Nat.sub_lt (by
          by_contra h0
          have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
          rw [G.chromaticNumber_eq_zero_of_isEmpty] at hχ
          have : 0 = χ := Nat.cast_injective hχ
          omega) Nat.one_pos⟩ =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((χ : ℝ) * (1 - α) - α) / ((χ : ℝ) - 1)) :
    IsInLambdaClass G := by
  have hne : Nonempty V :=
    nonempty_of_one_le_chromaticNumber G (by rw [hχ]; exact_mod_cast (by omega : 1 ≤ χ))
  obtain ⟨c⟩ : G.Colorable χ := G.chromaticNumber_le_iff_colorable.mp hχ.le
  have hsurj : Function.Surjective c := (G.chromaticNumber_eq_iff_forall_surjective ⟨c⟩).mp hχ c
  let μ := bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  have hχ1_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ3
    linarith
  obtain ⟨hlhs, hrhs⟩ := sum_colorTestVec_rayleigh c α μ
  have hsum_eq : (∑ k : Fin χ, μ * (colorTestVec c k ⬝ᵥ colorTestVec c k)) =
      ∑ k : Fin χ, colorTestVec c k ⬝ᵥ (bAlphaMatrix G α *ᵥ colorTestVec c k) := by
    rw [hlhs, hrhs, show μ = _ from heq_μ]; field_simp [hn_pos.ne', hχ1_pos.ne']
  have heig_k : ∀ k : Fin χ, bAlphaMatrix G α *ᵥ colorTestVec c k = μ • colorTestVec c k :=
    fun k ↦ bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_last G α
      (((Finset.sum_eq_sum_iff_of_le (fun j _ ↦
        bAlphaEigenvalues_last_mul_dotProduct_le G α (colorTestVec c j))).mp hsum_eq k
        (Finset.mem_univ k)).symm)
  -- Claim 1: G is regular
  have hfactor_ne : (χ : ℝ) * (1 - α) - α ≠ 0 := fun h0 ↦
    hα_crit ((eq_div_iff (by linarith : (χ : ℝ) + 1 ≠ 0)).mpr (by linarith))
  have hdeg_eq_μ : ∀ v : V, ((χ : ℝ) * (1 - α) - α) * (G.degree v : ℝ) = μ * ((χ : ℝ) - 1) :=
    fun v ↦ by
      have hv := congrFun (heig_k (c v)) v
      rw [bAlphaMatrix_mulVec_apply, colorTestVec_sum_neighborFinset_of_eq c rfl,
        Pi.smul_apply, smul_eq_mul] at hv
      simp only [colorTestVec, ↓reduceIte] at hv; linarith
  let v₀ : V := Classical.arbitrary V
  let d : ℕ := G.degree v₀
  have hreg : G.IsRegularOfDegree d := fun v ↦ by
    exact_mod_cast mul_left_cancel₀ hfactor_ne ((hdeg_eq_μ v).trans (hdeg_eq_μ v₀).symm)
  have hμ_eq_d : μ = (d : ℝ) * ((χ : ℝ) * (1 - α) - α) / ((χ : ℝ) - 1) := by
    change bAlphaEigenvalues G α _ = _
    rw [heq_μ, isRegularOfDegree_two_mul_card_edgeFinset hreg, mul_div_cancel_left₀ _ hn_pos.ne']
  -- Claim 3: Equitable neighbor counts across distinct color classes
  have h2α_ne : 2 * α - 1 ≠ 0 := fun h0 ↦ hα_half (by linarith)
  have hnb_real : ∀ (v : V) (k : Fin χ), c v ≠ k →
      ((χ : ℝ) - 1) * (#{w ∈ G.neighborFinset v | c w = k} : ℝ) = (d : ℝ) := fun v k hvk ↦ by
    have hv := congrFun (heig_k k) v
    rw [bAlphaMatrix_mulVec_apply, colorTestVec_sum_neighborFinset_of_ne c,
      Pi.smul_apply, smul_eq_mul, hreg v] at hv
    simp only [colorTestVec, hvk, ↓reduceIte] at hv
    have hμ_mul : μ * ((χ : ℝ) - 1) = (d : ℝ) * ((χ : ℝ) * (1 - α) - α) := by
      rw [hμ_eq_d, div_mul_cancel₀ _ hχ1_pos.ne']
    have hv' : (2 * α - 1) * (((χ : ℝ) - 1) *
        (#{w ∈ G.neighborFinset v | c w = k} : ℝ) - (d : ℝ)) * (χ : ℝ) = 0 := by
      linear_combination ((χ : ℝ) - 1) * hv - hμ_mul
    have hv'' := (mul_eq_zero.mp ((mul_eq_zero.mp hv').resolve_right hχ_pos.ne')).resolve_left
      h2α_ne
    linarith
  let k₀ : Fin χ := ⟨0, by omega⟩
  let k₁ : Fin χ := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
  obtain ⟨u₀, hu₀⟩ := hsurj k₀
  let neighborCount : ℕ := #{w ∈ G.neighborFinset u₀ | c w = k₁}
  have hnb_mul : (χ - 1) * neighborCount = d := by
    have h := hnb_real u₀ k₁ (by rw [hu₀]; exact hk01)
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ χ)] at h
    exact_mod_cast h
  have hnb_all : ∀ (v : V) (k : Fin χ), c v ≠ k →
      #{w ∈ G.neighborFinset v | c w = k} = neighborCount := fun v k hvk ↦ by
    exact_mod_cast mul_left_cancel₀ hχ1_pos.ne'
      ((hnb_real v k hvk).trans (hnb_real u₀ k₁ (by rw [hu₀]; exact hk01)).symm)
  -- Claim 2: Equal part sizes via orthogonality with the all-ones eigenvector
  have hone_eig : bAlphaMatrix G α *ᵥ (1 : V → ℝ) = ((d : ℝ) * α) • (1 : V → ℝ) := by
    ext v; rw [bAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.one_apply, Finset.sum_const, G.card_neighborFinset_eq_degree, hreg v,
      nsmul_eq_mul]; ring
  have hd_pos : 0 < d := by
    by_contra hd0
    have hbot : G = ⊥ := by
      ext a b; simp only [bot_adj, iff_false]; intro hab
      have hda : 0 < G.degree a := Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      rw [hreg a] at hda; omega
    rw [hbot, chromaticNumber_bot] at hχ
    have : 1 = χ := Nat.cast_injective hχ
    omega
  have hμ_ne_dα : μ ≠ (d : ℝ) * α := by
    rw [hμ_eq_d]; intro heq_eig
    have hmul_eq := (div_eq_iff hχ1_pos.ne').mp heq_eig
    have h1 : (d : ℝ) * (χ : ℝ) * (1 - 2 * α) = 0 := by linear_combination hmul_eq
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_pos (Nat.cast_pos.mpr hd_pos) hχ_pos).ne'
    exact hα_half (by linarith)
  have horth : ∀ k : Fin χ, (1 : V → ℝ) ⬝ᵥ colorTestVec c k = 0 := fun k ↦ by
    have hsym := (isSymm_bAlphaMatrix G α).dotProduct_mulVec_comm
      (x := (1 : V → ℝ)) (y := colorTestVec c k)
    rw [heig_k k, hone_eig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (colorTestVec c k) (1 : V → ℝ)] at hsym
    exact (mul_eq_zero.mp (by linarith :
      (μ - (d : ℝ) * α) * ((1 : V → ℝ) ⬝ᵥ colorTestVec c k) = 0)).resolve_left
      (sub_ne_zero.mpr hμ_ne_dα)
  have hcard_real : ∀ k : Fin χ, (χ : ℝ) * (#{v : V | c v = k} : ℝ) = (Fintype.card V : ℝ) :=
    fun k ↦ by
      have hk := horth k
      simp only [dotProduct, Pi.one_apply, one_mul, colorTestVec] at hk
      rw [sum_ite_color_eq Finset.univ c k ((χ : ℝ) - 1) (-1), Finset.card_univ] at hk; linarith
  let partSize : ℕ := #{v : V | c v = k₀}
  have hpart_mul : χ * partSize = Fintype.card V := by exact_mod_cast hcard_real k₀
  have hpart_all : ∀ k : Fin χ, #{v : V | c v = k} = partSize := fun k ↦ by
    exact_mod_cast mul_left_cancel₀ hχ_pos.ne' ((hcard_real k).trans (hcard_real k₀).symm)
  exact isInLambdaClass_iff.mpr
    ⟨χ, partSize, d, neighborCount, c, hχ, hχ3, hreg, hpart_mul, hnb_mul, hpart_all, hnb_all⟩

/-! ### 5. Eigenvalue Multiplicity Lower Bound for $G \in \Lambda$ -/

private noncomputable def kerBAlphaEquivEuclideanEigenspace {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin (bAlphaMatrix G α)) μ where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    exact WithLp.ofLp_injective 2 (by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        sub_eq_zero.mp (LinearMap.mem_ker.mp u.2))⟩
  invFun w := ⟨w.1.ofLp, by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Because `bAlphaMatrix G α` is real symmetric, the geometric multiplicity
`Module.finrank ℝ (LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id))` equals the
algebraic multiplicity `(bAlphaSpectrum G α).count μ`. -/
theorem finrank_ker_bAlphaMatrix_sub_eq_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id)) =
      (bAlphaSpectrum G α).count μ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_bAlphaMatrix G α)
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  rw [(kerBAlphaEquivEuclideanEigenspace G α μ).finrank_eq, ← hcard,
    bAlphaSpectrum_eq_map_univ_bAlphaEigenvalues, Multiset.count_map]
  have hfilt : (Finset.univ.val.filter fun i ↦ μ = bAlphaEigenvalues G α i).card =
      #{i : Fin (Fintype.card V) | bAlphaEigenvalues G α i = μ} := by
    simpa [Finset.card_def, Finset.filter_val] using
      congrArg Multiset.card (Multiset.filter_congr
        (p := fun i ↦ μ = bAlphaEigenvalues G α i)
        (q := fun i ↦ bAlphaEigenvalues G α i = μ) fun _ _ ↦ eq_comm)
  rw [hfilt]; simp only [bAlphaEigenvalues_def]; rfl

/-- For every graph `G` in `IsInLambdaClass` and every `α : ℝ`, the chromatic ratio
`μ = (2 * m / n) * (χ * (1 - α) - α) / (χ - 1)` has geometric and algebraic multiplicity at least
`χ - 1` as an eigenvalue of `bAlphaMatrix G α`, and in particular belongs to `bAlphaSpectrum G α`.
-/
theorem isInLambdaClass_eigenvalue_multiplicity_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hlam : IsInLambdaClass G) (α : ℝ) :
    let χ := G.chromaticNumber.toNat
    let μ := (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
      ((χ : ℝ) * (1 - α) - α) / ((χ : ℝ) - 1)
    χ - 1 ≤ Module.finrank ℝ
        (LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id)) ∧
      χ - 1 ≤ (bAlphaSpectrum G α).count μ ∧
      μ ∈ bAlphaSpectrum G α := by
  intro χ μ
  obtain ⟨χ', _, d, neighborCount, c, hχ, hχ3, hreg, _, hnb_mul, _, hnb_all⟩ :=
    isInLambdaClass_iff.mp hlam
  have hχ_eq : χ = χ' := by dsimp only [χ]; rw [hχ, ENat.toNat_natCast]
  subst hχ_eq
  have hne : Nonempty V :=
    nonempty_of_one_le_chromaticNumber G (by rw [hχ]; exact_mod_cast (by omega : 1 ≤ χ))
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  have hχ1_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ3
    linarith
  have hd_nb : (d : ℝ) = ((χ : ℝ) - 1) * (neighborCount : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ χ)]; exact_mod_cast hnb_mul.symm
  have hμ_nb : μ = (neighborCount : ℝ) * ((χ : ℝ) * (1 - α) - α) := by
    dsimp only [μ]
    rw [isRegularOfDegree_two_mul_card_edgeFinset hreg, mul_div_cancel_left₀ _ hn_pos.ne',
      hd_nb, mul_assoc, mul_div_cancel_left₀ _ hχ1_pos.ne']
  have heig_k : ∀ k : Fin χ, bAlphaMatrix G α *ᵥ colorTestVec c k = μ • colorTestVec c k :=
    fun k ↦ by
      ext v; rw [bAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hvk : c v = k
      · rw [colorTestVec_sum_neighborFinset_of_eq c hvk, hreg v, hd_nb, hμ_nb]
        simp only [colorTestVec, hvk, ↓reduceIte]; ring
      · rw [colorTestVec_sum_neighborFinset_of_ne c, hnb_all v k hvk, hreg v, hd_nb, hμ_nb]
        simp only [colorTestVec, hvk, ↓reduceIte]; ring
  have hsurj : Function.Surjective c :=
    (G.chromaticNumber_eq_iff_forall_surjective
      (G.chromaticNumber_le_iff_colorable.mp hχ.le)).mp hχ c
  let f : Fin (χ - 1) → LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id) :=
    fun i ↦ ⟨colorTestVec c ⟨i.val, by omega⟩, by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      exact heig_k ⟨i.val, by omega⟩⟩
  have hlin : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hg_val : ∑ j : Fin (χ - 1), g j • colorTestVec c ⟨j.val, by omega⟩ = 0 := by
      simpa using congrArg Subtype.val hg
    obtain ⟨vLast, hvLast⟩ := hsurj ⟨χ - 1, by omega⟩
    obtain ⟨vi, hvi⟩ := hsurj ⟨i.val, by omega⟩
    have hval_last := congrFun hg_val vLast
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval_last
    have hlast_sum : (∑ j : Fin (χ - 1), g j * colorTestVec c ⟨j.val, by omega⟩ vLast) =
        -(∑ j : Fin (χ - 1), g j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : c vLast ≠ ⟨j.val, by omega⟩ := by
        rw [hvLast]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp [colorTestVec, hne]
    rw [hlast_sum, neg_eq_zero] at hval_last
    have hval_vi := congrFun hg_val vi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval_vi
    have hvi_sum : (∑ j : Fin (χ - 1), g j * colorTestVec c ⟨j.val, by omega⟩ vi) =
        (χ : ℝ) * g i - ∑ j : Fin (χ - 1), g j := by
      have hterm : ∀ j : Fin (χ - 1),
          g j * colorTestVec c ⟨j.val, by omega⟩ vi =
            (if j = i then (χ : ℝ) * g j else 0) - g j := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [colorTestVec, hvi, ↓reduceIte]; ring
        · have hne : c vi ≠ ⟨j.val, by omega⟩ := by
            rw [hvi]; exact fun heq ↦ hji (Fin.ext (congrArg Fin.val heq).symm)
          simp only [colorTestVec, hne, hji, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq']
    rw [hvi_sum, hval_last, sub_zero] at hval_vi
    exact (mul_eq_zero.mp hval_vi).resolve_left hχ_pos.ne'
  have hfinrank : χ - 1 ≤
      Module.finrank ℝ (LinearMap.ker ((bAlphaMatrix G α).mulVecLin - μ • LinearMap.id)) := by
    simpa [Fintype.card_fin] using hlin.fintype_card_le_finrank
  have hcount : χ - 1 ≤ (bAlphaSpectrum G α).count μ := by
    rwa [← finrank_ker_bAlphaMatrix_sub_eq_count G α μ]
  exact ⟨hfinrank, hcount, Multiset.count_pos.mp (by omega)⟩

/-! ### 6. Signless Laplacian and Critical-Threshold $\beta_o(G)$ Corollaries -/

/-- For any finite simple graph `G` with at least one edge (`he : G.edgeFinset.Nonempty`), the
smallest signless Laplacian eigenvalue `q_n(G)` is bounded above by
`(2 * m / n) * ((χ - 2) / (χ - 1))`, where `χ = G.chromaticNumber.toNat`. -/
theorem signlessLapEigenvalues_last_le_chromatic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    signlessLapEigenvalues G
        ⟨Fintype.card V - 1, Nat.sub_lt
          (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
                exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ ≤
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        (((G.chromaticNumber.toNat : ℝ) - 2) / ((G.chromaticNumber.toNat : ℝ) - 1)) := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  have h23 := bAlphaEigenvalues_last_le_chromatic_bound G he (2 / 3)
  have hscale := three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues G
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have halg : 3 * ((2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        ((G.chromaticNumber.toNat : ℝ) * (1 - 2 / 3) - 2 / 3) /
        ((G.chromaticNumber.toNat : ℝ) - 1)) =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        (((G.chromaticNumber.toNat : ℝ) - 2) / ((G.chromaticNumber.toNat : ℝ) - 1)) := by ring
  linarith

/-- If a finite simple graph `G` with at least one edge attains equality in the chromatic upper
bound `q_n(G) = (2 * m / n) * ((χ - 2) / (χ - 1))` on the smallest signless Laplacian eigenvalue,
then `G` is either bipartite or belongs to `IsInLambdaClass`. -/
theorem signlessLapEigenvalues_last_eq_chromatic_bound_imp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty)
    (heq : signlessLapEigenvalues G
        ⟨Fintype.card V - 1, Nat.sub_lt
          (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
                exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ =
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
        (((G.chromaticNumber.toNat : ℝ) - 2) / ((G.chromaticNumber.toNat : ℝ) - 1))) :
    G.IsBipartite ∨ IsInLambdaClass G := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  let χ : ℕ := G.chromaticNumber.toNat
  have hχ2 : 2 ≤ χ := two_le_chromaticNumber_toNat_of_edgeFinset_nonempty he
  have hχ_coe : G.chromaticNumber = (χ : ℕ∞) := chromaticNumber_eq_natCast_toNat G
  rcases eq_or_lt_of_le hχ2 with hχ_eq2 | hχ_gt2
  · exact Or.inl (G.chromaticNumber_le_two_iff_isBipartite.mp (by rw [hχ_coe, ← hχ_eq2]; rfl))
  · right
    have hχ3 : 3 ≤ χ := by omega
    have hscale := three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have halg : 3 * ((2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
          ((χ : ℝ) * (1 - 2 / 3) - 2 / 3) / ((χ : ℝ) - 1)) =
        (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
          (((χ : ℝ) - 2) / ((χ : ℝ) - 1)) := by ring
    have hne_crit : (2 / 3 : ℝ) ≠ (χ : ℝ) / ((χ : ℝ) + 1) := by
      have : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ3
      intro h0; have := (eq_div_iff (by linarith : (χ : ℝ) + 1 ≠ 0)).mp h0; linarith
    refine bAlphaEigenvalues_last_eq_chromatic_bound_imp_isInLambdaClass hχ_coe hχ3
      (by norm_num) hne_crit ?_
    change bAlphaEigenvalues G (2 / 3)
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = _
    dsimp only [χ] at halg ⊢; linarith

/-- For any finite simple graph `G` with at least one edge (`he : G.edgeFinset.Nonempty`), the
critical positive-semidefiniteness threshold `betaZero G` satisfies
`betaZero G / (1 - betaZero G) ≤ G.chromaticNumber.toNat`. -/
theorem betaZero_div_one_sub_betaZero_le_chromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    betaZero G / (1 - betaZero G) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hne : Nonempty V := nonempty_of_edgeFinset_nonempty he
  have hβ_mem := betaZero_mem_Ioo he
  have hbound := bAlphaEigenvalues_last_le_chromatic_bound G he (betaZero G)
  have hzero' : bAlphaEigenvalues G (betaZero G)
      ⟨Fintype.card V - 1, Nat.sub_lt
        (by obtain ⟨e, _⟩ := he; induction e using Sym2.ind with | _ u _ =>
              exact Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩ = 0 :=
    bAlphaEigenvalues_last_betaZero_eq_zero G he
  rw [hzero'] at hbound
  have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hχ2 : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_edgeFinset_nonempty he
  have hχ1_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast hχ2
    linarith
  have hnum_nn : 0 ≤ (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) *
      ((G.chromaticNumber.toNat : ℝ) * (1 - betaZero G) - betaZero G) :=
    ((div_nonneg_iff.mp hbound).resolve_right
      (not_and_of_not_right _ (not_le_of_gt hχ1_pos))).1
  have hlin_nn : 0 ≤ (G.chromaticNumber.toNat : ℝ) * (1 - betaZero G) - betaZero G :=
    nonneg_of_mul_nonneg_right hnum_nn (div_pos (mul_pos zero_lt_two hm_pos) hn_pos)
  rw [div_le_iff₀ (sub_pos.mpr hβ_mem.2)]; linarith

end Papers.arxiv_2406_06922
