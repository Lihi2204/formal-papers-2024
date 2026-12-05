module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09093.EigenvalueEnergyBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complement Eigenvalue Inequalities and Nikiforov's Degree-Deviation Bound

Nordhaus–Gaddum-type upper and lower inequalities relating the sorted adjacency eigenvalues of a
self-loop graph `G.withLoops S` and its self-loop complement `selfLoopCompl G S`, together with a
proof of Nikiforov's degree-deviation complement eigenvalue bound under standard Lean axioms,
from `arXiv:2405.09093` (*Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs*, by
Saieed Akbari, Irena M. Jovanović, and Johnny Lim).

## Main declarations

- **Nordhaus–Gaddum upper bounds for self-loop eigenvalues**:
  `adjEigenvalues_withLoops_add_compl_le`,
  `adjEigenvalues_withLoops_add_withLoops_compl_le`,
  `adjEigenvalues_withLoops_add_compl_le_neg_one_of_ncard_eq_zero`,
  `adjEigenvalues_withLoops_add_compl_empty_le_neg_one`,
  `adjEigenvalues_withLoops_add_compl_le_one`.
- **Spectral-radius minus average-degree bound via fractional degree trimming**:
  `adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation`,
  `adjSpectralRadius_le_avgDegree_add_sqrt_degreeDeviation`.
- **Nikiforov's complement eigenvalue inequality via Courant–Fischer on `1⊥`**:
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_add`.
- **Nordhaus–Gaddum lower and two-sided bounds for self-loop eigenvalues**:
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl`,
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_withLoops_compl`,
  `nordhausGaddum_adjEigenvalues_withLoops_bounds`.
- **Concrete intended-domain non-vacuity witnesses**:
  `degreeDeviation_pathGraph_four`,
  `nordhausGaddum_pathGraph_four_endpoints`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`, Section 4 (lines 1061–1146):
- Theorem 4.12 (proved in `Papers.arxiv_2405_09093.Defs`):
  `adjEigenvalues_top_withLoops_of_ncard_eq_zero`,
  `adjEigenvalues_top_withLoops_of_pos_of_lt`,
  `adjEigenvalues_top_withLoops_of_ncard_eq_card`.
- Theorem 4.13:
  `adjEigenvalues_withLoops_add_compl_le`,
  `adjEigenvalues_withLoops_add_withLoops_compl_le`,
  `adjEigenvalues_withLoops_add_compl_le_neg_one_of_ncard_eq_zero`,
  `adjEigenvalues_withLoops_add_compl_empty_le_neg_one`,
  `adjEigenvalues_withLoops_add_compl_le_one`.
- Theorem 4.14:
  `adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation`,
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_add`.
- Corollary 4.15:
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl`,
  `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_withLoops_compl`,
  `nordhausGaddum_adjEigenvalues_withLoops_bounds`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2405_09093

/-! ### 1. Nordhaus–Gaddum Upper Bounds for Self-Loop Eigenvalues -/

section NordhausGaddumUpperBounds

private lemma eigenvalues₀_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma diagonal_indicator_eigenvalues₀_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) (j : Fin (Fintype.card V)) :
    (Matrix.isHermitian_diagonal (S.indicator fun _ ↦ (1 : ℝ))).eigenvalues₀ j ≤ 1 := by
  let d : V → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  let hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  let k : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) j
  have heig : hD.eigenvalues k = hD.eigenvalues₀ j := hD.eigenvalues_apply_equivOfCardEq j
  have hb_ne : (⇑(hD.eigenvectorBasis k) : V → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hD.eigenvectorBasis.orthonormal.ne_zero k)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hb_ne
  have hmul := congrFun (hD.mulVec_eigenvectorBasis k) v
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_real_eq_id, id_eq] at hmul
  have hdv : hD.eigenvalues₀ j = d v := by
    rw [← heig]
    exact mul_right_cancel₀ hv hmul.symm
  change hD.eigenvalues₀ j ≤ 1
  rw [hdv]
  dsimp only [d]
  by_cases hvS : v ∈ S
  · simp [Set.indicator_of_mem hvS]
  · simp [Set.indicator_of_notMem hvS]

private lemma adjEigenvalues_top_withLoops_one_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} (hpos : 0 < S.ncard) (hn : 2 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle_card : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ S)
  rcases eq_or_lt_of_le hle_card with hEq | hLt
  · rw [adjEigenvalues_top_withLoops_of_ncard_eq_card hEq]; simp
  · rw [adjEigenvalues_top_withLoops_of_pos_of_lt hpos hLt]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
    · have hneg := completeLoopedNegEig_neg (n := Fintype.card V) (σ := 1) (by omega) Nat.one_pos
      simp only [← h1, show ¬(1 : ℕ) = 0 by decide, show ¬(1 : ℕ) < 1 by decide, ↓reduceIte]
      exact hneg.le
    · simp [hgt1]

/-- Nordhaus–Gaddum upper bound for sorted adjacency eigenvalues of `G.withLoops S` and its
self-loop complement `selfLoopCompl G S`: in zero-based nonincreasing indexing, for every index
`k` with `1 ≤ k.1`, `λ_k(G_S) + λ_{|V| - k}(\overline{G_S}) ≤ -1` when `S.ncard = 0`, and `≤ 1`
when `0 < S.ncard`. -/
theorem adjEigenvalues_withLoops_add_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    (G.withLoops S).adjEigenvalues k +
      (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤
      if S.ncard = 0 then -1 else 1 := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hA : ((G.withLoops S).adjMatrix ℝ).IsHermitian := (G.withLoops S).isHermitian_adjMatrix_real
  have hB : ((selfLoopCompl G S).adjMatrix ℝ).IsHermitian :=
    (selfLoopCompl G S).isHermitian_adjMatrix_real
  have hA' : (((⊤ : SimpleGraph V).withLoops S).adjMatrix ℝ).IsHermitian :=
    ((⊤ : SimpleGraph V).withLoops S).isHermitian_adjMatrix_real
  have hB' : (Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ))).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have hweyl_low := weyl_le_eigenvalues₀_add hA hB (show i₁ ≤ k from hk)
  have hidx : (⟨i₁.1 + Fintype.card V - 1 - k.1, by dsimp only [i₁]; omega⟩ :
      Fin (Fintype.card V)) = ⟨Fintype.card V - k.1, by omega⟩ := by ext; simp [i₁]
  rw [hidx] at hweyl_low
  have hsum_mat := adjMatrix_withLoops_add_selfLoopCompl G S ℝ
  have hC_eq : (hA.add hB).eigenvalues₀ = (hA'.add hB').eigenvalues₀ :=
    eigenvalues₀_congr_eq (hA.add hB) (hA'.add hB') hsum_mat
  rw [LoopedGraph.adjEigenvalues_def, LoopedGraph.adjEigenvalues_def]
  split_ifs with hS0
  · have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hS0
    have hAB_eq_A' : (G.withLoops S).adjMatrix ℝ + (selfLoopCompl G S).adjMatrix ℝ =
        ((⊤ : SimpleGraph V).withLoops S).adjMatrix ℝ := by
      rw [hsum_mat, hempty, Set.indicator_empty, Matrix.diagonal_zero, add_zero]
    have hC_top : (hA.add hB).eigenvalues₀ i₁ =
        ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i₁ := by
      rw [LoopedGraph.adjEigenvalues_def, eigenvalues₀_congr_eq (hA.add hB) hA' hAB_eq_A']
    have htop1 : ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i₁ = -1 := by
      rw [adjEigenvalues_top_withLoops_of_ncard_eq_zero hS0 i₁]; simp [i₁]
    linarith
  · have hpos : 0 < S.ncard := Nat.pos_of_ne_zero hS0
    have hweyl_up := weyl_eigenvalues₀_add_le hA' hB' (le_rfl : i₁ ≤ i₁)
    have hA'_le : hA'.eigenvalues₀ i₁ ≤ 0 := by
      rw [← LoopedGraph.adjEigenvalues_def]
      exact adjEigenvalues_top_withLoops_one_le_zero hpos hn2
    have hB'_le : hB'.eigenvalues₀ ⟨i₁.1 - i₁.1, by omega⟩ ≤ 1 :=
      diagonal_indicator_eigenvalues₀_le_one S _
    have hC_le : (hA.add hB).eigenvalues₀ i₁ ≤ 1 := by rw [hC_eq]; linarith
    linarith

/-- Formulation of `adjEigenvalues_withLoops_add_compl_le` written directly in terms of
`Gᶜ.withLoops S`. -/
theorem adjEigenvalues_withLoops_add_withLoops_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    (G.withLoops S).adjEigenvalues k +
      (Gᶜ.withLoops S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤
      if S.ncard = 0 then -1 else 1 := by
  rw [← selfLoopCompl_eq G S]; exact adjEigenvalues_withLoops_add_compl_le G S hk

/-- When `S.ncard = 0`, `λ_k(G_S) + λ_{|V| - k}(\overline{G_S}) ≤ -1` for every `1 ≤ k.1`. -/
theorem adjEigenvalues_withLoops_add_compl_le_neg_one_of_ncard_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {S : Set V} (hS : S.ncard = 0)
    {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    (G.withLoops S).adjEigenvalues k +
      (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤ -1 := by
  simpa [hS] using adjEigenvalues_withLoops_add_compl_le G S hk

/-- When `S = ∅`, `λ_k(G_∅) + λ_{|V| - k}(\overline{G_∅}) ≤ -1` for every `1 ≤ k.1`. -/
theorem adjEigenvalues_withLoops_add_compl_empty_le_neg_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    (G.withLoops ∅).adjEigenvalues k +
      (selfLoopCompl G ∅).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤ -1 :=
  adjEigenvalues_withLoops_add_compl_le_neg_one_of_ncard_eq_zero G (Set.ncard_empty V) hk

/-- Uniform upper bound `λ_k(G_S) + λ_{|V| - k}(\overline{G_S}) ≤ 1` valid for every loop subset
`S : Set V` and every `1 ≤ k.1`. -/
theorem adjEigenvalues_withLoops_add_compl_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    (G.withLoops S).adjEigenvalues k +
      (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤ 1 := by
  have h := adjEigenvalues_withLoops_add_compl_le G S hk
  split_ifs at h <;> linarith

end NordhausGaddumUpperBounds

/-! ### 2. Fractional-Trimming Spectral-Radius Bound and Degree-Deviation L² Estimate -/

section DegreeDeviationPillars

private lemma two_mul_max_zero_sub_eq_abs (z : ℝ) : 2 * max 0 z - z = |z| := by
  rcases le_or_gt 0 z with hz | hz
  · rw [max_eq_right hz, abs_of_nonneg hz]; ring
  · rw [max_eq_left hz.le, abs_of_neg hz]; ring

private lemma two_mul_sum_max_zero_eq_sum_abs {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hsum : ∑ i : ι, z i = 0) : 2 * ∑ i : ι, max 0 (z i) = ∑ i : ι, |z i| := by
  have hcongr : ∑ i : ι, (2 * max 0 (z i) - z i) = ∑ i : ι, |z i| :=
    Finset.sum_congr rfl fun i _ ↦ two_mul_max_zero_sub_eq_abs (z i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, sub_zero] at hcongr
  exact hcongr

private lemma sum_degree_sub_avgDegree_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) = 0 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdeg : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_sub_distrib, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hn_ne, sub_self]

private lemma two_mul_sum_max_degree_sub_avgDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ∑ u : V,
        max 0 ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) =
      degreeDeviation G := by
  rw [two_mul_sum_max_zero_eq_sum_abs (sum_degree_sub_avgDegree_eq_zero G), degreeDeviation_def]

private lemma two_mul_sum_max_avgDegree_sub_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ∑ u : V,
        max 0 (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) - (G.degree u : ℝ)) =
      degreeDeviation G := by
  have hsum_neg :
      ∑ u : V, (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) - (G.degree u : ℝ)) = 0 := by
    rw [show (∑ u : V, (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) - (G.degree u : ℝ))) =
      -∑ u : V, ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_degree_sub_avgDegree_eq_zero G, neg_zero]
  rw [two_mul_sum_max_zero_eq_sum_abs hsum_neg, degreeDeviation_def]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- For every finite simple graph `G`, the excess of the adjacency spectral radius over the average
degree `2 |E(G)| / |V|` is bounded above by `√(degreeDeviation G)`. -/
theorem adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      Real.sqrt (degreeDeviation G) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · classical
    set n := Fintype.card V
    set d : ℝ := 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)
    have hd_nn : 0 ≤ d := by positivity
    let A : Matrix V V ℝ := G.adjMatrix ℝ
    obtain ⟨x, -, hx_unit, hx_eig⟩ :=
      exists_unit_nonneg_eigenvector_loopedSpectralRadius G.toLoopedGraph
    rw [G.adjMatrix_toLoopedGraph ℝ, loopedSpectralRadius_toLoopedGraph G] at hx_eig
    have hx_sq_sum : ∑ u : V, x u ^ 2 = 1 := by
      simpa only [dotProduct, sq] using hx_unit
    have hray : ∑ u : V, ∑ v : V, A u v * (x u * x v) = G.adjSpectralRadius := by
      have hdot : x ⬝ᵥ (A *ᵥ x) = G.adjSpectralRadius := by
        rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
      rw [← hdot, dotProduct]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    let c : V → ℝ := fun u ↦ if (G.degree u : ℝ) ≤ d then 1 else d / (G.degree u : ℝ)
    have hc_nn : ∀ u : V, 0 ≤ c u := fun u ↦ by
      dsimp only [c]; split_ifs with h
      · norm_num
      · push Not at h; exact div_nonneg hd_nn (lt_of_le_of_lt hd_nn h).le
    have hc_le_one : ∀ u : V, c u ≤ 1 := fun u ↦ by
      dsimp only [c]; split_ifs with h
      · exact le_rfl
      · push Not at h; exact (div_le_one (lt_of_le_of_lt hd_nn h)).mpr h.le
    have hc_mul_deg_le : ∀ u : V, c u * (G.degree u : ℝ) ≤ d := fun u ↦ by
      dsimp only [c]; split_ifs with h
      · linarith
      · push Not at h; rw [div_mul_cancel₀ d (lt_of_le_of_lt hd_nn h).ne']
    have hone_sub_c_mul_deg :
        ∀ u : V, (1 - c u) * (G.degree u : ℝ) = max 0 ((G.degree u : ℝ) - d) := fun u ↦ by
      dsimp only [c]; split_ifs with h
      · rw [sub_self, zero_mul, max_eq_left (sub_nonpos.mpr h)]
      · push Not at h
        rw [sub_mul, one_mul, div_mul_cancel₀ d (lt_of_le_of_lt hd_nn h).ne',
          max_eq_right (sub_nonneg.mpr h.le)]
    have hA_nn : ∀ u v : V, 0 ≤ A u v := fun u v ↦ by
      dsimp only [A]; rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    have hA_symm : ∀ u v : V, A u v = A v u := fun u v ↦ by
      dsimp only [A]; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    have hA_sq : ∀ u v : V, A u v ^ 2 = A u v := fun u v ↦ by
      dsimp only [A]; rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    have hA_row : ∀ u : V, ∑ v : V, A u v = (G.degree u : ℝ) := fun u ↦ by
      simpa [A, Matrix.mulVec, dotProduct] using
        G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := u)
    let SB : ℝ := ∑ u : V, ∑ v : V, (c u * c v * A u v) * (x u * x v)
    let SE : ℝ := ∑ u : V, ∑ v : V, ((1 - c u * c v) * A u v) * (x u * x v)
    have hsplit : G.adjSpectralRadius = SB + SE := by
      rw [← hray]; dsimp only [SB, SE]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hSB_le : SB ≤ d := by
      have h2SB : 2 * SB ≤ (∑ u : V, ∑ v : V, (c u * c v * A u v) * x u ^ 2) +
          ∑ u : V, ∑ v : V, (c u * c v * A u v) * x v ^ 2 := by
        dsimp only [SB]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hB_nn := mul_nonneg (mul_nonneg (hc_nn u) (hc_nn v)) (hA_nn u v)
        have h_amgm : 2 * (x u * x v) ≤ x u ^ 2 + x v ^ 2 := by nlinarith [sq_nonneg (x u - x v)]
        linarith [mul_le_mul_of_nonneg_left h_amgm hB_nn]
      have hsymm_sum : (∑ u : V, ∑ v : V, (c u * c v * A u v) * x v ^ 2) =
          ∑ u : V, ∑ v : V, (c u * c v * A u v) * x u ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hA_symm v u]; ring
      have hrow_le : ∀ u : V, ∑ v : V, c u * c v * A u v ≤ d := fun u ↦ by
        calc
          ∑ v : V, c u * c v * A u v ≤ ∑ v : V, c u * 1 * A u v :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hc_le_one v) (hc_nn u)) (hA_nn u v)
          _ = c u * (G.degree u : ℝ) := by
            rw [← hA_row u, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ d := hc_mul_deg_le u
      have hquad_le : ∑ u : V, ∑ v : V, (c u * c v * A u v) * x u ^ 2 ≤ d := by
        calc
          ∑ u : V, ∑ v : V, (c u * c v * A u v) * x u ^ 2 =
              ∑ u : V, (∑ v : V, c u * c v * A u v) * x u ^ 2 :=
            Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ u : V, d * x u ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hrow_le u) (sq_nonneg _)
          _ = d := by rw [← Finset.mul_sum, hx_sq_sum, mul_one]
      linarith
    have hcc_le_one : ∀ u v : V, c u * c v ≤ 1 := fun u v ↦
      (mul_le_mul (hc_le_one u) (hc_le_one v) (hc_nn v) zero_le_one).trans (by norm_num)
    have hSE_sq : SE ^ 2 ≤ degreeDeviation G := by
      have hSE_prod : SE = ∑ p : V × V, ((1 - c p.1 * c p.2) * A p.1 p.2) * (x p.1 * x p.2) := by
        rw [Fintype.sum_prod_type]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
        (fun p ↦ (1 - c p.1 * c p.2) * A p.1 p.2) (fun p ↦ x p.1 * x p.2)
      have hx_prod : ∑ p : V × V, (x p.1 * x p.2) ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hx_sq_sum, one_mul]
      rw [← hSE_prod, hx_prod, mul_one] at hcs
      have hE_frob : ∑ p : V × V, ((1 - c p.1 * c p.2) * A p.1 p.2) ^ 2 ≤ degreeDeviation G := by
        rw [Fintype.sum_prod_type]
        have hpt : ∀ u v : V,
            ((1 - c u * c v) * A u v) ^ 2 ≤ (1 - c u) * A u v + (1 - c v) * A u v := fun u v ↦ by
          have h1_nn : 0 ≤ 1 - c u * c v := sub_nonneg.mpr (hcc_le_one u v)
          have h1_le : 1 - c u * c v ≤ 1 := sub_le_self 1 (mul_nonneg (hc_nn u) (hc_nn v))
          have hsq_le : (1 - c u * c v) ^ 2 ≤ (1 - c u) + (1 - c v) := by
            have hs : (1 - c u * c v) ^ 2 ≤ 1 - c u * c v := by
              rw [sq]; exact (mul_le_mul_of_nonneg_left h1_le h1_nn).trans (by linarith)
            have hl : c u * (1 - c v) ≤ 1 * (1 - c v) :=
              mul_le_mul_of_nonneg_right (hc_le_one u) (sub_nonneg.mpr (hc_le_one v))
            linarith
          rw [mul_pow, hA_sq u v, ← add_mul]
          exact mul_le_mul_of_nonneg_right hsq_le (hA_nn u v)
        have hs1 : (∑ u : V, ∑ v : V, (1 - c u) * A u v) =
            ∑ u : V, (1 - c u) * (G.degree u : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.mul_sum, hA_row u]
        have hs2 : (∑ u : V, ∑ v : V, (1 - c v) * A u v) =
            ∑ v : V, (1 - c v) * (G.degree v : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp_rw [hA_symm _ v, ← Finset.mul_sum, hA_row v]
        calc
          ∑ u : V, ∑ v : V, ((1 - c u * c v) * A u v) ^ 2 ≤
              ∑ u : V, ∑ v : V, ((1 - c u) * A u v + (1 - c v) * A u v) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
          _ = 2 * ∑ u : V, max 0 ((G.degree u : ℝ) - d) := by
            simp_rw [Finset.sum_add_distrib, hs1, hs2, ← two_mul, hone_sub_c_mul_deg]
          _ = degreeDeviation G := two_mul_sum_max_degree_sub_avgDegree G
      exact hcs.trans hE_frob
    linarith [Real.le_sqrt_of_sq_le hSE_sq]

/-- Rearranged form of `adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation`:
`ρ(G) ≤ 2 |E(G)| / |V| + √(degreeDeviation G)`. -/
theorem adjSpectralRadius_le_avgDegree_add_sqrt_degreeDeviation {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + Real.sqrt (degreeDeviation G) := by
  linarith [adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation G]

private lemma sum_sq_degree_sub_avgDegree_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) / 2 * degreeDeviation G := by
  set n := Fintype.card V
  set d : ℝ := 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)
  have hpt : ∀ u : V, ((G.degree u : ℝ) - d) ^ 2 ≤
      ((n : ℝ) - 1 - d) * max 0 ((G.degree u : ℝ) - d) +
        d * max 0 (d - (G.degree u : ℝ)) := by
    intro u
    have hdeg_lt : G.degree u < n := G.degree_lt_card_verts u
    have hdeg_le : (G.degree u : ℝ) ≤ (n : ℝ) - 1 := by
      have hle : G.degree u ≤ n - 1 := Nat.le_sub_one_of_lt hdeg_lt
      have hcast : (G.degree u : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hcast
    have hdeg_nn : 0 ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    rcases le_or_gt 0 ((G.degree u : ℝ) - d) with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith : d - (G.degree u : ℝ) ≤ 0), mul_zero,
        add_zero, sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hz
    · have hneg_pos : 0 ≤ d - (G.degree u : ℝ) := by linarith
      rw [max_eq_left hz.le, mul_zero, zero_add, max_eq_right hneg_pos]
      calc
        ((G.degree u : ℝ) - d) ^ 2 = (d - (G.degree u : ℝ)) * (d - (G.degree u : ℝ)) := by ring
        _ ≤ d * (d - (G.degree u : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hneg_pos
  have h1 := two_mul_sum_max_degree_sub_avgDegree G
  have h2 := two_mul_sum_max_avgDegree_sub_degree G
  have hsum_le : ∑ u : V, ((G.degree u : ℝ) - d) ^ 2 ≤
      ((n : ℝ) - 1 - d) * (∑ u : V, max 0 ((G.degree u : ℝ) - d)) +
        d * (∑ u : V, max 0 (d - (G.degree u : ℝ))) := by
    calc
      ∑ u : V, ((G.degree u : ℝ) - d) ^ 2 ≤
          ∑ u : V, (((n : ℝ) - 1 - d) * max 0 ((G.degree u : ℝ) - d) +
            d * max 0 (d - (G.degree u : ℝ))) :=
        Finset.sum_le_sum fun u _ ↦ hpt u
      _ = ((n : ℝ) - 1 - d) * (∑ u : V, max 0 ((G.degree u : ℝ) - d)) +
            d * (∑ u : V, max 0 (d - (G.degree u : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hp : (∑ u : V, max 0 ((G.degree u : ℝ) - d)) = degreeDeviation G / 2 := by linarith
  have hm : (∑ u : V, max 0 (d - (G.degree u : ℝ))) = degreeDeviation G / 2 := by linarith
  rw [hp, hm] at hsum_le
  linarith [show ((n : ℝ) - 1 - d) * (degreeDeviation G / 2) + d * (degreeDeviation G / 2) =
    ((n : ℝ) - 1) / 2 * degreeDeviation G by ring]

private lemma div_card_sum_sq_degree_sub_avgDegree_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 2) /
        (Fintype.card V : ℝ) ≤
      degreeDeviation G / 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hn_pos]
  have hbase := sum_sq_degree_sub_avgDegree_le G
  have hdev_nn : 0 ≤ degreeDeviation G := degreeDeviation_nonneg G
  have hsub_le : ((Fintype.card V : ℝ) - 1) / 2 * degreeDeviation G ≤
      degreeDeviation G / 2 * (Fintype.card V : ℝ) := by nlinarith
  exact hbase.trans hsub_le

end DegreeDeviationPillars

/-! ### 3. Courant–Fischer Compression on `1⊥` and Nikiforov's Theorem -/

section NikiforovComplementTheorem

private noncomputable def unitAllOnes (V : Type*) [Fintype V] : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹)

private lemma norm_unitAllOnes {V : Type*} [Fintype V] [Nonempty V] :
    ‖unitAllOnes V‖ = 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖unitAllOnes V‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [unitAllOnes, WithLp.ofLp_toLp, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hn_pos.le,
      mul_inv_cancel₀ hn_pos.ne']
  nlinarith [norm_nonneg (unitAllOnes V)]

private lemma unitAllOnes_ne_zero {V : Type*} [Fintype V] [Nonempty V] :
    unitAllOnes V ≠ 0 := by
  intro h0
  have hn := norm_unitAllOnes (V := V)
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma finrank_orthogonal_unitAllOnes {V : Type*} [Fintype V] [Nonempty V] :
    Module.finrank ℝ ↥(ℝ ∙ unitAllOnes V)ᗮ = Fintype.card V - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ unitAllOnes V)
  rw [finrank_euclideanSpace, finrank_span_singleton unitAllOnes_ne_zero] at hsum
  omega

private lemma sum_eq_zero_of_mem_orthogonal_unitAllOnes {V : Type*} [Fintype V] [Nonempty V]
    {y : EuclideanSpace ℝ V} (hy : y ∈ (ℝ ∙ unitAllOnes V)ᗮ) :
    ∑ v : V, y.ofLp v = 0 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : ((Fintype.card V : ℝ).sqrt)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos)
  have hin : ⟪unitAllOnes V, y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy
  rw [PiLp.inner_apply] at hin
  simp only [unitAllOnes, WithLp.ofLp_toLp, RCLike.inner_apply, starRingEnd_apply,
    star_trivial] at hin
  have hmul : (∑ x : V, y.ofLp x) * ((Fintype.card V : ℝ).sqrt)⁻¹ = 0 := by
    rwa [← Finset.sum_mul] at hin
  exact (mul_eq_zero.mp hmul).resolve_right hsqrt_ne

private lemma inner_toEuclideanLin_adjMatrix_unitAllOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ⟪Matrix.toEuclideanLin (H.adjMatrix ℝ) (unitAllOnes V), unitAllOnes V⟫_ℝ =
      2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrow : ∀ v : V,
      (H.adjMatrix ℝ *ᵥ fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹) v =
        (H.degree v : ℝ) * ((Fintype.card V : ℝ).sqrt)⁻¹ := fun v ↦ by
    simp [mul_comm]
  rw [PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, unitAllOnes, WithLp.ofLp_toLp, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  simp_rw [hrow]
  have hcongr :
      ∑ v : V, ((Fintype.card V : ℝ).sqrt)⁻¹ *
          ((H.degree v : ℝ) * ((Fintype.card V : ℝ).sqrt)⁻¹) =
        (∑ v : V, (H.degree v : ℝ)) * (Fintype.card V : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show ((Fintype.card V : ℝ).sqrt)⁻¹ * ((H.degree v : ℝ) * ((Fintype.card V : ℝ).sqrt)⁻¹) =
      (H.degree v : ℝ) * (((Fintype.card V : ℝ).sqrt)⁻¹ * ((Fintype.card V : ℝ).sqrt)⁻¹) by ring,
      ← mul_inv, Real.mul_self_sqrt hn_pos.le]
  have hdeg : (∑ v : V, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  rw [hcongr, hdeg, div_eq_mul_inv]

private lemma norm_toEuclideanLin_adjMatrix_unitAllOnes_sub_le {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ‖Matrix.toEuclideanLin (H.adjMatrix ℝ) (unitAllOnes V) -
        (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) • unitAllOnes V‖ ≤
      Real.sqrt (degreeDeviation H / 2) := by
  let d : ℝ := 2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  let w : EuclideanSpace ℝ V := Matrix.toEuclideanLin (H.adjMatrix ℝ) (unitAllOnes V) -
    d • unitAllOnes V
  change ‖w‖ ≤ Real.sqrt (degreeDeviation H / 2)
  refine Real.le_sqrt_of_sq_le ?_
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrow : ∀ v : V,
      (H.adjMatrix ℝ *ᵥ fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹) v =
        (H.degree v : ℝ) * ((Fintype.card V : ℝ).sqrt)⁻¹ := fun v ↦ by
    simp [mul_comm]
  have hw_coord : ∀ v : V,
      w.ofLp v = ((H.degree v : ℝ) - d) * ((Fintype.card V : ℝ).sqrt)⁻¹ := fun v ↦ by
    change (H.adjMatrix ℝ *ᵥ fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹) v -
        d * ((Fintype.card V : ℝ).sqrt)⁻¹ = _
    rw [hrow v]; ring
  have hw_sq : ‖w‖ ^ 2 = (∑ v : V, ((H.degree v : ℝ) - d) ^ 2) / (Fintype.card V : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [hw_coord, RCLike.inner_apply, starRingEnd_apply, star_trivial, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show ((H.degree v : ℝ) - d) * ((Fintype.card V : ℝ).sqrt)⁻¹ *
        (((H.degree v : ℝ) - d) * ((Fintype.card V : ℝ).sqrt)⁻¹) =
        ((H.degree v : ℝ) - d) ^ 2 *
          (((Fintype.card V : ℝ).sqrt)⁻¹ * ((Fintype.card V : ℝ).sqrt)⁻¹) by ring,
      ← mul_inv, Real.mul_self_sqrt hn_pos.le]
  rw [hw_sq]
  exact div_card_sum_sq_degree_sub_avgDegree_le H

private noncomputable def compressSubmodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (S : E →ₗ[ℝ] E) : W →ₗ[ℝ] W :=
  W.orthogonalProjectionOnto.toLinearMap.comp (S.comp W.subtype)

private lemma inner_compressSubmodule_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (S : E →ₗ[ℝ] E) (y₁ y₂ : W) :
    ⟪compressSubmodule W S y₁, y₂⟫_ℝ = ⟪S y₁.1, y₂.1⟫_ℝ := by
  simp [compressSubmodule]

private lemma isSymmetric_compressSubmodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) :
    (compressSubmodule W S).IsSymmetric := fun y₁ y₂ ↦ by
  simp only [compressSubmodule, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hS y₁.1 y₂.1

private lemma adjMatrix_add_compl_eq_allOnes_sub_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.adjMatrix ℝ + Gᶜ.adjMatrix ℝ = Matrix.allOnes V V ℝ - 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · have hnadj : ¬ Gᶜ.Adj u v := by simp [SimpleGraph.compl_adj, huv, hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj, hnadj, Matrix.one_apply_ne huv]
    · have hcadj : Gᶜ.Adj u v := (SimpleGraph.compl_adj G u v).mpr ⟨huv, hadj⟩
      simp [SimpleGraph.adjMatrix_apply, hadj, hcadj, Matrix.one_apply_ne huv]

private lemma toEuclideanLin_compl_on_orthogonal_unitAllOnes {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {y : EuclideanSpace ℝ V} (hy : y ∈ (ℝ ∙ unitAllOnes V)ᗮ) :
    Matrix.toEuclideanLin (Gᶜ.adjMatrix ℝ) y =
      -y - Matrix.toEuclideanLin (G.adjMatrix ℝ) y := by
  have hsum_zero := sum_eq_zero_of_mem_orthogonal_unitAllOnes hy
  have hadd :
      Matrix.toEuclideanLin (G.adjMatrix ℝ) y + Matrix.toEuclideanLin (Gᶜ.adjMatrix ℝ) y = -y := by
    rw [← LinearMap.add_apply, ← map_add, adjMatrix_add_compl_eq_allOnes_sub_one G]
    apply WithLp.ofLp_injective 2; ext w
    change ((Matrix.allOnes V V ℝ - 1) *ᵥ y.ofLp) w = -y.ofLp w
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, hsum_zero]
  exact eq_sub_of_add_eq' hadd

private lemma compressSubmodule_compl_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (y : ↥(ℝ ∙ unitAllOnes V)ᗮ) :
    compressSubmodule (ℝ ∙ unitAllOnes V)ᗮ (Matrix.toEuclideanLin (Gᶜ.adjMatrix ℝ)) y =
      -y - compressSubmodule (ℝ ∙ unitAllOnes V)ᗮ (Matrix.toEuclideanLin (G.adjMatrix ℝ)) y := by
  simp only [compressSubmodule, LinearMap.comp_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, toEuclideanLin_compl_on_orthogonal_unitAllOnes G y.2, map_sub,
    map_neg, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private lemma le_adjEigenvalues_of_subspace_orthogonal_unitAllOnes {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {Y : Submodule ℝ ↥(ℝ ∙ unitAllOnes V)ᗮ} {m : ℕ} (hm : m < Fintype.card V)
    (hYdim : Module.finrank ℝ Y = m) {θ : ℝ}
    (hθ : ∀ y ∈ Y, θ * ‖y‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (H.adjMatrix ℝ) y.1, y.1⟫_ℝ) :
    θ - max 0 (θ - 2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) -
        Real.sqrt (degreeDeviation H / 2) ≤
      H.adjEigenvalues ⟨m, hm⟩ := by
  let u : EuclideanSpace ℝ V := unitAllOnes V
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ u)ᗮ
  let TH : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (H.adjMatrix ℝ)
  have hTH : TH.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr H.isHermitian_adjMatrix_real
  let U : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ u) ⊔ Submodule.map W.subtype Y
  have hmap_le_W : Submodule.map W.subtype Y ≤ W := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hdisj : Disjoint (ℝ ∙ u) (Submodule.map W.subtype Y) :=
    (Submodule.orthogonal_disjoint (ℝ ∙ u)).mono_right hmap_le_W
  have hmap_dim : Module.finrank ℝ (Submodule.map W.subtype Y) = m := by
    rw [← (Submodule.equivMapOfInjective _ W.injective_subtype Y).finrank_eq, hYdim]
  have hUdim : Module.finrank ℝ U = m + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u) (Submodule.map W.subtype Y)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton unitAllOnes_ne_zero,
      hmap_dim] at hsup
    dsimp only [U]; omega
  obtain ⟨x, hxU, hx_norm, hx_le⟩ :=
    hTH.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace ⟨m, hm⟩ U hUdim
  have heig_eq : hTH.eigenvalues finrank_euclideanSpace ⟨m, hm⟩ = H.adjEigenvalues ⟨m, hm⟩ := by
    rw [SimpleGraph.adjEigenvalues_def]; rfl
  rw [heig_eq, RCLike.re_to_real] at hx_le
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hxU
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  obtain ⟨y, hyY, rfl⟩ := Submodule.mem_map.mp hx₂
  have huy_orth : ⟪u, y.1⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp y.2
  have hαu_y_orth : ⟪α • u, y.1⟫_ℝ = 0 := by rw [real_inner_smul_left, huy_orth, mul_zero]
  have hpyth : α ^ 2 + ‖y‖ ^ 2 = 1 := by
    have h1 : ‖α • u + y.1‖ ^ 2 = 1 := by
      change ‖α • u + W.subtype y‖ ^ 2 = 1; rw [hx_norm, one_pow]
    have h2 : ‖α • u + y.1‖ ^ 2 = ‖α • u‖ ^ 2 + ‖y.1‖ ^ 2 := by
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • u) y.1 hαu_y_orth
    have hα_norm : ‖α • u‖ ^ 2 = α ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_unitAllOnes, mul_one, sq_abs]
    linarith [show ‖y.1‖ ^ 2 = ‖y‖ ^ 2 from rfl]
  set dH : ℝ := 2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  have hquad_expand : ⟪TH (α • u + W.subtype y), α • u + W.subtype y⟫_ℝ =
      α ^ 2 * dH + 2 * α * ⟪TH u, y.1⟫_ℝ + ⟪TH y.1, y.1⟫_ℝ := by
    change ⟪TH (α • u + y.1), α • u + y.1⟫_ℝ = _
    have hsym_uy : ⟪TH y.1, u⟫_ℝ = ⟪TH u, y.1⟫_ℝ := (hTH y.1 u).trans (real_inner_comm _ _)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym_uy, inner_toEuclideanLin_adjMatrix_unitAllOnes H]; ring
  have hcross_ge : -Real.sqrt (degreeDeviation H / 2) ≤ 2 * α * ⟪TH u, y.1⟫_ℝ := by
    have hshift : ⟪TH u, y.1⟫_ℝ = ⟪TH u - dH • u, y.1⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, huy_orth, mul_zero, sub_zero]
    have hcs : |⟪TH u - dH • u, y.1⟫_ℝ| ≤ ‖TH u - dH • u‖ * ‖y‖ :=
      abs_real_inner_le_norm (TH u - dH • u) y.1
    have hw_le : ‖TH u - dH • u‖ ≤ Real.sqrt (degreeDeviation H / 2) :=
      norm_toEuclideanLin_adjMatrix_unitAllOnes_sub_le H
    have h2αy : 2 * |α| * ‖y‖ ≤ 1 := by nlinarith [sq_nonneg (|α| - ‖y‖), sq_abs α]
    have habs_le : |2 * α * ⟪TH u, y.1⟫_ℝ| ≤ Real.sqrt (degreeDeviation H / 2) := by
      rw [hshift, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |α| * |⟪TH u - dH • u, y.1⟫_ℝ| ≤ 2 * |α| * (‖TH u - dH • u‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (2 * |α| * ‖y‖) * ‖TH u - dH • u‖ := by ring
        _ ≤ 1 * Real.sqrt (degreeDeviation H / 2) :=
          mul_le_mul h2αy hw_le (norm_nonneg _) (by positivity)
        _ = Real.sqrt (degreeDeviation H / 2) := one_mul _
    exact neg_le_of_abs_le habs_le
  have hdiag_ge : θ - max 0 (θ - dH) ≤ α ^ 2 * dH + ⟪TH y.1, y.1⟫_ℝ := by
    have hy_low : θ * (1 - α ^ 2) ≤ ⟪TH y.1, y.1⟫_ℝ := by
      rw [show 1 - α ^ 2 = ‖y‖ ^ 2 by linarith]; exact hθ y hyY
    have hα_le1 : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
    have hmul_max : α ^ 2 * (θ - dH) ≤ max 0 (θ - dH) :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 (θ - dH)) (sq_nonneg α)).trans
        ((mul_le_mul_of_nonneg_right hα_le1 (le_max_left 0 (θ - dH))).trans_eq (one_mul _))
    linarith [show α ^ 2 * dH + θ * (1 - α ^ 2) = θ - α ^ 2 * (θ - dH) by ring]
  linarith

/-- **Nikiforov's complement eigenvalue inequality** (2006): for every finite simple graph `G` and
every zero-based index `k : Fin (Fintype.card V)` with `1 ≤ k.1`,
`-1 - 2 √(2 · degreeDeviation G) ≤ λ_k(G) + λ_{|V| - k}(Gᶜ)`. -/
theorem neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_add {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    -1 - 2 * Real.sqrt (2 * degreeDeviation G) ≤
      G.adjEigenvalues k + Gᶜ.adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ unitAllOnes V)ᗮ
  have hWdim : Module.finrank ℝ W = Fintype.card V - 1 := finrank_orthogonal_unitAllOnes
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  let Tbar : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (Gᶜ.adjMatrix ℝ)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let TW : W →ₗ[ℝ] W := compressSubmodule W T
  let TbarW : W →ₗ[ℝ] W := compressSubmodule W Tbar
  have hTW : TW.IsSymmetric := isSymmetric_compressSubmodule W hT
  let b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ W := hTW.eigenvectorBasis hWdim
  let μ : Fin (Fintype.card V - 1) → ℝ := hTW.eigenvalues hWdim
  have hb_TW : ∀ j : Fin (Fintype.card V - 1), TW (b j) = μ j • b j :=
    hTW.apply_eigenvectorBasis hWdim
  have hb_TbarW : ∀ j : Fin (Fintype.card V - 1), TbarW (b j) = (-1 - μ j) • b j := fun j ↦ by
    dsimp only [TbarW, Tbar, TW, T]
    rw [compressSubmodule_compl_apply G (b j), hb_TW j, sub_smul, neg_one_smul]
  let r : Fin (Fintype.card V - 1) := ⟨k.1 - 1, by omega⟩
  let Y₁ : Submodule ℝ W := b.spanIndices ↑(Finset.Iic r)
  have hY₁_dim : Module.finrank ℝ Y₁ = k.1 := by
    rw [b.finrank_spanIndices, Fin.card_Iic]; change (k.1 - 1) + 1 = k.1; omega
  have hY₁_low : ∀ y ∈ Y₁, μ r * ‖y‖ ^ 2 ≤ ⟪T y.1, y.1⟫_ℝ := fun y hy ↦ by
    rw [← inner_compressSubmodule_apply W T y y]
    simpa only [RCLike.re_to_real] using
      LinearMap.le_re_inner_of_eigenbasis TW b hb_TW
        (fun j hj ↦ hTW.eigenvalues_antitone hWdim (by simpa using hj)) hy
  have hG_low := le_adjEigenvalues_of_subspace_orthogonal_unitAllOnes G k.2 hY₁_dim hY₁_low
  have hk_eq : (⟨k.1, k.2⟩ : Fin (Fintype.card V)) = k := Fin.ext rfl
  rw [hk_eq] at hG_low
  let Y₂ : Submodule ℝ W := b.spanIndices ↑(Finset.Ici r)
  have hY₂_dim : Module.finrank ℝ Y₂ = Fintype.card V - k.1 := by
    rw [b.finrank_spanIndices, Fin.card_Ici]
    change (Fintype.card V - 1) - (k.1 - 1) = Fintype.card V - k.1; omega
  have hY₂_low : ∀ y ∈ Y₂, (-1 - μ r) * ‖y‖ ^ 2 ≤ ⟪Tbar y.1, y.1⟫_ℝ := fun y hy ↦ by
    rw [← inner_compressSubmodule_apply W Tbar y y]
    simpa only [RCLike.re_to_real] using
      LinearMap.le_re_inner_of_eigenbasis TbarW b (μ := fun j ↦ -1 - μ j) hb_TbarW
        (fun j hj ↦ by
          have hj_ge : r ≤ j := by simpa using hj
          linarith [hTW.eigenvalues_antitone hWdim hj_ge]) hy
  have hGbar_low := le_adjEigenvalues_of_subspace_orthogonal_unitAllOnes Gᶜ
    (show Fintype.card V - k.1 < Fintype.card V by omega) hY₂_dim hY₂_low
  rw [degreeDeviation_compl G] at hGbar_low
  have hbr_unit : (b r).1.ofLp ⬝ᵥ (b r).1.ofLp = 1 := by
    have hsq : ‖(b r : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
      rw [Submodule.norm_coe, b.orthonormal.1 r, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa only [dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm] using hsq
  have hμ_le_ρ : μ r ≤ G.adjSpectralRadius := by
    have h1 : ⟪TW (b r), b r⟫_ℝ = μ r := by
      rw [hb_TW r, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow,
        mul_one]
    have h2 : ⟪TW (b r), b r⟫_ℝ = (b r).1.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ (b r).1.ofLp) := by
      rw [inner_compressSubmodule_apply, PiLp.inner_apply]
      simp only [T, Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
    have h3 := G.adjSpectralRadius_dotProduct_mulVec_le (b r).1.ofLp
    rw [hbr_unit, mul_one] at h3; linarith
  have hμbar_le_ρ : -1 - μ r ≤ Gᶜ.adjSpectralRadius := by
    have h1 : ⟪TbarW (b r), b r⟫_ℝ = -1 - μ r := by
      rw [hb_TbarW r, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow,
        mul_one]
    have h2 : ⟪TbarW (b r), b r⟫_ℝ = (b r).1.ofLp ⬝ᵥ (Gᶜ.adjMatrix ℝ *ᵥ (b r).1.ofLp) := by
      rw [inner_compressSubmodule_apply, PiLp.inner_apply]
      simp only [Tbar, Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
    have h3 := Gᶜ.adjSpectralRadius_dotProduct_mulVec_le (b r).1.ofLp
    rw [hbr_unit, mul_one] at h3; linarith
  set dG : ℝ := 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  set dGbar : ℝ := 2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  have hdG_nn : 0 ≤ dG := by positivity
  have hdGbar_nn : 0 ≤ dGbar := by positivity
  have hp_le : μ r - dG ≤ Real.sqrt (degreeDeviation G) := by
    linarith [adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation G]
  have hq_le : (-1 - μ r) - dGbar ≤ Real.sqrt (degreeDeviation G) := by
    have hc := adjSpectralRadius_sub_avgDegree_le_sqrt_degreeDeviation Gᶜ
    rw [degreeDeviation_compl G] at hc; linarith
  have hmax_sum :
      max 0 (μ r - dG) + max 0 ((-1 - μ r) - dGbar) ≤ Real.sqrt (degreeDeviation G) := by
    rcases le_or_gt 0 (μ r - dG) with hp | hp
    · rw [max_eq_right hp, max_eq_left (by linarith : (-1 - μ r) - dGbar ≤ 0), add_zero]
      exact hp_le
    · rw [max_eq_left hp.le, zero_add]
      exact max_le (Real.sqrt_nonneg _) hq_le
  have hrad_sum :
      Real.sqrt (degreeDeviation G) + 2 * Real.sqrt (degreeDeviation G / 2) ≤
        2 * Real.sqrt (2 * degreeDeviation G) := by
    have hs_nn : 0 ≤ degreeDeviation G := degreeDeviation_nonneg G
    have htwo_half : 2 * Real.sqrt (degreeDeviation G / 2) = Real.sqrt (2 * degreeDeviation G) := by
      rw [show (2 : ℝ) * Real.sqrt (degreeDeviation G / 2) =
          Real.sqrt 4 * Real.sqrt (degreeDeviation G / 2) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)],
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) * (degreeDeviation G / 2) = 2 * degreeDeviation G by ring]
    linarith [Real.sqrt_le_sqrt (show degreeDeviation G ≤ 2 * degreeDeviation G by linarith)]
  linarith

end NikiforovComplementTheorem

/-! ### 4. Nordhaus–Gaddum Lower and Two-Sided Bounds for Self-Loop Eigenvalues -/

section NordhausGaddumLowerBounds

/-- Nordhaus–Gaddum lower bound for sorted adjacency eigenvalues of `G.withLoops S` and its
self-loop complement `selfLoopCompl G S`: for every index `k` with `1 ≤ k.1`,
`-1 - 2 √(2 · degreeDeviation G) ≤ λ_k(G_S) + λ_{|V| - k}(\overline{G_S})`. -/
theorem neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    -1 - 2 * Real.sqrt (2 * degreeDeviation G) ≤
      (G.withLoops S).adjEigenvalues k +
        (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ := by
  let _ : DecidableRel Gᶜ.Adj := Classical.decRel Gᶜ.Adj
  have hnik := neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_add G hk
  have h1 := adjEigenvalues_le_withLoops G S k
  have h2 := adjEigenvalues_le_withLoops Gᶜ S ⟨Fintype.card V - k.1, by omega⟩
  rw [selfLoopCompl_eq G S]
  linarith

/-- Formulation of `neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl`
written directly in terms of `Gᶜ.withLoops S`. -/
theorem neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_withLoops_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    -1 - 2 * Real.sqrt (2 * degreeDeviation G) ≤
      (G.withLoops S).adjEigenvalues k +
        (Gᶜ.withLoops S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ := by
  rw [← selfLoopCompl_eq G S]
  exact neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl G S hk

/-- Combined two-sided Nordhaus–Gaddum sandwich for the complementary eigenvalue sums of a
self-loop graph `G.withLoops S` and `selfLoopCompl G S` across all indices `1 ≤ k.1`. -/
theorem nordhausGaddum_adjEigenvalues_withLoops_bounds
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    -1 - 2 * Real.sqrt (2 * degreeDeviation G) ≤
        (G.withLoops S).adjEigenvalues k +
          (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ∧
      (G.withLoops S).adjEigenvalues k +
          (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card V - k.1, by omega⟩ ≤
        if S.ncard = 0 then -1 else 1 :=
  ⟨neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl G S hk,
   adjEigenvalues_withLoops_add_compl_le G S hk⟩

end NordhausGaddumLowerBounds

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- On the irregular `4`-vertex path graph `SimpleGraph.pathGraph 4` (with vertex degrees
`(1, 2, 2, 1)` and average degree `3 / 2`), Nikiforov's degree deviation equals `2`. -/
theorem degreeDeviation_pathGraph_four : degreeDeviation (SimpleGraph.pathGraph 4) = 2 := by
  have hd0 : (SimpleGraph.pathGraph 4).degree 0 = 1 := by decide
  have hd1 : (SimpleGraph.pathGraph 4).degree 1 = 2 := by decide
  have hd2 : (SimpleGraph.pathGraph 4).degree 2 = 2 := by decide
  have hd3 : (SimpleGraph.pathGraph 4).degree 3 = 1 := by decide
  have hcardE : (SimpleGraph.pathGraph 4).edgeFinset.card = 3 := by decide
  have hcardV : Fintype.card (Fin 4) = 4 := by decide
  rw [degreeDeviation_def, hcardE, hcardV, Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num

/-- Concrete intended-domain Nordhaus–Gaddum witness on the irregular `4`-vertex path graph
`SimpleGraph.pathGraph 4` with self-loops attached at its endpoints `{0, 3}` at index
`k = ⟨1, by decide⟩`: `pathGraph 4` is irregular (`degreeDeviation = 2 > 0`) and satisfies the
two-sided eigenvalue sandwich `-5 ≤ λ_1((P_4)_{{0, 3}}) + λ_3(\overline{(P_4)_{{0, 3}}}) ≤ 1`. -/
theorem nordhausGaddum_pathGraph_four_endpoints :
    let G := SimpleGraph.pathGraph 4
    let S : Set (Fin 4) := {0, 3}
    let k : Fin (Fintype.card (Fin 4)) := ⟨1, by decide⟩
    ¬ G.IsRegular ∧ degreeDeviation G = 2 ∧
      -5 ≤ (G.withLoops S).adjEigenvalues k +
          (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card (Fin 4) - k.1, by decide⟩ ∧
      (G.withLoops S).adjEigenvalues k +
          (selfLoopCompl G S).adjEigenvalues ⟨Fintype.card (Fin 4) - k.1, by decide⟩ ≤ 1 := by
  intro G S k
  have hnot_reg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 : G.degree 0 = 1 := by decide
    have h1 : G.degree 1 = 2 := by decide
    have he0 := hd 0; have he1 := hd 1; omega
  have hdev : degreeDeviation G = 2 := degreeDeviation_pathGraph_four
  have hcardS : S.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)
  have hlow := neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl G S
    (k := k) (by decide)
  have hup := adjEigenvalues_withLoops_add_compl_le G S (k := k) (by decide)
  have hfive : -1 - 2 * Real.sqrt (2 * degreeDeviation G) = -5 := by
    rw [hdev, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hfive] at hlow; simp only [show S.ncard ≠ 0 by omega, ↓reduceIte] at hup
  exact ⟨hnot_reg, hdev, hlow, hup⟩

end Witnesses

end Papers.arxiv_2405_09093
