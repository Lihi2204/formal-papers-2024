module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Jiang Zhou, "Unified bounds for
   the independence number of graph powers", arXiv:2411.09450, https://arxiv.org/abs/2411.09450.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09450.UnifiedFramework
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Concluding Remarks: Distance Chromatic Parameters, Lovász $\vartheta(G^k)$, and
# Alternating Polynomials

This module formalizes Section 5 of Aida Abiad and Jiang Zhou,
*"Unified bounds for the independence number of graph powers"* (`arXiv:2411.09450`, 2024), under
standard Lean axioms:

1. **Distance-$k$ chromatic number $\chi_k(G)$ and distance-$k$ chromatic index $\chi_k'(G)$**:
   The distance-$k$ chromatic number `distChromaticNum G k = (G.graphPower k).chromaticNumber.toNat`
   and distance-$k$ chromatic index `distChromaticIndex G k = distChromaticNum G.lineGraph k`,
   together with the product and ratio lower bounds
   `Fintype.card V ≤ G.distIndepNum k * distChromaticNum G k` and
   `(Fintype.card V : ℝ) / (G.distIndepNum k : ℝ) ≤ (distChromaticNum G k : ℝ)`.
2. **Zhou's (2024) min-max characterization of $\vartheta(G^k)$ and $\Theta(G^k)$ upper bounds**:
   Weak duality, dual attainment, and the exact infimum formula expressing
   `(G.graphPower k).lovaszTheta` over `(M, x) ∈ distMatrixVectorPairSet G k`, yielding
   simultaneous upper bounds on `(G.distIndepNum k : ℝ)`, `(G.graphPower k).shannonCapacity`,
   and `(G.graphPower k).lovaszTheta`.
3. **Fiol's (1997) $k$-alternating polynomial theorem**:
   The extremal polynomial predicate `IsKAlternatingPoly G k P`, existence of $k$-alternating
   polynomials when `G` has at least `k + 1` distinct non-principal eigenvalues, the repaired
   upper bound `(G.distIndepNum k : ℝ) ≤ 2 * |V| / (P_k(d) + 1) ≤ 2 * |V| / P_k(d)` under the
   diameter hypothesis `∃ u v : V, u ≠ v ∧ (k : ℕ∞) < G.edist u v`, and an explicit
   counterexample on `cycleSixSumCycleThreeᶜ : SimpleGraph (Fin 9)` (`k = 2`) demonstrating that
   the diameter hypothesis is essential.

## Main declarations

* `Papers.arxiv_2411_09450.distChromaticNum`,
  `Papers.arxiv_2411_09450.distChromaticNum_def`,
  `Papers.arxiv_2411_09450.card_le_distIndepNum_mul_distChromaticNum`,
  `Papers.arxiv_2411_09450.card_div_distIndepNum_le_distChromaticNum`,
  `Papers.arxiv_2411_09450.distChromaticIndex`,
  `Papers.arxiv_2411_09450.distChromaticIndex_def`,
  `Papers.arxiv_2411_09450.distChromaticIndex_eq_distChromaticNum_lineGraph`,
  `Papers.arxiv_2411_09450.distChromaticIndex_eq_chromaticNum_lineGraph_pow`: distance-$k$
  chromatic number and index definitions and ratio lower bounds.
* `Papers.arxiv_2411_09450.lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.exists_mem_distMatrixVectorPairSet_eq_lovaszTheta_graphPower`,
  `Papers.arxiv_2411_09450.lovaszTheta_graphPower_eq_sInf_distMatrixVectorPairSet`,
  and `shannonCapacity_and_lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet`:
  Zhou's min-max characterization of $\vartheta(G^k)$ and Shannon capacity sandwich.
* `Papers.arxiv_2411_09450.IsKAlternatingPoly`,
  `Papers.arxiv_2411_09450.isKAlternatingPoly_def`,
  `Papers.arxiv_2411_09450.exists_isKAlternatingPoly`,
  `Papers.arxiv_2411_09450.fiol_alternatingPoly_bound`,
  `Papers.arxiv_2411_09450.cycleSixSumCycleThree`,
  `Papers.arxiv_2411_09450.cycleSixSumCycleThree_def`,
  `Papers.arxiv_2411_09450.cycleSixSumCycleThree_compl_witness`,
  `Papers.arxiv_2411_09450.not_fiol_alternatingPoly_without_diam`: Fiol's $k$-alternating
  polynomial theorem, existence, repaired bound, and diameter-sharpness counterexample.

## Source correspondence

Corresponds to Section 5 of
`main.tex`:
* Distance-$k$ chromatic number $\chi_k(G)$ and index $\chi_k'(G)$ (lines 600–602):
  `Papers.arxiv_2411_09450.distChromaticNum`,
  `Papers.arxiv_2411_09450.card_le_distIndepNum_mul_distChromaticNum`,
  `Papers.arxiv_2411_09450.card_div_distIndepNum_le_distChromaticNum`,
  `Papers.arxiv_2411_09450.distChromaticIndex`,
  `Papers.arxiv_2411_09450.distChromaticIndex_eq_distChromaticNum_lineGraph`,
  `Papers.arxiv_2411_09450.distChromaticIndex_eq_chromaticNum_lineGraph_pow`.
* Zhou's min-max characterization of $\vartheta(G^k)$ and $\Theta(G^k)$ bounds (lines 606–612):
  `Papers.arxiv_2411_09450.lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.exists_mem_distMatrixVectorPairSet_eq_lovaszTheta_graphPower`,
  `Papers.arxiv_2411_09450.lovaszTheta_graphPower_eq_sInf_distMatrixVectorPairSet`,
  and `shannonCapacity_and_lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet`.
* Fiol's $k$-alternating polynomial theorem (`\label{thm{F1997alternatingpolys}}`, lines 614–618):
  `Papers.arxiv_2411_09450.IsKAlternatingPoly`,
  `Papers.arxiv_2411_09450.exists_isKAlternatingPoly`,
  `Papers.arxiv_2411_09450.fiol_alternatingPoly_bound`,
  `Papers.arxiv_2411_09450.not_fiol_alternatingPoly_without_diam`.

## Formalization Notes

In `main.tex` (`arXiv:2411.09450v1`, lines 615–618), Theorem
`\ref{thm{F1997alternatingpolys}}` (citing Fiol 1997) states $\alpha_k(G) \leq 2n / P_k(\lambda_1)$
for every regular graph $G$ without the diameter condition $k < \mathrm{diam}(G)$ (equivalently,
$\exists u \neq v,\, k < \mathrm{edist}_G(u, v)$). Without this condition, the connected $6$-regular
graph `cycleSixSumCycleThreeᶜ : SimpleGraph (Fin 9)` of diameter $2$ has spectrum
$\{6, 1, 0^{(4)}, (-2)^{(2)}, -3\}$ and $2$-alternating polynomial
$P_2(x) = \frac{2}{3}x^2 + \frac{4}{3}x - 1$ with $P_2(6) = 31$, giving
$2n / P_2(6) = 18/31 < 1 = \alpha_2(G)$ (`not_fiol_alternatingPoly_without_diam`). Assuming
$\exists u \neq v,\, (k : \mathbb{N}\infty) < G.\mathrm{edist}\;u\;v$ yields the sharp bound
$\alpha_k(G) \leq 2n / (P_k(d) + 1) \leq 2n / P_k(d)$ (`fiol_alternatingPoly_bound`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2411_09450

/-! ### 1. Distance-$k$ chromatic number $\chi_k(G)$ and distance-$k$ chromatic index $\chi_k'(G)$
-/

/-- The distance-$k$ chromatic number $\chi_k(G)$ of a simple graph `G`, defined as the natural
chromatic number of its $k$-th distance power `G.graphPower k`. -/
noncomputable def distChromaticNum {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.graphPower k).chromaticNumber.toNat

/-- Definitional unfolding of `distChromaticNum`. -/
theorem distChromaticNum_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    distChromaticNum G k = (G.graphPower k).chromaticNumber.toNat :=
  rfl

/-- On any finite simple graph `G`, the vertex cardinality is bounded above by the product of
the $k$-independence number and the distance-$k$ chromatic number:
`Fintype.card V ≤ G.distIndepNum k * distChromaticNum G k`. -/
theorem card_le_distIndepNum_mul_distChromaticNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V ≤ G.distIndepNum k * distChromaticNum G k := by
  classical
  let c : (G.graphPower k).Coloring (Fin (distChromaticNum G k)) :=
    Classical.choice (G.graphPower k).colorable_chromaticNumber_of_fintype
  let S : Fin (distChromaticNum G k) → Finset V :=
    fun i ↦ Finset.univ.filter (fun u ↦ c u = i)
  have hS_ind : ∀ i : Fin (distChromaticNum G k), G.IsDistIndepSet k (S i : Set V) := by
    intro i u hu v hv _ hadj
    have hcu : c u = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : c v = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hS_card : ∀ i : Fin (distChromaticNum G k), (S i).card ≤ G.distIndepNum k :=
    fun i ↦ (hS_ind i).card_le_distIndepNum
  have hpart : Fintype.card V = ∑ i : Fin (distChromaticNum G k), (S i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      fun u _ ↦ Finset.mem_univ (c u)
  calc Fintype.card V
    _ = ∑ i : Fin (distChromaticNum G k), (S i).card := hpart
    _ ≤ ∑ _i : Fin (distChromaticNum G k), G.distIndepNum k :=
      Finset.sum_le_sum fun i _ ↦ hS_card i
    _ = G.distIndepNum k * distChromaticNum G k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- On any nonempty finite simple graph `G`, the distance-$k$ chromatic number satisfies
`(Fintype.card V : ℝ) / (G.distIndepNum k : ℝ) ≤ (distChromaticNum G k : ℝ)`. -/
theorem card_div_distIndepNum_le_distChromaticNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V : ℝ) / (G.distIndepNum k : ℝ) ≤ (distChromaticNum G k : ℝ) := by
  have hpos : (0 : ℝ) < G.distIndepNum k := Nat.cast_pos.mpr (G.distIndepNum_pos k)
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast card_le_distIndepNum_mul_distChromaticNum G k

/-- The distance-$k$ chromatic index $\chi_k'(G)$ of a simple graph `G`, defined as the
distance-$k$ chromatic number of its line graph `G.lineGraph`. -/
noncomputable def distChromaticIndex {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  distChromaticNum G.lineGraph k

/-- Definitional unfolding of `distChromaticIndex`. -/
theorem distChromaticIndex_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    distChromaticIndex G k = distChromaticNum G.lineGraph k :=
  rfl

/-- The distance-$k$ chromatic index of `G` equals the distance-$k$ chromatic number of
`G.lineGraph`. -/
theorem distChromaticIndex_eq_distChromaticNum_lineGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    distChromaticIndex G k = distChromaticNum G.lineGraph k :=
  rfl

/-- On any finite simple graph `G`, `(distChromaticIndex G k : ℕ∞)` equals the chromatic number
of `(G.lineGraph.graphPower k)`. -/
theorem distChromaticIndex_eq_chromaticNum_lineGraph_pow {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (distChromaticIndex G k : ℕ∞) = (G.lineGraph.graphPower k).chromaticNumber := by
  have instFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hle : (G.lineGraph.graphPower k).chromaticNumber ≤ Fintype.card G.edgeSet :=
    (G.lineGraph.graphPower k).chromaticNumber_le_card
  have hne : (G.lineGraph.graphPower k).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact ENat.natCast_toNat hne

/-! ### 2. Zhou's (2024) min-max characterization of $\vartheta(G^k)$ and $\Theta(G^k)$ bounds -/

/-- Weak duality upper bound for `(G.graphPower k).lovaszTheta` from any distance matrix-vector
pair `(M, x) ∈ distMatrixVectorPairSet G k`. -/
theorem lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ distMatrixVectorPairSet G k) :
    (G.graphPower k).lovaszTheta ≤
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2) := by
  rw [distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower, mem_matrixVectorPairSet_iff] at hMx
  rcases hMx with ⟨hM, hoff, hx_range, hx0⟩
  let H : SimpleGraph V := G.graphPower k
  let D : Matrix V V ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹)
  let c : ℝ := x ⬝ᵥ (drazinInverse M *ᵥ x)
  let N : Matrix V V ℝ := c • (D * M * D)
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2)
  have hc_nn : 0 ≤ c := hM.dotProduct_drazinInverse_mulVec_nonneg x
  have hNJ_psd : (N - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef :=
    hM.smul_diagonal_inv_mul_sub_ones_of_mem_range hx_range hx0
  have hDMD : ∀ u v : V, (D * M * D) u v = (x u)⁻¹ * M u v * (x v)⁻¹ := fun u v ↦ by
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (G := H) (M := N) (t := c * m) ?_ ?_ hNJ_psd
  · intro u
    have hNuu : N u u = c * (M u u / (x u) ^ 2) := by
      simp only [N, Matrix.smul_apply, smul_eq_mul, hDMD]
      ring
    rw [hNuu]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun v : V ↦ M v v / (x v) ^ 2) (Finset.mem_univ u)) hc_nn
  · intro u v huv hna
    dsimp only at hoff
    simp only [N, Matrix.smul_apply, smul_eq_mul, hDMD, hoff u v huv hna, mul_zero, zero_mul]

private lemma posSemidef_mul_eq_zero_of_trace_eq_zero {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef)
    (htr : (M * B).trace = 0) : M * B = 0 := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  let d : V → ℝ := hB.isHermitian.eigenvalues
  have hB_eq : B = U * Matrix.diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  let M' : Matrix V V ℝ := Uᴴ * M * U
  have hM'_psd : M'.PosSemidef := hM.conjTranspose_mul_mul_same U
  have hMB_eq : M * B = U * (M' * Matrix.diagonal d) * Uᴴ := by
    calc M * B
      _ = M * (U * Matrix.diagonal d * Uᴴ) := by rw [hB_eq]
      _ = (1 * M) * U * Matrix.diagonal d * Uᴴ := by simp [Matrix.mul_assoc]
      _ = ((U * Uᴴ) * M) * U * Matrix.diagonal d * Uᴴ := by rw [hU_mul]
      _ = U * ((Uᴴ * M * U) * Matrix.diagonal d) * Uᴴ := by simp only [Matrix.mul_assoc]
  have htr' : (M' * Matrix.diagonal d).trace = 0 := by
    have h1 : (M * B).trace = (M' * Matrix.diagonal d).trace := by
      rw [hMB_eq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU_star_mul, Matrix.one_mul]
    exact h1.symm.trans htr
  have hdiag_sum : (∑ j : V, M' j j * d j) = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal] using htr'
  have hdiag_zero : ∀ j : V, M' j j * d j = 0 := by
    simpa [d] using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg hM'_psd.diag_nonneg (hB.eigenvalues_nonneg j)).mp hdiag_sum
  have hprod_zero : M' * Matrix.diagonal d = 0 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hdj : d j = 0
    · simp [hdj]
    · have hMjj : M' j j = 0 := (mul_eq_zero.mp (hdiag_zero j)).resolve_right hdj
      rw [Matrix.PosSemidef.eq_zero_of_apply_self_eq_zero_right hM'_psd hMjj, zero_mul]
  rw [hMB_eq, hprod_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Strong duality attainment for `(G.graphPower k).lovaszTheta`: there exists a pair
`p ∈ distMatrixVectorPairSet G k` achieving equality in Zhou's matrix-vector bound. -/
theorem exists_mem_distMatrixVectorPairSet_eq_lovaszTheta_graphPower {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    ∃ p ∈ distMatrixVectorPairSet G k,
      (p.2 ⬝ᵥ (drazinInverse p.1 *ᵥ p.2)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ p.1 u u / (p.2 u) ^ 2) =
        (G.graphPower k).lovaszTheta := by
  let H : SimpleGraph V := G.graphPower k
  obtain ⟨B, hB_mem, hB_sum⟩ := H.exists_mem_lovaszThetaSet_eq_lovaszTheta
  rw [SimpleGraph.mem_lovaszThetaSet_iff] at hB_mem
  rcases hB_mem with ⟨hB_psd, hB_tr, hB_adj⟩
  obtain ⟨C, hC_psd, hC_diag, hC_off, hCJ_psd⟩ := H.exists_dual_certificate_eq_lovaszTheta
  let θ : ℝ := H.lovaszTheta
  have hθ_pos : 0 < θ := zero_lt_one.trans_le H.one_le_lovaszTheta
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  have hCB_tr : (C * B).trace = θ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hrow : ∀ u : V, (∑ v : V, C u v * B v u) = θ * B u u := fun u ↦ by
      rw [Finset.sum_eq_single u]
      · rw [hC_diag u]
      · intro v _ hvu
        by_cases hadj : H.Adj u v
        · have hBsymm : B v u = B u v := by
            simpa only [star_trivial] using (Matrix.IsHermitian.apply hB_psd.isHermitian v u).symm
          rw [hBsymm, hB_adj u v hadj, mul_zero]
        · rw [hC_off u v hvu.symm hadj, zero_mul]
      · intro hu
        exact False.elim (hu (Finset.mem_univ u))
    simp_rw [hrow, ← Finset.mul_sum]
    simpa [Matrix.trace, θ] using congrArg (θ * ·) hB_tr
  have hJB_tr : (J * B).trace = θ := by
    have h1 : (J * B).trace = ∑ u : V, ∑ v : V, B u v := by
      simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
      exact Finset.sum_comm
    exact h1.trans hB_sum
  have htr_zero : ((C - J) * B).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, hCB_tr, hJB_tr, sub_self]
  have hCB_eq_JB : C * B = J * B := by
    have hsub := posSemidef_mul_eq_zero_of_trace_eq_zero hCJ_psd hB_psd htr_zero
    rw [Matrix.sub_mul] at hsub
    exact sub_eq_zero.mp hsub
  let y : V → ℝ := θ⁻¹ • (B *ᵥ 1)
  have hJB_one : J *ᵥ (B *ᵥ (1 : V → ℝ)) = θ • (1 : V → ℝ) := by
    ext u
    simp [J, Matrix.mulVec, dotProduct, hB_sum, θ]
  have hCy : C *ᵥ y = (1 : V → ℝ) := by
    calc C *ᵥ y
      _ = θ⁻¹ • (C *ᵥ (B *ᵥ 1)) := by simp [y, Matrix.mulVec_smul]
      _ = θ⁻¹ • ((C * B) *ᵥ 1) := by rw [Matrix.mulVec_mulVec]
      _ = θ⁻¹ • ((J * B) *ᵥ 1) := by rw [hCB_eq_JB]
      _ = θ⁻¹ • (J *ᵥ (B *ᵥ 1)) := by rw [← Matrix.mulVec_mulVec]
      _ = θ⁻¹ • (θ • (1 : V → ℝ)) := by rw [hJB_one]
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hθ_pos.ne', one_smul]
  have hmem : (C, (1 : V → ℝ)) ∈ distMatrixVectorPairSet G k := by
    rw [distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower, mem_matrixVectorPairSet_iff]
    exact ⟨hC_psd, hC_off, ⟨y, hCy⟩, fun _ ↦ one_ne_zero⟩
  have hquad : (1 : V → ℝ) ⬝ᵥ (drazinInverse C *ᵥ 1) = 1 := by
    rw [hC_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hCy.symm, hCy]
    simp only [y, smul_dotProduct, smul_eq_mul]
    have hB11 : (B *ᵥ (1 : V → ℝ)) ⬝ᵥ 1 = θ := by
      simpa [Matrix.mulVec, dotProduct] using hB_sum
    rw [hB11, inv_mul_cancel₀ hθ_pos.ne']
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun u : V ↦ C u u / ((1 : V → ℝ) u) ^ 2) = θ := by
    have hpt : ∀ u : V, C u u / ((1 : V → ℝ) u) ^ 2 = θ := fun u ↦ by
      simp [hC_diag u, θ]
    simp_rw [hpt]
    exact Finset.sup'_const Finset.univ_nonempty θ
  refine ⟨(C, 1), hmem, ?_⟩
  rw [hquad, hsup, one_mul]

/-- **Zhou's (2024) min-max characterization of $\vartheta(G^k)$**: on any nonempty finite simple
graph `G`, `(G.graphPower k).lovaszTheta` equals the infimum over
`(M, x) ∈ distMatrixVectorPairSet G k` of
`(x ⬝ᵥ (drazinInverse M *ᵥ x)) * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ M u u / (x u) ^ 2)`.
-/
theorem lovaszTheta_graphPower_eq_sInf_distMatrixVectorPairSet {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    (G.graphPower k).lovaszTheta =
      sInf {v : ℝ | ∃ p ∈ distMatrixVectorPairSet G k,
        (p.2 ⬝ᵥ (drazinInverse p.1 *ᵥ p.2)) *
          Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ p.1 u u / (p.2 u) ^ 2) = v} := by
  let S : Set ℝ :=
    {v : ℝ | ∃ p ∈ distMatrixVectorPairSet G k,
      (p.2 ⬝ᵥ (drazinInverse p.1 *ᵥ p.2)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ p.1 u u / (p.2 u) ^ 2) = v}
  obtain ⟨p, hp, hpeq⟩ := exists_mem_distMatrixVectorPairSet_eq_lovaszTheta_graphPower G k
  have hmem : (G.graphPower k).lovaszTheta ∈ S := ⟨p, hp, hpeq⟩
  have hlb : ∀ v ∈ S, (G.graphPower k).lovaszTheta ≤ v := by
    rintro v ⟨q, hq, rfl⟩
    exact lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet hq
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Combined sandwich for `G.distIndepNum k`, `(G.graphPower k).shannonCapacity`, and
`(G.graphPower k).lovaszTheta` from any pair `(M, x) ∈ distMatrixVectorPairSet G k`. -/
theorem shannonCapacity_and_lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {M : Matrix V V ℝ} {x : V → ℝ} (hMx : (M, x) ∈ distMatrixVectorPairSet G k) :
    (G.distIndepNum k : ℝ) ≤ (G.graphPower k).shannonCapacity ∧
      (G.graphPower k).shannonCapacity ≤ (G.graphPower k).lovaszTheta ∧
      (G.graphPower k).lovaszTheta ≤
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
          Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2) :=
  ⟨by rw [SimpleGraph.distIndepNum_def]; exact (G.graphPower k).indepNum_le_shannonCapacity,
    (G.graphPower k).shannonCapacity_le_lovaszTheta,
    lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet hMx⟩

/-! ### 3. Fiol's (1997) $k$-alternating polynomial theorem -/

/-- A polynomial `P : ℝ[X]` is a *$k$-alternating polynomial* of a nonempty finite simple graph `G`
if `P.natDegree ≤ k`, `|P(λᵢ)| ≤ 1` on all non-principal adjacency eigenvalues `λᵢ` (`0 < i.val`),
and `P` maximizes `Q(λ₀)` among all polynomials `Q` of degree at most `k` satisfying `|Q(λᵢ)| ≤ 1`
for `0 < i.val`. -/
def IsKAlternatingPoly {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : ℝ[X]) : Prop :=
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  P.natDegree ≤ k ∧
    (∀ i : Fin (Fintype.card V), 0 < i.val → |P.eval (hA.eigenvalues₀ i)| ≤ 1) ∧
    ∀ Q : ℝ[X], Q.natDegree ≤ k →
      (∀ i : Fin (Fintype.card V), 0 < i.val → |Q.eval (hA.eigenvalues₀ i)| ≤ 1) →
      Q.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ≤
        P.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩)

/-- Definitional unfolding of `IsKAlternatingPoly`. -/
theorem isKAlternatingPoly_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : ℝ[X]) :
    IsKAlternatingPoly G k P =
      (let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
      P.natDegree ≤ k ∧
        (∀ i : Fin (Fintype.card V), 0 < i.val → |P.eval (hA.eigenvalues₀ i)| ≤ 1) ∧
        ∀ Q : ℝ[X], Q.natDegree ≤ k →
          (∀ i : Fin (Fintype.card V), 0 < i.val → |Q.eval (hA.eigenvalues₀ i)| ≤ 1) →
          Q.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ≤
            P.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) :=
  rfl

private lemma eigenvalues₀_zero_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA_nn : ∀ u v : V, 0 ≤ A u v := fun u v ↦ by
    by_cases hadj : G.Adj u v <;> simp [A, SimpleGraph.adjMatrix_apply, hadj]
  have hA_one : A *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [A] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hρ₁ : A.realSpectralRadius = (d : ℝ) :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA_nn (fun _ ↦ zero_lt_one) hA_one
  have hρ₂ : A.realSpectralRadius = G.isSymm_adjMatrix.maxEigenvalue :=
    G.isSymm_adjMatrix.realSpectralRadius_eq_maxEigenvalue_of_nonneg hA_nn
  have hρ₃ : G.isSymm_adjMatrix.maxEigenvalue =
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    G.isSymm_adjMatrix.maxEigenvalue_eq_eigenvalues₀_zero
  exact hρ₃.symm.trans (hρ₂.symm.trans hρ₁)

/-- Existence of a $k$-alternating polynomial `P_k` with `1 ≤ P_k.eval (d : ℝ)` whenever a regular
graph `G` has at least `k + 1` distinct non-principal adjacency eigenvalues. -/
theorem exists_isKAlternatingPoly {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ)
    (hdistinct :
      let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
      k + 1 ≤
        ((Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val)).image
          hA.eigenvalues₀).card) :
    ∃ P_k : ℝ[X], IsKAlternatingPoly G k P_k ∧ 1 ≤ P_k.eval (d : ℝ) := by
  classical
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let S_idx : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val)
  let E : Finset ℝ := S_idx.image hA.eigenvalues₀
  have hcard : k + 1 ≤ E.card := hdistinct
  let μ : Fin (k + 1) → ℝ := fun j ↦ ((Finset.equivFin E).symm (Fin.castLE hcard j)).1
  have hμ_inj : Function.Injective μ :=
    Subtype.coe_injective.comp
      ((Finset.equivFin E).symm.injective.comp (Fin.castLE_injective hcard))
  have hμ_mem : ∀ j : Fin (k + 1), ∃ i : Fin (Fintype.card V), 0 < i.val ∧
      hA.eigenvalues₀ i = μ j := by
    intro j
    have hjE : μ j ∈ E := ((Finset.equivFin E).symm (Fin.castLE hcard j)).2
    rcases Finset.mem_image.mp hjE with ⟨i, hiS, hij⟩
    exact ⟨i, (Finset.mem_filter.mp hiS).2, hij⟩
  let Ψ : (Fin (k + 1) → ℝ) → ℝ[X] := Lagrange.interpolate Finset.univ μ
  have hΨ_eval : ∀ (r : Fin (k + 1) → ℝ) (x : ℝ),
      (Ψ r).eval x = ∑ j : Fin (k + 1), r j * (Lagrange.basis Finset.univ μ j).eval x := by
    intro r x
    simp [Ψ, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hΨ_cont : ∀ x : ℝ, Continuous (fun r : Fin (k + 1) → ℝ ↦ (Ψ r).eval x) := by
    intro x
    let basisVal : Fin (k + 1) → ℝ := fun j ↦ (Lagrange.basis Finset.univ μ j).eval x
    have hrewrite : (fun r : Fin (k + 1) → ℝ ↦ (Ψ r).eval x) =
        fun r : Fin (k + 1) → ℝ ↦ ∑ j : Fin (k + 1), r j * basisVal j := by
      ext r
      exact hΨ_eval r x
    rw [hrewrite]
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun j s hjs ih ↦ ?_
    have hadd : (fun r : Fin (k + 1) → ℝ ↦ ∑ i ∈ insert j s, r i * basisVal i) =
        fun r : Fin (k + 1) → ℝ ↦ r j * basisVal j + ∑ i ∈ s, r i * basisVal i := by
      ext r
      exact Finset.sum_insert hjs
    rw [hadd]
    exact ((continuous_apply j).mul continuous_const).add ih
  let F : Set (Fin (k + 1) → ℝ) :=
    {r | ∀ i : Fin (Fintype.card V), 0 < i.val → |(Ψ r).eval (hA.eigenvalues₀ i)| ≤ 1}
  have hF_closed : IsClosed F := by
    have hF_eq : F = ⋂ i : {i : Fin (Fintype.card V) // 0 < i.val},
        (fun r : Fin (k + 1) → ℝ ↦ (Ψ r).eval (hA.eigenvalues₀ i.1)) ⁻¹'
          Set.Icc (-1 : ℝ) 1 := by
      ext r
      simp [F, abs_le]
    rw [hF_eq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (hΨ_cont (hA.eigenvalues₀ i.1))
  have hF_sub : F ⊆ Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc (-1 : ℝ) 1) := by
    intro r hr j _
    obtain ⟨i, hi_pos, hij⟩ := hμ_mem j
    have hbd := hr i hi_pos
    rw [hij, Lagrange.eval_interpolate_at_node r hμ_inj.injOn (Finset.mem_univ j)] at hbd
    exact abs_le.mp hbd
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ : Fin (k + 1) ↦ isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  have h1_mem : (1 : Fin (k + 1) → ℝ) ∈ F := by
    intro i _
    dsimp only [Ψ]
    rw [Lagrange.interpolate_one hμ_inj.injOn ⟨0, Finset.mem_univ _⟩, Polynomial.eval_one, abs_one]
  let lam₀ : ℝ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  obtain ⟨rStar, hrStar_mem, hrStar_max⟩ :=
    hF_compact.exists_isMaxOn ⟨1, h1_mem⟩ (hΨ_cont lam₀).continuousOn
  refine ⟨Ψ rStar, ⟨?_, hrStar_mem, fun Q hQ_deg hQ_bound ↦ ?_⟩, ?_⟩
  · have hdeg := Lagrange.degree_interpolate_le (s := Finset.univ) rStar hμ_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg
    exact Polynomial.natDegree_le_of_degree_le hdeg
  · have hQ_lt : Q.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ_deg))
    let rQ : Fin (k + 1) → ℝ := fun j ↦ Q.eval (μ j)
    have hΨQ : Ψ rQ = Q := (Lagrange.eq_interpolate hμ_inj.injOn hQ_lt).symm
    have hrQ_mem : rQ ∈ F := by
      intro i hi
      rw [hΨQ]
      exact hQ_bound i hi
    simpa [hΨQ, lam₀] using hrStar_max hrQ_mem
  · have h1_le : (Ψ (1 : Fin (k + 1) → ℝ)).eval lam₀ ≤ (Ψ rStar).eval lam₀ :=
      hrStar_max h1_mem
    dsimp only [Ψ] at h1_le
    rw [Lagrange.interpolate_one hμ_inj.injOn ⟨0, Finset.mem_univ _⟩, Polynomial.eval_one] at h1_le
    rwa [← eigenvalues₀_zero_eq_of_isRegularOfDegree G hreg]

private lemma aeval_hermitian_dotProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (P : ℝ[X]) (x : V → ℝ) :
    let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    x ⬝ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) ∧
      x ⬝ᵥ (Polynomial.aeval A P *ᵥ x) =
        ∑ i : V, P.eval (hA.eigenvalues i) * ((Uᵀ *ᵥ x) i) ^ 2 := by
  intro U
  let D : Matrix V V ℝ := Matrix.diagonal hA.eigenvalues
  have hA_eq : A = U * D * Uᵀ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_pow : ∀ m : ℕ, A ^ m = U * (D ^ m) * Uᵀ := by
    intro m
    induction m with
    | zero => simpa using hUU.symm
    | succ m ih =>
      calc A ^ (m + 1)
        _ = A ^ m * A := pow_succ A m
        _ = (U * D ^ m * Uᵀ) * (U * D * Uᵀ) := by rw [ih, hA_eq]
        _ = U * D ^ m * ((Uᵀ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * D ^ (m + 1) * Uᵀ := by
          have hU'U : Uᵀ * U = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose] using
              Unitary.coe_star_mul_self hA.eigenvectorUnitary
          rw [hU'U, Matrix.one_mul, pow_succ]
          simp only [Matrix.mul_assoc]
  have haeval_eq :
      Polynomial.aeval A P = U * Matrix.diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * Uᵀ := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq]
      have hdiag : Matrix.diagonal (fun i ↦ (p + q).eval (hA.eigenvalues i)) =
          Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i)) +
            Matrix.diagonal (fun i ↦ q.eval (hA.eigenvalues i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, ← Algebra.smul_def, hU_pow m, Matrix.diagonal_pow]
      have hdiag :
          Matrix.diagonal (fun i ↦ (Polynomial.C a * Polynomial.X ^ m).eval (hA.eigenvalues i)) =
            a • Matrix.diagonal (hA.eigenvalues ^ m) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  let y : V → ℝ := Uᵀ *ᵥ x
  refine ⟨?_, ?_⟩
  · calc x ⬝ᵥ x
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hUU, Matrix.one_mulVec]
      _ = y ⬝ᵥ y := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  · calc x ⬝ᵥ (Polynomial.aeval A P *ᵥ x)
      _ = x ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * Uᵀ) *ᵥ x) := by
        rw [haeval_eq]
      _ = y ⬝ᵥ (Matrix.diagonal (fun i ↦ P.eval (hA.eigenvalues i)) *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      _ = ∑ i : V, P.eval (hA.eigenvalues i) * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private lemma abs_dotProduct_aeval_le_of_dotProduct_ones_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {P : ℝ[X]}
    (hP_bound :
      let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
      ∀ i : Fin (Fintype.card V), 0 < i.val → |P.eval (hA.eigenvalues₀ i)| ≤ 1)
    (hP_gt : 1 < P.eval (d : ℝ)) {z : V → ℝ} (hz : (1 : V → ℝ) ⬝ᵥ z = 0) :
    |z ⬝ᵥ (Polynomial.aeval (G.adjMatrix ℝ) P *ᵥ z)| ≤ z ⬝ᵥ z := by
  have hA : (G.adjMatrix ℝ).IsHermitian := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let U : Matrix V V ℝ := (Matrix.IsHermitian.eigenvectorUnitary hA : Matrix V V ℝ)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  have hlam₀ : Matrix.IsHermitian.eigenvalues hA i₀ = (d : ℝ) := by
    change Matrix.IsHermitian.eigenvalues₀ hA (e.symm i₀) = (d : ℝ)
    rw [e.symm_apply_apply]
    exact eigenvalues₀_zero_eq_of_isRegularOfDegree G hreg
  have hlt_d : ∀ j : V, j ≠ i₀ → Matrix.IsHermitian.eigenvalues hA j < (d : ℝ) := by
    intro j hj
    have hj' : e.symm j ≠ ⟨0, Fintype.card_pos⟩ :=
      fun h ↦ hj (e.symm.injective (by simpa [i₀] using h))
    have hpos : 0 < (e.symm j).val := Nat.pos_of_ne_zero fun h ↦ hj' (Fin.ext h)
    have hle : Matrix.IsHermitian.eigenvalues hA j ≤ (d : ℝ) := by
      have hi₀_symm : e.symm i₀ = ⟨0, Fintype.card_pos⟩ := e.symm_apply_apply _
      have hle0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≤ e.symm j :=
        Fin.zero_le (e.symm j)
      rw [← hlam₀]
      change Matrix.IsHermitian.eigenvalues₀ hA (e.symm j) ≤
        Matrix.IsHermitian.eigenvalues₀ hA (e.symm i₀)
      rw [hi₀_symm]
      exact Matrix.IsHermitian.eigenvalues₀_antitone hA hle0
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hbd := hP_bound (e.symm j) hpos
    have heig : Matrix.IsHermitian.eigenvalues₀ hA (e.symm j) = (d : ℝ) := heq
    rw [heig] at hbd
    linarith [le_abs_self (P.eval (d : ℝ))]
  have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hU1_zero : ∀ j : V, j ≠ i₀ → (Uᵀ *ᵥ (1 : V → ℝ)) j = 0 := by
    intro j hj
    let vj : V → ℝ := ⇑(Matrix.IsHermitian.eigenvectorBasis hA j)
    have hvj_eig : G.adjMatrix ℝ *ᵥ vj = Matrix.IsHermitian.eigenvalues hA j • vj :=
      Matrix.IsHermitian.mulVec_eigenvectorBasis hA j
    have hU1_eq : (Uᵀ *ᵥ (1 : V → ℝ)) j = vj ⬝ᵥ 1 := by
      simp [U, Matrix.mulVec, dotProduct, vj]
    have hcomm0 := Matrix.IsHermitian.star_dotProduct_mulVec_comm hA vj (1 : V → ℝ)
    simp only [star_trivial] at hcomm0
    have hcomm : (d : ℝ) * (vj ⬝ᵥ 1) = Matrix.IsHermitian.eigenvalues hA j * (vj ⬝ᵥ 1) := by
      calc (d : ℝ) * (vj ⬝ᵥ 1)
        _ = vj ⬝ᵥ ((d : ℝ) • (1 : V → ℝ)) := by rw [dotProduct_smul, smul_eq_mul]
        _ = vj ⬝ᵥ (G.adjMatrix ℝ *ᵥ 1) := by rw [hA1]
        _ = 1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ vj) := hcomm0
        _ = Matrix.IsHermitian.eigenvalues hA j * (vj ⬝ᵥ 1) := by
          rw [hvj_eig, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hne : (d : ℝ) - Matrix.IsHermitian.eigenvalues hA j ≠ 0 :=
      sub_ne_zero.mpr (hlt_d j hj).ne'
    rw [hU1_eq]
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero hne (by linear_combination hcomm)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self (Matrix.IsHermitian.eigenvectorUnitary hA)
  have h1_eq : (1 : V → ℝ) = (Uᵀ *ᵥ (1 : V → ℝ)) i₀ • (U *ᵥ Pi.single i₀ 1) := by
    have hdecomp : (1 : V → ℝ) = U *ᵥ (Uᵀ *ᵥ 1) := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hvec : Uᵀ *ᵥ (1 : V → ℝ) = (Uᵀ *ᵥ (1 : V → ℝ)) i₀ • Pi.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj, hU1_zero j hj]
    conv_lhs => rw [hdecomp, hvec, Matrix.mulVec_smul]
  have hU1_i0_ne : (Uᵀ *ᵥ (1 : V → ℝ)) i₀ ≠ 0 := by
    intro h0
    simp [h0] at h1_eq
  have hUz_i0 : (Uᵀ *ᵥ z) i₀ = 0 := by
    have hdot : (1 : V → ℝ) ⬝ᵥ z =
        (Uᵀ *ᵥ (1 : V → ℝ)) i₀ * ((U *ᵥ Pi.single i₀ 1) ⬝ᵥ z) := by
      conv_lhs => rw [h1_eq, smul_dotProduct, smul_eq_mul]
    have hdot' : (U *ᵥ Pi.single i₀ 1) ⬝ᵥ z = (Uᵀ *ᵥ z) i₀ := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm]
    rw [hz, hdot'] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left hU1_i0_ne
  obtain ⟨hzz, hzPz⟩ := aeval_hermitian_dotProduct_mulVec hA P z
  rw [hzPz, hzz]
  calc |∑ i : V, P.eval (hA.eigenvalues i) * ((Uᵀ *ᵥ z) i) ^ 2|
    _ ≤ ∑ i : V, |P.eval (hA.eigenvalues i) * ((Uᵀ *ᵥ z) i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |P.eval (hA.eigenvalues i)| * ((Uᵀ *ᵥ z) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_sq]
    _ ≤ ∑ i : V, ((Uᵀ *ᵥ z) i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [hUz_i0]
      · have hi' : e.symm i ≠ ⟨0, Fintype.card_pos⟩ :=
          fun h ↦ hi (e.symm.injective (by simpa [i₀] using h))
        have hpos : 0 < (e.symm i).val := Nat.pos_of_ne_zero fun h ↦ hi' (Fin.ext h)
        have hbd : |P.eval (hA.eigenvalues i)| ≤ 1 := by
          simpa [Matrix.IsHermitian.eigenvalues] using hP_bound (e.symm i) hpos
        exact mul_le_of_le_one_left (sq_nonneg _) hbd
    _ = (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) := by
      simp [dotProduct, sq]

/-- **Fiol's (1997) $k$-alternating polynomial theorem** (repaired with the diameter condition):
for any nontrivial finite `d`-regular simple graph `G` with `k`-alternating polynomial `P_k`
satisfying `0 < P_k.eval (d : ℝ)` and `∃ u v : V, u ≠ v ∧ (k : ℕ∞) < G.edist u v`,
`(G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (P_k.eval (d : ℝ) + 1)` and
`(G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / P_k.eval (d : ℝ)`. -/
theorem fiol_alternatingPoly_bound {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {k : ℕ}
    {P_k : ℝ[X]} (hPk : IsKAlternatingPoly G k P_k) (hPk_pos : 0 < P_k.eval (d : ℝ))
    (hdiam : ∃ u v : V, u ≠ v ∧ (k : ℕ∞) < G.edist u v) :
    (G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (P_k.eval (d : ℝ) + 1) ∧
      (G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / P_k.eval (d : ℝ) := by
  have hfirst : (G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (P_k.eval (d : ℝ) + 1) := by
    by_cases hle1 : P_k.eval (d : ℝ) ≤ 1
    · have hdenom_pos : 0 < P_k.eval (d : ℝ) + 1 := by linarith
      have hcard : (G.distIndepNum k : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast G.distIndepNum_le_card k
      have hdiv : (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (P_k.eval (d : ℝ) + 1) := by
        rw [le_div_iff₀ hdenom_pos]
        nlinarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _]
      exact hcard.trans hdiv
    · push Not at hle1
      obtain ⟨u₀, v₀, huv₀, hdist₀⟩ := hdiam
      have htwo_le : 2 ≤ G.distIndepNum k := by
        have hpair : G.IsDistIndepSet k (({u₀, v₀} : Finset V) : Set V) := by
          rw [SimpleGraph.isDistIndepSet_iff]
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact hdist₀
          · rw [G.edist_comm]; exact hdist₀
          · exact False.elim (hxy rfl)
        simpa [Finset.card_pair huv₀] using hpair.card_le_distIndepNum
      obtain ⟨S, hS⟩ := G.exists_isNDistIndepSet_distIndepNum k
      have hs_ge : 2 ≤ S.card := by simpa [hS.card_eq] using htwo_le
      have hS_ind : G.IsDistIndepSet k (S : Set V) := hS.isDistIndepSet
      let M : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) P_k
      have hM_off : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → M u v = 0 := by
        intro u hu v hv huv
        have hlt : (k : ℕ∞) < G.edist u v :=
          SimpleGraph.isDistIndepSet_iff.mp hS_ind (Finset.mem_coe.mpr hu)
            (Finset.mem_coe.mpr hv) huv
        exact G.aeval_adjMatrix_apply_eq_zero_of_lt_edist hPk.1 hlt
      have hM_symm : M.IsSymm := by
        have hHerm : ∀ Q : ℝ[X], (Polynomial.aeval (G.adjMatrix ℝ) Q).IsHermitian := by
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q hp hq =>
            rw [map_add]
            exact hp.add hq
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, ← Algebra.smul_def]
            exact ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.pow n).smul (IsSelfAdjoint.all a)
        exact (hHerm P_k).isSymm
      have hpair_diag : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → M u u + M v v ≤ 2 := by
        intro u hu v hv huv
        let z : V → ℝ := Pi.single u 1 - Pi.single v 1
        have hz_eq : z = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ) := rfl
        have hsingle_self : ∀ a : V, Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a (1 : ℝ) = 1 :=
          fun a ↦ by simp [dotProduct, Pi.single_apply]
        have hsingle_ne : ∀ a b : V, a ≠ b → Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b (1 : ℝ) = 0 :=
          fun a b hab ↦ by simp [dotProduct, Pi.single_apply, hab.symm]
        have hsingle_M : ∀ a b : V, Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℝ)) = M a b :=
          fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have hz1 : (1 : V → ℝ) ⬝ᵥ z = 0 := by
          simp [z, dotProduct]
        have hzz : z ⬝ᵥ z = 2 := by
          rw [hz_eq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
            hsingle_self u, hsingle_ne u v huv, hsingle_ne v u huv.symm, hsingle_self v]
          norm_num
        have hzMz : z ⬝ᵥ (M *ᵥ z) = M u u + M v v := by
          have huv0 : M u v = 0 := hM_off u hu v hv huv
          have hvu0 : M v u = 0 := (Matrix.IsSymm.apply hM_symm u v).trans huv0
          rw [hz_eq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
            hsingle_M u u, hsingle_M u v, hsingle_M v u, hsingle_M v v, huv0, hvu0]
          ring
        have hbd := abs_dotProduct_aeval_le_of_dotProduct_ones_eq_zero G hreg hPk.2.1 hle1 hz1
        change |z ⬝ᵥ (M *ᵥ z)| ≤ z ⬝ᵥ z at hbd
        rw [hzMz, hzz] at hbd
        exact (abs_le.mp hbd).2
      have hdiag_sum : (∑ u ∈ S, M u u) ≤ (S.card : ℝ) := by
        have hrow : ∀ u ∈ S,
            ((S.card : ℝ) - 2) * M u u + (∑ v ∈ S, M v v) ≤ 2 * ((S.card : ℝ) - 1) := by
          intro u hu
          have hsum_erase : (∑ v ∈ S.erase u, (M u u + M v v)) ≤ ∑ _v ∈ S.erase u, (2 : ℝ) :=
            Finset.sum_le_sum fun v hv ↦
              hpair_diag u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
          have hsplit := Finset.add_sum_erase S (fun v ↦ M v v) hu
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hu,
            nsmul_eq_mul, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hsum_erase
          linarith
        have htot := Finset.sum_le_sum hrow
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          at htot
        have hs1 : (0 : ℝ) < (S.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ S.card := by exact_mod_cast hs_ge
          linarith
        have hmul : 2 * ((S.card : ℝ) - 1) * (∑ u ∈ S, M u u) ≤
            2 * ((S.card : ℝ) - 1) * (S.card : ℝ) := by linarith
        exact le_of_mul_le_mul_left hmul (by positivity)
      let n : ℝ := Fintype.card V
      let s : ℝ := S.card
      have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
      have hn_ne : n ≠ 0 := hn_pos.ne'
      have hs_pos : 0 < s := by
        have hs2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hs_ge
        dsimp [s]
        linarith
      let w : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
      let c : ℝ := s / n
      let z : V → ℝ := w - c • (1 : V → ℝ)
      have hw1 : (1 : V → ℝ) ⬝ᵥ w = s := by simp [w, dotProduct, s]
      have hww : w ⬝ᵥ w = s := by simp [w, dotProduct, s]
      have hz1 : (1 : V → ℝ) ⬝ᵥ z = 0 := by
        simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hw1]
        have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct, n]
        rw [h11]
        dsimp [c]
        field_simp [hn_ne]
        ring
      have hzz : z ⬝ᵥ z = s - s ^ 2 / n := by
        have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct, n]
        have hw1' : w ⬝ᵥ 1 = s := by rw [dotProduct_comm, hw1]
        simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hww, hw1, hw1', h11]
        dsimp [c]
        field_simp [hn_ne]
        ring
      have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
        ext v
        simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
      have hM1 : M *ᵥ (1 : V → ℝ) = P_k.eval (d : ℝ) • (1 : V → ℝ) :=
        aeval_mulVec_eq_eval_smul hA1 P_k
      have h1Mz : (1 : V → ℝ) ⬝ᵥ (M *ᵥ z) = 0 := by
        have hcomm := (hM_symm.isHermitian).star_dotProduct_mulVec_comm (1 : V → ℝ) z
        simp only [star_trivial] at hcomm
        rw [hcomm, hM1, dotProduct_smul, smul_eq_mul, dotProduct_comm, hz1, mul_zero]
      have hwMw_spec : w ⬝ᵥ (M *ᵥ w) =
          (s ^ 2 / n) * P_k.eval (d : ℝ) + z ⬝ᵥ (M *ᵥ z) := by
        have hw_eq : w = c • (1 : V → ℝ) + z := by simp [z]
        have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct, n]
        have hz1' : z ⬝ᵥ (1 : V → ℝ) = 0 := by rw [dotProduct_comm, hz1]
        conv_lhs => rw [hw_eq]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, h1Mz, hM1, h11, hz1']
        dsimp [c]
        field_simp [hn_ne]
        ring
      have hwMw_comb : w ⬝ᵥ (M *ᵥ w) = ∑ u ∈ S, M u u := by
        have hpt : ∀ u : V, w u * (M *ᵥ w) u = if u ∈ S then M u u else 0 := fun u ↦ by
          by_cases hu : u ∈ S
          · simp only [hu, ↓reduceIte, w, one_mul, Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single u]
            · simp [hu]
            · intro v _ hvu
              by_cases hv : v ∈ S
              · simp [hv, hM_off u hu v hv hvu.symm]
              · simp [hv]
            · simp
          · simp [w, hu]
        change (∑ u : V, w u * (M *ᵥ w) u) = ∑ u ∈ S, M u u
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
      have hbd := abs_dotProduct_aeval_le_of_dotProduct_ones_eq_zero G hreg hPk.2.1 hle1 hz1
      change |z ⬝ᵥ (M *ᵥ z)| ≤ z ⬝ᵥ z at hbd
      have hzMz_low : -(z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := (abs_le.mp hbd).1
      have hcleared : s ^ 2 * (P_k.eval (d : ℝ) + 1) ≤ 2 * s * n := by
        have h1 : (s ^ 2 / n) * P_k.eval (d : ℝ) - (s - s ^ 2 / n) ≤ s := by
          linarith [hwMw_spec, hwMw_comb, hdiag_sum, hzMz_low, hzz]
        have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
        have hid : ((s ^ 2 / n) * P_k.eval (d : ℝ) - (s - s ^ 2 / n)) * n =
            s ^ 2 * P_k.eval (d : ℝ) - s * n + s ^ 2 := by
          field_simp [hn_ne]
          ring
        rw [hid] at h2
        linarith
      have hdenom_pos : 0 < P_k.eval (d : ℝ) + 1 := by linarith
      rw [le_div_iff₀ hdenom_pos]
      have hmul : s * (s * (P_k.eval (d : ℝ) + 1)) ≤ s * (2 * n) := by linarith
      have hs_le : s ≤ 2 * n := by
        have : s * (P_k.eval (d : ℝ) + 1) ≤ 2 * n :=
          le_of_mul_le_mul_left hmul hs_pos
        nlinarith
      have hind_eq : (G.distIndepNum k : ℝ) = s := by
        dsimp [s]
        exact_mod_cast hS.card_eq.symm
      rw [hind_eq]
      exact le_of_mul_le_mul_left hmul hs_pos
  refine ⟨hfirst, hfirst.trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) hPk_pos (by linarith)

/-- Disjoint union of the $6$-cycle `C₆` on `{0, 1, 2, 3, 4, 5}` and the $3$-cycle `C₃` on
`{6, 7, 8}` as a `SimpleGraph (Fin 9)`. Its complement `cycleSixSumCycleThreeᶜ` is a connected
$6$-regular graph of diameter $2$ with adjacency spectrum $\{6, 1, 0^{(4)}, (-2)^{(2)}, -3\}$. -/
def cycleSixSumCycleThree : SimpleGraph (Fin 9) where
  Adj u v :=
    (u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
      (6 ≤ u.val ∧ 6 ≤ v.val ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, h1 | h2⟩ | ⟨hu, hv, hne⟩
    · exact Or.inl ⟨hv, hu, Or.inr h1⟩
    · exact Or.inl ⟨hv, hu, Or.inl h2⟩
    · exact Or.inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hu, _, h1 | h1⟩ | ⟨_, _, hne⟩
    · omega
    · omega
    · exact hne rfl⟩

/-- Definitional unfolding of `cycleSixSumCycleThree`. -/
theorem cycleSixSumCycleThree_def (u v : Fin 9) :
    cycleSixSumCycleThree.Adj u v =
      ((u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
        (6 ≤ u.val ∧ 6 ≤ v.val ∧ u ≠ v)) :=
  rfl

/-- Decidable adjacency instance for `cycleSixSumCycleThree`. -/
instance instDecidableRelCycleSixSumCycleThreeAdj :
    DecidableRel cycleSixSumCycleThree.Adj := fun u v ↦
  decidable_of_iff
    ((u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
      (6 ≤ u.val ∧ 6 ≤ v.val ∧ u ≠ v))
    (cycleSixSumCycleThree_def u v).symm.to_iff

private def eigVec9Z : Fin 9 → Fin 9 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 0, 0, 0],
    ![1, 0, -1, 1, 0, -1, 0, 0, 0],
    ![1, -2, 1, 1, -2, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, -2],
    ![1, 1, 0, -1, -1, 0, 0, 0, 0],
    ![1, -1, -2, -1, 1, 2, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, -2, -2, -2]]

private def eigVal9Z : Fin 9 → ℤ := ![6, 1, 0, 0, 0, 0, -2, -2, -3]

private lemma eigVec9Z_dot_eq_zero :
    ∀ i j : Fin 9, i ≠ j → (∑ u : Fin 9, eigVec9Z i u * eigVec9Z j u) = 0 := by
  decide

private lemma eigVec9Z_norm_ne_zero :
    ∀ i : Fin 9, (∑ u : Fin 9, eigVec9Z i u * eigVec9Z i u) ≠ 0 := by
  decide

private lemma adjMatrix_compl_mulVec_eigVec9Z :
    ∀ i u : Fin 9,
      (∑ w : Fin 9, (if cycleSixSumCycleThreeᶜ.Adj u w then (1 : ℤ) else 0) * eigVec9Z i w) =
        eigVal9Z i * eigVec9Z i u := by
  decide

private lemma eigenvalues₀_cycleSixSumCycleThree_compl (i : Fin (Fintype.card (Fin 9))) :
    ((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀ i =
      (eigVal9Z ⟨i.1, i.2⟩ : ℝ) := by
  let hA := (cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
  let v : Fin 9 → (Fin 9 → ℝ) := fun j u ↦ (eigVec9Z j u : ℝ)
  let lam : Fin 9 → ℝ := fun j ↦ (eigVal9Z j : ℝ)
  have hv_ortho : ∀ a b : Fin 9, a ≠ b → v a ⬝ᵥ v b = 0 := by
    intro a b hab
    have hZ := congrArg (Int.cast (R := ℝ)) (eigVec9Z_dot_eq_zero a b hab)
    simpa [v, dotProduct] using hZ
  have hv_ne : ∀ a : Fin 9, v a ⬝ᵥ v a ≠ 0 := by
    intro a
    have hZ : ((∑ u : Fin 9, eigVec9Z a u * eigVec9Z a u : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (eigVec9Z_norm_ne_zero a)
    simpa [v, dotProduct] using hZ
  have hv_eig : ∀ a : Fin 9, cycleSixSumCycleThreeᶜ.adjMatrix ℝ *ᵥ v a = lam a • v a := by
    intro a
    ext u
    have hZ := congrArg (Int.cast (R := ℝ)) (adjMatrix_compl_mulVec_eigVec9Z a u)
    simpa [v, lam, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply] using hZ
  let P : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of (fun u j ↦ v j u)
  have hPTP : Pᵀ * P = Matrix.diagonal (fun a ↦ v a ⬝ᵥ v a) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp [P, dotProduct]
    · simp only [hab, ↓reduceIte]
      simpa [P, dotProduct] using hv_ortho a b hab
  have hP_det : P.det ≠ 0 := by
    intro h0
    have hmul0 : (Pᵀ * P).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hPTP, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hmul0
    obtain ⟨a, _, ha⟩ := hmul0
    exact hv_ne a ha
  have hAP : cycleSixSumCycleThreeᶜ.adjMatrix ℝ * P = P * Matrix.diagonal lam := by
    ext u a
    have hcol := congrFun (hv_eig a) u
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [P, Matrix.mulVec, dotProduct, mul_comm] using hcol
  have hchar :
      (cycleSixSumCycleThreeᶜ.adjMatrix ℝ).charpoly =
        ∏ a : Fin 9, (Polynomial.X - Polynomial.C (lam a)) := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hAP, Matrix.charpoly_diagonal]
  have hroots :
      (cycleSixSumCycleThreeᶜ.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hmap : (Multiset.map lam Finset.univ.val).map RCLike.re =
      Multiset.map lam Finset.univ.val := by
    simp
  rw [hmap] at hsort
  have hpwZ : (List.ofFn eigVal9Z).Pairwise (· ≥ ·) :=
    List.sortedGE_iff_pairwise.mp (by decide)
  have hpwR : (List.ofFn lam).Pairwise (· ≥ ·) := by
    have hmap_fn : List.ofFn lam = (List.ofFn eigVal9Z).map (Int.cast (R := ℝ)) := by
      rw [List.map_ofFn]
      rfl
    rw [hmap_fn]
    exact hpwZ.map _ fun a b h ↦ Int.cast_le.mpr h
  have hsort_lam : (Multiset.map lam Finset.univ.val).sort (· ≥ ·) = List.ofFn lam := by
    have hcoe : Multiset.map lam Finset.univ.val = (List.ofFn lam : Multiset ℝ) := by
      rw [Fin.univ_val_map]
    rw [hcoe, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simpa only [decide_eq_true_eq] using hpwR)
  have hofFn : List.ofFn hA.eigenvalues₀ = List.ofFn lam := hsort.symm.trans hsort_lam
  have hfun : hA.eigenvalues₀ = lam := List.ofFn_inj.mp hofFn
  exact congrFun hfun ⟨i.1, i.2⟩

/-- Concrete witness demonstrating that `cycleSixSumCycleThreeᶜ : SimpleGraph (Fin 9)` is a
connected $6$-regular graph of diameter $2$ whose $2$-alternating polynomial
`P_2 = (2 / 3) * X^2 + (4 / 3) * X - 1` satisfies `P_2.eval 6 = 31` and
`2 * (Fintype.card (Fin 9) : ℝ) / P_2.eval 6 = 18 / 31 < 1` while
`(cycleSixSumCycleThreeᶜ.distIndepNum 2 : ℝ) = 1`. -/
theorem cycleSixSumCycleThree_compl_witness :
    let P_2 : ℝ[X] := (2 / 3 : ℝ) • Polynomial.X ^ 2 + (4 / 3 : ℝ) • Polynomial.X - 1
    cycleSixSumCycleThreeᶜ.Connected ∧
      cycleSixSumCycleThreeᶜ.IsRegularOfDegree 6 ∧
      (∀ u v : Fin 9, u ≠ v → cycleSixSumCycleThreeᶜ.edist u v ≤ 2) ∧
      IsKAlternatingPoly cycleSixSumCycleThreeᶜ 2 P_2 ∧
      0 < P_2.eval (6 : ℝ) ∧
      P_2.eval (6 : ℝ) = 31 ∧
      (cycleSixSumCycleThreeᶜ.distIndepNum 2 : ℝ) = 1 ∧
      2 * (Fintype.card (Fin 9) : ℝ) / P_2.eval (6 : ℝ) = 18 / 31 ∧
      2 * (Fintype.card (Fin 9) : ℝ) / P_2.eval (6 : ℝ) <
        (cycleSixSumCycleThreeᶜ.distIndepNum 2 : ℝ) := by
  intro P_2
  have hdeg_dec : ∀ u : Fin 9, (cycleSixSumCycleThreeᶜ.neighborFinset u).card = 6 := by decide
  have hreg : cycleSixSumCycleThreeᶜ.IsRegularOfDegree 6 := fun u ↦ by
    rw [← cycleSixSumCycleThreeᶜ.card_neighborFinset_eq_degree]
    exact hdeg_dec u
  have hwalk2 : ∀ u v : Fin 9, u ≠ v →
      cycleSixSumCycleThreeᶜ.Adj u v ∨
        ∃ w : Fin 9, cycleSixSumCycleThreeᶜ.Adj u w ∧ cycleSixSumCycleThreeᶜ.Adj w v := by
    decide
  have hconn : cycleSixSumCycleThreeᶜ.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · rcases hwalk2 u v huv with hadj | ⟨w, h1, h2⟩
      · exact ⟨SimpleGraph.Walk.cons hadj .nil⟩
      · exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)⟩
  have hedist2 : ∀ u v : Fin 9, u ≠ v → cycleSixSumCycleThreeᶜ.edist u v ≤ 2 := by
    intro u v huv
    rcases hwalk2 u v huv with hadj | ⟨w, h1, h2⟩
    · exact (SimpleGraph.Walk.cons (G := cycleSixSumCycleThreeᶜ) hadj .nil).edist_le.trans
        one_le_two
    · exact (SimpleGraph.Walk.cons (G := cycleSixSumCycleThreeᶜ) h1
        (SimpleGraph.Walk.cons h2 .nil)).edist_le
  have hpow2 : cycleSixSumCycleThreeᶜ.graphPower 2 = ⊤ := by
    ext u v
    simp only [SimpleGraph.graphPower_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    exact hedist2 u v
  have hind2 : cycleSixSumCycleThreeᶜ.distIndepNum 2 = 1 := by
    rw [SimpleGraph.distIndepNum_def, hpow2, ← SimpleGraph.distIndepNum_one,
      SimpleGraph.distIndepNum_top le_rfl]
  have hind2_real : (cycleSixSumCycleThreeᶜ.distIndepNum 2 : ℝ) = 1 := by exact_mod_cast hind2
  have hP2_deg : P_2.natDegree ≤ 2 := by
    dsimp [P_2]
    compute_degree!
  have hP2_eval6 : P_2.eval (6 : ℝ) = 31 := by
    simp [P_2]
    norm_num
  have hP2_pos : 0 < P_2.eval (6 : ℝ) := by rw [hP2_eval6]; norm_num
  have hP2_alt : IsKAlternatingPoly cycleSixSumCycleThreeᶜ 2 P_2 := by
    refine ⟨hP2_deg, fun i hi ↦ ?_, fun Q hQ_deg hQ_bound ↦ ?_⟩
    · rw [eigenvalues₀_cycleSixSumCycleThree_compl i]
      have hidx_mem : ∀ k : ℕ, (hk9 : k < 9) → 0 < k →
          |P_2.eval (eigVal9Z ⟨k, hk9⟩ : ℝ)| ≤ 1 := by
        intro k hk9 hk0
        interval_cases k <;> dsimp only [eigVal9Z, P_2] <;> norm_num
      exact hidx_mem i.1 i.2 hi
    · have hQ_eq : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X +
          Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 := by
        rw [Q.as_sum_range_C_mul_X_pow]
        have hsum3 : (∑ i ∈ Finset.range (Q.natDegree + 1),
            Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
            ∑ i ∈ Finset.range 3, Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ_deg)) fun m _ hm ↦ ?_
          rw [Finset.mem_range, not_lt] at hm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero, zero_mul]
        rw [hsum3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [add_assoc]
      have h1_eig :
          ((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
            ⟨1, by decide⟩ = (1 : ℝ) := by
        simpa [eigVal9Z] using eigenvalues₀_cycleSixSumCycleThree_compl ⟨1, by decide⟩
      have h2_eig :
          ((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
            ⟨2, by decide⟩ = (0 : ℝ) := by
        simpa [eigVal9Z] using eigenvalues₀_cycleSixSumCycleThree_compl ⟨2, by decide⟩
      have h8_eig :
          ((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
            ⟨8, by decide⟩ = (-3 : ℝ) := by
        simpa [eigVal9Z] using eigenvalues₀_cycleSixSumCycleThree_compl ⟨8, by decide⟩
      have h0_eig :
          ((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
            ⟨0, Fintype.card_pos⟩ = (6 : ℝ) := by
        simpa [eigVal9Z] using eigenvalues₀_cycleSixSumCycleThree_compl ⟨0, Fintype.card_pos⟩
      have hQ1 : |Q.eval 1| ≤ 1 := h1_eig ▸ hQ_bound ⟨1, by decide⟩ (by decide)
      have hQ0 : |Q.eval 0| ≤ 1 := h2_eig ▸ hQ_bound ⟨2, by decide⟩ (by decide)
      have hQm3 : |Q.eval (-3)| ≤ 1 := h8_eig ▸ hQ_bound ⟨8, by decide⟩ (by decide)
      have hQ1_val : Q.eval 1 = Q.coeff 0 + Q.coeff 1 + Q.coeff 2 := by
        conv_lhs => rw [hQ_eq]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
      have hQ0_val : Q.eval 0 = Q.coeff 0 := by
        conv_lhs => rw [hQ_eq]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
      have hQm3_val : Q.eval (-3) = Q.coeff 0 - 3 * Q.coeff 1 + 9 * Q.coeff 2 := by
        conv_lhs => rw [hQ_eq]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      have hQ6_val : Q.eval 6 = Q.coeff 0 + 6 * Q.coeff 1 + 36 * Q.coeff 2 := by
        conv_lhs => rw [hQ_eq]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      change
        Q.eval (((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
          ⟨0, Fintype.card_pos⟩) ≤
        P_2.eval (((cycleSixSumCycleThreeᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
          ⟨0, Fintype.card_pos⟩)
      rw [h0_eig, hP2_eval6, hQ6_val]
      rw [hQ1_val] at hQ1
      rw [hQ0_val] at hQ0
      rw [hQm3_val] at hQm3
      linarith [(abs_le.mp hQ1).1, (abs_le.mp hQ1).2, (abs_le.mp hQ0).1, (abs_le.mp hQ0).2,
        (abs_le.mp hQm3).1, (abs_le.mp hQm3).2]
  have hratio : 2 * (Fintype.card (Fin 9) : ℝ) / P_2.eval (6 : ℝ) = 18 / 31 := by
    rw [Fintype.card_fin, hP2_eval6]
    norm_num
  have hlt : 2 * (Fintype.card (Fin 9) : ℝ) / P_2.eval (6 : ℝ) <
      (cycleSixSumCycleThreeᶜ.distIndepNum 2 : ℝ) := by
    rw [hratio, hind2_real]
    norm_num
  exact ⟨hconn, hreg, hedist2, hP2_alt, hP2_pos, hP2_eval6, hind2_real, hratio, hlt⟩

/-- Sharpness of the diameter hypothesis in `fiol_alternatingPoly_bound`: without assuming
`∃ u v : V, u ≠ v ∧ (k : ℕ∞) < G.edist u v`, Fiol's bound
`(G.distIndepNum k : ℝ) ≤ 2 * |V| / P_k(d)` fails even for connected regular graphs with
`0 < P_k.eval (d : ℝ)`. -/
theorem not_fiol_alternatingPoly_without_diam :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.Connected → G.IsRegularOfDegree d → ∀ (k : ℕ) (P_k : ℝ[X]),
        IsKAlternatingPoly G k P_k → 0 < P_k.eval (d : ℝ) →
        (G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / P_k.eval (d : ℝ) := by
  intro h
  obtain ⟨hconn, hreg, _, hP2_alt, hP2_pos, _, _, _, hlt⟩ :=
    cycleSixSumCycleThree_compl_witness
  have hbound := h (Fin 9) cycleSixSumCycleThreeᶜ 6 hconn hreg 2
    ((2 / 3 : ℝ) • Polynomial.X ^ 2 + (4 / 3 : ℝ) • Polynomial.X - 1)
    hP2_alt hP2_pos
  linarith

end Papers.arxiv_2411_09450
