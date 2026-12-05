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
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Consequences: Spectral, Laplacian, Coloring, and Minimum-Rank Bounds

This module formalizes Section 4 of Aida Abiad and Jiang Zhou,
*"Unified bounds for the independence number of graph powers"* (`arXiv:2411.09450`, 2024), under
standard Lean axioms:

1. **Principal eigenvector bound and SDP equivalence (`\label{subsec:sdp}` /
   `\label{coro:alphaksdpbound}`)**: Upper bound on $\alpha_k(G)$ for a connected graph $G$ in
   terms of its spectral radius $\rho$ and principal eigenvector $y$, together with the exact
   reciprocal equivalence between the ratio infimum `sdpRatioSet` and the normalized SDP supremum
   `sdpPrimalSet`.
2. **Ratio-type bound**: Identification of the principal adjacency
   eigenvalue of a $d$-regular graph with $d$, positive-semidefiniteness of matrix polynomials
   nonnegative on the spectrum, and the ratio-type bound for $\alpha_k(G)$.
3. **$k$-partially walk-regular graphs and $k$-minor polynomials**: Walk-regularity
   `IsPartiallyWalkRegular`, $k$-minor polynomial existence `exists_isKMinorPoly`, repaired
   trace bounds for $k \ge 2$, $k = 0$, and $k \le 2$ regular graphs, and counterexamples at
   $k = 1$ (on $K_{1,4}$) and $k = 3$ (for regular graphs without $3$-partial walk-regularity).
4. **Laplacian power and independent-set bounds (`\label{thm4}` and Corollary 5)**: Upper bounds on
   $|S|$ for $k$-independent and ordinary independent sets in terms of the largest Laplacian
   eigenvalue $\mu$ and average diagonal entries of $L^k$.
5. **Distance-$k$ coloring bound**: Sum-of-squares part-size upper bound for $k$-distance colorings
   of regular graphs.
6. **Minimum rank-type bound**: Extension of Haemers's rank bound to $\alpha_k(G)$ and
   $\Theta(G^{(k)})$ for matrices in `adjSupportMatrixSet F G`.

## Main declarations

* `Papers.arxiv_2411_09450.distIndepNum_le_of_connected_spectralRadius`: connected spectral radius
  and principal eigenvector upper bound on $\alpha_k(G)$.
* `Papers.arxiv_2411_09450.sdpRatioSet`, `Papers.arxiv_2411_09450.sdpRatioSet_def`,
  `Papers.arxiv_2411_09450.mem_sdpRatioSet_iff`, `Papers.arxiv_2411_09450.sdpPrimalSet`,
  `Papers.arxiv_2411_09450.sdpPrimalSet_def`,
  `Papers.arxiv_2411_09450.mem_sdpPrimalSet_iff`,
  `Papers.arxiv_2411_09450.sInf_sdpRatioSet_eq_inv_sSup_sdpPrimalSet`: SDP ratio/primal sets and
  reciprocal equivalence.
* `Papers.arxiv_2411_09450.eigenvalues₀_zero_eq_degree_of_isRegularOfDegree`,
  `Papers.arxiv_2411_09450.aeval_posSemidef_of_forall_eigenvalues_nonneg`,
  `Papers.arxiv_2411_09450.distIndepNum_le_ratio_type_bound`: ratio-type spectral bound for
  regular graphs.
* `Papers.arxiv_2411_09450.IsPartiallyWalkRegular`,
  `Papers.arxiv_2411_09450.isPartiallyWalkRegular_def`,
  `Papers.arxiv_2411_09450.isPartiallyWalkRegular_iff_adjMatrix_pow_diag`,
  `Papers.arxiv_2411_09450.kMinorPolySet`, `Papers.arxiv_2411_09450.kMinorPolySet_def`,
  `Papers.arxiv_2411_09450.mem_kMinorPolySet_iff`, `Papers.arxiv_2411_09450.IsKMinorPoly`,
  `Papers.arxiv_2411_09450.isKMinorPoly_def`, `Papers.arxiv_2411_09450.isKMinorPoly_iff`,
  `Papers.arxiv_2411_09450.exists_isKMinorPoly`: $k$-partially walk-regular graphs and
  $k$-minor polynomials.
* `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_isRegular`,
  `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_two_le`,
  `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_zero`,
  `Papers.arxiv_2411_09450.not_kMinorPoly_bound_at_one_starFive`,
  `Papers.arxiv_2411_09450.not_kMinorPoly_bound_of_isRegular_at_three`: repaired $k$-minor
  polynomial bounds and sharpness counterexamples at $k = 1$ and $k = 3$.
* `Papers.arxiv_2411_09450.avgLaplacianPowDiag`,
  `Papers.arxiv_2411_09450.avgLaplacianPowDiag_def`,
  `Papers.arxiv_2411_09450.card_le_laplacian_pow_bound`,
  `Papers.arxiv_2411_09450.card_le_laplacian_bound_of_isIndepSet`: Laplacian bounds for
  $k$-independent sets and independent sets.
* `Papers.arxiv_2411_09450.sum_sq_card_coloring_le_trace_of_isRegular`: $k$-distance coloring
  bound for regular graphs.
* `Papers.arxiv_2411_09450.distIndepNum_le_shannonCapacity_graphPower_and_le_rank_aeval`:
  minimum rank-type bound on $\alpha_k(G)$ and $\Theta(G^{(k)})$.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
* Section 4.1 (`\label{coro:alphaksdpbound}`, lines 396–435):
  `Papers.arxiv_2411_09450.distIndepNum_le_of_connected_spectralRadius`,
  `Papers.arxiv_2411_09450.sdpRatioSet`, `Papers.arxiv_2411_09450.sdpPrimalSet`,
  `Papers.arxiv_2411_09450.sInf_sdpRatioSet_eq_inv_sSup_sdpPrimalSet`
* Section 4.2 (`\label{coro:ratiotypebound}`, line 446):
  `Papers.arxiv_2411_09450.eigenvalues₀_zero_eq_degree_of_isRegularOfDegree`,
  `Papers.arxiv_2411_09450.aeval_posSemidef_of_forall_eigenvalues_nonneg`,
  `Papers.arxiv_2411_09450.distIndepNum_le_ratio_type_bound`
* Section 4.2 ($k$-partially walk-regular graphs and Corollary 4, lines 468–488):
  `Papers.arxiv_2411_09450.IsPartiallyWalkRegular`,
  `Papers.arxiv_2411_09450.kMinorPolySet`, `Papers.arxiv_2411_09450.IsKMinorPoly`,
  `Papers.arxiv_2411_09450.exists_isKMinorPoly`,
  `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_isRegular`,
  `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_two_le`,
  `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_zero`,
  `Papers.arxiv_2411_09450.not_kMinorPoly_bound_at_one_starFive`,
  `Papers.arxiv_2411_09450.not_kMinorPoly_bound_of_isRegular_at_three`
* Section 4.2 (`\label{thm4}` and Corollary 5, lines 497–523):
  `Papers.arxiv_2411_09450.avgLaplacianPowDiag`,
  `Papers.arxiv_2411_09450.card_le_laplacian_pow_bound`,
  `Papers.arxiv_2411_09450.card_le_laplacian_bound_of_isIndepSet`
* Section 4.3 (Theorem 6, line 542):
  `Papers.arxiv_2411_09450.sum_sq_card_coloring_le_trace_of_isRegular`
* Section 4.4 (Theorem 7, line 571):
  `Papers.arxiv_2411_09450.distIndepNum_le_shannonCapacity_graphPower_and_le_rank_aeval`

## Formalization Notes

In `arXiv:2411.09450v1`, Section 4.2, Corollary 4 (lines 473–487) states that for any
$k$-partially walk-regular graph $G$ with $k$-minor polynomial $f_k$, $\alpha_k(G) \le \mathrm{tr}\,
f_k(A)$, and its proof claims that $A$ has constant row sum $\lambda_1$. At $k = 1$, every simple
graph is $1$-partially walk-regular (since $(A^0)_{uu} = 1$ and $(A^1)_{uu} = 0$ for all $u$), so
$G$ need not be regular: on the star graph $K_{1,4}$ (`starFive`), $f_1(x) = \frac{1}{4} x +
\frac{1}{2}$ gives $\mathrm{tr}\, f_1(A) = 5/2 < 4 = \alpha_1(K_{1,4})$
(`not_kMinorPoly_bound_at_one_starFive`). The bound holds for all $k \ge 2$
(`distIndepNum_le_trace_kMinorPoly_of_two_le`), at $k = 0$
(`distIndepNum_le_trace_kMinorPoly_zero`), and for regular graphs when $k \le 2$
(`distIndepNum_le_trace_kMinorPoly_of_isRegular`, which is sharp in $k$ since a $12$-vertex
$3$-regular graph violates the bound at $k = 3$, as shown in
`not_kMinorPoly_bound_of_isRegular_at_three`).
-/

@[expose] public section

open scoped Finset Matrix InnerProductSpace Polynomial

namespace Papers.arxiv_2411_09450

private lemma adjMatrix_mem_symmAdjSupportMatrixSet {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjMatrix ℝ ∈ symmAdjSupportMatrixSet G := by
  rw [mem_symmAdjSupportMatrixSet_iff_adj]
  refine ⟨G.isSymm_adjMatrix, fun u v _ hadj ↦ ?_⟩
  simp [SimpleGraph.adjMatrix_apply, hadj]

private lemma adjMatrix_mulVec_one_of_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
  ext u
  simpa using G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := 1) (v := u)

/-! ### 1. Principal eigenvector bound and SDP equivalence -/

/-- Upper bound on the $k$-independence number `G.distIndepNum k` for a connected finite simple
graph `G` in terms of its adjacency spectral radius `G.adjSpectralRadius` and positive unit
principal eigenvector `y`. -/
theorem distIndepNum_le_of_connected_spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {y : V → ℝ}
    (hy_pos : ∀ u, 0 < y u) (hy_unit : y ⬝ᵥ y = 1)
    (hy_eig : G.adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k)
    (hp_psd : (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef)
    (hp_rho : 0 < p.eval G.adjSpectralRadius) :
    (G.distIndepNum k : ℝ) ≤
      (p.eval G.adjSpectralRadius)⁻¹ *
        Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
          (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u / (y u) ^ 2) := by
  let _ : Nonempty V := hG.nonempty
  have hbound := distIndepNum_le_of_mem_symmAdjSupportMatrixSet
    (adjMatrix_mem_symmAdjSupportMatrixSet G) (fun u ↦ (hy_pos u).ne') hy_eig
    hp_deg hp_psd hp_rho
  rwa [hy_unit, one_div] at hbound

/-- The ratio objective set for the polynomial SDP bound on `(G, k, y)`: values
`(p.eval ρ)⁻¹ * max_u (p(A)_{uu} / y_u^2)` over polynomials `p` of degree at most `k` with
`p(A)` positive semidefinite and `p(ρ) > 0`. -/
noncomputable def sdpRatioSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (y : V → ℝ) : Set ℝ :=
  {r : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
    (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
    0 < p.eval G.adjSpectralRadius ∧
    (p.eval G.adjSpectralRadius)⁻¹ *
      Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u / (y u) ^ 2) = r}

/-- Definitional unfolding of `sdpRatioSet`. -/
theorem sdpRatioSet_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (y : V → ℝ) :
    sdpRatioSet G k y =
      {r : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
        0 < p.eval G.adjSpectralRadius ∧
        (p.eval G.adjSpectralRadius)⁻¹ *
          Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u / (y u) ^ 2) = r} :=
  rfl

/-- Membership characterization for `sdpRatioSet`. -/
@[simp, grind =]
theorem mem_sdpRatioSet_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {y : V → ℝ} {r : ℝ} :
    r ∈ sdpRatioSet G k y ↔
      ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
        0 < p.eval G.adjSpectralRadius ∧
        (p.eval G.adjSpectralRadius)⁻¹ *
          Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u / (y u) ^ 2) = r :=
  Iff.rfl

/-- The normalized primal SDP feasible objective set for `(G, k, y)`: values `p.eval ρ` over
polynomials `p` of degree at most `k` with `p(A)` positive semidefinite, `p(ρ) > 0`, and
`p(A)_{uu} ≤ y_u^2` for all vertices `u`. -/
noncomputable def sdpPrimalSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (y : V → ℝ) : Set ℝ :=
  {r : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
    (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
    0 < p.eval G.adjSpectralRadius ∧
    (∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ (y u) ^ 2) ∧
    p.eval G.adjSpectralRadius = r}

/-- Definitional unfolding of `sdpPrimalSet`. -/
theorem sdpPrimalSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (y : V → ℝ) :
    sdpPrimalSet G k y =
      {r : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
        0 < p.eval G.adjSpectralRadius ∧
        (∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ (y u) ^ 2) ∧
        p.eval G.adjSpectralRadius = r} :=
  rfl

/-- Membership characterization for `sdpPrimalSet`. -/
@[simp, grind =]
theorem mem_sdpPrimalSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {y : V → ℝ} {r : ℝ} :
    r ∈ sdpPrimalSet G k y ↔
      ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef ∧
        0 < p.eval G.adjSpectralRadius ∧
        (∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ (y u) ^ 2) ∧
        p.eval G.adjSpectralRadius = r :=
  Iff.rfl

/-- Equivalence between minimizing the SDP ratio bound and maximizing the normalized SDP primal
objective: `sInf (sdpRatioSet G k y) = (sSup (sdpPrimalSet G k y))⁻¹`. -/
theorem sInf_sdpRatioSet_eq_inv_sSup_sdpPrimalSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {y : V → ℝ}
    (hy_pos : ∀ u, 0 < y u) :
    sInf (sdpRatioSet G k y) = (sSup (sdpPrimalSet G k y))⁻¹ := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let rho : ℝ := G.adjSpectralRadius
  let R : Set ℝ := sdpRatioSet G k y
  let P : Set ℝ := sdpPrimalSet G k y
  let maxRatio : ℝ[X] → ℝ := fun p ↦
    Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ (Polynomial.aeval A p) u u / (y u) ^ 2)
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hP_ne : P.Nonempty := by
    let ymin2 : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ (y u) ^ 2)
    have hymin2_pos : 0 < ymin2 :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ sq_pos_of_pos (hy_pos u)
    refine ⟨ymin2, Polynomial.C ymin2, by simp, ?_, by simp [hymin2_pos], fun u ↦ ?_, by simp⟩
    · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Matrix.PosSemidef.one.smul hymin2_pos.le
    · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact Finset.inf'_le (fun w : V ↦ (y w) ^ 2) (Finset.mem_univ u)
  have hP_pos : ∀ s ∈ P, 0 < s := by rintro s ⟨p, _, _, hp_rho, _, rfl⟩; exact hp_rho
  let C : ℝ := (∑ u : V, v u * y u) ^ 2
  have hC_pos : 0 < C := by
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
    exact sq_pos_of_pos (Finset.sum_pos' (fun u _ ↦ mul_nonneg (hv_nn u) (hy_pos u).le)
      ⟨u₀, Finset.mem_univ u₀, mul_pos ((hv_nn u₀).lt_of_ne' hu₀) (hy_pos u₀)⟩)
  have hP_le_C : ∀ s ∈ P, s ≤ C := by
    rintro s ⟨p, _, hp_psd, _, hp_le, rfl⟩
    have hpv : Polynomial.aeval A p *ᵥ v = p.eval rho • v := aeval_mulVec_eq_eval_smul heig p
    have hquad : p.eval rho = ∑ u : V, ∑ w : V, v u * (Polynomial.aeval A p) u w * v w := by
      calc p.eval rho
        _ = p.eval rho * (v ⬝ᵥ v) := by rw [hv1, mul_one]
        _ = v ⬝ᵥ (Polynomial.aeval A p *ᵥ v) := by rw [hpv, dotProduct_smul, smul_eq_mul]
        _ = ∑ u : V, ∑ w : V, v u * (Polynomial.aeval A p) u w * v w := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    have hentry : ∀ u w : V, (Polynomial.aeval A p) u w ≤ y u * y w := fun u w ↦ by
      have hcs := hp_psd.normSq_le u w
      simp only [RCLike.normSq_apply, RCLike.re_to_real, RCLike.im_to_real, mul_zero,
        add_zero] at hcs
      have hprod : (Polynomial.aeval A p) u u * (Polynomial.aeval A p) w w ≤ (y u * y w) ^ 2 :=
        (mul_le_mul (hp_le u) (hp_le w) hp_psd.diag_nonneg (sq_nonneg (y u))).trans_eq (by ring)
      exact le_of_sq_le_sq (by simpa [sq] using hcs.trans hprod)
        (mul_nonneg (hy_pos u).le (hy_pos w).le)
    calc p.eval rho
      _ = ∑ u : V, ∑ w : V, v u * (Polynomial.aeval A p) u w * v w := hquad
      _ ≤ ∑ u : V, ∑ w : V, (v u * y u) * (v w * y w) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ by
          have hmul : v u * (Polynomial.aeval A p) u w * v w ≤ v u * (y u * y w) * v w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hentry u w) (hv_nn u)) (hv_nn w)
          linarith
      _ = C := by rw [Finset.sum_comm]; simp only [C, sq, Finset.sum_mul, Finset.mul_sum]
  have hP_bdd : BddAbove P := ⟨C, hP_le_C⟩
  obtain ⟨s₀, hs₀⟩ := hP_ne
  have hsSup_pos : 0 < sSup P := lt_of_lt_of_le (hP_pos s₀ hs₀) (le_csSup hP_bdd hs₀)
  have hR_ne : R.Nonempty := by
    refine ⟨(1 : ℝ)⁻¹ * maxRatio 1, 1, by simp, ?_, by simp, by simp [maxRatio, A]⟩
    rw [map_one]
    exact Matrix.PosSemidef.one
  have hR_to_P : ∀ r ∈ R, ∃ s ∈ P, r = s⁻¹ := by
    rintro r ⟨p, hp_deg, hp_psd, hp_rho, rfl⟩
    have hMp_pos : 0 < maxRatio p := by
      by_contra! hle
      have hdiag0 : ∀ u : V, (Polynomial.aeval A p) u u = 0 := fun u ↦ by
        have hdiv : (Polynomial.aeval A p) u u / (y u) ^ 2 ≤ 0 :=
          (Finset.le_sup' (fun w : V ↦ (Polynomial.aeval A p) w w / (y w) ^ 2)
            (Finset.mem_univ u)).trans hle
        have hnonpos : (Polynomial.aeval A p) u u ≤ 0 := by
          have h1 := (div_le_iff₀ (sq_pos_of_pos (hy_pos u))).mp hdiv
          rwa [zero_mul] at h1
        exact le_antisymm hnonpos hp_psd.diag_nonneg
      have hM0 : Polynomial.aeval A p = 0 := by
        ext u w
        exact hp_psd.eq_zero_of_apply_self_eq_zero_left (hdiag0 u)
      have hpv : Polynomial.aeval A p *ᵥ v = p.eval rho • v := aeval_mulVec_eq_eval_smul heig p
      have h0 : p.eval rho = 0 := by
        have h1 : (0 : ℝ) = p.eval rho * (v ⬝ᵥ v) := by
          calc (0 : ℝ)
            _ = v ⬝ᵥ ((0 : Matrix V V ℝ) *ᵥ v) := by simp
            _ = v ⬝ᵥ (Polynomial.aeval A p *ᵥ v) := by rw [hM0]
            _ = p.eval rho * (v ⬝ᵥ v) := by rw [hpv, dotProduct_smul, smul_eq_mul]
        rw [hv1, mul_one] at h1
        exact h1.symm
      exact hp_rho.ne' h0
    let q : ℝ[X] := (maxRatio p)⁻¹ • p
    have hq_deg : q.natDegree ≤ k := (Polynomial.natDegree_smul_le _ _).trans hp_deg
    have hq_aeval : Polynomial.aeval A q = (maxRatio p)⁻¹ • Polynomial.aeval A p := by
      dsimp only [q]
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    have hq_psd : (Polynomial.aeval A q).PosSemidef := by
      rw [hq_aeval]
      exact hp_psd.smul (inv_nonneg.mpr hMp_pos.le)
    have hq_rho : 0 < q.eval rho := by
      rw [Polynomial.eval_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hMp_pos) hp_rho
    have hq_le : ∀ u : V, (Polynomial.aeval A q) u u ≤ (y u) ^ 2 := fun u ↦ by
      rw [hq_aeval, Matrix.smul_apply, smul_eq_mul]
      have hy2 : 0 < (y u) ^ 2 := sq_pos_of_pos (hy_pos u)
      have hratio : (Polynomial.aeval A p) u u / (y u) ^ 2 ≤ maxRatio p :=
        Finset.le_sup' (fun w : V ↦ (Polynomial.aeval A p) w w / (y w) ^ 2) (Finset.mem_univ u)
      calc (maxRatio p)⁻¹ * (Polynomial.aeval A p) u u
        _ = ((maxRatio p)⁻¹ * ((Polynomial.aeval A p) u u / (y u) ^ 2)) * (y u) ^ 2 := by
          rw [mul_assoc, div_mul_cancel₀ _ hy2.ne']
        _ ≤ ((maxRatio p)⁻¹ * maxRatio p) * (y u) ^ 2 := by
          gcongr
        _ = (y u) ^ 2 := by rw [inv_mul_cancel₀ hMp_pos.ne', one_mul]
    refine ⟨q.eval rho, ⟨q, hq_deg, hq_psd, hq_rho, hq_le, rfl⟩, ?_⟩
    rw [Polynomial.eval_smul, smul_eq_mul, mul_inv, inv_inv, mul_comm]
  have hP_to_R : ∀ s ∈ P, ∃ r ∈ R, r ≤ s⁻¹ := by
    rintro s ⟨p, hp_deg, hp_psd, hp_rho, hp_le, rfl⟩
    refine ⟨(p.eval rho)⁻¹ * maxRatio p, ⟨p, hp_deg, hp_psd, hp_rho, rfl⟩, ?_⟩
    have hMp_le : maxRatio p ≤ 1 := Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
      (div_le_one (sq_pos_of_pos (hy_pos u))).mpr (hp_le u)
    calc (p.eval rho)⁻¹ * maxRatio p
      _ ≤ (p.eval rho)⁻¹ * 1 := mul_le_mul_of_nonneg_left hMp_le (inv_pos.mpr hp_rho).le
      _ = (p.eval rho)⁻¹ := mul_one _
  have hR_bdd : BddBelow R := by
    refine ⟨C⁻¹, fun r hr ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := hR_to_P r hr
    exact (inv_le_inv₀ hC_pos (hP_pos s hs)).mpr (hP_le_C s hs)
  have hsInf_pos : 0 < sInf R :=
    lt_of_lt_of_le (inv_pos.mpr hC_pos) (le_csInf hR_ne fun r hr ↦ by
      obtain ⟨s, hs, rfl⟩ := hR_to_P r hr
      exact (inv_le_inv₀ hC_pos (hP_pos s hs)).mpr (hP_le_C s hs))
  refine le_antisymm ?_ ?_
  · have hP_le_inv : sSup P ≤ (sInf R)⁻¹ := by
      refine csSup_le ⟨s₀, hs₀⟩ fun s hs ↦ ?_
      obtain ⟨r, hr, hrs⟩ := hP_to_R s hs
      have h1 : sInf R ≤ s⁻¹ := (csInf_le hR_bdd hr).trans hrs
      exact (le_inv_comm₀ hsInf_pos (hP_pos s hs)).mp h1
    exact (le_inv_comm₀ hsSup_pos hsInf_pos).mp hP_le_inv
  · refine le_csInf hR_ne fun r hr ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hR_to_P r hr
    have hs_le : s ≤ sSup P := le_csSup hP_bdd hs
    exact (inv_le_inv₀ hsSup_pos (hP_pos s hs)).mpr hs_le

/-! ### 2. Ratio-type bound -/

/-- On a nonempty finite vertex set, the leading adjacency eigenvalue `eigenvalues₀ 0` of a
`d`-regular simple graph equals `(d : ℝ)`. -/
theorem eigenvalues₀_zero_eq_degree_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  have hspec0 :
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        G.adjSpectralRadius := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.adjEigenvalues_def]
  rw [hspec0]
  refine le_antisymm ?_ ?_
  · rw [G.adjSpectralRadius_eq_maxEigenvalue]
    obtain ⟨v, hv1, heig⟩ := (G.isSymm_adjMatrix (α := ℝ)).exists_unit_eigenvector_maxEigenvalue
    have hlap : 0 ≤ star v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) :=
      (G.posSemidef_lapMatrix (R := ℝ)).dotProduct_mulVec_nonneg v
    have hdeg_mul : G.degMatrix ℝ *ᵥ v = (d : ℝ) • v := by
      ext u
      rw [G.degMatrix_mulVec_apply, hreg.degree_eq u, Pi.smul_apply, smul_eq_mul]
    rw [star_trivial, SimpleGraph.lapMatrix, Matrix.sub_mulVec, hdeg_mul, heig, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one] at hlap
    linarith
  · have hv_ne : (1 : V → ℝ) ≠ 0 := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact Function.ne_iff.mpr ⟨v₀, by simp⟩
    refine G.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne ?_
    rw [adjMatrix_mulVec_one_of_isRegular hreg, dotProduct_smul, smul_eq_mul, mul_comm]

/-- If `A` is a real symmetric (`IsHermitian`) matrix and `q : ℝ[X]` is nonnegative on all
eigenvalues `hA.eigenvalues₀ i`, then `Polynomial.aeval A q` is positive semidefinite. -/
theorem aeval_posSemidef_of_forall_eigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (q : ℝ[X])
    (hq : ∀ i : Fin (Fintype.card V), 0 ≤ q.eval (hA.eigenvalues₀ i)) :
    (Polynomial.aeval A q).PosSemidef := by
  let M : Matrix V V ℝ := Polynomial.aeval A q
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hA_symm : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
    have haeval_symm : ∀ r : ℝ[X], (Polynomial.aeval A r)ᵀ = Polynomial.aeval A r := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Matrix.transpose_add, hp₁, hp₂]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, Matrix.transpose_smul, Matrix.transpose_pow, hA_symm]
    exact haeval_symm q
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let b := hA.eigenvectorBasis
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hx_repr : x = ∑ i : V, ⟪b i, v⟫_ℝ • ⇑(b i) := by
    have hv : v = ∑ i : V, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    ext u
    have hu := congrArg (fun w : EuclideanSpace ℝ V ↦ w u) hv
    simpa [v] using hu
  have hMx : M *ᵥ x = ∑ i : V, (⟪b i, v⟫_ℝ * q.eval (hA.eigenvalues i)) • ⇑(b i) := by
    conv_lhs => rw [hx_repr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, aeval_mulVec_eq_eval_smul (hA.mulVec_eigenvectorBasis i) q,
      smul_smul]
  have hquad : star x ⬝ᵥ (M *ᵥ x) = ∑ i : V, q.eval (hA.eigenvalues i) * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [star_trivial]
    calc x ⬝ᵥ (M *ᵥ x)
      _ = (∑ i : V, ⟪b i, v⟫_ℝ • ⇑(b i)) ⬝ᵥ (M *ᵥ x) := by
        nth_rw 1 [hx_repr]
      _ = ∑ i : V, ⟪b i, v⟫_ℝ * (⇑(b i) ⬝ᵥ (M *ᵥ x)) := by
        simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = ∑ i : V, ⟪b i, v⟫_ℝ * ((M *ᵥ x) ⬝ᵥ ⇑(b i)) := by
        simp_rw [dotProduct_comm ⇑(b _)]
      _ = ∑ i : V, ⟪b i, v⟫_ℝ * (⟪b i, v⟫_ℝ * q.eval (hA.eigenvalues i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hMx, sum_dotProduct, Finset.sum_eq_single i]
        · have hbi : ⇑(b i) ⬝ᵥ ⇑(b i) = 1 := by
            have hnorm := b.orthonormal.1 i
            rw [EuclideanSpace.norm_eq] at hnorm
            have hsq := congrArg (· ^ 2) hnorm
            simp only [Real.norm_eq_abs, sq_abs, one_pow] at hsq
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
            simpa [dotProduct, sq] using hsq
          rw [smul_dotProduct, smul_eq_mul, hbi, mul_one]
        · intro j _ hji
          have hbij : ⇑(b j) ⬝ᵥ ⇑(b i) = 0 := by
            have horth : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hji.symm
            rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
          rw [smul_dotProduct, smul_eq_mul, hbij, mul_zero]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = ∑ i : V, q.eval (hA.eigenvalues i) * ⟪b i, v⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  rw [hquad]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hev : 0 ≤ q.eval (hA.eigenvalues i) :=
    hq ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm i)
  exact mul_nonneg hev (sq_nonneg _)

/-- Ratio-type spectral bound on `G.distIndepNum k` for a `d`-regular graph `G` on a nontrivial
finite vertex set. -/
theorem distIndepNum_le_ratio_type_bound {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {k : ℕ}
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let nonPrinIdx : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun i ↦ 0 < i.val)
    let hne : nonPrinIdx.Nonempty :=
      ⟨⟨1, Fintype.one_lt_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
    let lamP := nonPrinIdx.inf' hne (fun i ↦ p.eval (hA.eigenvalues₀ i))
    lamP < p.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) →
    (G.distIndepNum k : ℝ) ≤
      (Fintype.card V : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u) - lamP) /
          (p.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) - lamP)) := by
  intro hA nonPrinIdx hne lamP hp_gt
  let q : ℝ[X] := p - Polynomial.C lamP
  have hq_deg : q.natDegree ≤ k := by
    rw [Polynomial.natDegree_sub_C]
    exact hp_deg
  have hlam0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (d : ℝ) :=
    eigenvalues₀_zero_eq_degree_of_isRegularOfDegree hreg
  have hq_d : 0 < q.eval (d : ℝ) := by
    rw [Polynomial.eval_sub, Polynomial.eval_C, ← hlam0]
    exact sub_pos.mpr hp_gt
  have hq_psd : (Polynomial.aeval (G.adjMatrix ℝ) q).PosSemidef := by
    refine aeval_posSemidef_of_forall_eigenvalues_nonneg hA q fun i ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
      rw [hi]
      exact (sub_pos.mpr hp_gt).le
    · have hi : i ∈ nonPrinIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos⟩
      exact sub_nonneg.mpr (Finset.inf'_le (fun j ↦ p.eval (hA.eigenvalues₀ j)) hi)
  have hbound := distIndepNum_le_of_rowSum_aeval (adjMatrix_mem_symmAdjSupportMatrixSet G)
    (adjMatrix_mulVec_one_of_isRegular hreg) hq_deg hq_psd hq_d
  have hsup_eq :
      Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) q) u u) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u) - lamP := by
    have hentry : ∀ u : V,
        (Polynomial.aeval (G.adjMatrix ℝ) q) u u =
          (Polynomial.aeval (G.adjMatrix ℝ) p) u u - lamP := fun u ↦ by
      simp [q, Algebra.algebraMap_eq_smul_one]
    simp_rw [hentry]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
      exact sub_le_sub_right
        (Finset.le_sup' (fun w : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) w w) hu) lamP
    · have hle : Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u - lamP) + lamP := by
        refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
        linarith [Finset.le_sup'
          (fun w : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) w w - lamP) hu]
      linarith
  rw [hsup_eq, Polynomial.eval_sub, Polynomial.eval_C, ← hlam0] at hbound
  calc (G.distIndepNum k : ℝ)
    _ ≤ (Fintype.card V : ℝ) / (p.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) - lamP) *
          (Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u) - lamP) := hbound
    _ = (Fintype.card V : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty
              (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u) - lamP) /
            (p.eval (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) - lamP)) := by ring

/-! ### 3. $k$-partially walk-regular graphs and $k$-minor polynomials -/

/-- A finite simple graph `G` is *$k$-partially walk-regular* if for every `l ≤ k`, the number of
closed walks of length `l` based at `u` is independent of `u : V`. -/
def IsPartiallyWalkRegular {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ l ≤ k, ∃ c : ℕ, ∀ u : V, Fintype.card {w : G.Walk u u // w.length = l} = c

/-- Definitional unfolding of `IsPartiallyWalkRegular`. -/
theorem isPartiallyWalkRegular_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsPartiallyWalkRegular G k =
      (∀ l ≤ k, ∃ c : ℕ, ∀ u : V, Fintype.card {w : G.Walk u u // w.length = l} = c) :=
  rfl

/-- Characterization of `IsPartiallyWalkRegular`. -/
@[simp, grind =]
theorem isPartiallyWalkRegular_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    IsPartiallyWalkRegular G k ↔
      ∀ l ≤ k, ∃ c : ℕ, ∀ u : V, Fintype.card {w : G.Walk u u // w.length = l} = c :=
  Iff.rfl

private lemma adjMatrix_pow_diag_eq_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) (u : V) :
    (G.adjMatrix ℝ ^ l) u u = (Fintype.card {w : G.Walk u u // w.length = l} : ℝ) := by
  have h := G.aeval_adjMatrix_X_pow_diag_eq_card_walk (R := ℝ) l u
  simpa using h

/-- Matrix-diagonal characterization of `IsPartiallyWalkRegular`: `G` is $k$-partially
walk-regular if and only if for every `l ≤ k`, `(G.adjMatrix ℝ ^ l)` has constant diagonal. -/
theorem isPartiallyWalkRegular_iff_adjMatrix_pow_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsPartiallyWalkRegular G k ↔
      ∀ l ≤ k, ∃ c : ℝ, ∀ u : V, (G.adjMatrix ℝ ^ l) u u = c := by
  rw [isPartiallyWalkRegular_iff]
  refine forall₂_congr fun l _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨(c : ℝ), fun u ↦ by rw [adjMatrix_pow_diag_eq_card_walk, hc u]⟩
  · rintro ⟨c, hc⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, fun u ↦ isEmptyElim u⟩
    · obtain ⟨u₀⟩ := hV
      refine ⟨Fintype.card {w : G.Walk u₀ u₀ // w.length = l}, fun u ↦ ?_⟩
      have heq : (Fintype.card {w : G.Walk u u // w.length = l} : ℝ) =
          (Fintype.card {w : G.Walk u₀ u₀ // w.length = l} : ℝ) := by
        rw [← adjMatrix_pow_diag_eq_card_walk, ← adjMatrix_pow_diag_eq_card_walk, hc u, hc u₀]
      exact_mod_cast heq

/-- The feasible set $\mathcal{P}_k$ of real polynomials of degree at most `k` normalized to `1`
at the largest adjacency eigenvalue and nonnegative on all remaining adjacency eigenvalues. -/
noncomputable def kMinorPolySet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Set ℝ[X] :=
  {f : ℝ[X] | f.natDegree ≤ k ∧
    f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) = 1 ∧
    ∀ i : Fin (Fintype.card V), 0 < i.val →
      0 ≤ f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i)}

/-- Definitional unfolding of `kMinorPolySet`. -/
theorem kMinorPolySet_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    kMinorPolySet G k =
      {f : ℝ[X] | f.natDegree ≤ k ∧
        f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) =
          1 ∧
        ∀ i : Fin (Fintype.card V), 0 < i.val →
          0 ≤ f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i)} :=
  rfl

/-- Membership characterization for `kMinorPolySet`. -/
@[simp, grind =]
theorem mem_kMinorPolySet_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : ℝ[X]} :
    f ∈ kMinorPolySet G k ↔
      f.natDegree ≤ k ∧
      f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) = 1 ∧
      ∀ i : Fin (Fintype.card V), 0 < i.val →
        0 ≤ f.eval ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i) :=
  Iff.rfl

/-- A polynomial `f : ℝ[X]` is a *$k$-minor polynomial* of `G` if `f ∈ kMinorPolySet G k` and `f`
minimizes `(Polynomial.aeval (G.adjMatrix ℝ) f).trace` over `kMinorPolySet G k`. -/
def IsKMinorPoly {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : ℝ[X]) : Prop :=
  f ∈ kMinorPolySet G k ∧
    ∀ g ∈ kMinorPolySet G k,
      (Polynomial.aeval (G.adjMatrix ℝ) f).trace ≤
        (Polynomial.aeval (G.adjMatrix ℝ) g).trace

/-- Definitional unfolding of `IsKMinorPoly`. -/
theorem isKMinorPoly_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : ℝ[X]) :
    IsKMinorPoly G k f =
      (f ∈ kMinorPolySet G k ∧
        ∀ g ∈ kMinorPolySet G k,
          (Polynomial.aeval (G.adjMatrix ℝ) f).trace ≤
            (Polynomial.aeval (G.adjMatrix ℝ) g).trace) :=
  rfl

/-- Characterization of `IsKMinorPoly`. -/
@[simp, grind =]
theorem isKMinorPoly_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : ℝ[X]} :
    IsKMinorPoly G k f ↔
      f ∈ kMinorPolySet G k ∧
        ∀ g ∈ kMinorPolySet G k,
          (Polynomial.aeval (G.adjMatrix ℝ) f).trace ≤
            (Polynomial.aeval (G.adjMatrix ℝ) g).trace :=
  Iff.rfl

private lemma trace_aeval_eq_sum_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).trace =
      ∑ i : Fin (Fintype.card V), p.eval (hA.eigenvalues₀ i) := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU_left : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_right : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hpow : ∀ m : ℕ, A ^ m = U * D ^ m * star U := by
    intro m
    induction m with
    | zero => simp [hU_right]
    | succ m ih =>
      calc A ^ (m + 1)
        _ = A ^ m * A := pow_succ A m
        _ = (U * D ^ m * star U) * (U * D * star U) := by rw [ih, hspec]
        _ = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * star U := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D ^ (m + 1) * star U := by rw [← pow_succ]
  have hpow_tr : ∀ m : ℕ, (A ^ m).trace = ∑ v : V, hA.eigenvalues v ^ m := fun m ↦ by
    rw [hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
    simp [D, Matrix.diagonal_pow, Matrix.trace]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Matrix.trace_sum]
  calc ∑ j ∈ Finset.range (p.natDegree + 1),
        (Polynomial.aeval A (Polynomial.C (p.coeff j) * Polynomial.X ^ j)).trace
    _ = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (A ^ j).trace := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * ∑ v : V, hA.eigenvalues v ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hpow_tr j]
    _ = ∑ v : V, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * hA.eigenvalues v ^ j := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ v : V, p.eval (hA.eigenvalues v) :=
      Finset.sum_congr rfl fun v _ ↦ (p.eval_eq_sum_range (hA.eigenvalues v)).symm
    _ = ∑ i : Fin (Fintype.card V), p.eval (hA.eigenvalues₀ i) := by
      let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
      exact e.sum_comp fun i ↦ p.eval (hA.eigenvalues₀ i)

/-- Every nonempty finite simple graph admits a $k$-minor polynomial for every
`k : ℕ`. -/
theorem exists_isKMinorPoly {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ f : ℝ[X], IsKMinorPoly G k f := by
  let n : ℕ := Fintype.card V
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let ev : Fin n → ℝ := hA.eigenvalues₀
  let polyOfVec : (Fin (k + 1) → ℝ) → ℝ[X] := fun c ↦
    ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hpoly_deg : ∀ c : Fin (k + 1) → ℝ, (polyOfVec c).natDegree ≤ k := fun c ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le j.val).trans (Nat.lt_succ_iff.mp j.isLt))
  have hvec_of_poly : ∀ g : ℝ[X], g.natDegree ≤ k →
      ∃ c : Fin (k + 1) → ℝ, polyOfVec c = g := fun g hg ↦ by
    refine ⟨fun j ↦ g.coeff j.val, ?_⟩
    dsimp only [polyOfVec]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (g.coeff j) * Polynomial.X ^ j) (k + 1),
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hg))]
    · exact g.as_sum_range_C_mul_X_pow.symm
    · intro j _ hj2
      have hgt : g.natDegree < j := by rw [Finset.mem_range] at hj2; omega
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp le_rfl j hgt, map_zero, zero_mul]
  let Φ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i ↦ (polyOfVec c).eval (ev i)
      map_add' := fun c₁ c₂ ↦ by
        ext i
        have hadd : polyOfVec (c₁ + c₂) = polyOfVec c₁ + polyOfVec c₂ := by
          simp only [polyOfVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        simp only [Pi.add_apply]
        rw [hadd, Polynomial.eval_add]
      map_smul' := fun a c ↦ by
        ext i
        have hsmul : polyOfVec (a • c) = a • polyOfVec c := by
          simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul,
            Finset.mul_sum, mul_assoc]
        rw [hsmul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul] }
  let sumLin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n, v i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
  have hS_cont : Continuous sumLin := sumLin.continuous_of_finiteDimensional
  let W : Submodule ℝ (Fin n → ℝ) := LinearMap.range Φ
  let i₀ : Fin n := ⟨0, Fintype.card_pos⟩
  let K : Set (Fin n → ℝ) :=
    {v : Fin n → ℝ | v ∈ W ∧ v i₀ = 1 ∧ (∀ i : Fin n, 0 < i.val → 0 ≤ v i) ∧
      ∑ i : Fin n, v i ≤ (n : ℝ)}
  have hv1_mem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ K := by
    refine ⟨?_, rfl, fun _ _ ↦ zero_le_one, by simp⟩
    obtain ⟨c, hc⟩ := hvec_of_poly (1 : ℝ[X]) (by simp)
    exact ⟨c, funext fun i ↦ by simp [Φ, hc]⟩
  have hK_closed : IsClosed K := by
    have hpos : IsClosed {v : Fin n → ℝ | ∀ i : Fin n, 0 < i.val → 0 ≤ v i} := by
      have heq : {v : Fin n → ℝ | ∀ i : Fin n, 0 < i.val → 0 ≤ v i} =
          ⋂ i : {i : Fin n // 0 < i.val}, {v : Fin n → ℝ | 0 ≤ v i.1} := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i.1)
    exact W.isClosed_of_finiteDimensional.inter
      ((isClosed_eq (continuous_apply i₀) continuous_const).inter
        (hpos.inter (isClosed_le hS_cont continuous_const)))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(n : ℝ), fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
    intro i
    have hv_nn : ∀ j : Fin n, 0 ≤ v j := fun j ↦ by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj : j = i₀ := Fin.ext hj0
        rw [hj, hv.2.1]; exact zero_le_one
      · exact hv.2.2.1 j hjpos
    rw [Real.norm_of_nonneg (hv_nn i)]
    exact (Finset.single_le_sum (fun j _ ↦ hv_nn j) (Finset.mem_univ i)).trans hv.2.2.2
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      ⟨_, hv1_mem⟩ hS_cont.continuousOn
  obtain ⟨cmin, hcmin⟩ := hvmin_mem.1
  let f : ℝ[X] := polyOfVec cmin
  have hf_eval : ∀ i : Fin n, f.eval (ev i) = vmin i := fun i ↦ congrFun hcmin i
  refine ⟨f, ⟨hpoly_deg cmin, by rw [hf_eval i₀, hvmin_mem.2.1],
    fun i hi ↦ by rw [hf_eval i]; exact hvmin_mem.2.2.1 i hi⟩, fun g hg ↦ ?_⟩
  rw [trace_aeval_eq_sum_eigenvalues₀ hA f, trace_aeval_eq_sum_eigenvalues₀ hA g]
  have hf_sum : (∑ i : Fin n, f.eval (ev i)) = ∑ i : Fin n, vmin i :=
    Finset.sum_congr rfl fun i _ ↦ hf_eval i
  rw [hf_sum]
  by_cases hsum_le : ∑ i : Fin n, g.eval (ev i) ≤ (n : ℝ)
  · obtain ⟨cg, hcg⟩ := hvec_of_poly g hg.1
    exact hvmin_min ⟨⟨cg, funext fun i ↦ by simp [Φ, hcg]; rfl⟩, hg.2.1, hg.2.2, hsum_le⟩
  · exact hvmin_mem.2.2.2.trans (le_of_not_ge hsum_le)

/-- If `G` is both `d`-regular and `k`-partially walk-regular, then `(G.distIndepNum k : ℝ)` is
at most the trace of `Polynomial.aeval (G.adjMatrix ℝ) f` for any `k`-minor polynomial `f`. -/
theorem distIndepNum_le_trace_kMinorPoly_of_isPartiallyWalkRegular_of_isRegular {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {k : ℕ} (hwalk : IsPartiallyWalkRegular G k) {f : ℝ[X]}
    (hf : IsKMinorPoly G k f) :
    (G.distIndepNum k : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace := by
  have hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hlam0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (d : ℝ) :=
    eigenvalues₀_zero_eq_degree_of_isRegularOfDegree hreg
  have hf_d : f.eval (d : ℝ) = 1 := by rw [← hlam0]; exact hf.1.2.1
  have hf_psd : (Polynomial.aeval (G.adjMatrix ℝ) f).PosSemidef := by
    refine aeval_posSemidef_of_forall_eigenvalues_nonneg hA f fun i ↦ ?_
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
      rw [hi, hf.1.2.1]; exact zero_le_one
    · exact hf.1.2.2 i hipos
  have hbound := distIndepNum_le_of_rowSum_aeval (adjMatrix_mem_symmAdjSupportMatrixSet G)
    (adjMatrix_mulVec_one_of_isRegular hreg) hf.1.1 hf_psd (by rw [hf_d]; exact zero_lt_one)
  rw [hf_d, div_one] at hbound
  have hpow_const : ∀ l ≤ k, ∃ c : ℝ, ∀ u : V, (G.adjMatrix ℝ ^ l) u u = c :=
    (isPartiallyWalkRegular_iff_adjMatrix_pow_diag G k).mp hwalk
  choose c hc using hpow_const
  let diagVal : ℝ :=
    ∑ j ∈ Finset.range (f.natDegree + 1), if hj : j ≤ k then f.coeff j * c j hj else 0
  have hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) f) u u = diagVal := fun u ↦ by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hf.1.1
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
      hc j hjk]
    split_ifs
    rfl
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) f) u u) = diagVal := by
    simp_rw [hdiag]; exact Finset.sup'_const Finset.univ_nonempty diagVal
  have htr : (Polynomial.aeval (G.adjMatrix ℝ) f).trace = (Fintype.card V : ℝ) * diagVal := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [hsup, ← htr] at hbound

private lemma isPartiallyWalkRegular_of_isRegular_of_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {k : ℕ} (hk : k ≤ 2) :
    IsPartiallyWalkRegular G k := by
  rw [isPartiallyWalkRegular_iff_adjMatrix_pow_diag]
  intro l hl
  have hl2 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl2 with rfl | rfl | rfl
  · exact ⟨1, fun u ↦ by simp⟩
  · exact ⟨0, fun u ↦ by simp⟩
  · refine ⟨(d : ℝ), fun u ↦ ?_⟩
    rw [sq, G.adjMatrix_mul_self_apply_self, hreg.degree_eq u]

/-- For any `d`-regular graph `G` on a nonempty finite vertex set and any `k ≤ 2`,
`(G.distIndepNum k : ℝ)` is at most the trace of `Polynomial.aeval (G.adjMatrix ℝ) f` for any
`k`-minor polynomial `f`. -/
theorem distIndepNum_le_trace_kMinorPoly_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {k : ℕ} (hk : k ≤ 2) {f : ℝ[X]}
    (hf : IsKMinorPoly G k f) :
    (G.distIndepNum k : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace :=
  distIndepNum_le_trace_kMinorPoly_of_isPartiallyWalkRegular_of_isRegular hreg
    (isPartiallyWalkRegular_of_isRegular_of_le_two hreg hk) hf

/-- For any $k$-partially walk-regular graph `G` with `2 ≤ k` on a nonempty finite vertex set,
`(G.distIndepNum k : ℝ)` is at most the trace of `Polynomial.aeval (G.adjMatrix ℝ) f` for any
`k`-minor polynomial `f`. -/
theorem distIndepNum_le_trace_kMinorPoly_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hwalk : IsPartiallyWalkRegular G k) {f : ℝ[X]} (hf : IsKMinorPoly G k f) :
    (G.distIndepNum k : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace := by
  obtain ⟨d, hd⟩ := hwalk 2 hk
  have hreg : G.IsRegularOfDegree d := by
    intro u
    have h2 : ((G.adjMatrix ℝ ^ 2) u u) = (d : ℝ) := by
      rw [adjMatrix_pow_diag_eq_card_walk, hd u]
    rw [sq, G.adjMatrix_mul_self_apply_self] at h2
    exact_mod_cast h2
  exact distIndepNum_le_trace_kMinorPoly_of_isPartiallyWalkRegular_of_isRegular hreg hwalk hf

/-- On any nonempty finite vertex set, for any `0`-minor polynomial `f` of `G`,
`(G.distIndepNum 0 : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace`. -/
theorem distIndepNum_le_trace_kMinorPoly_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {f : ℝ[X]}
    (hf : IsKMinorPoly G 0 f) :
    (G.distIndepNum 0 : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace := by
  have hdeg0 : f.natDegree = 0 := Nat.le_zero.mp hf.1.1
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  have hc1 : c = 1 := by simpa using hf.1.2.1
  subst hc1
  simp

/-- The $5$-vertex star graph $K_{1,4}$ on `Fin 5` with center `0`. -/
def starFive : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- Definitional unfolding of `starFive`. -/
theorem starFive_def :
    starFive =
      { Adj := fun u v : Fin 5 ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ } :=
  rfl

/-- Adjacency characterization for `starFive`. -/
@[simp, grind =]
theorem starFive_adj {u v : Fin 5} :
    starFive.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) :=
  Iff.rfl

/-- Decidable adjacency instance for `starFive`. -/
instance instDecidableRelStarFiveAdj : DecidableRel starFive.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- Counterexample at `k = 1` to the unguarded $k$-partially walk-regular trace bound: `starFive`
($K_{1,4}$) is connected and `1`-partially walk-regular, its `1`-minor polynomial is
`f = (1 / 4 : ℝ) • Polynomial.X + Polynomial.C (1 / 2)` with trace `5 / 2`, yet
`starFive.distIndepNum 1 = 4`. -/
theorem not_kMinorPoly_bound_at_one_starFive :
    let f : ℝ[X] := (1 / 4 : ℝ) • Polynomial.X + Polynomial.C (1 / 2)
    starFive.Connected ∧
      IsPartiallyWalkRegular starFive 1 ∧
      IsKMinorPoly starFive 1 f ∧
      (Polynomial.aeval (starFive.adjMatrix ℝ) f).trace = 5 / 2 ∧
      starFive.distIndepNum 1 = 4 ∧
      ¬ ((starFive.distIndepNum 1 : ℝ) ≤ (Polynomial.aeval (starFive.adjMatrix ℝ) f).trace) := by
  intro f
  have hconn : starFive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      exact SimpleGraph.Reachable.refl 0
    · exact (starFive_adj.mpr (Or.inl ⟨rfl, hv⟩)).reachable
  have hwalk : IsPartiallyWalkRegular starFive 1 := by
    rw [isPartiallyWalkRegular_iff_adjMatrix_pow_diag]
    intro l hl
    have hl1 : l = 0 ∨ l = 1 := by omega
    rcases hl1 with rfl | rfl
    · exact ⟨1, fun u ↦ by simp⟩
    · exact ⟨0, fun u ↦ by simp⟩
  let A : Matrix (Fin 5) (Fin 5) ℝ := starFive.adjMatrix ℝ
  let hA := (starFive.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hquad_bounds : ∀ x : Fin 5 → ℝ,
      x ⬝ᵥ (A *ᵥ x) ≤ 2 * (x ⬝ᵥ x) ∧ -(2 * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x
    have hAx : x ⬝ᵥ (A *ᵥ x) = 2 * x 0 * (x 1 + x 2 + x 3 + x 4) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, SimpleGraph.adjMatrix_apply, A,
        starFive_adj]
      norm_num; ring
    have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_five, sq]
    rw [hAx, hxx]
    exact ⟨by nlinarith [sq_nonneg (x 0 - 2 * x 1), sq_nonneg (x 0 - 2 * x 2),
        sq_nonneg (x 0 - 2 * x 3), sq_nonneg (x 0 - 2 * x 4)],
      by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0 + 2 * x 2),
        sq_nonneg (x 0 + 2 * x 3), sq_nonneg (x 0 + 2 * x 4)]⟩
  have heig_bounds : ∀ i : Fin (Fintype.card (Fin 5)),
      -2 ≤ hA.eigenvalues₀ i ∧ hA.eigenvalues₀ i ≤ 2 := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 5)))
    let w : Fin 5 → ℝ := ⇑(hA.eigenvectorBasis (e i))
    have hw1 : w ⬝ᵥ w = 1 := by
      have hnorm := hA.eigenvectorBasis.orthonormal.1 (e i)
      rw [EuclideanSpace.norm_eq] at hnorm
      have hsq := congrArg (· ^ 2) hnorm
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hsq
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [w, dotProduct, sq] using hsq
    have hAw : A *ᵥ w = hA.eigenvalues₀ i • w := by
      simpa [w, Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e i)
    have hray : w ⬝ᵥ (A *ᵥ w) = hA.eigenvalues₀ i := by
      rw [hAw, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    have ⟨hub, hlb⟩ := hquad_bounds w
    rw [hray, hw1, mul_one] at hub hlb
    exact ⟨by linarith, hub⟩
  have heig_of_vec : ∀ (v : Fin 5 → ℝ) (lam : ℝ), v ≠ 0 → A *ᵥ v = lam • v →
      ∃ j : Fin (Fintype.card (Fin 5)), hA.eigenvalues₀ j = lam := fun v lam hv hAv ↦ by
    have hmem : lam ∈ spectrum ℝ A := by
      rw [← Matrix.spectrum_toLin']
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_genEigenspace_one.mpr hAv, hv⟩ |>.mem_spectrum
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨u, hu⟩ := hmem
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 5)))
    exact ⟨e.symm u, hu⟩
  have heig0 : hA.eigenvalues₀ 0 = 2 := by
    let v₁ : Fin 5 → ℝ := ![2, 1, 1, 1, 1]
    obtain ⟨j, hj⟩ := heig_of_vec v₁ 2
      (fun h0 ↦ by have h := congrFun h0 0; norm_num [v₁] at h)
      (by
        ext u
        fin_cases u <;> simp [A, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        norm_num)
    exact le_antisymm (heig_bounds 0).2 (hj ▸ hA.eigenvalues₀_antitone (Fin.zero_le j))
  have heig4 : hA.eigenvalues₀ 4 = -2 := by
    let v₂ : Fin 5 → ℝ := ![2, -1, -1, -1, -1]
    obtain ⟨j, hj⟩ := heig_of_vec v₂ (-2)
      (fun h0 ↦ by have h := congrFun h0 0; norm_num [v₂] at h)
      (by
        ext u
        fin_cases u <;> simp [A, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        norm_num)
    exact le_antisymm (hj ▸ hA.eigenvalues₀_antitone (Fin.le_last j)) (heig_bounds 4).1
  have hf_deg : f.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_smul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hf_mem : f ∈ kMinorPolySet starFive 1 := by
    refine ⟨hf_deg, ?_, fun i _ ↦ ?_⟩
    · change f.eval (hA.eigenvalues₀ 0) = 1; rw [heig0]; simp [f]; norm_num
    · change 0 ≤ f.eval (hA.eigenvalues₀ i)
      simp only [f, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_X, Polynomial.eval_C,
        smul_eq_mul]
      linarith [(heig_bounds i).1]
  have hf_tr : (Polynomial.aeval A f).trace = 5 / 2 := by
    simp [f, A, starFive.trace_adjMatrix ℝ, Algebra.algebraMap_eq_smul_one]; norm_num
  have hf_min : IsKMinorPoly starFive 1 f := by
    refine ⟨hf_mem, fun g hg ↦ ?_⟩
    rw [hf_tr]
    have hg_eq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X := by
      ext m
      rcases m with _ | _ | m <;> [simp; simp;
        (rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.1 (by simp))]; simp)]
    have hg0 : g.eval 2 = 1 := by
      have h := hg.2.1; change g.eval (hA.eigenvalues₀ 0) = 1 at h; rwa [heig0] at h
    have hg4 : 0 ≤ g.eval (-2) := by
      have h := hg.2.2 4 (by decide); change 0 ≤ g.eval (hA.eigenvalues₀ 4) at h; rwa [heig4] at h
    rw [hg_eq] at hg0 hg4 ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hg0 hg4
    have hc0 : 1 / 2 ≤ g.coeff 0 := by linarith
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, starFive.trace_adjMatrix ℝ, mul_zero, add_zero, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hind : starFive.distIndepNum 1 = 4 := by
    rw [SimpleGraph.distIndepNum_one]
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := starFive.exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      by_cases h0 : (0 : Fin 5) ∈ S
      · have hsub : S ⊆ ({0} : Finset (Fin 5)) := fun u hu ↦ by
          rw [Finset.mem_singleton]
          by_contra hu0
          exact hS.isIndepSet (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr hu) (Ne.symm hu0)
            (starFive_adj.mpr (Or.inl ⟨rfl, hu0⟩))
        exact (Finset.card_le_card hsub).trans (by decide)
      · exact (Finset.card_le_card (fun u hu ↦
          Finset.mem_erase.mpr ⟨fun (h : u = 0) ↦ h0 (h ▸ hu), Finset.mem_univ u⟩)).trans
          (by decide)
    · let S : Finset (Fin 5) := {1, 2, 3, 4}
      have hS : starFive.IsIndepSet (S : Set (Fin 5)) := by
        intro u hu v hv _ hadj
        have hu0 : u ≠ 0 := by fin_cases u <;> simp [S] at hu ⊢
        have hv0 : v ≠ 0 := by fin_cases v <;> simp [S] at hv ⊢
        rcases starFive_adj.mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hu0 rfl; exact hv0 rfl]
      simpa [S] using hS.card_le_indepNum
  refine ⟨hconn, hwalk, hf_min, hf_tr, hind, ?_⟩
  rw [hf_tr, hind]; norm_num

private def counterRegAdjBool (u v : Fin 12) : Bool :=
  (u == 0 && (v == 2 || v == 8 || v == 10)) || (u == 1 && (v == 4 || v == 5 || v == 6)) ||
  (u == 2 && (v == 0 || v == 3 || v == 10)) || (u == 3 && (v == 2 || v == 4 || v == 7)) ||
  (u == 4 && (v == 1 || v == 3 || v == 8)) || (u == 5 && (v == 1 || v == 6 || v == 7)) ||
  (u == 6 && (v == 1 || v == 5 || v == 9)) || (u == 7 && (v == 3 || v == 5 || v == 11)) ||
  (u == 8 && (v == 0 || v == 4 || v == 9)) || (u == 9 && (v == 6 || v == 8 || v == 11)) ||
  (u == 10 && (v == 0 || v == 2 || v == 11)) || (u == 11 && (v == 7 || v == 9 || v == 10))

private lemma counterRegAdjBool_symm : ∀ u v : Fin 12,
    counterRegAdjBool u v = counterRegAdjBool v u := by decide

private lemma counterRegAdjBool_loopless : ∀ u : Fin 12, counterRegAdjBool u u = false := by decide

private def counterRegGraph : SimpleGraph (Fin 12) where
  Adj u v := counterRegAdjBool u v = true
  symm := ⟨fun u v h ↦ (counterRegAdjBool_symm u v).symm.trans h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true ((counterRegAdjBool_loopless u).symm.trans h)⟩

private instance : DecidableRel counterRegGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (counterRegAdjBool u v = true))

private def stepMulVec (v : Fin 12 → ℤ) : Fin 12 → ℤ :=
  ![v 2 + v 8 + v 10, v 4 + v 5 + v 6, v 0 + v 3 + v 10, v 2 + v 4 + v 7,
    v 1 + v 3 + v 8, v 1 + v 6 + v 7, v 1 + v 5 + v 9, v 3 + v 5 + v 11,
    v 0 + v 4 + v 9, v 6 + v 8 + v 11, v 0 + v 2 + v 11, v 7 + v 9 + v 10]

private lemma stepMulVec_eq (v : Fin 12 → ℤ) :
    counterRegGraph.adjMatrix ℤ *ᵥ v = stepMulVec v := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [SimpleGraph.adjMatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;>
    simp [counterRegGraph, counterRegAdjBool, stepMulVec] <;>
    ring

private lemma stepMulVec_pow2_apply (j i : Fin 12) :
    (counterRegGraph.adjMatrix ℤ ^ 2) i j =
      stepMulVec (stepMulVec (Pi.single j (1 : ℤ))) i := by
  have h2 := congrFun (stepMulVec_eq (stepMulVec (Pi.single j (1 : ℤ)))) i
  conv_lhs at h2 =>
    rw [← stepMulVec_eq (Pi.single j (1 : ℤ)), Matrix.mulVec_mulVec, ← sq,
      Matrix.mulVec_single_one, Matrix.col_apply]
  exact h2

private lemma stepMulVec_pow3_apply (j i : Fin 12) :
    (counterRegGraph.adjMatrix ℤ ^ 3) i j =
      stepMulVec (stepMulVec (stepMulVec (Pi.single j (1 : ℤ)))) i := by
  have h3 := congrFun (stepMulVec_eq (stepMulVec (stepMulVec (Pi.single j (1 : ℤ))))) i
  conv_lhs at h3 =>
    rw [← stepMulVec_eq (stepMulVec (Pi.single j (1 : ℤ))),
      ← stepMulVec_eq (Pi.single j (1 : ℤ)), Matrix.mulVec_mulVec, ← sq,
      Matrix.mulVec_mulVec, ← pow_succ, Matrix.mulVec_single_one, Matrix.col_apply]
  exact h3

private lemma counterReg_annihilating_basis (j : Fin 12) :
    let f1 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec w + 2 • w
    let f2 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec w
    let f3 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec w - w
    let f4 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec (stepMulVec w) - 2 • w
    let f5 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec (stepMulVec w) - 5 • w
    let f6 : (Fin 12 → ℤ) → (Fin 12 → ℤ) := fun w ↦ stepMulVec w - 3 • w
    f6 (f5 (f4 (f3 (f2 (f1 (Pi.single j 1)))))) = 0 := by
  fin_cases j <;> decide

/-- Counterexample at `k = 3` showing that regularity alone (without $k$-partial walk-regularity
or `k ≤ 2`) does not imply `(G.distIndepNum k : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace`:
there exists a `3`-regular graph on `Fin 12` with `G.distIndepNum 3 ≥ 2` while every `3`-minor
polynomial has trace at most `29 / 15 < 2`. -/
theorem not_kMinorPoly_bound_of_isRegular_at_three :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧
      ∀ f : ℝ[X], IsKMinorPoly G 3 f →
        ¬ ((G.distIndepNum 3 : ℝ) ≤ (Polynomial.aeval (G.adjMatrix ℝ) f).trace) := by
  refine ⟨counterRegGraph, inferInstance, ?_, fun f hf hle ↦ ?_⟩
  · intro u; fin_cases u <;> decide
  · let Aint : Matrix (Fin 12) (Fin 12) ℤ := counterRegGraph.adjMatrix ℤ
    let A : Matrix (Fin 12) (Fin 12) ℝ := counterRegGraph.adjMatrix ℝ
    let hA := (counterRegGraph.isSymm_adjMatrix (α := ℝ)).isHermitian
    have hA_map : Aint.map (Int.castRingHom ℝ) = A := by ext u v; simp [Aint, A]
    let mkLin1 : ℝ → (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) := fun a ↦
      { toFun := fun x ↦ A *ᵥ x + a • x
        map_add' := fun x y ↦ by rw [Matrix.mulVec_add, smul_add]; abel
        map_smul' := fun c x ↦ by rw [Matrix.mulVec_smul, smul_add, smul_comm a c x]; rfl }
    let mkLin2 : ℝ → (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) := fun a ↦
      { toFun := fun x ↦ A *ᵥ (A *ᵥ x) - a • x
        map_add' := fun x y ↦ by rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add]; abel
        map_smul' := fun c x ↦ by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub, smul_comm a c x]; rfl }
    have hAnn : ∀ w : Fin 12 → ℝ,
        (mkLin1 (-3)) ((mkLin2 5) ((mkLin2 2) ((mkLin1 (-1))
          (Matrix.mulVecLin A ((mkLin1 2) w))))) = 0 := by
      intro w
      set T1 := mkLin1 2; set T2 := Matrix.mulVecLin A; set T3 := mkLin1 (-1)
      set T4 := mkLin2 2; set T5 := mkLin2 5; set T6 := mkLin1 (-3)
      have hbasis : ∀ j : Fin 12, T6 (T5 (T4 (T3 (T2 (T1 (Pi.single j 1)))))) = 0 := fun j ↦ by
        have hcast : ∀ (u : Fin 12 → ℤ),
            A *ᵥ (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec u i : ℤ) : ℝ) := fun u ↦ by
          rw [← stepMulVec_eq]; ext i
          simp only [Matrix.mulVec, dotProduct, ← hA_map, Matrix.map_apply, eq_intCast]
          push_cast; rfl
        have hstep : ∀ (u : Fin 12 → ℤ),
            (T1 (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec u + 2 • u) i : ℝ)) ∧
            (T2 (fun i ↦ (u i : ℝ)) = fun i ↦ (stepMulVec u i : ℝ)) ∧
            (T3 (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec u - u) i : ℝ)) ∧
            (T4 (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec (stepMulVec u) - 2 • u) i : ℝ)) ∧
            (T5 (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec (stepMulVec u) - 5 • u) i : ℝ)) ∧
            (T6 (fun i ↦ (u i : ℝ)) = fun i ↦ ((stepMulVec u - 3 • u) i : ℝ)) := fun u ↦ by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [T1, T2, T3, T4, T5, T6, mkLin1, mkLin2, Matrix.mulVecLin_apply,
              LinearMap.coe_mk, AddHom.coe_mk, hcast]
          all_goals (ext i; simp [sub_eq_add_neg])
        have hs : (Pi.single j (1 : ℝ) : Fin 12 → ℝ) =
            fun i ↦ ((Pi.single j 1 : Fin 12 → ℤ) i : ℝ) := by ext i; simp [Pi.single_apply]
        rw [hs, (hstep _).1, (hstep _).2.1, (hstep _).2.2.1, (hstep _).2.2.2.1,
          (hstep _).2.2.2.2.1, (hstep _).2.2.2.2.2]
        ext i
        have hzi := congrFun (counterReg_annihilating_basis j) i
        dsimp only at hzi
        simpa only [Pi.zero_apply, Int.cast_zero] using congrArg (Int.cast (R := ℝ)) hzi
      let F := T6.comp (T5.comp (T4.comp (T3.comp (T2.comp T1))))
      change F w = 0
      conv_lhs =>
        rw [show w = ∑ j : Fin 12, w j • (Pi.single j (1 : ℝ) : Fin 12 → ℝ) by
          ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply], map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, show F (Pi.single j 1) = 0 from hbasis j, smul_zero]
    have heig_root : ∀ i : Fin (Fintype.card (Fin 12)),
        let lam := hA.eigenvalues₀ i
        (lam - 3) * (lam ^ 2 - 5) * (lam ^ 2 - 2) * (lam - 1) * lam * (lam + 2) = 0 := by
      intro i lam
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 12)))
      let w : Fin 12 → ℝ := ⇑(hA.eigenvectorBasis (e i))
      have hw_ne : w ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero (e i))
      have hAw : A *ᵥ w = lam • w := by
        simpa [w, lam, Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e i)
      have hA2w : A *ᵥ (A *ᵥ w) = lam ^ 2 • w := by
        rw [hAw, Matrix.mulVec_smul, hAw, smul_smul, sq]
      have h0 := hAnn w
      dsimp only [mkLin1, mkLin2, Matrix.mulVecLin_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have h1 : A *ᵥ w + (2 : ℝ) • w = (lam + 2) • w := by rw [hAw]; module
      have h3 : A *ᵥ w + (-1 : ℝ) • w = (lam - 1) • w := by rw [hAw]; module
      have h4 : A *ᵥ (A *ᵥ w) - (2 : ℝ) • w = (lam ^ 2 - 2) • w := by rw [hA2w]; module
      have h5 : A *ᵥ (A *ᵥ w) - (5 : ℝ) • w = (lam ^ 2 - 5) • w := by rw [hA2w]; module
      have h6 : A *ᵥ w + (-3 : ℝ) • w = (lam - 3) • w := by rw [hAw]; module
      rw [h1, Matrix.mulVec_smul, hAw, smul_smul] at h0
      rw [Matrix.mulVec_smul, smul_comm (-1 : ℝ) _ w, ← smul_add, h3, smul_smul] at h0
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm (2 : ℝ) _ w, ← smul_sub, h4,
        smul_smul] at h0
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm (5 : ℝ) _ w, ← smul_sub, h5,
        smul_smul] at h0
      rw [Matrix.mulVec_smul, smul_comm (-3 : ℝ) _ w, ← smul_add, h6, smul_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_right hw_ne |> fun h ↦ by linear_combination h
    let g : ℝ[X] := Polynomial.C (1 / 100 : ℝ) + Polynomial.C (-7 / 100 : ℝ) * Polynomial.X +
      Polynomial.C (1 / 25 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (7 / 225 : ℝ) * Polynomial.X ^ 3
    have hg_deg : g.natDegree ≤ 3 := (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hlam0 : hA.eigenvalues₀ 0 = 3 :=
      eigenvalues₀_zero_eq_degree_of_isRegularOfDegree (G := counterRegGraph) (d := 3)
        fun u ↦ by fin_cases u <;> decide
    have hg0 : g.eval (hA.eigenvalues₀ 0) = 1 := by rw [hlam0]; simp [g]; norm_num
    have hg_nonneg : ∀ i : Fin 12, 0 < i.val → 0 ≤ g.eval (hA.eigenvalues₀ i) := by
      intro i _
      set lam : ℝ := hA.eigenvalues₀ i
      have hrt := heig_root i
      change (lam - 3) * (lam ^ 2 - 5) * (lam ^ 2 - 2) * (lam - 1) * lam * (lam + 2) = 0 at hrt
      simp only [mul_eq_zero] at hrt
      rw [show g.eval lam =
        1 / 100 + (-7 / 100) * lam + (1 / 25) * lam ^ 2 + (7 / 225) * lam ^ 3 by simp [g]]
      rcases hrt with (((((h3 | h5) | h2) | h1) | h0) | hm2)
      · rw [sub_eq_zero.mp h3]; norm_num
      · have hsq : lam ^ 2 = 5 := sub_eq_zero.mp h5
        rw [hsq, show lam ^ 3 = 5 * lam by linear_combination lam * hsq]
        nlinarith [sq_nonneg (189 + 77 * lam)]
      · have hsq : lam ^ 2 = 2 := sub_eq_zero.mp h2
        rw [hsq, show lam ^ 3 = 2 * lam by linear_combination lam * hsq]
        nlinarith [sq_nonneg (81 - 7 * lam)]
      · rw [sub_eq_zero.mp h1]; norm_num
      · rw [h0]; norm_num
      · rw [add_eq_zero_iff_eq_neg.mp hm2]; norm_num
    have hg_tr : (Polynomial.aeval A g).trace = 29 / 15 := by
      have htr1 : A.trace = 0 := counterRegGraph.trace_adjMatrix ℝ
      have htr2 : (A ^ 2).trace = 36 := by
        have h2 : (∑ j : Fin 12, stepMulVec (stepMulVec (Pi.single j 1)) j) = 36 := by decide
        have hA2_map : (Aint ^ 2).map (Int.castRingHom ℝ) = A ^ 2 := by rw [Matrix.map_pow, hA_map]
        calc (A ^ 2).trace
          _ = ∑ j : Fin 12, ((Aint ^ 2) j j : ℝ) := by
            simp only [Matrix.trace, Matrix.diag_apply, ← hA2_map, Matrix.map_apply, eq_intCast]
          _ = ((∑ j : Fin 12, stepMulVec (stepMulVec (Pi.single j 1)) j : ℤ) : ℝ) := by
            dsimp only [Aint]; simp_rw [stepMulVec_pow2_apply]; push_cast; rfl
          _ = 36 := by exact_mod_cast h2
      have htr3 : (A ^ 3).trace = 12 := by
        have h3 : (∑ j : Fin 12,
            stepMulVec (stepMulVec (stepMulVec (Pi.single j 1))) j) = 12 := by decide
        have hA3_map : (Aint ^ 3).map (Int.castRingHom ℝ) = A ^ 3 := by rw [Matrix.map_pow, hA_map]
        calc (A ^ 3).trace
          _ = ∑ j : Fin 12, ((Aint ^ 3) j j : ℝ) := by
            simp only [Matrix.trace, Matrix.diag_apply, ← hA3_map, Matrix.map_apply, eq_intCast]
          _ = ((∑ j : Fin 12,
              stepMulVec (stepMulVec (stepMulVec (Pi.single j 1))) j : ℤ) : ℝ) := by
            dsimp only [Aint]; simp_rw [stepMulVec_pow3_apply]; push_cast; rfl
          _ = 12 := by exact_mod_cast h3
      simp only [g, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, htr1, htr2, htr3, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_ofNat]
      norm_num
    have htr_le : (Polynomial.aeval A f).trace ≤ 29 / 15 :=
      (hf.2 g ⟨hg_deg, hg0, hg_nonneg⟩).trans_eq hg_tr
    have hdist_gt : (3 : ℕ∞) < counterRegGraph.edist 0 5 := by
      by_contra! hle3
      obtain ⟨w, hw_len⟩ :=
        SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hle3)
      have hw_le : w.length ≤ 3 := by exact_mod_cast (hw_len ▸ hle3 : (w.length : ℕ∞) ≤ 3)
      have hpos_walk : 0 < (counterRegGraph.adjMatrix ℤ ^ w.length) 0 5 := by
        rw [counterRegGraph.adjMatrix_pow_apply_eq_card_walk (α := ℤ),
          SimpleGraph.card_set_walk_length_eq]
        exact_mod_cast Finset.card_pos.mpr ⟨w, SimpleGraph.mem_finsetWalkLength_iff.mpr rfl⟩
      have h05 : ∀ m ≤ 3, (counterRegGraph.adjMatrix ℤ ^ m) 0 5 = 0 := fun m hm ↦ by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
          [decide; decide; (rw [stepMulVec_pow2_apply]; decide);
            (rw [stepMulVec_pow3_apply]; decide)]
      have hzero := h05 w.length hw_le; omega
    have hind : 2 ≤ counterRegGraph.distIndepNum 3 := by
      have hS : counterRegGraph.IsDistIndepSet 3 (({0, 5} : Finset (Fin 12)) : Set (Fin 12)) := by
        rw [SimpleGraph.isDistIndepSet_iff]
        rintro u hu v hv huv
        rcases (by simpa using hu : u = 0 ∨ u = 5) with rfl | rfl <;>
          rcases (by simpa using hv : v = 0 ∨ v = 5) with rfl | rfl
        exacts [False.elim (huv rfl), hdist_gt,
          counterRegGraph.edist_comm (u := 5) (v := 0) ▸ hdist_gt, False.elim (huv rfl)]
      simpa using hS.card_le_distIndepNum
    linarith [show (2 : ℝ) ≤ counterRegGraph.distIndepNum 3 by exact_mod_cast hind]

/-! ### 4. Laplacian power bound and independent set specialization -/

/-- The average diagonal entry `|S|⁻¹ ∑_{u ∈ S} (L^k)_{uu}` of the `k`-th power of the real
combinatorial Laplacian `G.lapMatrix ℝ` over a vertex subset `S : Finset V`. -/
noncomputable def avgLaplacianPowDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ u ∈ S, (G.lapMatrix ℝ ^ k) u u

/-- Definitional unfolding of `avgLaplacianPowDiag`. -/
theorem avgLaplacianPowDiag_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    avgLaplacianPowDiag G k S = (S.card : ℝ)⁻¹ * ∑ u ∈ S, (G.lapMatrix ℝ ^ k) u u :=
  rfl

/-- Laplacian power upper bound on the cardinality of any $k$-independent set `S` (`1 ≤ k`) in
terms of the largest Laplacian eigenvalue `μ > 0` and `avgLaplacianPowDiag G k S`. -/
theorem card_le_laplacian_pow_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (hS : G.IsDistIndepSet k (S : Set V)) :
    let mu := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    0 < mu →
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (mu ^ k - avgLaplacianPowDiag G k S) / mu ^ k := by
  intro mu hmu
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.card_empty, CharP.cast_eq_zero, avgLaplacianPowDiag_def, inv_zero,
      Finset.sum_empty, mul_zero, sub_zero]
    rw [mul_div_cancel_right₀ _ (pow_pos hmu k).ne']
    exact Nat.cast_nonneg _
  · let L : Matrix V V ℝ := G.lapMatrix ℝ
    let M : Matrix V V ℝ := mu ^ k • (1 : Matrix V V ℝ) - L ^ k
    let x : V → ℝ := 1
    have hL_herm : L.IsHermitian := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    have hM_eq : M = Polynomial.aeval L (Polynomial.C (mu ^ k) - Polynomial.X ^ k) := by
      dsimp only [M]
      rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X]
    have hM_psd : M.PosSemidef := by
      rw [hM_eq]
      refine aeval_posSemidef_of_forall_eigenvalues_nonneg hL_herm _ fun i ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_nonneg]
      have h0 : 0 ≤ hL_herm.eigenvalues₀ i := by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
        have hmem : hL_herm.eigenvalues₀ i = hL_herm.eigenvalues (e i) := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        rw [hmem, hL_herm.eigenvalues_eq]
        simpa only [RCLike.re_to_real, star_trivial] using
          (G.posSemidef_lapMatrix (R := ℝ)).dotProduct_mulVec_nonneg
            ⇑(hL_herm.eigenvectorBasis (e i))
      exact pow_le_pow_left₀ h0 (hL_herm.eigenvalues₀_antitone (Fin.zero_le i)) k
    have hL_mem : L ∈ symmAdjSupportMatrixSet G := by
      rw [mem_symmAdjSupportMatrixSet_iff_adj]
      exact ⟨G.isSymm_lapMatrix ℝ, fun u v huv hadj ↦ by
        simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
          huv, hadj]⟩
    have hM_off : ∀ u v : V, (k : ℕ∞) < G.edist u v → M u v = 0 := fun u v huv ↦ by
      have hne : u ≠ v := by
        rintro rfl
        have h1_lt : (1 : ℕ∞) < G.edist u u := lt_of_le_of_lt (Nat.cast_le.mpr hk) huv
        simp at h1_lt
      have hLk0 : (L ^ k) u v = 0 := by
        simpa using aeval_eq_zero_of_mem_symmAdjSupportMatrixSet hL_mem (Polynomial.X ^ k : ℝ[X])
          (Polynomial.natDegree_X_pow_le k) huv
      simp [M, Matrix.one_apply_ne hne, hLk0]
    have hLk_one : (L ^ k) *ᵥ x = 0 := by
      cases k with
      | zero => omega
      | succ m =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ,
          Matrix.mulVec_zero]
    have hMx_eig : M *ᵥ x = (mu ^ k) • x := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLk_one, sub_zero]
    have hmu_pow_ne : (mu ^ k) ≠ 0 := (pow_pos hmu k).ne'
    have hx_range : x ∈ Set.range M.mulVec := ⟨(mu ^ k)⁻¹ • x,
      by rw [Matrix.mulVec_smul, hMx_eig, smul_smul, inv_mul_cancel₀ hmu_pow_ne, one_smul]⟩
    have hMx_mem : (M, x) ∈ distMatrixVectorPairSet G k :=
      ⟨hM_psd, hM_off, hx_range, fun _ ↦ one_ne_zero⟩
    have hdrazin : drazinInverse M *ᵥ x = (mu ^ k)⁻¹ • x :=
      drazinInverse_mulVec_of_mulVec_eq_smul hM_psd.isHermitian.isGroupInvertible
        hmu_pow_ne hMx_eig
    have hquad : x ⬝ᵥ (drazinInverse M *ᵥ x) = (Fintype.card V : ℝ) / mu ^ k := by
      rw [hdrazin, dotProduct_smul, smul_eq_mul]; simp [x, dotProduct, inv_mul_eq_div]
    have hdiag_sum :
        (∑ u ∈ S, M u u / (x u) ^ 2) = (S.card : ℝ) * (mu ^ k - avgLaplacianPowDiag G k S) := by
      have hS_ne0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
      simp only [x, Pi.one_apply, one_pow, div_one, M, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, avgLaplacianPowDiag_def, L]
      field_simp [hS_ne0]
    have hbound := sum_sq_card_le_of_mem_distMatrixVectorPairSet hMx_mem hS
    rw [hquad, hdiag_sum] at hbound
    have hmul : (S.card : ℝ) * (S.card : ℝ) ≤
        (S.card : ℝ) * ((Fintype.card V : ℝ) * (mu ^ k - avgLaplacianPowDiag G k S) / mu ^ k) :=
      calc (S.card : ℝ) * (S.card : ℝ)
        _ = (S.card : ℝ) ^ 2 := (sq _).symm
        _ ≤ ((Fintype.card V : ℝ) / mu ^ k) *
              ((S.card : ℝ) * (mu ^ k - avgLaplacianPowDiag G k S)) := hbound
        _ = (S.card : ℝ) *
              ((Fintype.card V : ℝ) * (mu ^ k - avgLaplacianPowDiag G k S) / mu ^ k) := by ring
    exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hS_ne.card_pos)

/-- Godsil–Newman Laplacian upper bound on the cardinality of any independent set `S` in terms of
the largest Laplacian eigenvalue `μ > 0` and the average degree of vertices in `S`. -/
theorem card_le_laplacian_bound_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let mu := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    0 < mu →
    (S.card : ℝ) ≤
      (Fintype.card V : ℝ) * (mu - (S.card : ℝ)⁻¹ * ∑ u ∈ S, (G.degree u : ℝ)) / mu := by
  intro mu hmu
  have hbound := card_le_laplacian_pow_bound (G := G) (k := 1) le_rfl
    (SimpleGraph.isDistIndepSet_one_iff.mpr hS) hmu
  have hdiag : avgLaplacianPowDiag G 1 S = (S.card : ℝ)⁻¹ * ∑ u ∈ S, (G.degree u : ℝ) := by
    rw [avgLaplacianPowDiag_def, pow_one]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  simpa [mu, hdiag] using hbound

/-! ### 5. Bound for distance-$k$ coloring -/

/-- Sum-of-squares upper bound on the part sizes of any $t$-part $k$-distance coloring of a
$d$-regular graph `G` in terms of a positive-semidefinite matrix polynomial `p(A)` with
`p(d) > 0`. -/
theorem sum_sq_card_coloring_le_trace_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {k : ℕ} {p : ℝ[X]} (hp_deg : p.natDegree ≤ k)
    (hp_psd : (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef) (hp_d : 0 < p.eval (d : ℝ))
    {t : ℕ} {part : Fin t → Finset V} (hpart : IsDistColoring G k t part) :
    (∑ i : Fin t, ((part i).card : ℝ) ^ 2) ≤
      ((Fintype.card V : ℝ) / p.eval (d : ℝ)) * (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
  let M : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) p
  let x : V → ℝ := 1
  have hMx_eig : M *ᵥ x = p.eval (d : ℝ) • x :=
    aeval_mulVec_eq_eval_smul (adjMatrix_mulVec_one_of_isRegular hreg) p
  have hx_range : x ∈ Set.range M.mulVec := ⟨(p.eval (d : ℝ))⁻¹ • x,
    by rw [Matrix.mulVec_smul, hMx_eig, smul_smul, inv_mul_cancel₀ hp_d.ne', one_smul]⟩
  have hMx_mem : (M, x) ∈ distMatrixVectorPairSet G k :=
    ⟨hp_psd, fun u v huv ↦ aeval_eq_zero_of_mem_symmAdjSupportMatrixSet
      (adjMatrix_mem_symmAdjSupportMatrixSet G) p hp_deg huv, hx_range, fun _ ↦ one_ne_zero⟩
  have hdrazin : drazinInverse M *ᵥ x = (p.eval (d : ℝ))⁻¹ • x :=
    drazinInverse_mulVec_of_mulVec_eq_smul hp_psd.isHermitian.isGroupInvertible hp_d.ne' hMx_eig
  have hquad : x ⬝ᵥ (drazinInverse M *ᵥ x) = (Fintype.card V : ℝ) / p.eval (d : ℝ) := by
    rw [hdrazin, dotProduct_smul, smul_eq_mul]; simp [x, dotProduct, inv_mul_eq_div]
  have hbound := sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet hMx_mem hpart
  have htr : (∑ u : V, M u u / (x u) ^ 2) = M.trace := by simp [x, Matrix.trace]
  rwa [hquad, htr] at hbound

/-! ### 6. Minimum rank-type bound on $\alpha_k$ -/

private lemma pow_apply_eq_zero_of_mem_adjSupportMatrixSet {F V : Type*} [Field F] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V F} (hA : A ∈ adjSupportMatrixSet F G) :
    ∀ (m : ℕ) (u v : V), (m : ℕ∞) < G.edist u v → (A ^ m) u v = 0
  | 0, u, v, h => by rw [pow_zero, Matrix.one_apply_ne (by rintro rfl; simp at h)]
  | m + 1, u, v, h => by
    classical
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases huw : u = w
    · subst huw
      rw [pow_apply_eq_zero_of_mem_adjSupportMatrixSet hA m u v
        (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ m)) h), mul_zero]
    · by_cases hadj : G.Adj u w
      · have hlt : (m : ℕ∞) < G.edist w v := by
          by_contra! hle
          have h1 : 1 + G.edist w v ≤ 1 + (m : ℕ∞) := add_le_add_right hle 1
          conv_lhs at h1 => rw [← G.edist_eq_one_iff_adj.mpr hadj]
          exact h.not_ge (G.edist_triangle.trans (h1.trans_eq (by rw [add_comm]; norm_cast)))
        rw [pow_apply_eq_zero_of_mem_adjSupportMatrixSet hA m w v hlt, mul_zero]
      · rw [(mem_adjSupportMatrixSet_iff.mp hA) u w huw hadj, zero_mul]

/-- Minimum rank-type upper bound on `G.distIndepNum k` and `(G.graphPower k).shannonCapacity`
from any matrix `A ∈ adjSupportMatrixSet F G` and polynomial `p : F[X]` of degree at most `k`
such that `(Polynomial.aeval A p) u u ≠ 0` for all `u : V`. -/
theorem distIndepNum_le_shannonCapacity_graphPower_and_le_rank_aeval {F V : Type*} [Field F]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V F}
    (hA : A ∈ adjSupportMatrixSet F G) {k : ℕ} {p : F[X]} (hp_deg : p.natDegree ≤ k)
    (hp_diag : ∀ u : V, (Polynomial.aeval A p) u u ≠ 0) :
    (G.distIndepNum k : ℝ) ≤ (G.graphPower k).shannonCapacity ∧
      (G.graphPower k).shannonCapacity ≤ ((Polynomial.aeval A p).rank : ℝ) := by
  have hp_mem : Polynomial.aeval A p ∈ adjSupportMatrixSet F (G.graphPower k) := by
    rw [mem_adjSupportMatrixSet_iff]
    intro u v huv hna
    rw [SimpleGraph.graphPower_adj, not_and, not_le] at hna
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [pow_apply_eq_zero_of_mem_adjSupportMatrixSet hA i u v
      (lt_of_le_of_lt (Nat.cast_le.mpr
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp_deg)) (hna huv)), mul_zero]
  simpa [G.distIndepNum_def k] using
    indepNum_le_shannonCapacity_and_le_rank_of_mem_adjSupportMatrixSet hp_mem hp_diag
end Papers.arxiv_2411_09450
