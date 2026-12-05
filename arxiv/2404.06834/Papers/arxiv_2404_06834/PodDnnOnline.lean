module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.ParametricMapComplexity
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.ShiftedPod

/-!
# Canonical POD/SVD Bridges, Online POD-DNN Error Bounds, and 2D Helmholtz Instantiation

This module completes the formalization of `arXiv:2404.06834` in Lean under standard Lean axioms by:

1. **Canonical `PaperLib` SVD & POD Bridges**:
   * Exact identifications between Section 2.3's `snapshotMatrix`, `orthonormalBases`,
     `podSnapshotError`, and `IsSVD` and the canonical `PaperLib` carriers
     `ReducedOrder.snapshotMatrix`, `Matrix.IsOrthonormalCols`,
     `ReducedOrder.discreteSubspaceResidualSq`, `ReducedOrder.podEnergyRatio`, and
     `Matrix.FullSVD.IsFullSVD`.
2. **Algorithm 1 Online POD-DNN Prediction & Full-Order Solution Error**:
   * Single-parameter (`exists_reluNet_podDnnOnline`) and batch-parameter
     (`exists_reluNet_podDnnOnline_batch`) online POD-DNN existence and complexity theorems
     combining `exists_reluNet_parametricMap_uniform` (Theorem 1) with `podDnnOnline`
     (Algorithm 1) and `norm_podDnnOnline_sub_eq`.
   * Full-order discrete solution error bound `norm_highFidelity_sub_podDnnOnline_le` decomposing
     $\|\mathbf{u}_\mu - V\,\mathbf{NN}(\mu)\|_2$ into the POD projection error
     $\|(I - V V^T)\mathbf{u}_\mu\|_2$, the reduced Galerkin/least-squares discrepancy
     $\|V^T\mathbf{u}_\mu - \mathbf{c}_\mu\|_2$, and the neural-network approximation error
     $\|\mathbf{c}_\mu - \mathbf{NN}(\mu)\|_2$.
3. **End-to-End Concrete Section 5 2D Helmholtz IMQ Instantiation**:
   * Non-vacuous simultaneous inhabitation of Proposition 3 (`helmholtzConcrete_invGram_approx`),
     Theorem 1 (`helmholtzConcrete_parametricMap_approx`), and Algorithm 1 online POD-DNN prediction
     (`helmholtzConcrete_podDnnOnline_approx`) for the 4-node 2D Helmholtz IMQ RBF-FD system on
     `helmholtzDomain` and `helmholtzParamDomain = [1/10, 4] × [0, 2]` with explicit depth-1
     subnetworks `helmholtzConcretePhiB` ($L_B = 1$, $M_B \le 24$) and `helmholtzConcretePhiFg`
     ($L_{\mathbf{fg}} = 1$, $M_{\mathbf{fg}} \le 4$), universally quantified across all orthonormal
     reduced bases $V \in \mathcal{W}_2$ and all $\mu \in \mathcal{D}$.

## Main declarations

* `Papers.arxiv_2404_06834.snapshotMatrix_eq_reducedOrder`,
  `Papers.arxiv_2404_06834.mem_orthonormalBases_iff_isOrthonormalCols`,
  `Papers.arxiv_2404_06834.podColSpace`,
  `Papers.arxiv_2404_06834.podSnapshotError_eq_discreteSubspaceResidualSq`,
  `Papers.arxiv_2404_06834.podToleranceDim_energy_ratio_ge`,
  `Papers.arxiv_2404_06834.isFullSVD_of_isSVD_min`,
  `Papers.arxiv_2404_06834.isSVD_of_isFullSVD`
* `Papers.arxiv_2404_06834.exists_reluNet_podDnnOnline`,
  `Papers.arxiv_2404_06834.exists_reluNet_podDnnOnline_batch`,
  `Papers.arxiv_2404_06834.norm_highFidelity_sub_podDnnOnline_le`
* `Papers.arxiv_2404_06834.helmholtzConcrete_invGram_approx`,
  `Papers.arxiv_2404_06834.helmholtzConcrete_parametricMap_approx`,
  `Papers.arxiv_2404_06834.helmholtzConcrete_podDnnOnline_approx`

## Source correspondence

* Section 2.3 (POD-based RBM, Eqs. (2.9)--(2.12), Proposition 1):
  `snapshotMatrix_eq_reducedOrder`, `mem_orthonormalBases_iff_isOrthonormalCols`,
  `podSnapshotError_eq_discreteSubspaceResidualSq`, `podToleranceDim_energy_ratio_ge`,
  `isFullSVD_of_isSVD_min`, `isSVD_of_isFullSVD`.
* Section 3 (Algorithm 1 `POD-DNN algorithm`) & Section 4.2 (Theorem 1 online error):
  `exists_reluNet_podDnnOnline`, `exists_reluNet_podDnnOnline_batch`,
  `norm_highFidelity_sub_podDnnOnline_le`.
* Section 5 (Eq. (5.1) 2D parametric Helmholtz problem on `helmholtzDomain`):
  `helmholtzConcrete_invGram_approx`, `helmholtzConcrete_parametricMap_approx`,
  `helmholtzConcrete_podDnnOnline_approx`.

## Formalization Notes

None.
-/

public section

open Set Function PaperLib
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2404_06834

/-! ### 1. Canonical `PaperLib` SVD and POD Bridges -/

/-- Exact agreement between `snapshotMatrix` and `ReducedOrder.snapshotMatrix`. -/
theorem snapshotMatrix_eq_reducedOrder {N ns : ℕ}
    (u : Fin ns → EuclideanSpace ℝ (Fin N)) :
    snapshotMatrix u = ReducedOrder.snapshotMatrix u := by
  ext i j; rw [snapshotMatrix_apply, ReducedOrder.snapshotMatrix_apply]

/-- Exact equivalence between `W ∈ orthonormalBases N nPOD` and `Matrix.IsOrthonormalCols W`. -/
theorem mem_orthonormalBases_iff_isOrthonormalCols {N nPOD : ℕ}
    (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    W ∈ orthonormalBases N nPOD ↔ W.IsOrthonormalCols :=
  mem_orthonormalBases_iff.trans (Matrix.isOrthonormalCols_iff).symm

/-- Column subspace $\mathrm{range}(W) \subseteq \mathbb{R}^N$ spanned by the reduced basis
$W \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$. -/
@[expose] noncomputable def podColSpace {N nPOD : ℕ} (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.range W.toEuclideanLin

/-- Definitional formula for `podColSpace`. -/
theorem podColSpace_def {N nPOD : ℕ} (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    podColSpace W = LinearMap.range W.toEuclideanLin := rfl

private lemma inner_podColSpace_mulVec_proj {N nPOD : ℕ} {W : Matrix (Fin N) (Fin nPOD) ℝ}
    (hW : W ∈ orthonormalBases N nPOD) (v : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin N)) (hz : z ∈ podColSpace W) :
    inner ℝ (v - WithLp.toLp 2 ((W * Wᵀ) *ᵥ v.ofLp)) z = 0 := by
  rw [podColSpace_def, LinearMap.mem_range] at hz
  rcases hz with ⟨c, rfl⟩
  have h1 : WithLp.toLp 2 ((W * Wᵀ) *ᵥ v.ofLp) =
      W.toEuclideanLin (WithLp.toLp 2 (Wᵀ *ᵥ v.ofLp)) := by
    apply PiLp.ext; intro i
    change ((W * Wᵀ) *ᵥ v.ofLp) i = (W *ᵥ (Wᵀ *ᵥ v.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have hWTW : Wᵀ * W = 1 := mem_orthonormalBases_iff.mp hW
  have h_adj : inner ℝ (W.toEuclideanLin (WithLp.toLp 2 (Wᵀ *ᵥ v.ofLp))) (W.toEuclideanLin c) =
      inner ℝ v (W.toEuclideanLin c) := by
    change dotProduct (W *ᵥ c.ofLp) (W *ᵥ (Wᵀ *ᵥ v.ofLp)) = dotProduct (W *ᵥ c.ofLp) v.ofLp
    calc dotProduct (W *ᵥ c.ofLp) (W *ᵥ (Wᵀ *ᵥ v.ofLp))
        = dotProduct ((W *ᵥ c.ofLp) ᵥ* W) (Wᵀ *ᵥ v.ofLp) := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (Wᵀ *ᵥ (W *ᵥ c.ofLp)) (Wᵀ *ᵥ v.ofLp) := by
          rw [← Matrix.mulVec_transpose]
      _ = dotProduct ((Wᵀ * W) *ᵥ c.ofLp) (Wᵀ *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct c.ofLp (Wᵀ *ᵥ v.ofLp) := by rw [hWTW, Matrix.one_mulVec]
      _ = dotProduct (c.ofLp ᵥ* Wᵀ) v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (W *ᵥ c.ofLp) v.ofLp := by rw [Matrix.vecMul_transpose]
  rw [h1, inner_sub_left, h_adj, sub_self]

/-- For an orthonormal basis matrix $W \in \mathcal{W}_{n_{\mathrm{POD}}}$, multiplying by
$W W^T$ equals the canonical Hilbert-space orthogonal projection
`(podColSpace W).starProjection`. -/
theorem toLp_projMatrix_mulVec_eq_starProjection {N nPOD : ℕ}
    {W : Matrix (Fin N) (Fin nPOD) ℝ} (hW : W ∈ orthonormalBases N nPOD)
    (v : EuclideanSpace ℝ (Fin N)) :
    WithLp.toLp 2 ((W * Wᵀ) *ᵥ v.ofLp) = (podColSpace W).starProjection v := by
  let p := WithLp.toLp 2 ((W * Wᵀ) *ᵥ v.ofLp)
  have hp_mem : p ∈ podColSpace W := by
    rw [podColSpace_def, LinearMap.mem_range]
    refine ⟨WithLp.toLp 2 (Wᵀ *ᵥ v.ofLp), ?_⟩
    apply PiLp.ext; intro i
    change (W *ᵥ (Wᵀ *ᵥ v.ofLp)) i = ((W * Wᵀ) *ᵥ v.ofLp) i
    rw [Matrix.mulVec_mulVec]
  have hp_proj : (podColSpace W).starProjection p = p :=
    Submodule.starProjection_eq_self_iff.mpr hp_mem
  have hvp_proj : (podColSpace W).starProjection (v - p) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro w hw
    rw [real_inner_comm]
    exact inner_podColSpace_mulVec_proj hW v w hw
  have hsub := map_sub (podColSpace W).starProjection v p
  rw [hvp_proj, hp_proj, eq_comm, sub_eq_zero] at hsub
  exact hsub.symm

/-- Exact agreement between `podSnapshotError u W` and `ReducedOrder.discreteSubspaceResidualSq`
onto `podColSpace W` whenever $W \in \mathcal{W}_{n_{\mathrm{POD}}}$. -/
theorem podSnapshotError_eq_discreteSubspaceResidualSq {N ns nPOD : ℕ}
    (u : Fin ns → EuclideanSpace ℝ (Fin N)) {W : Matrix (Fin N) (Fin nPOD) ℝ}
    (hW : W ∈ orthonormalBases N nPOD) :
    podSnapshotError u W = ReducedOrder.discreteSubspaceResidualSq u (podColSpace W) := by
  rw [podSnapshotError_def, ReducedOrder.discreteSubspaceResidualSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toLp_projMatrix_mulVec_eq_starProjection hW (u j)]

/-- Agreement between `podToleranceDim` energy threshold and `ReducedOrder.podEnergyRatio` on
squared singular values when $r > 0$ and $\sigma_k > 0$. -/
theorem podToleranceDim_energy_ratio_ge {r : ℕ} (hr : 0 < r) {σ : Fin r → ℝ}
    (hσ : ∀ k : Fin r, 0 < σ k) (εPOD : ℝ) :
    ReducedOrder.podEnergyRatio (fun k : Fin r ↦ (σ k) ^ 2) (podToleranceDim σ εPOD) ≥
      1 - εPOD ^ 2 := by
  rw [ReducedOrder.podEnergyRatio_def, ReducedOrder.podCapturedEnergy_def,
    ReducedOrder.podTotalEnergy_def, Finset.sum_filter]
  exact podToleranceDim_energy_ge hr hσ εPOD

private lemma sigmaMatrix_eq_svdDiagMatrix {N ns : ℕ} (U : Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin (min N ns) → ℝ) (Z : Matrix (Fin ns) (Fin ns) ℝ) :
    (⟨U, σ, Z⟩ : Matrix.FullSVD N ns).sigmaMatrix = svdDiagMatrix N ns (min N ns) σ := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, svdDiagMatrix_apply]
  by_cases h : (i : ℕ) = (j : ℕ)
  · have hlt : (i : ℕ) < min N ns := Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩
    rw [dite_eq_left h, dite_eq_left ⟨h, hlt⟩]
  · have hnot : ¬ ((i : ℕ) = (j : ℕ) ∧ (i : ℕ) < min N ns) := fun hc ↦ h hc.1
    rw [dite_eq_right h, dite_eq_right hnot]

/-- Bridge from `IsSVD S r U σ Z` at full rank $r = \min(N, n_s)$ to `Matrix.FullSVD.IsFullSVD`
(extending $\sigma$ by zeros when $r < \min(N, n_s)$ via `Matrix.FullSVD`). -/
theorem isFullSVD_of_isSVD_min {N ns : ℕ} {S : Matrix (Fin N) (Fin ns) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {σ : Fin (min N ns) → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ}
    (hSVD : IsSVD S (min N ns) U σ Z) :
    Matrix.FullSVD.IsFullSVD ⟨U, σ, Z⟩ S := by
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mpr hSVD.orth_left
  have hZ_orth : Z ∈ Matrix.orthogonalGroup (Fin ns) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin ns) ℝ).mpr hSVD.orth_right
  refine ⟨hU_orth, hZ_orth, fun i ↦ (hSVD.pos_sigma i).le, hSVD.antitone_sigma, ?_⟩
  rw [Matrix.FullSVD.eval_def, hSVD.eq_mul, sigmaMatrix_eq_svdDiagMatrix]

/-- Converse bridge: any full SVD with strictly positive singular values satisfies `IsSVD`. -/
theorem isSVD_of_isFullSVD {N ns : ℕ} {S : Matrix (Fin N) (Fin ns) ℝ}
    (D : Matrix.FullSVD N ns) (hD : D.IsFullSVD S) (hpos : ∀ k, 0 < D.s k) :
    IsSVD S (min N ns) D.U D.s D.V := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin ns) ℝ).mp hD.2.1
  refine ⟨le_rfl, hU, hV, hD.2.2.2.1, hpos, ?_⟩
  rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, sigmaMatrix_eq_svdDiagMatrix]

/-! ### 2. Online POD-DNN Prediction and Full-Order Error Decomposition -/

/-- **Single-query Algorithm 1 online POD-DNN approximation theorem**: under Assumptions 1--3 for
a reduced basis $V \in \mathcal{W}_{n_{\mathrm{POD}}}$, the ReLU network $\Phi$ produced by
Theorem 1 achieves $\|V R(\Phi)(\mu) - V \mathbf{c}(\mu)\|_2 \le \varepsilon$ uniformly on
$\mathcal{D}$ (via `norm_podDnnOnline_sub_eq`), with Theorem 1's $(\alpha, \beta,
\gamma)$-universal depth and $\ell_0$ parameter complexity bounds. -/
theorem exists_reluNet_podDnnOnline {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ {p N nPOD : ℕ} (_hnPOD : 1 ≤ nPOD)
        (D : Set (EuclideanSpace ℝ (Fin p))) (_hD : D.Nonempty)
        (VSet : Set (Matrix (Fin N) (Fin nPOD) ℝ))
        (_hV_orth : ∀ V ∈ VSet, V ∈ orthonormalBases N nPOD)
        (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
        (fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
        (LB MB : Matrix (Fin N) (Fin nPOD) ℝ → ℝ → ℕ)
        (Lfg Mfg : ℝ → ℕ),
        (∀ V ∈ VSet, ∀ μ ∈ D,
          spectrum ℝ ((reducedMatrix A V μ)ᵀ * reducedMatrix A V μ) ⊆ Set.Icc (β ^ 2) (α ^ 2)) →
        (∀ μ ∈ D, ‖fg μ‖ ≤ γ) →
        (∀ V ∈ VSet, ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
          (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB V η ∧ nnzCount ΦB ≤ MB V η ∧
          ∀ μ ∈ D, ‖reducedMatrix A V μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η) →
        (∀ η > 0, ∃ (Φfg : NeuralNetwork.ANN) (hinfg : Φfg.inDim = p)
          (houtfg : Φfg.outDim = N), Φfg.length ≤ Lfg η ∧ nnzCount Φfg ≤ Mfg η ∧
          ∀ μ ∈ D, ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ η) →
        ∀ V ∈ VSet, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
          ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD),
            (∀ μ ∈ D,
              ‖WithLp.toLp 2 (V *ᵥ (realizeReluAt Φ hin hout μ).ofLp) -
                  WithLp.toLp 2 (V *ᵥ (parametricCoeff (reducedMatrix A V μ) (fg μ)).ofLp)‖ ≤
                ε) ∧
            (Φ.length : ℝ) ≤
              CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CLc * Real.logb 2 (N : ℝ) +
              (LB V (paraMapEps3 ε α β γ) : ℝ) + (LB V (paraMapEps1 ε α β γ) : ℝ) +
              (Lfg (paraMapEps2 ε α β γ) : ℝ) ∧
            (nnzCount Φ : ℝ) ≤
              CMc * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
                (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (N : ℝ) +
              16 * (MB V (paraMapEps1 ε α β γ) : ℝ) + 16 * (Mfg (paraMapEps2 ε α β γ) : ℝ) +
              8 * (MB V (paraMapEps3 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (LB V (paraMapEps1 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) +
              16 * (nPOD : ℝ) ^ 2 * (LB V (paraMapEps3 ε α β γ) : ℝ) := by
  obtain ⟨CLc, CMc, hCL, hCM, hMain⟩ := exists_reluNet_parametricMap_uniform hβ hβα hγ
  refine ⟨CLc, CMc, hCL, hCM, fun hnPOD D hD VSet hV_orth A fg LB MB Lfg Mfg hSpec hfg_bd
      hApproxB hApproxfg V hV ε hε ↦ ?_⟩
  obtain ⟨Φ, hin, hout, herr, hlen, hnnz⟩ :=
    hMain hnPOD D hD VSet A fg LB MB Lfg Mfg hSpec hfg_bd hApproxB hApproxfg V hV hε
  refine ⟨Φ, hin, hout, fun μ hμ ↦ ?_, hlen, hnnz⟩
  rw [norm_podDnnOnline_sub_eq (hV_orth V hV)
    (fun ν ↦ realizeReluAt Φ hin hout ν)
    (fun ν ↦ parametricCoeff (reducedMatrix A V ν) (fg ν)) μ, norm_sub_rev]
  exact herr μ hμ

/-- **Batch Algorithm 1 online POD-DNN approximation theorem**: for any batch of $n$ parameters
$\mu^1, \dots, \mu^n \in \mathcal{D}$, each column $j$ of the matrix online prediction
`podDnnOnline V (realizeReluAt Φ hin hout) μBatch` satisfies $\|(\mathrm{podDnnOnline})_j -
V \mathbf{c}(\mu^j)\|_2 \le \varepsilon$. -/
theorem exists_reluNet_podDnnOnline_batch {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ {p N nPOD : ℕ} (_hnPOD : 1 ≤ nPOD)
        (D : Set (EuclideanSpace ℝ (Fin p))) (_hD : D.Nonempty)
        (VSet : Set (Matrix (Fin N) (Fin nPOD) ℝ))
        (_hV_orth : ∀ V ∈ VSet, V ∈ orthonormalBases N nPOD)
        (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
        (fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
        (LB MB : Matrix (Fin N) (Fin nPOD) ℝ → ℝ → ℕ)
        (Lfg Mfg : ℝ → ℕ),
        (∀ V ∈ VSet, ∀ μ ∈ D,
          spectrum ℝ ((reducedMatrix A V μ)ᵀ * reducedMatrix A V μ) ⊆ Set.Icc (β ^ 2) (α ^ 2)) →
        (∀ μ ∈ D, ‖fg μ‖ ≤ γ) →
        (∀ V ∈ VSet, ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
          (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB V η ∧ nnzCount ΦB ≤ MB V η ∧
          ∀ μ ∈ D, ‖reducedMatrix A V μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η) →
        (∀ η > 0, ∃ (Φfg : NeuralNetwork.ANN) (hinfg : Φfg.inDim = p)
          (houtfg : Φfg.outDim = N), Φfg.length ≤ Lfg η ∧ nnzCount Φfg ≤ Mfg η ∧
          ∀ μ ∈ D, ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ η) →
        ∀ V ∈ VSet, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
          ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD),
            (∀ {n : ℕ} (μBatch : Fin n → EuclideanSpace ℝ (Fin p)),
              (∀ j, μBatch j ∈ D) → ∀ j : Fin n,
                ‖WithLp.toLp 2 ((podDnnOnline V (realizeReluAt Φ hin hout) μBatch).col j) -
                    WithLp.toLp 2 (V *ᵥ
                      (parametricCoeff (reducedMatrix A V (μBatch j)) (fg (μBatch j))).ofLp)‖ ≤
                  ε) ∧
            (Φ.length : ℝ) ≤
              CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CLc * Real.logb 2 (N : ℝ) +
              (LB V (paraMapEps3 ε α β γ) : ℝ) + (LB V (paraMapEps1 ε α β γ) : ℝ) +
              (Lfg (paraMapEps2 ε α β γ) : ℝ) ∧
            (nnzCount Φ : ℝ) ≤
              CMc * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
                (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (N : ℝ) +
              16 * (MB V (paraMapEps1 ε α β γ) : ℝ) + 16 * (Mfg (paraMapEps2 ε α β γ) : ℝ) +
              8 * (MB V (paraMapEps3 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (LB V (paraMapEps1 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) +
              16 * (nPOD : ℝ) ^ 2 * (LB V (paraMapEps3 ε α β γ) : ℝ) := by
  obtain ⟨CLc, CMc, hCL, hCM, hMain⟩ := exists_reluNet_podDnnOnline hβ hβα hγ
  refine ⟨CLc, CMc, hCL, hCM, fun hnPOD D hD VSet hV_orth A fg LB MB Lfg Mfg hSpec hfg_bd
      hApproxB hApproxfg V hV ε hε ↦ ?_⟩
  obtain ⟨Φ, hin, hout, herr, hlen, hnnz⟩ :=
    hMain hnPOD D hD VSet hV_orth A fg LB MB Lfg Mfg hSpec hfg_bd hApproxB hApproxfg V hV hε
  refine ⟨Φ, hin, hout, fun {n} μBatch hμBatch j ↦ ?_, hlen, hnnz⟩
  rw [podDnnOnline_col]
  exact herr (μBatch j) (hμBatch j)

/-- **Full-order discrete solution error decomposition**: for any high-fidelity solution
$\mathbf{u}_\mu \in \mathbb{R}^N$, orthonormal reduced basis $V \in \mathcal{W}_{n_{\mathrm{POD}}}$,
least-squares reduced coefficient $\mathbf{c}_\mu \in \mathbb{R}^{n_{\mathrm{POD}}}$, and ReLU
network approximation $\mathbf{NN}(\mu) \in \mathbb{R}^{n_{\mathrm{POD}}}$,
$$\|\mathbf{u}_\mu - V\,\mathbf{NN}(\mu)\|_2 \le
  \|\mathbf{u}_\mu - V V^T \mathbf{u}_\mu\|_2 +
  \|V^T \mathbf{u}_\mu - \mathbf{c}_\mu\|_2 +
  \|\mathbf{c}_\mu - \mathbf{NN}(\mu)\|_2.$$ -/
theorem norm_highFidelity_sub_podDnnOnline_le {N nPOD : ℕ}
    {V : Matrix (Fin N) (Fin nPOD) ℝ} (hV : V ∈ orthonormalBases N nPOD)
    (uμ : EuclideanSpace ℝ (Fin N)) (cμ nnμ : EuclideanSpace ℝ (Fin nPOD)) :
    ‖uμ - WithLp.toLp 2 (V *ᵥ nnμ.ofLp)‖ ≤
      ‖uμ - WithLp.toLp 2 ((V * Vᵀ) *ᵥ uμ.ofLp)‖ +
        ‖WithLp.toLp 2 (Vᵀ *ᵥ uμ.ofLp) - cμ‖ + ‖cμ - nnμ‖ := by
  let Vtu : EuclideanSpace ℝ (Fin nPOD) := WithLp.toLp 2 (Vᵀ *ᵥ uμ.ofLp)
  have hproj : WithLp.toLp 2 ((V * Vᵀ) *ᵥ uμ.ofLp) = WithLp.toLp 2 (V *ᵥ Vtu.ofLp) := by
    apply PiLp.ext; intro i
    change ((V * Vᵀ) *ᵥ uμ.ofLp) i = (V *ᵥ (Vᵀ *ᵥ uμ.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have htri : uμ - WithLp.toLp 2 (V *ᵥ nnμ.ofLp) =
      (uμ - WithLp.toLp 2 ((V * Vᵀ) *ᵥ uμ.ofLp)) +
        (WithLp.toLp 2 (V *ᵥ Vtu.ofLp) - WithLp.toLp 2 (V *ᵥ cμ.ofLp)) +
        (WithLp.toLp 2 (V *ᵥ cμ.ofLp) - WithLp.toLp 2 (V *ᵥ nnμ.ofLp)) := by
    rw [hproj]; abel
  have hiso₁ : ‖WithLp.toLp 2 (V *ᵥ Vtu.ofLp) - WithLp.toLp 2 (V *ᵥ cμ.ofLp)‖ =
      ‖Vtu - cμ‖ :=
    norm_podDnnOnline_sub_eq (p := 1) hV (fun _ ↦ Vtu) (fun _ ↦ cμ) 0
  have hiso₂ : ‖WithLp.toLp 2 (V *ᵥ cμ.ofLp) - WithLp.toLp 2 (V *ᵥ nnμ.ofLp)‖ =
      ‖cμ - nnμ‖ :=
    norm_podDnnOnline_sub_eq (p := 1) hV (fun _ ↦ cμ) (fun _ ↦ nnμ) 0
  rw [htri]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [hiso₁, hiso₂])

/-! ### 3. End-to-End Concrete Section 5 2D Helmholtz Instantiation -/

/-- **Concrete 2D Helmholtz Proposition 3 instantiation**: on the 4-node IMQ RBF-FD discretization
`helmholtzConcreteSystemMatrix` over `helmholtzDomain` and `helmholtzParamDomain = [1/10, 4] ×
[0, 2]`, for every orthonormal reduced basis $V \in \mathcal{W}_2$ (`orthonormalBases 4 2`) and
every $\varepsilon \in (0, 1/4)$, there exists an explicit ReLU network approximating $\mu \mapsto
(B_\mu^T B_\mu)^{-1}$ within spectral-norm error $\varepsilon$ uniformly on $\mathcal{D}$ with
$L_B = 1$ and $M_B \le 24$. -/
theorem helmholtzConcrete_invGram_approx :
    ∃ (CLB CMB : ℝ), 0 < CLB ∧ 0 < CMB ∧
      ∀ V ∈ orthonormalBases 4 2, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
        ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2 * 2),
          (∀ μ ∈ helmholtzParamDomain,
            ‖((helmholtzConcreteB V μ)ᵀ * helmholtzConcreteB V μ)⁻¹ -
                matrVec (realizeReluAt Φ hin hout μ)‖ ≤ ε) ∧
          (Φ.length : ℝ) ≤
            CLB * Real.logb 2 (Real.logb 2 (1 / ε)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CLB * Real.logb 2 (4 : ℝ) + 1 ∧
          (nnzCount Φ : ℝ) ≤
            CMB * (2 : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
              (Real.logb 2 (Real.logb 2 (1 / ε)) + (2 : ℝ)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CMB * (4 : ℝ) * (2 : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (4 : ℝ)) +
            8 * (24 : ℝ) := by
  obtain ⟨CLB, CMB, hCL, hCM, hMain⟩ :=
    exists_reluNet_invGram_uniform helmholtzBeta_pos helmholtzBeta_lt_helmholtzAlpha
  have hJoint := helmholtzConcrete_joint_inhabitation
  have hSpec : ∀ V ∈ orthonormalBases 4 2, ∀ μ ∈ helmholtzParamDomain,
      spectrum ℝ ((reducedMatrix helmholtzConcreteSystemMatrix V μ)ᵀ *
        reducedMatrix helmholtzConcreteSystemMatrix V μ) ⊆
        Set.Icc (helmholtzBeta ^ 2) (helmholtzAlpha ^ 2) :=
    fun V hV μ hμ ↦ hJoint.2.2.2.2.2.2.2.1 V hV μ hμ
  have hApproxB : ∀ V ∈ orthonormalBases 4 2, ∀ η > 0,
      ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = 2) (houtB : ΦB.outDim = 4 * 2),
        ΦB.length ≤ 1 ∧ nnzCount ΦB ≤ 24 ∧
        ∀ μ ∈ helmholtzParamDomain,
          ‖reducedMatrix helmholtzConcreteSystemMatrix V μ -
              matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η := by
    intro V _ η hη
    obtain ⟨hL, hM, herr⟩ := hJoint.2.2.2.2.2.2.2.2.1 V hη
    exact ⟨helmholtzConcretePhiB V, inDim_helmholtzConcretePhiB V, outDim_helmholtzConcretePhiB V,
      hL.le, hM, herr⟩
  refine ⟨CLB, CMB, hCL, hCM, fun V hV {ε} hε ↦ ?_⟩
  obtain ⟨Φ, hin, hout, herr, hlen, hnnz⟩ := hMain (p := 2) (N := 4) (nPOD := 2) (by decide)
    helmholtzParamDomain helmholtzParamDomain_nonempty (orthonormalBases 4 2)
    helmholtzConcreteSystemMatrix (fun _ _ ↦ 1) (fun _ _ ↦ 24) hSpec hApproxB V hV hε
  refine ⟨Φ, hin, hout, herr, ?_, ?_⟩
  · simpa [Nat.cast_ofNat] using hlen
  · simpa [Nat.cast_ofNat] using hnnz

/-- **Concrete 2D Helmholtz Theorem 1 instantiation**: simultaneously across every orthonormal
reduced basis $V \in \mathcal{W}_2$ and every $\varepsilon \in (0, 1/4)$, there exists a ReLU
network $\Phi$ approximating $\mu \mapsto \mathbf{c}(\mu)$ on `helmholtzParamDomain` within
Euclidean error $\varepsilon$ with $L_B = L_{\mathbf{fg}} = 1$, $M_B \le 24$, and
$M_{\mathbf{fg}} \le 4$. -/
theorem helmholtzConcrete_parametricMap_approx :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ V ∈ orthonormalBases 4 2, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
        ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2),
          (∀ μ ∈ helmholtzParamDomain,
            ‖parametricCoeff (helmholtzConcreteB V μ) helmholtzConcreteRhs -
                realizeReluAt Φ hin hout μ‖ ≤ ε) ∧
          (Φ.length : ℝ) ≤
            CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CLc * Real.logb 2 (4 : ℝ) + 3 ∧
          (nnzCount Φ : ℝ) ≤
            CMc * (4 : ℝ) * (2 : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (4 : ℝ)) +
            CMc * (2 : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
              (Real.logb 2 (Real.logb 2 (1 / ε)) + (2 : ℝ)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CMc * (2 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (4 : ℝ) +
            16 * (24 : ℝ) + 16 * (4 : ℝ) + 8 * (24 : ℝ) +
            80 * (4 : ℝ) * (2 : ℝ) * 1 + 80 * (4 : ℝ) * (2 : ℝ) * 1 + 16 * (2 : ℝ) ^ 2 * 1 := by
  obtain ⟨CLc, CMc, hCL, hCM, hMain⟩ :=
    exists_reluNet_parametricMap_uniform helmholtzBeta_pos helmholtzBeta_lt_helmholtzAlpha
      helmholtzGamma_pos
  have hJoint := helmholtzConcrete_joint_inhabitation
  have hSpec : ∀ V ∈ orthonormalBases 4 2, ∀ μ ∈ helmholtzParamDomain,
      spectrum ℝ ((reducedMatrix helmholtzConcreteSystemMatrix V μ)ᵀ *
        reducedMatrix helmholtzConcreteSystemMatrix V μ) ⊆
        Set.Icc (helmholtzBeta ^ 2) (helmholtzAlpha ^ 2) :=
    fun V hV μ hμ ↦ hJoint.2.2.2.2.2.2.2.1 V hV μ hμ
  have hfg_bd : ∀ _μ ∈ helmholtzParamDomain, ‖helmholtzConcreteRhs‖ ≤ helmholtzGamma :=
    fun _ _ ↦ hJoint.2.2.2.2.2.2.1
  have hApproxB : ∀ V ∈ orthonormalBases 4 2, ∀ η > 0,
      ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = 2) (houtB : ΦB.outDim = 4 * 2),
        ΦB.length ≤ 1 ∧ nnzCount ΦB ≤ 24 ∧
        ∀ μ ∈ helmholtzParamDomain,
          ‖reducedMatrix helmholtzConcreteSystemMatrix V μ -
              matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η := by
    intro V _ η hη
    obtain ⟨hL, hM, herr⟩ := hJoint.2.2.2.2.2.2.2.2.1 V hη
    exact ⟨helmholtzConcretePhiB V, inDim_helmholtzConcretePhiB V, outDim_helmholtzConcretePhiB V,
      hL.le, hM, herr⟩
  have hApproxfg : ∀ η > 0,
      ∃ (Φfg : NeuralNetwork.ANN) (hinfg : Φfg.inDim = 2) (houtfg : Φfg.outDim = 4),
        Φfg.length ≤ 1 ∧ nnzCount Φfg ≤ 4 ∧
        ∀ _μ ∈ helmholtzParamDomain,
          ‖helmholtzConcreteRhs - realizeReluAt Φfg hinfg houtfg _μ‖ ≤ η := by
    intro η hη
    obtain ⟨hL, hM, herr⟩ := hJoint.2.2.2.2.2.2.2.2.2 hη
    exact ⟨helmholtzConcretePhiFg, inDim_helmholtzConcretePhiFg, outDim_helmholtzConcretePhiFg,
      hL.le, hM, herr⟩
  refine ⟨CLc, CMc, hCL, hCM, fun V hV {ε} hε ↦ ?_⟩
  obtain ⟨Φ, hin, hout, herr, hlen, hnnz⟩ := hMain (p := 2) (N := 4) (nPOD := 2) (by decide)
    helmholtzParamDomain helmholtzParamDomain_nonempty (orthonormalBases 4 2)
    helmholtzConcreteSystemMatrix (fun _ ↦ helmholtzConcreteRhs) (fun _ _ ↦ 1) (fun _ _ ↦ 24)
    (fun _ ↦ 1) (fun _ ↦ 4) hSpec hfg_bd hApproxB hApproxfg V hV hε
  refine ⟨Φ, hin, hout, herr, ?_, ?_⟩
  · norm_num at hlen ⊢; linarith
  · simpa [Nat.cast_ofNat] using hnnz

/-- **Concrete 2D Helmholtz Algorithm 1 online POD-DNN instantiation**: simultaneously across all
$V \in \mathcal{W}_2$ (`orthonormalBases 4 2`), $\varepsilon \in (0, 1/4)$, and finite batches of
parameters $\mu^1, \dots, \mu^n \in \mathcal{D}$, `podDnnOnline` recovers $V \mathbf{c}(\mu^j)$
within Euclidean error $\varepsilon$ with Theorem 1's depth and $\ell_0$ complexity bounds. -/
theorem helmholtzConcrete_podDnnOnline_approx :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ V ∈ orthonormalBases 4 2, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
        ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2),
          (∀ {n : ℕ} (μBatch : Fin n → EuclideanSpace ℝ (Fin 2)),
            (∀ j, μBatch j ∈ helmholtzParamDomain) → ∀ j : Fin n,
              ‖WithLp.toLp 2 ((podDnnOnline V (realizeReluAt Φ hin hout) μBatch).col j) -
                  WithLp.toLp 2 (V *ᵥ
                    (parametricCoeff (helmholtzConcreteB V (μBatch j))
                      helmholtzConcreteRhs).ofLp)‖ ≤ ε) ∧
          (Φ.length : ℝ) ≤
            CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CLc * Real.logb 2 (4 : ℝ) + 3 ∧
          (nnzCount Φ : ℝ) ≤
            CMc * (4 : ℝ) * (2 : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (4 : ℝ)) +
            CMc * (2 : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
              (Real.logb 2 (Real.logb 2 (1 / ε)) + (2 : ℝ)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (2 : ℝ)) +
            CMc * (2 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (4 : ℝ) +
            16 * (24 : ℝ) + 16 * (4 : ℝ) + 8 * (24 : ℝ) +
            80 * (4 : ℝ) * (2 : ℝ) * 1 + 80 * (4 : ℝ) * (2 : ℝ) * 1 + 16 * (2 : ℝ) ^ 2 * 1 := by
  obtain ⟨CLc, CMc, hCL, hCM, hMain⟩ := helmholtzConcrete_parametricMap_approx
  refine ⟨CLc, CMc, hCL, hCM, fun V hV {ε} hε ↦ ?_⟩
  obtain ⟨Φ, hin, hout, herr, hlen, hnnz⟩ := hMain V hV hε
  refine ⟨Φ, hin, hout, fun {n} μBatch hμBatch j ↦ ?_, hlen, hnnz⟩
  rw [podDnnOnline_col, norm_podDnnOnline_sub_eq hV
    (fun ν ↦ realizeReluAt Φ hin hout ν)
    (fun ν ↦ parametricCoeff (helmholtzConcreteB V ν) helmholtzConcreteRhs)
    (μBatch j), norm_sub_rev]
  exact herr (μBatch j) (hμBatch j)

end Papers.arxiv_2404_06834
