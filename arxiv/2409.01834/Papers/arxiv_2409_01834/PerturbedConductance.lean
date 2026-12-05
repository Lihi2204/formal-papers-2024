module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costy Kodsi, Dimosthenis Pasadakis,
   "Nonlinear PageRank Problem for Local Graph Partitioning", arXiv:2409.01834,
   https://arxiv.org/abs/2409.01834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01834.NonlinearPageRank

/-!
# Perturbed Nonlinear PageRank Conductance Bound and Reference-Set Consistency

This module formalizes Proposition 4.5 (`npr.tex:181-277`) of Kodsi and Pasadakis,
*Nonlinear PageRank Problem for Local Graph Partitioning* (`arXiv:2409.01834`):

1. **Deviation decomposition and perturbed projection operator (`npr.tex:190-238`)**:
   - `nprDeviationMean` (`σ`) and `nprDeviationVec` (`δ`) decomposing
     `((B x₀)^∘2 + ζ q)^∘(-ε/2) = (1 + σ) q + δ`.
   - `perturbedNprMatrix` (`N(δ) = (1 + σ) B⁺ B + B⁺ diag(δ) B`), proving `ker N(δ) = span {q}`,
     `rank N(δ) = n - 1`, and the closed-form pseudoinverse
     `N(δ)⁺ = (B⁺ B) ((1 + σ) I + B⁺ diag(δ) B)⁻¹` for small `‖δ‖₂`.
   - `perturbedNprApproxSol` (`x^ε = N(δ)⁺ c`) and `perturbedNprZeroDevSol`
     (`y^ε = (1 + σ)⁻¹ (c - n⁻¹ q)`), with Euclidean perturbation bound `‖x^ε - y^ε‖₂ ≤ C ‖δ‖₂`.
2. **Repaired conductance inequality (`npr.tex:181`, `perturbed_npr_conductance_lt`)**:
   - Under `w(u, v) = 1`, `ζ = ε_scale (1 + σ)² τ`, `(B x₀)_e² + ζ < 1` for all `e ∈ E`, and
     `|∂(S_*^ε)| ≤ |∂(F)|`, for sufficiently small `‖δ‖₂` (and hence for sufficiently small
     `ε > 0`, `perturbed_npr_conductance_lt_of_small_eps`), any minimum-conductance sweep set
     `S_*^ε` of `x^ε` satisfies `Φ(S_*^ε) < (ε_scale (1 + σ)²)⁻¹ Φ(F)`.
3. **Source erratum witness (`npr.tex:184-185`)**:
   - `not_max_card_edgeBoundary_of_not_incident` and `counterexample_prop4_5_fin_three` show that
     on any simple connected graph with `E ≠ ∅`, no subset `F` containing `s` with no boundary edge
     incident to `s` can maximize `|∂(F)|` (removing `s` increases `|∂(F)|` by `deg(s) ≥ 1`),
     whereas replacing maximality with `|∂(S_*^ε)| ≤ |∂(F)|` makes all hypotheses jointly
     satisfiable (witnessed on the path graph `P₃`).

## Main declarations

- `Papers.arxiv_2409_01834.nprDeviationMean`, `Papers.arxiv_2409_01834.nprDeviationVec`
- `Papers.arxiv_2409_01834.perturbedNprMatrix`,
  `Papers.arxiv_2409_01834.perturbedNprApproxSol`,
  `Papers.arxiv_2409_01834.perturbedNprZeroDevSol`
- `Papers.arxiv_2409_01834.ker_perturbedNprMatrix_and_rank`,
  `Papers.arxiv_2409_01834.perturbedNprMatrix_pinv_eq`,
  `Papers.arxiv_2409_01834.norm_perturbedNprApproxSol_sub_zeroDevSol_le`
- `Papers.arxiv_2409_01834.perturbed_npr_conductance_lt`,
  `Papers.arxiv_2409_01834.perturbed_npr_conductance_lt_of_small_eps`
- `Papers.arxiv_2409_01834.not_max_card_edgeBoundary_of_not_incident`,
  `Papers.arxiv_2409_01834.counterexample_prop4_5_fin_three`

## Source correspondence

- `npr.tex` (`\label{sec:npr}`, Proposition 4.5, `npr.tex:181-277`):
  - `npr.tex:190-196`: `nprDeviationMean`, `nprDeviationVec`.
  - `npr.tex:213-259`: `perturbedNprZeroDevSol`, `perturbedNprMatrix`, `perturbedNprApproxSol`,
    `ker_perturbedNprMatrix_and_rank`, `norm_perturbedNprApproxSol_sub_zeroDevSol_le`.
  - `npr.tex:181`: `perturbed_npr_conductance_lt`, `perturbed_npr_conductance_lt_of_small_eps`.

## Formalization Notes

1. `npr.tex:184-185`: Proposition 4.5 assumes `F ⊂ V` contains `s`,
   `|∂(F)|` is a maximum, and no edge of `∂(F)` includes `s`. On any connected graph with `E ≠ ∅`,
   removing `s` from such an `F` gives `|∂(F \ {s})| = |∂(F)| + deg(s) > |∂(F)|`, so no such `F`
   exists (`not_max_card_edgeBoundary_of_not_incident`). Replacing maximality with the bound
   `|∂(S_*^ε)| ≤ |∂(F)|` used in `npr.tex:263` (and strengthening `(B x₀)(v) + ζ ≤ 1` to edgewise
   `(B x₀)_e² + ζ < 1`) restores consistency and yields `perturbed_npr_conductance_lt`.
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_01834

section PerturbedDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mean deviation scalar `σ = (1 / |E|) ∑_e ((B x₀)_e^2 + ζ)^(-ε / 2) - 1` (`npr.tex:194`). -/
noncomputable def nprDeviationMean (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet]
    (orient : N.supportGraph.edgeSet → V × V) (β ζ ε : ℝ) (s : V) : ℝ :=
  let B := orientedIncMatrix N.supportGraph orient
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
  let w_ε := hadamardRpow (hadamardPow (B *ᵥ x₀) 2 + ζ • onesVec N.supportGraph.edgeSet) (-ε / 2)
  ((Fintype.card N.supportGraph.edgeSet : ℝ)⁻¹) * (∑ e : N.supportGraph.edgeSet, w_ε e) - 1

/-- Deviation vector `δ = ((B x₀)^∘2 + ζ q)^∘(-ε / 2) - (1 + σ) q` (`npr.tex:190`). -/
noncomputable def nprDeviationVec (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet]
    (orient : N.supportGraph.edgeSet → V × V) (β ζ ε : ℝ) (s : V) :
    N.supportGraph.edgeSet → ℝ :=
  let B := orientedIncMatrix N.supportGraph orient
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
  let w_ε := hadamardRpow (hadamardPow (B *ᵥ x₀) 2 + ζ • onesVec N.supportGraph.edgeSet) (-ε / 2)
  w_ε - (1 + nprDeviationMean N orient β ζ ε s) • onesVec N.supportGraph.edgeSet

/-- Perturbed operator `N(δ) = (1 + σ) B⁺ B + B⁺ diag(δ) B` (`npr.tex:216`). -/
noncomputable def perturbedNprMatrix (G : SimpleGraph V) [Fintype G.edgeSet]
    (orient : G.edgeSet → V × V) (σ : ℝ) (δ : G.edgeSet → ℝ) : Matrix V V ℝ :=
  let B := orientedIncMatrix G orient
  (1 + σ) • (B.pinv * B) + B.pinv * Matrix.diagonal δ * B

/-- Zero-deviation solution `y(ε) = (1 / (1 + σ)) (c - (1 / n) q)` (`npr.tex:213`). -/
noncomputable def perturbedNprZeroDevSol (N : ElectricalNetwork.ResistorNetwork V)
    (β σ : ℝ) (s : V) : V → ℝ :=
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  (1 / (1 + σ)) • (c - ((Fintype.card V : ℝ)⁻¹) • onesVec V)

/-- Minimum-norm least-squares solution `x(ε) = N(δ)⁺ c` to `T N(δ) x(ε) = β r` (`npr.tex:242`). -/
noncomputable def perturbedNprApproxSol (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet]
    (orient : N.supportGraph.edgeSet → V × V) (β σ : ℝ)
    (δ : N.supportGraph.edgeSet → ℝ) (s : V) : V → ℝ :=
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  (perturbedNprMatrix N.supportGraph orient σ δ).pinv *ᵥ c

end PerturbedDefinitions

section PerturbedLinearAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decomposition `((B x₀)^∘2 + ζ q)^∘(-ε / 2) = (1 + σ) q + δ` (`npr.tex:190`). -/
theorem nprWeight_eq_one_add_mean_add_dev (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet]
    (orient : N.supportGraph.edgeSet → V × V) (β ζ ε : ℝ) (s : V) :
    let B := orientedIncMatrix N.supportGraph orient
    let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
    let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
    hadamardRpow (hadamardPow (B *ᵥ x₀) 2 + ζ • onesVec N.supportGraph.edgeSet) (-ε / 2) =
      (1 + nprDeviationMean N orient β ζ ε s) • onesVec N.supportGraph.edgeSet +
        nprDeviationVec N orient β ζ ε s := by
  dsimp only [nprDeviationVec]
  abel

/-- Nonnegativity `0 ≤ σ` when `0 < ζ`, `0 ≤ ε`, and `(B x₀)_e^2 + ζ ≤ 1` on every edge
(`npr.tex:205`). -/
theorem nprDeviationMean_nonneg (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet]
    (hedge : N.supportGraph.edgeSet.Nonempty)
    (orient : N.supportGraph.edgeSet → V × V) {β ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 ≤ ε) (s : V)
    (hbound : ∀ e : N.supportGraph.edgeSet,
      ((orientedIncMatrix N.supportGraph orient *ᵥ
        ((pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) e) ^ 2 + ζ ≤ 1) :
    0 ≤ nprDeviationMean N orient β ζ ε s := by
  have : Nonempty N.supportGraph.edgeSet := hedge.to_subtype
  dsimp only [nprDeviationMean]
  have hm_pos : 0 < (Fintype.card N.supportGraph.edgeSet : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ e : N.supportGraph.edgeSet,
      1 ≤ (hadamardRpow (hadamardPow (orientedIncMatrix N.supportGraph orient *ᵥ
        ((pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) 2 +
          ζ • onesVec N.supportGraph.edgeSet) (-ε / 2)) e := by
    intro e
    simp only [hadamardRpow_apply, Pi.add_apply, hadamardPow_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    have hpos : 0 < (orientedIncMatrix N.supportGraph orient *ᵥ
        ((pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) e ^ 2 + ζ :=
      lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos (hbound e) (by linarith)
  have hsum : (Fintype.card N.supportGraph.edgeSet : ℝ) ≤
      ∑ e : N.supportGraph.edgeSet,
        (hadamardRpow (hadamardPow (orientedIncMatrix N.supportGraph orient *ᵥ
          ((pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) -
            ((Fintype.card V : ℝ)⁻¹) • onesVec V)) 2 +
            ζ • onesVec N.supportGraph.edgeSet) (-ε / 2)) e := by
    calc (Fintype.card N.supportGraph.edgeSet : ℝ)
        = ∑ _e : N.supportGraph.edgeSet, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦ hterm e
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  rw [inv_mul_cancel₀ hm_pos.ne'] at hmul
  linarith

private lemma frobeniusNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤
      Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤
      (∑ i : m, ∑ j : n, (A i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) v
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))
      (‖WithLp.toLp 2 v‖ ^ 2),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma frobeniusNorm_perturbedTerm_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (orient : G.edgeSet → V × V) (δ : G.edgeSet → ℝ) :
    let B := orientedIncMatrix G orient
    let E := B.pinv * Matrix.diagonal δ * B
    let CB := Real.sqrt (∑ i : V, ∑ e : G.edgeSet, (B.pinv i e) ^ 2) *
      Real.sqrt (∑ e : G.edgeSet, ∑ j : V, (B e j) ^ 2)
    Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) ≤ CB * ‖WithLp.toLp 2 δ‖ := by
  intro B E CB
  have hE_entry : ∀ i j : V,
      (E i j) ^ 2 ≤ (∑ e : G.edgeSet, (B.pinv i e) ^ 2) *
        (∑ e : G.edgeSet, (δ e * B e j) ^ 2) := by
    intro i j
    have hij : E i j = ∑ e : G.edgeSet, B.pinv i e * (δ e * B e j) := by
      simp [E, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
    rw [hij]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e ↦ B.pinv i e) (fun e ↦ δ e * B e j)
  have hsum_sq : ∑ i : V, ∑ j : V, (E i j) ^ 2 ≤
      (∑ i : V, ∑ e : G.edgeSet, (B.pinv i e) ^ 2) *
        ((∑ e : G.edgeSet, ∑ j : V, (B e j) ^ 2) * ‖WithLp.toLp 2 δ‖ ^ 2) := by
    calc ∑ i : V, ∑ j : V, (E i j) ^ 2
        ≤ ∑ i : V, ∑ j : V,
            (∑ e : G.edgeSet, (B.pinv i e) ^ 2) * (∑ e : G.edgeSet, (δ e * B e j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hE_entry i j
      _ = (∑ i : V, ∑ e : G.edgeSet, (B.pinv i e) ^ 2) *
            ∑ j : V, ∑ e : G.edgeSet, (δ e * B e j) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ i : V, ∑ e : G.edgeSet, (B.pinv i e) ^ 2) *
            ((∑ e : G.edgeSet, ∑ j : V, (B e j) ^ 2) * ‖WithLp.toLp 2 δ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg _)
          rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          simp_rw [mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
          rw [mul_comm (δ e ^ 2)]
          refine mul_le_mul_of_nonneg_right
            (Finset.single_le_sum
              (fun e' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (B e' j))
              (Finset.mem_univ e))
            (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsum_sq
  have hA_nn : 0 ≤ ∑ i : V, ∑ e : G.edgeSet, (B.pinv i e) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∑ e : G.edgeSet, ∑ j : V, (B e j) ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [Real.sqrt_mul hA_nn, Real.sqrt_mul hB_nn, Real.sqrt_sq (norm_nonneg _), ← mul_assoc] at hsqrt
  exact hsqrt

/-- **Kernel and rank of `N(δ)` (`npr.tex:236-238`)**: when `1 + σ > 0` and
`‖B⁺ diag(δ) B‖_F < 1 + σ`, `ker N(δ) = span {q}` and `rank N(δ) = n - 1`. -/
theorem ker_perturbedNprMatrix_and_rank {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) {orient : G.edgeSet → V × V} (horient : IsEdgeOrientation G orient)
    {σ : ℝ} (hσ : 0 < 1 + σ) (δ : G.edgeSet → ℝ)
    (hsmall : Real.sqrt (∑ i : V, ∑ j : V,
      ((orientedIncMatrix G orient).pinv * Matrix.diagonal δ *
        orientedIncMatrix G orient) i j ^ 2) <
      1 + σ) :
    LinearMap.ker (perturbedNprMatrix G orient σ δ).mulVecLin =
      Submodule.span ℝ ({onesVec V} : Set (V → ℝ)) ∧
    (perturbedNprMatrix G orient σ δ).rank = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let B := orientedIncMatrix G orient
  let N := perturbedNprMatrix G orient σ δ
  let E := B.pinv * Matrix.diagonal δ * B
  have hproj : (1 : Matrix V V ℝ) - B.pinv * B = ((Fintype.card V : ℝ)⁻¹) • onesMatrix V :=
    one_sub_pinv_mul_orientedIncMatrix hconn horient
  have hker : LinearMap.ker N.mulVecLin = Submodule.span ℝ ({onesVec V} : Set (V → ℝ)) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · let κ : ℝ := ((Fintype.card V : ℝ)⁻¹) * (∑ v : V, x v)
      let z : V → ℝ := x - κ • onesVec V
      have hsum_z : ∑ v : V, z v = 0 := by
        have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        simp [z, κ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, onesVec_apply]
      have hNq : N *ᵥ onesVec V = 0 := by
        simp only [N, perturbedNprMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, orientedIncMatrix_mulVec_onesVec horient, Matrix.mulVec_zero,
          smul_zero, add_zero]
      have hNz : N *ᵥ z = 0 := by
        simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hNq, smul_zero, sub_zero]
      have hBBz : (B.pinv * B) *ᵥ z = z := by
        have hsub : z - (B.pinv * B) *ᵥ z = 0 := by
          calc z - (B.pinv * B) *ᵥ z
              = ((1 : Matrix V V ℝ) - B.pinv * B) *ᵥ z := by
                rw [Matrix.sub_mulVec, Matrix.one_mulVec]
            _ = (((Fintype.card V : ℝ)⁻¹) • onesMatrix V) *ᵥ z := by rw [hproj]
            _ = 0 := by
                ext v
                simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum_z]
        exact (sub_eq_zero.mp hsub).symm
      have hlin : (1 + σ) • z + E *ᵥ z = 0 := by
        simpa [N, E, B, perturbedNprMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, hBBz] using hNz
      have hz_eq : (1 + σ) • z = -(E *ᵥ z) := eq_neg_of_add_eq_zero_left hlin
      have hnorm_eq : (1 + σ) * ‖WithLp.toLp 2 z‖ = ‖WithLp.toLp 2 (E *ᵥ z)‖ := by
        have hvec : (1 + σ) • WithLp.toLp 2 z = -WithLp.toLp 2 (E *ᵥ z) := by
          apply WithLp.ofLp_injective 2
          simpa using hz_eq
        rw [← norm_neg (WithLp.toLp 2 (E *ᵥ z)), ← hvec, norm_smul, Real.norm_eq_abs,
          abs_of_pos hσ]
      have hz0 : z = 0 := by
        by_contra hzne
        have hpos : 0 < ‖WithLp.toLp 2 z‖ := by
          rw [norm_pos_iff]
          intro h0
          exact hzne (congrArg WithLp.ofLp h0)
        have hle := frobeniusNorm_mulVec_le E z
        rw [← hnorm_eq] at hle
        have hcontra : 1 + σ ≤ Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) :=
          le_of_mul_le_mul_right hle hpos
        linarith
      refine ⟨κ, funext fun v ↦ ?_⟩
      have hv := congrFun hz0 v
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, Pi.zero_apply] at hv
      exact (sub_eq_zero.mp hv).symm
    · rintro ⟨κ, rfl⟩
      have hq : N *ᵥ onesVec V = 0 := by
        simp only [N, perturbedNprMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, orientedIncMatrix_mulVec_onesVec horient, Matrix.mulVec_zero,
          smul_zero, add_zero]
      rw [Matrix.mulVec_smul, hq, smul_zero]
  refine ⟨hker, ?_⟩
  have hne : onesVec V ≠ (0 : V → ℝ) := fun h ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun h v₀)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker N.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hrn := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_ker] at hrn
  dsimp only [Matrix.rank, N] at hrn ⊢
  have hrange_le : Module.finrank ℝ
      (LinearMap.range (perturbedNprMatrix G orient σ δ).mulVecLin) ≤ Fintype.card V := by
    simpa [Module.finrank_pi] using
      Submodule.finrank_le (LinearMap.range (perturbedNprMatrix G orient σ δ).mulVecLin)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Closed-form pseudoinverse `N(δ)⁺ = (B⁺ B) ((1 + σ) I + B⁺ diag(δ) B)⁻¹` when
`‖B⁺ diag(δ) B‖_F < 1 + σ`. -/
theorem perturbedNprMatrix_pinv_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) {orient : G.edgeSet → V × V} (horient : IsEdgeOrientation G orient)
    {σ : ℝ} (hσ : 0 < 1 + σ) (δ : G.edgeSet → ℝ)
    (hsmall : Real.sqrt (∑ i : V, ∑ j : V,
      ((orientedIncMatrix G orient).pinv * Matrix.diagonal δ *
        orientedIncMatrix G orient) i j ^ 2) <
      1 + σ) :
    let B := orientedIncMatrix G orient
    let P := B.pinv * B
    let A := (1 + σ) • (1 : Matrix V V ℝ) + B.pinv * Matrix.diagonal δ * B
    (perturbedNprMatrix G orient σ δ).pinv = P * A⁻¹ := by
  intro B P A
  have : Nonempty V := hconn.nonempty
  let E := B.pinv * Matrix.diagonal δ * B
  let N := perturbedNprMatrix G orient σ δ
  have hproj : (1 : Matrix V V ℝ) - P = ((Fintype.card V : ℝ)⁻¹) • onesMatrix V :=
    one_sub_pinv_mul_orientedIncMatrix hconn horient
  have hPsymm : Pᵀ = P := by
    have hH : P.IsHermitian := Matrix.isHermitian_pinv_mul B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hPidem : P * P = P := by
    calc P * P = (B.pinv * B * B.pinv) * B := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hPE : P * E = E := by
    calc P * E = (B.pinv * B * B.pinv) * Matrix.diagonal δ * B := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hEP : E * P = E := by
    calc E * P = B.pinv * Matrix.diagonal δ * (B * B.pinv * B) := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.mul_pinv_mul_self]
  have hPA : P * A = N := by
    simp only [A, N, P, B, perturbedNprMatrix, E, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, hPE]
  have hAP : A * P = N := by
    simp only [A, N, P, B, perturbedNprMatrix, E, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, hEP]
  have hA_unit : IsUnit A := by
    have hkerA : ∀ x : V → ℝ, A *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hlin : (1 + σ) • x + E *ᵥ x = 0 := by
        simpa [A, E, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hx
      have hz_eq : (1 + σ) • x = -(E *ᵥ x) := eq_neg_of_add_eq_zero_left hlin
      have hnorm_eq : (1 + σ) * ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 (E *ᵥ x)‖ := by
        have hvec : (1 + σ) • WithLp.toLp 2 x = -WithLp.toLp 2 (E *ᵥ x) := by
          apply WithLp.ofLp_injective 2
          simpa using hz_eq
        rw [← norm_neg (WithLp.toLp 2 (E *ᵥ x)), ← hvec, norm_smul, Real.norm_eq_abs,
          abs_of_pos hσ]
      by_contra hxne
      have hpos : 0 < ‖WithLp.toLp 2 x‖ := by
        rw [norm_pos_iff]
        intro h0
        exact hxne (congrArg WithLp.ofLp h0)
      have hle := frobeniusNorm_mulVec_le E x
      rw [← hnorm_eq] at hle
      have hcontra : 1 + σ ≤ Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) :=
        le_of_mul_le_mul_right hle hpos
      linarith
    exact Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦
      sub_eq_zero.mp (hkerA (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  have hA_inv_r : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hA_inv_l : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hcomm_inv : P * A⁻¹ = A⁻¹ * P := by
    have h1 : P * A = A * P := hPA.trans hAP.symm
    calc P * A⁻¹ = A⁻¹ * (A * P) * A⁻¹ := by
          rw [← Matrix.mul_assoc A⁻¹ A, hA_inv_l, Matrix.one_mul]
      _ = A⁻¹ * (P * A) * A⁻¹ := by rw [h1]
      _ = A⁻¹ * P * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * P := by rw [hA_inv_r, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc N * (P * A⁻¹) * N = (A * P) * (P * A⁻¹) * (P * A) := by rw [hAP, hPA]
      _ = A * ((P * P) * A⁻¹) * (P * A) := by simp only [Matrix.mul_assoc]
      _ = A * (P * A⁻¹) * (P * A) := by rw [hPidem]
      _ = A * (A⁻¹ * P) * (P * A) := by rw [hcomm_inv]
      _ = (A * A⁻¹) * (P * P) * A := by simp only [Matrix.mul_assoc]
      _ = P * A := by rw [hA_inv_r, hPidem, Matrix.one_mul]
      _ = N := hPA
  · calc (P * A⁻¹) * N * (P * A⁻¹) = (P * A⁻¹) * (A * P) * (P * A⁻¹) := by rw [hAP]
      _ = P * (A⁻¹ * A) * (P * P) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (P * P) * A⁻¹ := by rw [hA_inv_l, Matrix.mul_one]
      _ = P * A⁻¹ := by rw [hPidem, hPidem]
  · have hNP : N * (P * A⁻¹) = P := by
      calc N * (P * A⁻¹) = (A * P) * (P * A⁻¹) := by rw [hAP]
        _ = A * ((P * P) * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A * (A⁻¹ * P) := by rw [hPidem, hcomm_inv]
        _ = (A * A⁻¹) * P := by simp only [Matrix.mul_assoc]
        _ = P := by rw [hA_inv_r, Matrix.one_mul]
    rw [hNP]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPsymm
  · have hPN : (P * A⁻¹) * N = P := by
      calc (P * A⁻¹) * N = (P * A⁻¹) * (A * P) := by rw [hAP]
        _ = P * (A⁻¹ * A) * P := by simp only [Matrix.mul_assoc]
        _ = P * P := by rw [hA_inv_l, Matrix.mul_one]
        _ = P := hPidem
    rw [hPN]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPsymm

/-- Euclidean perturbation bound `‖x(ε) - y(ε)‖₂ ≤ C ‖δ‖₂` (`npr.tex:242-259`). -/
theorem norm_perturbedNprApproxSol_sub_zeroDevSol_le
    (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet] (hconn : N.Connected)
    (hedge : N.supportGraph.edgeSet.Nonempty)
    {orient : N.supportGraph.edgeSet → V × V} (horient : IsEdgeOrientation N.supportGraph orient)
    {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < 1 + σ) (s : V) :
    let B := orientedIncMatrix N.supportGraph orient
    let CB := Real.sqrt (∑ i : V, ∑ e : N.supportGraph.edgeSet, (B.pinv i e) ^ 2) *
      Real.sqrt (∑ e : N.supportGraph.edgeSet, ∑ j : V, (B e j) ^ 2)
    let y_ε := perturbedNprZeroDevSol N β σ s
    ∀ δ : N.supportGraph.edgeSet → ℝ,
      CB * ‖WithLp.toLp 2 δ‖ ≤ (1 + σ) / 2 →
      ‖WithLp.toLp 2 (perturbedNprApproxSol N orient β σ δ s) - WithLp.toLp 2 y_ε‖ ≤
        ((2 / (1 + σ)) * CB * ‖WithLp.toLp 2 y_ε‖) * ‖WithLp.toLp 2 δ‖ := by
  classical
  intro B CB y_ε δ hδ
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let E := B.pinv * Matrix.diagonal δ * B
  let P := B.pinv * B
  let A := (1 + σ) • (1 : Matrix V V ℝ) + E
  have hE_le : Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) ≤ CB * ‖WithLp.toLp 2 δ‖ :=
    frobeniusNorm_perturbedTerm_le orient δ
  have hE_lt : Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) < 1 + σ := by linarith
  have hpinv : (perturbedNprMatrix N.supportGraph orient σ δ).pinv = P * A⁻¹ :=
    perturbedNprMatrix_pinv_eq (N.connected_iff.mp hconn) horient hσ δ hE_lt
  have hdeg : ∀ v : V, 0 < weightedDegree N v := weightedDegree_pos_of_connected N hconn hedge
  have hunit : IsUnit (pagerankLinearOperator N β) := isUnit_pagerankLinearOperator N hdeg hβ
  have hTc : pagerankLinearOperator N β *ᵥ c = β • teleportVec s := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hsum_c : ∑ v : V, c v = 1 := pagerank_sol_sum_eq_one N hdeg hβ s hTc
  have hproj : (1 : Matrix V V ℝ) - P = ((Fintype.card V : ℝ)⁻¹) • onesMatrix V :=
    one_sub_pinv_mul_orientedIncMatrix (N.connected_iff.mp hconn) horient
  have hPc : P *ᵥ c = c - ((Fintype.card V : ℝ)⁻¹) • onesVec V := by
    have hsub : c - P *ᵥ c = ((Fintype.card V : ℝ)⁻¹) • onesVec V := by
      calc c - P *ᵥ c = ((1 : Matrix V V ℝ) - P) *ᵥ c := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = (((Fintype.card V : ℝ)⁻¹) • onesMatrix V) *ᵥ c := by rw [hproj]
        _ = ((Fintype.card V : ℝ)⁻¹) • onesVec V := by
            ext v
            simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum_c]
    ext v
    have hv := congrFun hsub v
    simp only [Pi.sub_apply] at hv ⊢
    linarith
  have hA_unit : IsUnit A := by
    have hkerA : ∀ x : V → ℝ, A *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hlin : (1 + σ) • x + E *ᵥ x = 0 := by
        simpa [A, E, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hx
      have hz_eq : (1 + σ) • x = -(E *ᵥ x) := eq_neg_of_add_eq_zero_left hlin
      have hnorm_eq : (1 + σ) * ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 (E *ᵥ x)‖ := by
        have hvec : (1 + σ) • WithLp.toLp 2 x = -WithLp.toLp 2 (E *ᵥ x) := by
          apply WithLp.ofLp_injective 2
          simpa using hz_eq
        rw [← norm_neg (WithLp.toLp 2 (E *ᵥ x)), ← hvec, norm_smul, Real.norm_eq_abs,
          abs_of_pos hσ]
      by_contra hxne
      have hpos : 0 < ‖WithLp.toLp 2 x‖ := by
        rw [norm_pos_iff]
        intro h0
        exact hxne (congrArg WithLp.ofLp h0)
      have hle := frobeniusNorm_mulVec_le E x
      rw [← hnorm_eq] at hle
      have hcontra : 1 + σ ≤ Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) :=
        le_of_mul_le_mul_right hle hpos
      linarith
    exact Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦
      sub_eq_zero.mp (hkerA (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  have hA_inv_r : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hA_inv_l : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hPE : P * E = E := by
    calc P * E = (B.pinv * B * B.pinv) * Matrix.diagonal δ * B := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hEP : E * P = E := by
    calc E * P = B.pinv * Matrix.diagonal δ * (B * B.pinv * B) := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.mul_pinv_mul_self]
  have hcomm_inv : P * A⁻¹ = A⁻¹ * P := by
    have h1 : P * A = A * P := by
      simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hPE, hEP]
    calc P * A⁻¹ = A⁻¹ * (A * P) * A⁻¹ := by
          rw [← Matrix.mul_assoc A⁻¹ A, hA_inv_l, Matrix.one_mul]
      _ = A⁻¹ * (P * A) * A⁻¹ := by rw [h1]
      _ = A⁻¹ * P * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * P := by rw [hA_inv_r, Matrix.mul_one]
  let x_ε := perturbedNprApproxSol N orient β σ δ s
  have hx_eq : x_ε = A⁻¹ *ᵥ (P *ᵥ c) := by
    dsimp only [x_ε, perturbedNprApproxSol]
    rw [hpinv, hcomm_inv, ← Matrix.mulVec_mulVec]
  have hAx : A *ᵥ x_ε = P *ᵥ c := by
    rw [hx_eq, Matrix.mulVec_mulVec, hA_inv_r, Matrix.one_mulVec]
  have hAy : A *ᵥ y_ε = P *ᵥ c + E *ᵥ y_ε := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 : (1 + σ) • y_ε = P *ᵥ c := by
      dsimp only [y_ε, perturbedNprZeroDevSol]
      rw [← hPc, smul_smul, mul_one_div_cancel hσ.ne', one_smul]
    rw [h1]
  have hAdiff : A *ᵥ (x_ε - y_ε) = -(E *ᵥ y_ε) := by
    rw [Matrix.mulVec_sub, hAx, hAy]
    abel
  have hsplit : (1 + σ) • (x_ε - y_ε) = A *ᵥ (x_ε - y_ε) - E *ᵥ (x_ε - y_ε) := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have hnorm_lhs : (1 + σ) * ‖WithLp.toLp 2 (x_ε - y_ε)‖ ≤
      ‖WithLp.toLp 2 (E *ᵥ y_ε)‖ + ‖WithLp.toLp 2 (E *ᵥ (x_ε - y_ε))‖ := by
    have hvec : (1 + σ) • WithLp.toLp 2 (x_ε - y_ε) =
        WithLp.toLp 2 (A *ᵥ (x_ε - y_ε)) - WithLp.toLp 2 (E *ᵥ (x_ε - y_ε)) := by
      apply WithLp.ofLp_injective 2
      simpa using hsplit
    have hnorm_A : ‖WithLp.toLp 2 (A *ᵥ (x_ε - y_ε))‖ = ‖WithLp.toLp 2 (E *ᵥ y_ε)‖ := by
      have hv : WithLp.toLp 2 (A *ᵥ (x_ε - y_ε)) = -WithLp.toLp 2 (E *ᵥ y_ε) := by
        apply WithLp.ofLp_injective 2
        simpa using hAdiff
      rw [hv, norm_neg]
    calc (1 + σ) * ‖WithLp.toLp 2 (x_ε - y_ε)‖
        = ‖(1 + σ) • WithLp.toLp 2 (x_ε - y_ε)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      _ ≤ ‖WithLp.toLp 2 (A *ᵥ (x_ε - y_ε))‖ + ‖WithLp.toLp 2 (E *ᵥ (x_ε - y_ε))‖ := by
          rw [hvec]; exact norm_sub_le _ _
      _ = ‖WithLp.toLp 2 (E *ᵥ y_ε)‖ + ‖WithLp.toLp 2 (E *ᵥ (x_ε - y_ε))‖ := by rw [hnorm_A]
  have hE1 := frobeniusNorm_mulVec_le E y_ε
  have hE2 := frobeniusNorm_mulVec_le E (x_ε - y_ε)
  have hhalf : ‖WithLp.toLp 2 (E *ᵥ (x_ε - y_ε))‖ ≤
      ((1 + σ) / 2) * ‖WithLp.toLp 2 (x_ε - y_ε)‖ := by
    calc ‖WithLp.toLp 2 (E *ᵥ (x_ε - y_ε))‖
        ≤ Real.sqrt (∑ i : V, ∑ j : V, (E i j) ^ 2) * ‖WithLp.toLp 2 (x_ε - y_ε)‖ := hE2
      _ ≤ ((1 + σ) / 2) * ‖WithLp.toLp 2 (x_ε - y_ε)‖ :=
          mul_le_mul_of_nonneg_right (hE_le.trans hδ) (norm_nonneg _)
  have hstep : ((1 + σ) / 2) * ‖WithLp.toLp 2 (x_ε - y_ε)‖ ≤
      CB * ‖WithLp.toLp 2 δ‖ * ‖WithLp.toLp 2 y_ε‖ := by
    have hE1' : ‖WithLp.toLp 2 (E *ᵥ y_ε)‖ ≤ CB * ‖WithLp.toLp 2 δ‖ * ‖WithLp.toLp 2 y_ε‖ :=
      hE1.trans (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _))
    linarith
  have hdiff_eq : WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε = WithLp.toLp 2 (x_ε - y_ε) := by
    apply WithLp.ofLp_injective 2; rfl
  rw [hdiff_eq]
  have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 / (1 + σ) by positivity)
  have hcancel : (2 / (1 + σ)) * (((1 + σ) / 2) * ‖WithLp.toLp 2 (x_ε - y_ε)‖) =
      ‖WithLp.toLp 2 (x_ε - y_ε)‖ := by
    field_simp [hσ.ne']
  linarith

end PerturbedLinearAlgebra

section ConductanceBoundAndErratum

variable {V : Type*} [Fintype V] [DecidableEq V]

private def NprConductanceBoundAt (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.resistorNetwork 1).supportGraph.Adj]
    [Fintype (G.resistorNetwork 1).supportGraph.edgeSet]
    (orient : (G.resistorNetwork 1).supportGraph.edgeSet → V × V)
    (β σ : ℝ) (δ : (G.resistorNetwork 1).supportGraph.edgeSet → ℝ)
    (s : V) (τ ε_scale : ℝ) : Prop :=
  let N := G.resistorNetwork 1
  ∀ (S_star F : Finset V),
    IsMinConductanceSweepSet N (perturbedNprApproxSol N orient β σ δ s) S_star →
    s ∈ F → F ≠ Finset.univ →
    (edgeBoundary G S_star).card ≤ (edgeBoundary G F).card →
    subsetVolume N F = τ * subsetVolume N S_star →
    subsetVolume N F ≤ subsetVolume N Fᶜ →
    subsetVolume N S_star ≤ subsetVolume N S_starᶜ →
    conductance N S_star < (1 / (ε_scale * (1 + σ) ^ 2)) * conductance N F

private lemma edge_sq_strict_of_perturbation
    {σ C M_y gap ζ ε_scale τ norm_δ d_x d_y yu yv : ℝ}
    (hσ_nn : 0 ≤ σ) (hC_nn : 0 ≤ C) (hMy_nn : 0 ≤ M_y)
    (hgap_pos : 0 < gap) (hζ : 0 < ζ) (hnorm_nn : 0 ≤ norm_δ)
    (hδ2 : norm_δ < gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1))
    (hζ_eq : ζ = ε_scale * (1 + σ) ^ 2 * τ)
    (hdy_def : d_y = yu - yv) (hyu : |yu| ≤ M_y) (hyv : |yv| ≤ M_y)
    (hdiff_d : |d_x - d_y| ≤ 2 * C * norm_δ)
    (hedge_gap : ((1 + σ) * d_y) ^ 2 + ζ ≤ 1 - gap) :
    d_x ^ 2 + ε_scale * τ < 1 / (1 + σ) ^ 2 := by
  have h1σ : 0 < 1 + σ := by linarith
  have h1σ_sq_ge : 1 ≤ (1 + σ) ^ 2 := by nlinarith
  have h1σ_sq_pos : 0 < (1 + σ) ^ 2 := by positivity
  have hgap_le_one : gap ≤ 1 := by nlinarith [sq_nonneg ((1 + σ) * d_y)]
  have hsum_d : |d_x + d_y| ≤ 2 * C * norm_δ + 4 * (M_y + 1) := by
    calc |d_x + d_y| = |(d_x - d_y) + 2 * d_y| := by ring_nf
      _ ≤ |d_x - d_y| + |2 * d_y| := abs_add_le _ _
      _ = |d_x - d_y| + 2 * |yu - yv| := by
          rw [hdy_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * C * norm_δ + 2 * (|yu| + |yv|) := by linarith [abs_sub yu yv]
      _ ≤ 2 * C * norm_δ + 4 * (M_y + 1) := by
          have : 2 * (|yu| + |yv|) ≤ 4 * (M_y + 1) := by
            have := add_le_add hyu hyv
            nlinarith
          linarith
  have h2C_le : 2 * C * norm_δ ≤ 2 * (M_y + 1) := by
    have hdenom_pos : 0 < 12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1 := by positivity
    have h1 : 2 * C * norm_δ ≤ 2 * (C + 1) *
        (gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)) := by nlinarith
    have h2 : 2 * (C + 1) * (gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)) ≤
        2 * (M_y + 1) := by
      rw [mul_div_assoc', div_le_iff₀ hdenom_pos]
      have hp1 : 1 ≤ (1 + σ) ^ 2 * (M_y + 1) := by nlinarith
      have hp2 : C + 1 ≤ (1 + σ) ^ 2 * (C + 1) * (M_y + 1) := by nlinarith
      nlinarith
    exact h1.trans h2
  have hsum_le : |d_x + d_y| ≤ 6 * (M_y + 1) := by linarith
  have hdiff_le : |d_x - d_y| ≤ 2 * (C + 1) * norm_δ := by nlinarith
  have habs_prod : |(d_x - d_y) * (d_x + d_y)| ≤ 12 * (C + 1) * (M_y + 1) * norm_δ := by
    rw [abs_mul]
    calc |d_x - d_y| * |d_x + d_y|
        ≤ (2 * (C + 1) * norm_δ) * (6 * (M_y + 1)) :=
          mul_le_mul hdiff_le hsum_le (abs_nonneg _) (by positivity)
      _ = 12 * (C + 1) * (M_y + 1) * norm_δ := by ring
  have hmul_lt : (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1) * norm_δ < gap := by
    have hdenom_pos : 0 < 12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1 := by positivity
    have h := mul_lt_mul_of_pos_left hδ2 hdenom_pos
    rwa [mul_div_cancel₀ _ hdenom_pos.ne'] at h
  have hlt_gap : (1 + σ) ^ 2 * (12 * (C + 1) * (M_y + 1) * norm_δ) < gap := by nlinarith
  have hsq_diff : ((1 + σ) * d_x) ^ 2 - ((1 + σ) * d_y) ^ 2 < gap := by
    have hfac : ((1 + σ) * d_x) ^ 2 - ((1 + σ) * d_y) ^ 2 =
        (1 + σ) ^ 2 * ((d_x - d_y) * (d_x + d_y)) := by ring
    rw [hfac]
    have hle1 : (1 + σ) ^ 2 * ((d_x - d_y) * (d_x + d_y)) ≤
        (1 + σ) ^ 2 * |(d_x - d_y) * (d_x + d_y)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) h1σ_sq_pos.le
    have hle2 : (1 + σ) ^ 2 * |(d_x - d_y) * (d_x + d_y)| ≤
        (1 + σ) ^ 2 * (12 * (C + 1) * (M_y + 1) * norm_δ) :=
      mul_le_mul_of_nonneg_left habs_prod h1σ_sq_pos.le
    linarith
  have hmain : ((1 + σ) * d_x) ^ 2 + ζ < 1 := by linarith
  have hdiv := div_lt_div_of_pos_right hmain h1σ_sq_pos
  have hζ_div : ζ / (1 + σ) ^ 2 = ε_scale * τ := by
    rw [hζ_eq]
    field_simp [h1σ.ne']
  have hdx_div : (((1 + σ) * d_x) ^ 2 + ζ) / (1 + σ) ^ 2 = d_x ^ 2 + ζ / (1 + σ) ^ 2 := by
    field_simp [h1σ.ne']
  rw [hdx_div, hζ_div] at hdiv
  exact hdiv

private theorem perturbed_npr_conductance_lt_explicit (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.resistorNetwork 1).supportGraph.Adj]
    [Fintype (G.resistorNetwork 1).supportGraph.edgeSet]
    (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    {orient : (G.resistorNetwork 1).supportGraph.edgeSet → V × V}
    (horient : IsEdgeOrientation (G.resistorNetwork 1).supportGraph orient)
    {β ζ ε τ ε_scale gap CB C M_y : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) (hε : 0 ≤ ε)
    (hτ : 0 < τ) (hε_scale : 0 < ε_scale) (hgap_pos : 0 < gap)
    (hCB_nn : 0 ≤ CB) (hC_nn : 0 ≤ C) (hMy_nn : 0 ≤ M_y) (s : V)
    (hCB_eq : CB =
      Real.sqrt (∑ i : V, ∑ e : (G.resistorNetwork 1).supportGraph.edgeSet,
        ((orientedIncMatrix (G.resistorNetwork 1).supportGraph orient).pinv i e) ^ 2) *
      Real.sqrt (∑ e : (G.resistorNetwork 1).supportGraph.edgeSet, ∑ j : V,
        (orientedIncMatrix (G.resistorNetwork 1).supportGraph orient e j) ^ 2))
    (hC_eq : C = (2 / (1 + nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s)) * CB *
      ‖WithLp.toLp 2 (perturbedNprZeroDevSol (G.resistorNetwork 1) β
        (nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) s)‖)
    (hMy_eq : M_y = ∑ u : V,
      |perturbedNprZeroDevSol (G.resistorNetwork 1) β
        (nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) s u|)
    (hζ_eq : ζ = ε_scale * (1 + nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) ^ 2 * τ)
    (hBx₀_lt : ∀ e : (G.resistorNetwork 1).supportGraph.edgeSet,
      ((orientedIncMatrix (G.resistorNetwork 1).supportGraph orient *ᵥ
        ((pagerankLinearOperator (G.resistorNetwork 1) β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) e) ^ 2 + ζ ≤ 1 - gap)
    (δ : (G.resistorNetwork 1).supportGraph.edgeSet → ℝ)
    (hδ : ‖WithLp.toLp 2 δ‖ <
      min ((1 + nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) / (2 * (CB + 1)))
        (gap / (12 * (1 + nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) ^ 2 *
          (C + 1) * (M_y + 1) + 1))) :
    NprConductanceBoundAt G orient β
      (nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) δ s τ ε_scale := by
  intro S_star F hS_min hsF hFne hcard_le hvol_eq hvol_F hvol_S
  let N := G.resistorNetwork 1
  let σ := nprDeviationMean N orient β ζ ε s
  let B := orientedIncMatrix N.supportGraph orient
  let y_ε := perturbedNprZeroDevSol N β σ s
  let η₁ := (1 + σ) / (2 * (CB + 1))
  let η₂ := gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)
  have hsupp : N.supportGraph = G := SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos
  have hconnN : N.Connected := N.connected_iff.mpr (by rwa [hsupp])
  have hedgeN : N.supportGraph.edgeSet.Nonempty := by rwa [hsupp]
  have : Nonempty N.supportGraph.edgeSet := hedgeN.to_subtype
  have hσ_nn : 0 ≤ σ := nprDeviationMean_nonneg N hedgeN orient hζ hε s
    (fun e ↦ by linarith [hBx₀_lt e])
  have h1σ : 0 < 1 + σ := by linarith
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
  have hy_diff : ∀ u v : V, (1 + σ) * (y_ε u - y_ε v) = x₀ u - x₀ v := by
    intro u v
    dsimp only [y_ε, perturbedNprZeroDevSol, x₀, c]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [h1σ.ne']
  have hedge_gap : ∀ u v : V, G.Adj u v →
      ((1 + σ) * (y_ε u - y_ε v)) ^ 2 + ζ ≤ 1 - gap := by
    intro u v huv
    have huvN : N.supportGraph.Adj u v := by rwa [hsupp]
    let e : N.supportGraph.edgeSet := ⟨s(u, v), N.supportGraph.mem_edgeSet.mpr huvN⟩
    have he_eq : s((orient e).1, (orient e).2) = s(u, v) := horient e
    have hsq_eq : ((1 + σ) * (y_ε u - y_ε v)) ^ 2 = (B *ᵥ x₀) e ^ 2 := by
      rw [hy_diff u v, orientedIncMatrix_mulVec_apply horient]
      rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; ring
      · rw [h1, h2]
    rw [hsq_eq]
    exact hBx₀_lt e
  have hC_bound := norm_perturbedNprApproxSol_sub_zeroDevSol_le N hconnN hedgeN horient hβ h1σ s
  have hδ1 : ‖WithLp.toLp 2 δ‖ < η₁ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : ‖WithLp.toLp 2 δ‖ < η₂ := lt_of_lt_of_le hδ (min_le_right _ _)
  have hCB_cond : CB * ‖WithLp.toLp 2 δ‖ ≤ (1 + σ) / 2 := by
    calc CB * ‖WithLp.toLp 2 δ‖
        ≤ (CB + 1) * η₁ := mul_le_mul (by linarith) hδ1.le (norm_nonneg _) (by positivity)
      _ = (1 + σ) / 2 := by dsimp only [η₁]; field_simp
  let x_ε := perturbedNprApproxSol N orient β σ δ s
  have hx_norm : ‖WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε‖ ≤ C * ‖WithLp.toLp 2 δ‖ := by
    rw [hC_eq, hCB_eq]
    exact hC_bound δ (hCB_eq ▸ hCB_cond)
  have hcoord : ∀ u : V, |x_ε u - y_ε u| ≤ C * ‖WithLp.toLp 2 δ‖ := by
    intro u
    have hsq : |x_ε u - y_ε u| ^ 2 ≤ ‖WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε‖ ^ 2 := by
      have hvec : WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε = WithLp.toLp 2 (x_ε - y_ε) := by
        apply WithLp.ofLp_injective 2; rfl
      rw [hvec, EuclideanSpace.norm_sq_eq]
      have hterm : ‖(x_ε - y_ε) u‖ ^ 2 ≤ ∑ v : V, ‖(x_ε - y_ε) v‖ ^ 2 :=
        Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖(x_ε - y_ε) v‖) (Finset.mem_univ u)
      simpa [Real.norm_eq_abs] using hterm
    have hle : |x_ε u - y_ε u| ≤ ‖WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε‖ := by
      nlinarith [abs_nonneg (x_ε u - y_ε u),
        norm_nonneg (WithLp.toLp 2 x_ε - WithLp.toLp 2 y_ε)]
    exact hle.trans hx_norm
  have hy_le_My : ∀ u : V, |y_ε u| ≤ M_y := fun u ↦ by
    rw [hMy_eq]
    exact Finset.single_le_sum (fun v _ ↦ abs_nonneg (y_ε v)) (Finset.mem_univ u)
  have hedge_strict : ∀ u v : V, G.Adj u v →
      (x_ε u - x_ε v) ^ 2 + ε_scale * τ < 1 / (1 + σ) ^ 2 := by
    intro u v huv
    have hdiff_d : |(x_ε u - x_ε v) - (y_ε u - y_ε v)| ≤ 2 * C * ‖WithLp.toLp 2 δ‖ := by
      calc |(x_ε u - x_ε v) - (y_ε u - y_ε v)|
          = |(x_ε u - y_ε u) - (x_ε v - y_ε v)| := by ring_nf
        _ ≤ |x_ε u - y_ε u| + |x_ε v - y_ε v| := abs_sub _ _
        _ ≤ C * ‖WithLp.toLp 2 δ‖ + C * ‖WithLp.toLp 2 δ‖ :=
            add_le_add (hcoord u) (hcoord v)
        _ = 2 * C * ‖WithLp.toLp 2 δ‖ := by ring
    exact edge_sq_strict_of_perturbation hσ_nn hC_nn hMy_nn hgap_pos hζ
      (norm_nonneg (WithLp.toLp 2 δ)) hδ2 hζ_eq rfl
      (hy_le_My u) (hy_le_My v) hdiff_d (hedge_gap u v huv)
  obtain ⟨ord, k, hk1, hk2, _, rfl, _⟩ := hS_min
  let S_star := sweepSet ord k
  have hS_ne : S_star.Nonempty := sweepSet_nonempty ord hk1 hk2
  have hS_proper : S_star ≠ Finset.univ := sweepSet_ne_univ ord hk2
  have hbd_ne : (edgeBoundary G S_star).Nonempty :=
    edgeBoundary_nonempty_of_connected G hconn hS_ne hS_proper
  let edgeSq : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ (x_ε u - x_ε v) ^ 2, fun u v ↦ by ring⟩
  have hsum_lt : ∑ e ∈ edgeBoundary G S_star, (edgeSq e + ε_scale * τ) <
      ((edgeBoundary G S_star).card : ℝ) / (1 + σ) ^ 2 := by
    have hlt_each : ∀ e ∈ edgeBoundary G S_star, edgeSq e + ε_scale * τ < 1 / (1 + σ) ^ 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := ((mem_edgeBoundary_iff G S_star u v).mp he).1
        simpa [edgeSq] using hedge_strict u v hadj
    calc ∑ e ∈ edgeBoundary G S_star, (edgeSq e + ε_scale * τ)
        < ∑ _e ∈ edgeBoundary G S_star, (1 / (1 + σ) ^ 2) :=
          Finset.sum_lt_sum_of_nonempty hbd_ne hlt_each
      _ = ((edgeBoundary G S_star).card : ℝ) / (1 + σ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hsum_ge : ε_scale * τ * ((edgeBoundary G S_star).card : ℝ) ≤
      ∑ e ∈ edgeBoundary G S_star, (edgeSq e + ε_scale * τ) := by
    calc ε_scale * τ * ((edgeBoundary G S_star).card : ℝ)
        = ∑ _e ∈ edgeBoundary G S_star, (ε_scale * τ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ edgeBoundary G S_star, (edgeSq e + ε_scale * τ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u v => simp [edgeSq, sq_nonneg]
  have hcard_bound : ε_scale * τ * ((edgeBoundary G S_star).card : ℝ) <
      ((edgeBoundary G F).card : ℝ) / (1 + σ) ^ 2 := by
    have hF_ge : ((edgeBoundary G S_star).card : ℝ) / (1 + σ) ^ 2 ≤
        ((edgeBoundary G F).card : ℝ) / (1 + σ) ^ 2 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
    linarith
  have hvolS_pos : 0 < subsetVolume N S_star :=
    subsetVolume_pos_of_connected N hconnN hedgeN hS_ne
  have hphiS : conductance N S_star =
      ((edgeBoundary G S_star).card : ℝ) / subsetVolume N S_star := by
    rw [conductance_eq_div_subsetVolume N hvol_S, cutWeight_resistorNetwork_one G S_star]
  have hphiF : conductance N F =
      ((edgeBoundary G F).card : ℝ) / (τ * subsetVolume N S_star) := by
    rw [conductance_eq_div_subsetVolume N hvol_F, cutWeight_resistorNetwork_one G F, hvol_eq]
  rw [hphiS, hphiF, div_lt_iff₀ hvolS_pos]
  have hrhs : (1 / (ε_scale * (1 + σ) ^ 2)) *
      (((edgeBoundary G F).card : ℝ) / (τ * subsetVolume N S_star)) * subsetVolume N S_star =
      (((edgeBoundary G F).card : ℝ) / (1 + σ) ^ 2) / (ε_scale * τ) := by
    have hvol_ne : subsetVolume N S_star ≠ 0 := hvolS_pos.ne'
    calc (1 / (ε_scale * (1 + σ) ^ 2)) *
        (((edgeBoundary G F).card : ℝ) / (τ * subsetVolume N S_star)) * subsetVolume N S_star
        = (1 / (ε_scale * (1 + σ) ^ 2)) *
          ((((edgeBoundary G F).card : ℝ) / τ / subsetVolume N S_star) *
            subsetVolume N S_star) := by
            rw [div_div]; ring
      _ = (1 / (ε_scale * (1 + σ) ^ 2)) * (((edgeBoundary G F).card : ℝ) / τ) := by
            rw [div_mul_cancel₀ _ hvol_ne]
      _ = (((edgeBoundary G F).card : ℝ) / (1 + σ) ^ 2) / (ε_scale * τ) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
  rw [hrhs, lt_div_iff₀ (mul_pos hε_scale hτ)]
  linarith

/-- **Repaired Proposition 4.5 (`npr.tex:181`)**: On a simple connected unweighted graph `G` with
`E ≠ ∅`, `β > 0`, `ζ > 0`, `ε ≥ 0`, `τ > 0`, `ε_scale > 0`, `ζ = ε_scale (1 + σ)² τ`, and
`(B x₀)_e² + ζ < 1` for every edge `e`, for sufficiently small `‖δ‖₂`, any minimum-conductance
sweep set `S_*^ε` of `x^ε = N(δ)⁺ c` and any reference subset `F` (`s ∈ F`, `F ≠ univ`) with
`vol(F) = τ vol(S_*^ε)`, `vol(F) ≤ vol(Fᶜ)`, `vol(S_*^ε) ≤ vol((S_*^ε)ᶜ)`, and
`|∂(S_*^ε)| ≤ |∂(F)|` satisfy `Φ(S_*^ε) < (ε_scale (1 + σ)²)⁻¹ Φ(F)`. -/
theorem perturbed_npr_conductance_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.resistorNetwork 1).supportGraph.Adj]
    [Fintype (G.resistorNetwork 1).supportGraph.edgeSet]
    (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    {orient : (G.resistorNetwork 1).supportGraph.edgeSet → V × V}
    (horient : IsEdgeOrientation (G.resistorNetwork 1).supportGraph orient)
    {β ζ ε τ ε_scale : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) (hε : 0 ≤ ε)
    (hτ : 0 < τ) (hε_scale : 0 < ε_scale) (s : V)
    (hζ_eq : ζ = ε_scale * (1 + nprDeviationMean (G.resistorNetwork 1) orient β ζ ε s) ^ 2 * τ)
    (hBx₀_lt : ∀ e : (G.resistorNetwork 1).supportGraph.edgeSet,
      ((orientedIncMatrix (G.resistorNetwork 1).supportGraph orient *ᵥ
        ((pagerankLinearOperator (G.resistorNetwork 1) β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) e) ^ 2 + ζ < 1) :
    let N := G.resistorNetwork 1
    let σ := nprDeviationMean N orient β ζ ε s
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (δ : N.supportGraph.edgeSet → ℝ),
      ‖WithLp.toLp 2 δ‖ < η₀ →
      ∀ (S_star F : Finset V),
        IsMinConductanceSweepSet N (perturbedNprApproxSol N orient β σ δ s) S_star →
        s ∈ F → F ≠ Finset.univ →
        (edgeBoundary G S_star).card ≤ (edgeBoundary G F).card →
        subsetVolume N F = τ * subsetVolume N S_star →
        subsetVolume N F ≤ subsetVolume N Fᶜ →
        subsetVolume N S_star ≤ subsetVolume N S_starᶜ →
        conductance N S_star < (1 / (ε_scale * (1 + σ) ^ 2)) * conductance N F := by
  intro N σ
  have hsupp : N.supportGraph = G := SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos
  have hedgeN : N.supportGraph.edgeSet.Nonempty := by rwa [hsupp]
  have : Nonempty N.supportGraph.edgeSet := hedgeN.to_subtype
  let B := orientedIncMatrix N.supportGraph orient
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
  obtain ⟨e_max, _, he_max⟩ := Finset.exists_max_image Finset.univ
    (fun e : N.supportGraph.edgeSet ↦ (B *ᵥ x₀) e ^ 2 + ζ) Finset.univ_nonempty
  obtain ⟨gap, hgap_pos, hgap_eq⟩ : ∃ gap : ℝ, 0 < gap ∧
      gap = 1 - ((B *ᵥ x₀) e_max ^ 2 + ζ) :=
    ⟨_, sub_pos.mpr (hBx₀_lt e_max), rfl⟩
  have hgap_le : ∀ e : N.supportGraph.edgeSet, (B *ᵥ x₀) e ^ 2 + ζ ≤ 1 - gap := fun e ↦ by
    have hle := he_max e (Finset.mem_univ e)
    linarith
  have hσ_nn : 0 ≤ σ := nprDeviationMean_nonneg N hedgeN orient hζ hε s (fun e ↦ (hBx₀_lt e).le)
  have h1σ : 0 < 1 + σ := by linarith
  obtain ⟨CB, hCB_nn, hCB_eq⟩ : ∃ CB : ℝ, 0 ≤ CB ∧
      CB = Real.sqrt (∑ i : V, ∑ e : N.supportGraph.edgeSet, (B.pinv i e) ^ 2) *
        Real.sqrt (∑ e : N.supportGraph.edgeSet, ∑ j : V, (B e j) ^ 2) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C, hC_nn, hC_eq⟩ : ∃ C : ℝ, 0 ≤ C ∧
      C = (2 / (1 + σ)) * CB * ‖WithLp.toLp 2 (perturbedNprZeroDevSol N β σ s)‖ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_y, hMy_nn, hMy_eq⟩ : ∃ M_y : ℝ, 0 ≤ M_y ∧
      M_y = ∑ u : V, |perturbedNprZeroDevSol N β σ s u| :=
    ⟨_, Finset.sum_nonneg fun u _ ↦ abs_nonneg _, rfl⟩
  refine ⟨min ((1 + σ) / (2 * (CB + 1))) (gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)),
    lt_min (by positivity) (by positivity), fun δ hδ ↦ ?_⟩
  exact perturbed_npr_conductance_lt_explicit G hconn hedge horient hβ hζ hε hτ hε_scale hgap_pos
    hCB_nn hC_nn hMy_nn s hCB_eq hC_eq hMy_eq hζ_eq hgap_le δ hδ

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact Continuous.congr (h1.add h2) fun a ↦ (Finset.sum_insert (f := fun j ↦ f j a) hi).symm

/-- **Small-`ε` asymptotic corollary of Proposition 4.5 (`npr.tex:188-201`)**: since
`δ(ε) = nprDeviationVec ... → 0` as `ε → 0⁺`, for sufficiently small `ε > 0` the exact deviation
vector satisfies `‖δ(ε)‖₂ < η₀` and hence the conductance inequality holds directly. -/
theorem perturbed_npr_conductance_lt_of_small_eps (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.resistorNetwork 1).supportGraph.Adj]
    [Fintype (G.resistorNetwork 1).supportGraph.edgeSet]
    (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    {orient : (G.resistorNetwork 1).supportGraph.edgeSet → V × V}
    (horient : IsEdgeOrientation (G.resistorNetwork 1).supportGraph orient)
    {β ζ : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) (s : V)
    (hBx₀_lt : ∀ e : (G.resistorNetwork 1).supportGraph.edgeSet,
      ((orientedIncMatrix (G.resistorNetwork 1).supportGraph orient *ᵥ
        ((pagerankLinearOperator (G.resistorNetwork 1) β)⁻¹ *ᵥ (β • teleportVec s) -
          ((Fintype.card V : ℝ)⁻¹) • onesVec V)) e) ^ 2 + ζ < 1) :
    let N := G.resistorNetwork 1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let σ := nprDeviationMean N orient β ζ ε s
      let δ := nprDeviationVec N orient β ζ ε s
      ∀ (τ ε_scale : ℝ) (S_star F : Finset V),
        0 < τ → 0 < ε_scale → ζ = ε_scale * (1 + σ) ^ 2 * τ →
        IsMinConductanceSweepSet N (perturbedNprApproxSol N orient β σ δ s) S_star →
        s ∈ F → F ≠ Finset.univ →
        (edgeBoundary G S_star).card ≤ (edgeBoundary G F).card →
        subsetVolume N F = τ * subsetVolume N S_star →
        subsetVolume N F ≤ subsetVolume N Fᶜ →
        subsetVolume N S_star ≤ subsetVolume N S_starᶜ →
        conductance N S_star < (1 / (ε_scale * (1 + σ) ^ 2)) * conductance N F := by
  intro N
  have hsupp : N.supportGraph = G := SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos
  have hedgeN : N.supportGraph.edgeSet.Nonempty := by rwa [hsupp]
  have : Nonempty N.supportGraph.edgeSet := hedgeN.to_subtype
  let B := orientedIncMatrix N.supportGraph orient
  let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
  let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
  obtain ⟨e_max, _, he_max⟩ := Finset.exists_max_image Finset.univ
    (fun e : N.supportGraph.edgeSet ↦ (B *ᵥ x₀) e ^ 2 + ζ) Finset.univ_nonempty
  obtain ⟨gap, hgap_pos, hgap_eq⟩ : ∃ gap : ℝ, 0 < gap ∧
      gap = 1 - ((B *ᵥ x₀) e_max ^ 2 + ζ) :=
    ⟨_, sub_pos.mpr (hBx₀_lt e_max), rfl⟩
  have hgap_le : ∀ e : N.supportGraph.edgeSet, (B *ᵥ x₀) e ^ 2 + ζ ≤ 1 - gap := fun e ↦ by
    have hle := he_max e (Finset.mem_univ e)
    linarith
  obtain ⟨CB, hCB_nn, hCB_eq⟩ : ∃ CB : ℝ, 0 ≤ CB ∧
      CB = Real.sqrt (∑ i : V, ∑ e : N.supportGraph.edgeSet, (B.pinv i e) ^ 2) *
        Real.sqrt (∑ e : N.supportGraph.edgeSet, ∑ j : V, (B e j) ^ 2) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_σ, hM_σ_nn, hM_σ_eq⟩ : ∃ M_σ : ℝ, 0 ≤ M_σ ∧
      M_σ = ((Fintype.card N.supportGraph.edgeSet : ℝ)⁻¹) *
        ∑ e : N.supportGraph.edgeSet, ((B *ᵥ x₀) e ^ 2 + ζ) ^ (-(1 : ℝ) / 2) := by
    refine ⟨_, mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg ?_ _), rfl⟩
    exact le_of_lt (lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _)))
  obtain ⟨C_max, hC_max_nn, hC_max_eq⟩ : ∃ C_max : ℝ, 0 ≤ C_max ∧
      C_max = 2 * CB * ‖WithLp.toLp 2 x₀‖ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_x, hM_x_nn, hM_x_eq⟩ : ∃ M_x : ℝ, 0 ≤ M_x ∧ M_x = ∑ u : V, |x₀ u| :=
    ⟨_, Finset.sum_nonneg fun u _ ↦ abs_nonneg _, rfl⟩
  let η_unif : ℝ := min (1 / (2 * (CB + 1)))
    (gap / (12 * (M_σ + 1) ^ 2 * (C_max + 1) * (M_x + 1) + 1))
  have hη_unif_pos : 0 < η_unif := lt_min (by positivity) (by positivity)
  have hid : Continuous (fun ε : ℝ ↦ -ε / 2) := (continuous_id (X := ℝ)).neg.div_const 2
  have hcoord_cont : ∀ e : N.supportGraph.edgeSet,
      Continuous (fun ε : ℝ ↦ nprDeviationVec N orient β ζ ε s e) := by
    intro e
    dsimp only [nprDeviationVec, nprDeviationMean]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hadamardRpow_apply, hadamardPow_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    have hbase_pos : ∀ e' : N.supportGraph.edgeSet,
        0 < (B *ᵥ x₀) e' ^ 2 + ζ := fun e' ↦
      lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))
    refine Continuous.sub ?_ ?_
    · exact Continuous.rpow continuous_const hid (fun _ ↦ Or.inl (hbase_pos e).ne')
    · refine continuous_const.add
        ((continuous_const.mul (continuous_finset_sum' Finset.univ _ fun e' _ ↦ ?_)).sub
          continuous_const)
      exact Continuous.rpow continuous_const hid (fun _ ↦ Or.inl (hbase_pos e').ne')
  have hcont : Continuous (fun ε : ℝ ↦
      ‖WithLp.toLp 2 (nprDeviationVec N orient β ζ ε s)‖) := by
    have heq : (fun ε : ℝ ↦ ‖WithLp.toLp 2 (nprDeviationVec N orient β ζ ε s)‖) =
        fun ε : ℝ ↦ Real.sqrt (∑ e : N.supportGraph.edgeSet,
          ‖nprDeviationVec N orient β ζ ε s e‖ ^ 2) := by
      ext ε
      rw [EuclideanSpace.norm_eq]
    rw [heq]
    exact Continuous.sqrt (continuous_finset_sum' Finset.univ _ fun e _ ↦
      ((hcoord_cont e).norm).pow 2)
  have hzero : ‖WithLp.toLp 2 (nprDeviationVec N orient β ζ 0 s)‖ = 0 := by
    have hm_pos : 0 < (Fintype.card N.supportGraph.edgeSet : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hvec0 : nprDeviationVec N orient β ζ 0 s = 0 := by
      ext e
      simp only [nprDeviationVec, nprDeviationMean, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        hadamardRpow_apply, onesVec_apply, smul_eq_mul, mul_one, neg_zero, zero_div,
        Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel₀ hm_pos.ne', sub_self, Pi.zero_apply]
      norm_num
    rw [hvec0]
    simp
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ ‖WithLp.toLp 2 (nprDeviationVec N orient β ζ ε s)‖) (nhds 0) (nhds 0) := by
    have h0 := hcont.tendsto 0
    rwa [hzero] at h0
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨δ_ball, hδ_ball_pos, hball⟩ :=
    Metric.eventually_nhds_iff.mp (htend (η_unif / 2) (half_pos hη_unif_pos))
  refine ⟨min 1 δ_ball, lt_min one_pos hδ_ball_pos,
    fun ε hε0 hε_lt τ ε_scale S_star F hτ hε_scale hζ_eq ↦ ?_⟩
  let σ := nprDeviationMean N orient β ζ ε s
  let δ := nprDeviationVec N orient β ζ ε s
  have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))
  have hε_ball : ε < δ_ball := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hσ_nn : 0 ≤ σ := nprDeviationMean_nonneg N hedgeN orient hζ hε0.le s (fun e ↦ (hBx₀_lt e).le)
  have h1σ_ge1 : 1 ≤ 1 + σ := by linarith
  have h1σ_pos : 0 < 1 + σ := by linarith
  have h1σ_le : 1 + σ ≤ M_σ := by
    rw [hM_σ_eq]
    dsimp only [σ, nprDeviationMean]
    simp only [hadamardRpow_apply, Pi.add_apply, hadamardPow_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one, add_sub_cancel]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hpos : 0 < (B *ᵥ x₀) e ^ 2 + ζ :=
      lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))
    exact Real.rpow_le_rpow_of_exponent_ge hpos (hBx₀_lt e).le (by linarith)
  let y_ε := perturbedNprZeroDevSol N β σ s
  have hy_norm : ‖WithLp.toLp 2 y_ε‖ ≤ ‖WithLp.toLp 2 x₀‖ := by
    have hy_vec : WithLp.toLp 2 y_ε = (1 / (1 + σ)) • WithLp.toLp 2 x₀ := by
      apply WithLp.ofLp_injective 2
      rfl
    rw [hy_vec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiv_le : 1 / (1 + σ) ≤ 1 := div_le_one_of_le₀ h1σ_ge1 h1σ_pos.le
    calc (1 / (1 + σ)) * ‖WithLp.toLp 2 x₀‖ ≤ 1 * ‖WithLp.toLp 2 x₀‖ :=
          mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      _ = ‖WithLp.toLp 2 x₀‖ := one_mul _
  obtain ⟨C, hC_nn, hC_eq⟩ : ∃ C : ℝ, 0 ≤ C ∧
      C = (2 / (1 + σ)) * CB * ‖WithLp.toLp 2 y_ε‖ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_y, hMy_nn, hMy_eq⟩ : ∃ M_y : ℝ, 0 ≤ M_y ∧
      M_y = ∑ u : V, |y_ε u| :=
    ⟨_, Finset.sum_nonneg fun u _ ↦ abs_nonneg _, rfl⟩
  have hC_le : C ≤ C_max := by
    rw [hC_eq, hC_max_eq]
    have hdiv_le : 2 / (1 + σ) ≤ 2 := by
      rw [div_le_iff₀ h1σ_pos]
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le hCB_nn) hy_norm (norm_nonneg _)
      (by positivity)
  have hMy_le : M_y ≤ M_x := by
    rw [hMy_eq, hM_x_eq]
    dsimp only [y_ε, perturbedNprZeroDevSol]
    have hdiv_le : 1 / (1 + σ) ≤ 1 := div_le_one_of_le₀ h1σ_ge1 h1σ_pos.le
    calc (∑ u : V, |((1 / (1 + σ)) • x₀) u|)
        = (1 / (1 + σ)) * ∑ u : V, |x₀ u| := by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (show (0 : ℝ) < 1 / (1 + σ) by positivity), ← Finset.mul_sum]
      _ ≤ 1 * ∑ u : V, |x₀ u| :=
          mul_le_mul_of_nonneg_right hdiv_le (Finset.sum_nonneg fun u _ ↦ abs_nonneg _)
      _ = ∑ u : V, |x₀ u| := one_mul _
  have hη_le : η_unif ≤ min ((1 + σ) / (2 * (CB + 1)))
      (gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)) := by
    refine le_min ?_ ?_
    · exact le_trans (min_le_left _ _)
        (div_le_div_of_nonneg_right h1σ_ge1 (by positivity))
    · refine le_trans (min_le_right _ _) (div_le_div_of_nonneg_left hgap_pos.le (by positivity) ?_)
      have hsq_le : (1 + σ) ^ 2 ≤ (M_σ + 1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos h1σ_pos, abs_of_pos (by linarith)]; linarith)
      have h12 : 12 * (1 + σ) ^ 2 * (C + 1) ≤ 12 * (M_σ + 1) ^ 2 * (C_max + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (by linarith)
          (by positivity) (by positivity)
      have hprod : 12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) ≤
          12 * (M_σ + 1) ^ 2 * (C_max + 1) * (M_x + 1) :=
        mul_le_mul h12 (by linarith) (by positivity) (by positivity)
      linarith
  have hnorm_lt : ‖WithLp.toLp 2 δ‖ < min ((1 + σ) / (2 * (CB + 1)))
      (gap / (12 * (1 + σ) ^ 2 * (C + 1) * (M_y + 1) + 1)) := by
    have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_ball)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
    linarith
  exact perturbed_npr_conductance_lt_explicit G hconn hedge horient hβ hζ hε0.le hτ hε_scale
    hgap_pos hCB_nn hC_nn hMy_nn s hCB_eq hC_eq hMy_eq hζ_eq hgap_le δ hnorm_lt S_star F

/-- **Exact cut-size identity (`npr.tex:184-185`)**: if `s ∈ F` and no edge of `∂(F)` contains `s`,
then removing `s` from `F` increases `|∂(F)|` by exactly `deg(s)`:
`|∂(F \ {s})| = |∂(F)| + deg(s)`. -/
theorem card_edgeBoundary_erase_start_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset V} {s : V} (hsF : s ∈ F)
    (hno_inc : ∀ e ∈ edgeBoundary G F, s ∉ e) :
    (edgeBoundary G (F.erase s)).card = (edgeBoundary G F).card + G.degree s := by
  let emb : V ↪ Sym2 V := ⟨fun u ↦ s(s, u), fun u v h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exact h2.trans h1⟩
  have hdisj : Disjoint (edgeBoundary G F) ((G.neighborFinset s).map emb) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.mp he2 with ⟨u, _, he_eq⟩
    rw [← he_eq] at he1
    exact hno_inc s(s, u) he1 (Sym2.mem_mk_left s u)
  have hunion : edgeBoundary G (F.erase s) =
      edgeBoundary G F ∪ (G.neighborFinset s).map emb := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeBoundary_iff, Finset.mem_erase, Finset.mem_union, Finset.mem_map,
        SimpleGraph.mem_neighborFinset, emb]
      constructor
      · rintro ⟨hadj, ⟨⟨hu_ne, huF⟩, hv⟩ | ⟨⟨hv_ne, hvF⟩, hu⟩⟩
        · by_cases hvs : v = s
          · subst hvs
            exact Or.inr ⟨u, hadj.symm, Sym2.eq_swap⟩
          · exact Or.inl ⟨hadj, Or.inl ⟨huF, fun hvF ↦ hv ⟨hvs, hvF⟩⟩⟩
        · by_cases hus : u = s
          · subst hus
            exact Or.inr ⟨v, hadj, rfl⟩
          · exact Or.inl ⟨hadj, Or.inr ⟨hvF, fun huF ↦ hu ⟨hus, huF⟩⟩⟩
      · rintro (⟨hadj, ⟨huF, hvF⟩ | ⟨hvF, huF⟩⟩ | ⟨w, hsw, heq⟩)
        · have hus : u ≠ s := fun h ↦ hno_inc s(u, v)
            ((mem_edgeBoundary_iff G F u v).mpr ⟨hadj, Or.inl ⟨huF, hvF⟩⟩)
            (h ▸ Sym2.mem_mk_left u v)
          exact ⟨hadj, Or.inl ⟨⟨hus, huF⟩, fun h ↦ hvF h.2⟩⟩
        · have hvs : v ≠ s := fun h ↦ hno_inc s(u, v)
            ((mem_edgeBoundary_iff G F u v).mpr ⟨hadj, Or.inr ⟨hvF, huF⟩⟩)
            (h ▸ Sym2.mem_mk_right u v)
          exact ⟨hadj, Or.inr ⟨⟨hvs, hvF⟩, fun h ↦ huF h.2⟩⟩
        · rcases Sym2.eq_iff.mp heq with ⟨hsu, hwv⟩ | ⟨hsv, hwu⟩
          · subst hsu; subst hwv
            have hwF : w ∈ F := by
              by_contra hwF
              exact hno_inc s(s, w)
                ((mem_edgeBoundary_iff G F s w).mpr ⟨hsw, Or.inl ⟨hsF, hwF⟩⟩)
                (Sym2.mem_mk_left s w)
            exact ⟨hsw, Or.inr ⟨⟨hsw.ne', hwF⟩, fun h ↦ h.1 rfl⟩⟩
          · subst hsv; subst hwu
            have hwF : w ∈ F := by
              by_contra hwF
              exact hno_inc s(w, s)
                ((mem_edgeBoundary_iff G F w s).mpr ⟨hsw.symm, Or.inr ⟨hsF, hwF⟩⟩)
                (Sym2.mem_mk_right w s)
            exact ⟨hsw.symm, Or.inl ⟨⟨hsw.ne', hwF⟩, fun h ↦ h.1 rfl⟩⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- **Source erratum disproof (`npr.tex:184-185`)**: on any simple connected graph `G` with
`E ≠ ∅`, no subset `F` containing `s` with no boundary edge incident to `s` can maximize
`|∂(F)|`. -/
theorem not_max_card_edgeBoundary_of_not_incident (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hedge : G.edgeSet.Nonempty) {F : Finset V} {s : V}
    (hsF : s ∈ F) (hno_inc : ∀ e ∈ edgeBoundary G F, s ∉ e) :
    ¬ ∀ A : Finset V, (edgeBoundary G A).card ≤ (edgeBoundary G F).card := by
  intro hmax
  have hdeg_pos : 0 < G.degree s := by
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      obtain ⟨w⟩ := hconn.preconnected s a
      cases w with
      | nil => exact (SimpleGraph.degree_pos_iff_exists_adj G s).mpr ⟨b, hab⟩
      | @cons _ u _ hadj _ => exact (SimpleGraph.degree_pos_iff_exists_adj G s).mpr ⟨u, hadj⟩
  have hle := hmax (F.erase s)
  rw [card_edgeBoundary_erase_start_eq G hsF hno_inc] at hle
  omega

/-- Concrete counterexample on the path graph `P₃` (`SimpleGraph (Fin 3)`): the two bullet
hypotheses on `F` in `npr.tex:184-185` are mutually inconsistent (`F = {0, 1}` avoids `s = 0` on its
boundary `{1, 2}` of size `1`, while `{0, 2}` has boundary size `2`), whereas replacing maximality
with `|∂(S)| ≤ |∂(F)|` makes all hypotheses jointly satisfiable. -/
theorem counterexample_prop4_5_fin_three :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((1 : Fin 3), 2)}
    P3.Connected ∧ P3.edgeSet.Nonempty ∧
    (∀ F : Finset (Fin 3), (0 : Fin 3) ∈ F → (∀ e ∈ edgeBoundary P3 F, (0 : Fin 3) ∉ e) →
      ¬ ∀ A : Finset (Fin 3), (edgeBoundary P3 A).card ≤ (edgeBoundary P3 F).card) ∧
    (∃ F : Finset (Fin 3), (0 : Fin 3) ∈ F ∧ F ≠ Finset.univ ∧
      (∀ e ∈ edgeBoundary P3 F, (0 : Fin 3) ∉ e) ∧
      (∀ S : Finset (Fin 3), S = {(0 : Fin 3)} ∨ S = {(0 : Fin 3), 1} →
        (edgeBoundary P3 S).card ≤ (edgeBoundary P3 F).card)) := by
  intro P3
  have hconn : P3.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil⟩
    · exact ⟨@SimpleGraph.Walk.cons _ P3 _ (1 : Fin 3) _ (by decide)
        (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil⟩
    · exact ⟨@SimpleGraph.Walk.cons _ P3 _ (1 : Fin 3) _ (by decide)
        (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.nil⟩
  have hedge : P3.edgeSet.Nonempty := ⟨s((0 : Fin 3), 1), by decide⟩
  refine ⟨hconn, hedge, fun F hsF hno_inc ↦
    not_max_card_edgeBoundary_of_not_incident P3 hconn hedge hsF hno_inc,
    ⟨{(0 : Fin 3), 1}, by decide, by decide, by decide, ?_⟩⟩
  rintro S (rfl | rfl) <;> decide

end ConductanceBoundAndErratum

end Papers.arxiv_2409_01834
