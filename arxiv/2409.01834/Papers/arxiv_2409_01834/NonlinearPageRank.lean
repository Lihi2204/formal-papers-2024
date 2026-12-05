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

public import Papers.arxiv_2409_01834.PageRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.Instances.Matrix

/-!
# Nonlinear PageRank Problem, `p = 2` Equivalence, and Perturbation Expansion

This module formalizes Section 4 (`sec:npr`) of Kodsi and Pasadakis, *Nonlinear PageRank Problem
for Local Graph Partitioning* (`arXiv:2409.01834`), up to the Perturbed Nonlinear PageRank
residual bound (`prop:perturb`):

1. **Gradient of `‖B x‖_p^p` (`npr.tex:9`, Proposition 4.1)**:
   `hasFDerivAt_pNormPow` and `hasDerivAt_pNormPow_update` prove that for `p ∈ (1, ∞)`,
   `∂/∂x (‖B x‖_p^p) = p (|B x|^∘(p - 2) ⊙ B x)ᵀ B`.
2. **Nonlinear PageRank operator (`npr.tex:35–41`)**:
   `nprEdgeWeight`, `nprEdgeMap`, and `nprOperator`:
   `T B⁺ (((B x)^∘2 + ζ q)^∘((p - 2)/2) ⊙ B x) = β r`.
3. **Incidence pseudoinverse projector**:
   `one_sub_pinv_mul_orientedIncMatrix`: `I - B⁺ B = (1 / n) Q` on any simple connected graph.
4. **Equivalence at `p = 2`**:
   `nprOperator_two_eq` and `p2_min_norm_leastSquares_sol`: the minimal least-squares solution at
   `p = 2` is `x₀ = c - (1 / n) q` where `c = β T⁻¹ r`, and `‖(1 / n) q‖₂ = 1 / √n → 0`.
5. **Perturbed Nonlinear PageRank expansion**:
   `perturbedNprResidualAt` and `exists_perturbed_npr_expansion`: existence of
   `x(ε) = x₀ + ε x₁ + O(ε²)` satisfying the residual norm bound
   `‖β r - T B⁺ (((B x₀)^∘2 + ζ q)^∘(-ε/2) ⊙ B x(ε))‖₂ ≤ h₁ / √n + (h₂ / √n) ε + h₃ ε²`
   with `h₁ = (β + 1) + √((w_max / w_min) Δ)`.

## Main declarations

- `Papers.arxiv_2409_01834.pNormPow`, `Papers.arxiv_2409_01834.hasFDerivAt_pNormPow`,
  `Papers.arxiv_2409_01834.hasDerivAt_pNormPow_update`
- `Papers.arxiv_2409_01834.nprEdgeWeight`, `Papers.arxiv_2409_01834.nprEdgeMap`,
  `Papers.arxiv_2409_01834.nprOperator`
- `Papers.arxiv_2409_01834.one_sub_pinv_mul_orientedIncMatrix`,
  `Papers.arxiv_2409_01834.p2_min_norm_leastSquares_sol`,
  `Papers.arxiv_2409_01834.norm_inv_card_smul_onesVec`
- `Papers.arxiv_2409_01834.perturbedNprResidualAt`,
  `Papers.arxiv_2409_01834.exists_perturbed_npr_expansion`

## Source correspondence

- `npr.tex`:
  - `npr.tex:9` (Proposition 4.1): `hasFDerivAt_pNormPow`, `hasDerivAt_pNormPow_update`.
  - `\label{prop:mp}`: `one_sub_pinv_mul_orientedIncMatrix`.
  - `\label{prop:p2equiv}`: `p2_min_norm_leastSquares_sol`, `norm_inv_card_smul_onesVec`.
  - `\label{prop:perturb}`, `\label{eq:pnpr}`: `perturbedNprResidualAt`,
    `exists_perturbed_npr_expansion`.

## Formalization Notes

None (Proposition 4.5 at `npr.tex:181` is treated in `PerturbedConductance.lean`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_01834

/-! ### 1. Gradient of `‖B x‖_p^p` and the Nonlinear PageRank Operator -/

section PNormGradient

/-- `p`-th power of the `ℓ_p` norm of `B *ᵥ x`: `‖B x‖_p^p = ∑_e |(B x)_e|^p`. -/
noncomputable def pNormPow {m V : Type*} [Fintype m] [Fintype V] (B : Matrix m V ℝ) (p : ℝ)
    (x : V → ℝ) : ℝ :=
  ∑ e : m, |(B *ᵥ x) e| ^ p

/-- Definitional unfolding of `pNormPow`. -/
theorem pNormPow_def {m V : Type*} [Fintype m] [Fintype V] (B : Matrix m V ℝ) (p : ℝ)
    (x : V → ℝ) :
    pNormPow B p x = ∑ e : m, |(B *ᵥ x) e| ^ p := rfl

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * (|t| ^ (p - 2) * t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
    have heq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds t] (fun s : ℝ ↦ (-s) ^ p) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_neg ht]
    have hpow : (-t) ^ (p - 1) = (-t) ^ (p - 2) * (-t) := by
      rw [← Real.rpow_add_one (neg_pos.mpr ht).ne']
      ring_nf
    rw [hpow]
    ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun s : ℝ ↦ s⁻¹ • (|0 + s| ^ p - |0| ^ p)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun s : ℝ ↦ s⁻¹ * |s| ^ p) := by
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [Real.zero_rpow (zero_lt_one.trans hp).ne', smul_eq_mul]
    refine Filter.Tendsto.congr' hslope.symm ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun s : ℝ ↦ ‖s⁻¹ * |s| ^ p‖) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun s : ℝ ↦ |s| ^ (p - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := hs
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p),
        ← div_eq_inv_mul, Real.rpow_sub_one (abs_pos.mpr hs0).ne' p]
    refine Filter.Tendsto.congr' hnorm.symm ?_
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le)
    have h0 : (|0| : ℝ) ^ (p - 1) = 0 := by
      rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    exact h0.symm
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have heq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds t] (fun s : ℝ ↦ s ^ p) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos ht]
    have hpow : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [← Real.rpow_add_one ht.ne']
      ring_nf
    rw [hpow]

/-- **Proposition 4.1 (`npr.tex:9`, Fréchet form)**: For `p ∈ (1, ∞)` and any matrix
`B : Matrix m V ℝ`, the Fréchet derivative of `x ↦ ‖B x‖_p^p` at `x` is the continuous linear
functional `v ↦ p * ((|B x|^∘(p - 2) ⊙ B x) ᵥ* B) ⬝ᵥ v`. -/
theorem hasFDerivAt_pNormPow {m V : Type*} [Fintype m] [Fintype V]
    (B : Matrix m V ℝ) {p : ℝ} (hp : 1 < p) (x : V → ℝ) :
    HasFDerivAt (pNormPow B p)
      (∑ e : m, (p * (|(B *ᵥ x) e| ^ (p - 2) * (B *ᵥ x) e)) •
        ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap)) x := by
  have hterm : ∀ e ∈ (Finset.univ : Finset m),
      HasFDerivAt (fun y : V → ℝ ↦ |(B *ᵥ y) e| ^ p)
        ((p * (|(B *ᵥ x) e| ^ (p - 2) * (B *ᵥ x) e)) •
          ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap)) x := by
    intro e _
    exact (hasDerivAt_abs_rpow hp ((B *ᵥ x) e)).comp_hasFDerivAt x
      ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap).hasFDerivAt
  convert HasFDerivAt.sum hterm using 1
  ext y
  simp [pNormPow_def]

/-- **Proposition 4.1 (`npr.tex:9`, partial-derivative form)**: For `p ∈ (1, ∞)` and `j ∈ V`,
`∂/∂x_j (‖B x‖_p^p) = p * ((|B x|^∘(p - 2) ⊙ B x)ᵀ B)_j`. -/
theorem hasDerivAt_pNormPow_update {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (B : Matrix m V ℝ) {p : ℝ} (hp : 1 < p) (x : V → ℝ) (j : V) :
    HasDerivAt (fun t : ℝ ↦ pNormPow B p (Function.update x j t))
      (p * ((hadamardMul (hadamardRpow (fun e ↦ |(B *ᵥ x) e|) (p - 2)) (B *ᵥ x)) ᵥ* B) j)
      (x j) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x j) • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) (x j) := by
    simpa using ((hasDerivAt_id (x j)).sub_const (x j)).smul_const (Pi.single j (1 : ℝ))
      |>.const_add x
  have hupd : (fun t : ℝ ↦ pNormPow B p (Function.update x j t)) =
      (pNormPow B p) ∘ (fun t : ℝ ↦ x + (t - x j) • Pi.single j (1 : ℝ)) := by
    ext t
    congr 1
    ext v
    by_cases hv : v = j
    · subst hv; simp
    · simp [hv]
  rw [hupd]
  have hcomp := (hasFDerivAt_pNormPow B hp x).comp_hasDerivAt_of_eq (x j) hline (by simp)
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.vecMul, dotProduct, hadamardMul_apply, hadamardRpow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcol : (B *ᵥ Pi.single j (1 : ℝ)) e = B e j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol]
  ring

/-- Regularized edge weight `((B x)^∘2 + ζ q)^∘((p - 2) / 2)`. -/
noncomputable def nprEdgeWeight {m : Type*} (p ζ : ℝ) (z : m → ℝ) : m → ℝ :=
  hadamardRpow (hadamardPow z 2 + ζ • onesVec m) ((p - 2) / 2)

/-- Definitional unfolding of `nprEdgeWeight`. -/
theorem nprEdgeWeight_def {m : Type*} (p ζ : ℝ) (z : m → ℝ) :
    nprEdgeWeight p ζ z = hadamardRpow (hadamardPow z 2 + ζ • onesVec m) ((p - 2) / 2) := rfl

/-- Entrywise evaluation of `nprEdgeWeight`. -/
@[simp, grind =]
theorem nprEdgeWeight_apply {m : Type*} (p ζ : ℝ) (z : m → ℝ) (e : m) :
    nprEdgeWeight p ζ z e = (z e ^ 2 + ζ) ^ ((p - 2) / 2) := by
  simp [nprEdgeWeight_def]

/-- Regularized nonlinear edge map `((B x)^∘2 + ζ q)^∘((p - 2) / 2) ⊙ B x`. -/
noncomputable def nprEdgeMap {m : Type*} (p ζ : ℝ) (z : m → ℝ) : m → ℝ :=
  hadamardMul (nprEdgeWeight p ζ z) z

/-- Definitional unfolding of `nprEdgeMap`. -/
theorem nprEdgeMap_def {m : Type*} (p ζ : ℝ) (z : m → ℝ) :
    nprEdgeMap p ζ z = hadamardMul (nprEdgeWeight p ζ z) z := rfl

/-- Entrywise evaluation of `nprEdgeMap`. -/
@[simp, grind =]
theorem nprEdgeMap_apply {m : Type*} (p ζ : ℝ) (z : m → ℝ) (e : m) :
    nprEdgeMap p ζ z e = (z e ^ 2 + ζ) ^ ((p - 2) / 2) * z e := by
  simp [nprEdgeMap_def]

/-- Nonlinear PageRank operator `x ↦ T B⁺ (((B x)^∘2 + ζ q)^∘((p - 2) / 2) ⊙ B x)`. -/
noncomputable def nprOperator {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) [DecidableRel N.supportGraph.Adj]
    (orient : N.supportGraph.edgeSet → V × V) (β p ζ : ℝ) (x : V → ℝ) : V → ℝ :=
  pagerankLinearOperator N β *ᵥ
    ((orientedIncMatrix N.supportGraph orient).pinv *ᵥ
      nprEdgeMap p ζ (orientedIncMatrix N.supportGraph orient *ᵥ x))

/-- Definitional unfolding of `nprOperator`. -/
theorem nprOperator_def {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) [DecidableRel N.supportGraph.Adj]
    (orient : N.supportGraph.edgeSet → V × V) (β p ζ : ℝ) (x : V → ℝ) :
    nprOperator N orient β p ζ x = pagerankLinearOperator N β *ᵥ
      ((orientedIncMatrix N.supportGraph orient).pinv *ᵥ
        nprEdgeMap p ζ (orientedIncMatrix N.supportGraph orient *ᵥ x)) := rfl

end PNormGradient

/-! ### 2. Incidence Pseudoinverse Projector and `p = 2` Equivalence -/

section P2Equivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 4.2 (`prop:mp`)**: For a simple and connected graph `G` with `n` vertices and
arbitrary edge orientation `orient`, `I - B⁺ B = (1 / n) Q`. -/
theorem one_sub_pinv_mul_orientedIncMatrix {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) {orient : G.edgeSet → V × V} (horient : IsEdgeOrientation G orient) :
    (1 : Matrix V V ℝ) - (orientedIncMatrix G orient).pinv * orientedIncMatrix G orient =
      ((Fintype.card V : ℝ)⁻¹) • onesMatrix V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let B := orientedIncMatrix G orient
  let P : Matrix V V ℝ := 1 - B.pinv * B
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one]
    have hH : (B.pinv * B).IsHermitian := Matrix.isHermitian_pinv_mul B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrArg (1 - ·) hH.eq
  have hP_idem : P * P = P := by
    calc P * P
        = 1 - B.pinv * B - B.pinv * B + B.pinv * (B * B.pinv * B) := by
          simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = P := by
          rw [Matrix.mul_pinv_mul_self B]
          simp only [P]
          abel
  have hBP : B * P = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self B, sub_self]
  have hcol_const : ∀ v : V, ∃ c : ℝ, ∀ u : V, P u v = c := by
    intro v
    have hBv : B *ᵥ (fun u ↦ P u v) = 0 := by
      ext e
      have h0 := congrFun (congrFun hBP e) v
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0
    obtain ⟨c, hc⟩ := (orientedIncMatrix_mulVec_eq_zero_iff_const hconn horient _).mp hBv
    exact ⟨c, fun u ↦ congrFun hc u⟩
  obtain ⟨c₀, hc₀⟩ := hcol_const v₀
  have hall_eq : ∀ u v : V, P u v = c₀ := by
    intro u v
    obtain ⟨cv, hcv⟩ := hcol_const v
    have h1 : P u v = cv := hcv u
    have h2 : P v₀ v = cv := hcv v₀
    have hsym : P v₀ v = P v v₀ := by simpa using congrFun (congrFun hP_symm.eq v) v₀
    rw [h1, ← h2, hsym, hc₀ v]
  have hquad : (Fintype.card V : ℝ) * c₀ ^ 2 = c₀ := by
    have h0 := congrFun (congrFun hP_idem v₀) v₀
    rw [Matrix.mul_apply] at h0
    simp_rw [hall_eq] at h0
    simpa [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc] using h0
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hP0 : P = 0 := by
      ext u v
      rw [hall_eq u v, h0, Matrix.zero_apply]
    have hBB1 : B.pinv * B = (1 : Matrix V V ℝ) := by
      have : (1 : Matrix V V ℝ) - B.pinv * B = 0 := hP0
      exact (sub_eq_zero.mp this).symm
    have hq0 : B *ᵥ onesVec V = 0 := orientedIncMatrix_mulVec_onesVec horient
    have h10 : onesVec V = 0 := by
      calc onesVec V = (1 : Matrix V V ℝ) *ᵥ onesVec V := (Matrix.one_mulVec _).symm
        _ = (B.pinv * B) *ᵥ onesVec V := by rw [hBB1]
        _ = B.pinv *ᵥ (B *ᵥ onesVec V) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hq0, Matrix.mulVec_zero]
    exact one_ne_zero (congrFun h10 v₀)
  have hc₀_val : c₀ = (Fintype.card V : ℝ)⁻¹ := by
    have hfac : c₀ * ((Fintype.card V : ℝ) * c₀ - 1) = 0 := by linarith
    have hlin : (Fintype.card V : ℝ) * c₀ - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hc₀_ne
    exact eq_inv_of_mul_eq_one_right (by linarith)
  ext u v
  change P u v = _
  rw [hall_eq u v, hc₀_val]
  simp [onesMatrix_apply]

/-- At `p = 2`, the Nonlinear PageRank operator simplifies to `T B⁺ B`. -/
theorem nprOperator_two_eq (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β ζ : ℝ) (x : V → ℝ) :
    nprOperator N orient β 2 ζ x =
      pagerankLinearOperator N β *ᵥ
        ((orientedIncMatrix N.supportGraph orient).pinv *ᵥ
          (orientedIncMatrix N.supportGraph orient *ᵥ x)) := by
  rw [nprOperator_def]
  congr 2
  ext e
  simp [nprEdgeMap, nprEdgeWeight]

/-- **Proposition 4.3 (`prop:p2equiv`)**: On a simple connected weighted graph with `E ≠ ∅` and
`β > 0`, let `c = β T⁻¹ r` be the linear PageRank vector. Then `x₀ = c - (1 / n) q` equals
`B⁺ B c = (B⁺ B)⁺ c`, is the unique minimum-norm Euclidean least-squares solution to `(B⁺ B) x ≈ c`,
and satisfies `T B⁺ B x₀ = β r - (1 / n) T q`. -/
theorem p2_min_norm_leastSquares_sol (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hconn : N.Connected)
    (hedge : N.supportGraph.edgeSet.Nonempty)
    {orient : N.supportGraph.edgeSet → V × V} (horient : IsEdgeOrientation N.supportGraph orient)
    {β : ℝ} (hβ : 0 < β) (s : V) (ζ : ℝ) :
    let B := orientedIncMatrix N.supportGraph orient
    let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
    let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
    x₀ = (B.pinv * B) *ᵥ c ∧
      nprOperator N orient β 2 ζ x₀ =
        β • teleportVec s - ((Fintype.card V : ℝ)⁻¹) • (pagerankLinearOperator N β *ᵥ onesVec V) ∧
      (B.pinv * B).IsLeastSquaresSol (WithLp.toLp 2 c) (WithLp.toLp 2 x₀) ∧
      (∀ y : EuclideanSpace ℝ V,
        (B.pinv * B).IsLeastSquaresSol (WithLp.toLp 2 c) y → ‖WithLp.toLp 2 x₀‖ ≤ ‖y‖) := by
  intro B c x₀
  have hdeg : ∀ v : V, 0 < weightedDegree N v := weightedDegree_pos_of_connected N hconn hedge
  have hunit : IsUnit (pagerankLinearOperator N β) := isUnit_pagerankLinearOperator N hdeg hβ
  have hTc : pagerankLinearOperator N β *ᵥ c = β • teleportVec s := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hsum_c : ∑ v : V, c v = 1 := pagerank_sol_sum_eq_one N hdeg hβ s hTc
  have hproj : (1 : Matrix V V ℝ) - B.pinv * B = ((Fintype.card V : ℝ)⁻¹) • onesMatrix V :=
    one_sub_pinv_mul_orientedIncMatrix hconn horient
  have hBBc : x₀ = (B.pinv * B) *ᵥ c := by
    have hsub : c - (B.pinv * B) *ᵥ c = ((Fintype.card V : ℝ)⁻¹) • onesVec V := by
      calc c - (B.pinv * B) *ᵥ c
          = ((1 : Matrix V V ℝ) - B.pinv * B) *ᵥ c := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = (((Fintype.card V : ℝ)⁻¹) • onesMatrix V) *ᵥ c := by rw [hproj]
        _ = ((Fintype.card V : ℝ)⁻¹) • onesVec V := by
            ext v
            simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum_c]
    ext v
    have hv := congrFun hsub v
    dsimp only [x₀]
    simp only [Pi.sub_apply] at hv ⊢
    linarith
  have hpinv_idem : (B.pinv * B).pinv = B.pinv * B := pinv_pinv_mul_self B
  have htoLp : (B.pinv * B).pinv.toEuclideanLin (WithLp.toLp 2 c) = WithLp.toLp 2 x₀ := by
    rw [hpinv_idem]
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hBBc.symm
  refine ⟨hBBc, ?_, ?_, ?_⟩
  · rw [nprOperator_two_eq]
    change pagerankLinearOperator N β *ᵥ (B.pinv *ᵥ (B *ᵥ x₀)) = _
    have hB4 : B.pinv *ᵥ (B *ᵥ x₀) = x₀ := by
      rw [hBBc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (B.pinv * B) B.pinv B, Matrix.pinv_mul_self_mul_pinv B]
    rw [hB4]
    dsimp only [x₀]
    rw [Matrix.mulVec_sub, hTc, Matrix.mulVec_smul]
  · simpa [htoLp] using Matrix.isLeastSquaresSol_pinv (B.pinv * B) (WithLp.toLp 2 c)
  · intro y hy
    simpa [htoLp] using Matrix.norm_pinv_toEuclideanLin_le hy

/-- **Remark (`npr.tex:99`)**: `‖(1 / n) q‖₂ = 1 / √n` for any nonempty finite vertex set `W`. -/
theorem norm_inv_card_smul_onesVec {W : Type*} [Fintype W] [Nonempty W] :
    ‖((Fintype.card W : ℝ)⁻¹) • WithLp.toLp 2 (onesVec W)‖ = 1 / Real.sqrt (Fintype.card W) := by
  have hn_pos : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖WithLp.toLp 2 (onesVec W)‖ ^ 2 = (Fintype.card W : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesVec_apply]
  have hnorm_q : ‖WithLp.toLp 2 (onesVec W)‖ = Real.sqrt (Fintype.card W) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), hnorm_q,
    ← div_eq_inv_mul, div_eq_div_iff hn_pos.ne' (Real.sqrt_ne_zero'.mpr hn_pos),
    one_mul, Real.mul_self_sqrt hn_pos.le]

end P2Equivalence

/-! ### 3. Perturbed Nonlinear PageRank Expansion (`prop:perturb`) -/

section PerturbationExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Residual vector `β r_s - T B⁺ (((B x₀)^∘2 + ζ q)^∘(-ε/2) ⊙ B x)` of the Perturbed Nonlinear
PageRank problem. -/
noncomputable def perturbedNprResidualAt (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β ζ : ℝ) (s : V) (x₀ : V → ℝ) (ε : ℝ) (x : V → ℝ) : V → ℝ :=
  β • teleportVec s -
    pagerankLinearOperator N β *ᵥ
      ((orientedIncMatrix N.supportGraph orient).pinv *ᵥ
        hadamardMul
          (hadamardRpow (hadamardPow (orientedIncMatrix N.supportGraph orient *ᵥ x₀) 2 +
            ζ • onesVec N.supportGraph.edgeSet) (-ε / 2))
          (orientedIncMatrix N.supportGraph orient *ᵥ x))

private lemma frobenius_mulVec_norm_le {m n : Type*} [Fintype m] [Fintype n]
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

private lemma norm_pagerankLinearOperator_mulVec_onesVec_le
    (N : ElectricalNetwork.ResistorNetwork V) [DecidableRel N.supportGraph.Adj]
    (hconn : N.Connected) (hedge : N.supportGraph.edgeSet.Nonempty)
    {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_bounds : ∀ u v : V, N.supportGraph.Adj u v →
      w_min ≤ N.conductance u v ∧ N.conductance u v ≤ w_max)
    {Δ : ℕ} (hdeg_le : ∀ v : V, N.supportGraph.degree v ≤ Δ) {β : ℝ} (hβ : 0 < β) :
    ‖WithLp.toLp 2 (pagerankLinearOperator N β *ᵥ onesVec V)‖ ≤
      ((β + 1) + Real.sqrt ((w_max / w_min) * (Δ : ℝ))) * Real.sqrt (Fintype.card V) := by
  have hdeg_pos : ∀ v : V, 0 < weightedDegree N v := weightedDegree_pos_of_connected N hconn hedge
  have hdeg_ge_min : ∀ u : V, w_min ≤ weightedDegree N u := by
    intro u
    obtain ⟨v, huv⟩ := (SimpleGraph.degree_pos_iff_exists_adj N.supportGraph u).mp (by
      by_contra h0
      have hz : N.supportGraph.degree u = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨e, he⟩ := hedge
      induction e using Sym2.ind with
      | _ a b =>
        have hab : N.supportGraph.Adj a b := N.supportGraph.mem_edgeSet.mp he
        obtain ⟨p⟩ := hconn.preconnected u a
        cases p with
        | nil =>
          exact ((SimpleGraph.degree_pos_iff_exists_adj N.supportGraph u).mpr ⟨b, hab⟩).ne' hz
        | @cons _ w _ hadj _ =>
          exact ((SimpleGraph.degree_pos_iff_exists_adj N.supportGraph u).mpr ⟨w, hadj⟩).ne' hz)
    rw [weightedDegree_eq_sum_neighborFinset]
    have hv_mem : v ∈ N.supportGraph.neighborFinset u := by
      rwa [SimpleGraph.mem_neighborFinset]
    calc w_min ≤ N.conductance u v := (hw_bounds u v huv).1
      _ = N.conductance v u := N.conductance_symm u v
      _ ≤ ∑ k ∈ N.supportGraph.neighborFinset u, N.conductance k u :=
        Finset.single_le_sum (fun k _ ↦ N.conductance_nonneg k u) hv_mem
  have hw_max_nonneg : 0 ≤ w_max := by
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ a b =>
      have hab := hw_bounds a b (N.supportGraph.mem_edgeSet.mp he)
      linarith
  let w : V → ℝ := fun v ↦ ∑ u : V, N.conductance u v / weightedDegree N u
  have hdecomp : pagerankLinearOperator N β *ᵥ onesVec V = (β + 1) • onesVec V - w := by
    ext v
    rw [pagerankLinearOperator_mulVec_apply N hdeg_pos]
    simp [w, onesVec_apply]
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ((w_max / w_min) * (Δ : ℝ)) * (Fintype.card V : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hv_bound : ∀ v : V, ‖(WithLp.toLp 2 w) v‖ ^ 2 ≤
        ((Δ : ℝ) * w_max) * ∑ u : V, N.conductance u v / (weightedDegree N u) ^ 2 := by
      intro v
      simp only [Real.norm_eq_abs, sq_abs]
      have hw_eq : w v = ∑ u ∈ N.supportGraph.neighborFinset v,
          Real.sqrt (N.conductance u v) * (Real.sqrt (N.conductance u v) / weightedDegree N u) := by
        dsimp only [w]
        rw [← Finset.sum_subset (Finset.subset_univ (N.supportGraph.neighborFinset v))]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← mul_div_assoc, Real.mul_self_sqrt (N.conductance_nonneg u v)]
        · intro u _ hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          have h0 : N.conductance u v = 0 := by
            rw [N.conductance_symm]
            exact le_antisymm (not_lt.mp hu) (N.conductance_nonneg v u)
          simp [h0]
      rw [hw_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (N.supportGraph.neighborFinset v)
        (fun u ↦ Real.sqrt (N.conductance u v))
        (fun u ↦ Real.sqrt (N.conductance u v) / weightedDegree N u)
      have hf1 : (∑ u ∈ N.supportGraph.neighborFinset v, Real.sqrt (N.conductance u v) ^ 2) ≤
          (Δ : ℝ) * w_max := by
        calc ∑ u ∈ N.supportGraph.neighborFinset v, Real.sqrt (N.conductance u v) ^ 2
            = ∑ u ∈ N.supportGraph.neighborFinset v, N.conductance u v :=
              Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt (N.conductance_nonneg u v)
          _ ≤ ∑ _u ∈ N.supportGraph.neighborFinset v, w_max := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              rw [SimpleGraph.mem_neighborFinset] at hu
              exact (hw_bounds u v hu.symm).2
          _ = (N.supportGraph.degree v : ℝ) * w_max := by
              simp [SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ (Δ : ℝ) * w_max :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg_le v)) hw_max_nonneg
      have hf2 : (∑ u ∈ N.supportGraph.neighborFinset v,
          (Real.sqrt (N.conductance u v) / weightedDegree N u) ^ 2) =
          ∑ u : V, N.conductance u v / (weightedDegree N u) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (N.supportGraph.neighborFinset v))]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [div_pow, Real.sq_sqrt (N.conductance_nonneg u v)]
        · intro u _ hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          have h0 : N.conductance u v = 0 := by
            rw [N.conductance_symm]
            exact le_antisymm (not_lt.mp hu) (N.conductance_nonneg v u)
          simp [h0]
      rw [hf2] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hf1
        (Finset.sum_nonneg fun u _ ↦ div_nonneg (N.conductance_nonneg u v) (sq_nonneg _)))
    calc ∑ v : V, ‖(WithLp.toLp 2 w) v‖ ^ 2
        ≤ ∑ v : V, ((Δ : ℝ) * w_max) *
            ∑ u : V, N.conductance u v / (weightedDegree N u) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ hv_bound v
      _ = ((Δ : ℝ) * w_max) *
            ∑ v : V, ∑ u : V, N.conductance u v / (weightedDegree N u) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((Δ : ℝ) * w_max) *
            ∑ u : V, (∑ v : V, N.conductance v u) / (weightedDegree N u) ^ 2 := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [N.conductance_symm u v]
      _ = ((Δ : ℝ) * w_max) * ∑ u : V, (weightedDegree N u)⁻¹ := by
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← weightedDegree_def N u, sq, div_mul_cancel_left₀ (hdeg_pos u).ne']
      _ ≤ ((Δ : ℝ) * w_max) * ∑ _u : V, w_min⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_)
            (mul_nonneg (Nat.cast_nonneg _) hw_max_nonneg)
          exact inv_anti₀ hw_min (hdeg_ge_min u)
      _ = ((w_max / w_min) * (Δ : ℝ)) * (Fintype.card V : ℝ) := by
          simp [div_eq_mul_inv]
          ring
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤
      Real.sqrt ((w_max / w_min) * (Δ : ℝ)) * Real.sqrt (Fintype.card V) := by
    have hsqrt := Real.sqrt_le_sqrt hw_sq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (mul_nonneg (div_nonneg hw_max_nonneg hw_min.le) (Nat.cast_nonneg _))] at hsqrt
  have hq_norm : ‖WithLp.toLp 2 (onesVec V)‖ = Real.sqrt (Fintype.card V) := by
    have hsq : ‖WithLp.toLp 2 (onesVec V)‖ ^ 2 = (Fintype.card V : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [onesVec_apply]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖WithLp.toLp 2 (pagerankLinearOperator N β *ᵥ onesVec V)‖ ≤
      (β + 1) * ‖WithLp.toLp 2 (onesVec V)‖ + ‖WithLp.toLp 2 w‖ := by
    have hvec : WithLp.toLp 2 (pagerankLinearOperator N β *ᵥ onesVec V) =
        (β + 1) • WithLp.toLp 2 (onesVec V) - WithLp.toLp 2 w := by
      apply WithLp.ofLp_injective 2
      simpa using hdecomp
    rw [hvec]
    calc ‖(β + 1) • WithLp.toLp 2 (onesVec V) - WithLp.toLp 2 w‖
        ≤ ‖(β + 1) • WithLp.toLp 2 (onesVec V)‖ + ‖WithLp.toLp 2 w‖ := norm_sub_le _ _
      _ = (β + 1) * ‖WithLp.toLp 2 (onesVec V)‖ + ‖WithLp.toLp 2 w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hq_norm] at htri
  linarith

private lemma rpow_neg_half_taylor_bounds {a ζ : ℝ} (hζ : 0 < ζ) (ha : ζ ≤ a)
    {L : ℝ} (hL : |Real.log a| ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let M := max 1 (ζ ^ (-(1 : ℝ) / 2))
    |a ^ (-ε / 2) - 1| ≤ (L / 2 * M) * ε ∧
      |a ^ (-ε / 2) - (1 - (ε / 2) * Real.log a)| ≤ ((L / 2) ^ 2 * M) * ε ^ 2 := by
  intro M
  have ha_pos : 0 < a := lt_of_lt_of_le hζ ha
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hL_nonneg : 0 ≤ L := le_trans (abs_nonneg _) hL
  let φ : ℝ → ℝ := fun s ↦ a ^ (-s / 2)
  have hφ_eq : φ = fun s ↦ Real.exp ((-s / 2) * Real.log a) := by
    ext s
    dsimp only [φ]
    rw [Real.rpow_def_of_pos ha_pos]
    ring_nf
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ ((-Real.log a / 2) * φ s) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ (-t / 2) * Real.log a) (-Real.log a / 2) s := by
      refine (((hasDerivAt_id s).neg.div_const (2 : ℝ)).mul_const (Real.log a)).congr_deriv ?_
      ring
    rw [hφ_eq]
    convert hlin.exp using 1
    ring
  have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖φ s‖ ≤ M := by
    intro s ⟨hs0, hs1⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ha_pos _)]
    rcases le_or_gt 1 a with ha1 | ha1
    · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)) (le_max_left _ _)
    · have hexp : -(1 : ℝ) / 2 ≤ -s / 2 := by linarith
      have h1 : a ^ (-s / 2) ≤ a ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos ha1.le hexp
      have h2 : a ^ (-(1 : ℝ) / 2) ≤ ζ ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ha_pos.le,
          Real.rpow_neg hζ.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hζ _) (Real.rpow_le_rpow hζ.le ha (by norm_num))
      exact le_trans (h1.trans h2) (le_max_right _ _)
  have h1_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t - 1| ≤ (L / 2 * M) * t := by
    intro t ht
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact mul_le_mul (div_le_div_of_nonneg_right hL two_pos.le)
          (hφ_bound s (Set.Ico_subset_Icc_self hs)) (norm_nonneg _)
          (div_nonneg hL_nonneg two_pos.le))
      t ht
    simpa [φ] using hseg
  refine ⟨h1_bound ε ⟨hε0, hε1⟩, ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ φ s - (1 - (s / 2) * Real.log a)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ ((Real.log a / 2) * (1 - φ s)) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (t / 2) * Real.log a) (-(1 / 2) * Real.log a) s := by
      simpa using (((hasDerivAt_id s).div_const (2 : ℝ)).mul_const (Real.log a)).const_sub 1
    refine ((hφ_deriv s).sub hlin).congr_deriv ?_
    ring
  have hseg2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := ε)
    (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        Real.norm_eq_abs, abs_sub_comm]
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hε1⟩
      calc (|Real.log a| / 2) * |φ s - 1|
          ≤ (L / 2) * ((L / 2 * M) * s) :=
            mul_le_mul (div_le_div_of_nonneg_right hL two_pos.le) (h1_bound s hs_icc)
              (abs_nonneg _) (div_nonneg hL_nonneg two_pos.le)
        _ ≤ (L / 2) * ((L / 2 * M) * ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hs.2.le
                (mul_nonneg (div_nonneg hL_nonneg two_pos.le) hM_nonneg))
              (div_nonneg hL_nonneg two_pos.le)
        _ = ((L / 2) ^ 2 * M) * ε := by ring)
    ε ⟨hε0, le_rfl⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ]
  simpa [ψ, φ, hψ0, sq, mul_assoc] using hseg2

private lemma pinv_perturbed_edgeWeight_op_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) {orient : G.edgeSet → V × V}
    {w : G.edgeSet → ℝ} (hw : ∀ e : G.edgeSet, 0 < w e) :
    let B := orientedIncMatrix G orient
    let P := B.pinv * B
    let E := B.pinv * Matrix.diagonal (w - onesVec G.edgeSet) * B
    let A := (1 : Matrix V V ℝ) + E
    let M_w := B.pinv * Matrix.diagonal w * B
    IsUnit A ∧ M_w.pinv = P * A⁻¹ ∧ M_w * M_w.pinv = P := by
  classical
  intro B P E A M_w
  have : Nonempty V := hconn.nonempty
  have hPsymm : Pᵀ = P := by
    have hH : P.IsHermitian := Matrix.isHermitian_pinv_mul B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hPidem : P * P = P := by
    calc P * P = (B.pinv * B * B.pinv) * B := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hPE : P * E = E := by
    calc P * E = (B.pinv * B * B.pinv) * Matrix.diagonal (w - onesVec _) * B := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hEP : E * P = E := by
    calc E * P = B.pinv * Matrix.diagonal (w - onesVec _) * (B * B.pinv * B) := by
          simp only [P, E, Matrix.mul_assoc]
      _ = E := by rw [Matrix.mul_pinv_mul_self]
  have hdiag_split : Matrix.diagonal w =
      (1 : Matrix G.edgeSet G.edgeSet ℝ) + Matrix.diagonal (w - onesVec G.edgeSet) := by
    ext e₁ e₂
    by_cases h : e₁ = e₂
    · subst h
      simp [onesVec_apply]
    · simp [h]
  have hM_eq : M_w = P + E := by
    dsimp only [M_w, P, E]
    rw [hdiag_split, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  have hPA : P * A = M_w := by
    rw [hM_eq]
    simp only [A, Matrix.mul_add, Matrix.mul_one, hPE]
  have hAP : A * P = M_w := by
    rw [hM_eq]
    simp only [A, Matrix.add_mul, Matrix.one_mul, hEP]
  have hBT_pinv : Bᵀ = Bᵀ * B * B.pinv := by
    have h1 : B * B.pinv * B = B := Matrix.mul_pinv_mul_self B
    have hH : (B * B.pinv).IsHermitian := Matrix.isHermitian_mul_pinv B
    have hsymm : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    calc Bᵀ = (B * B.pinv * B)ᵀ := by rw [h1]
      _ = Bᵀ * (B * B.pinv)ᵀ := Matrix.transpose_mul _ _
      _ = Bᵀ * (B * B.pinv) := by rw [hsymm]
      _ = Bᵀ * B * B.pinv := (Matrix.mul_assoc _ _ _).symm
  have hA_unit : IsUnit A := by
    have hkerA : ∀ u : V → ℝ, A *ᵥ u = 0 → u = 0 := by
      intro u hu
      have hPu : P *ᵥ u = u := by
        have hPAu : (P * A) *ᵥ u = 0 := by rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
        rw [hPA, hM_eq, Matrix.add_mulVec] at hPAu
        have hEu : E *ᵥ u = -(P *ᵥ u) := eq_neg_of_add_eq_zero_right hPAu
        have hu_add : u + E *ᵥ u = 0 := by
          simpa [A, Matrix.add_mulVec, Matrix.one_mulVec] using hu
        ext v
        have hv1 := congrFun hu_add v
        have hv2 := congrFun hEu v
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hv1 hv2
        linarith
      have hMu : M_w *ᵥ u = 0 := by
        rw [← hAP, ← Matrix.mulVec_mulVec, hPu]
        exact hu
      have hpinv_z : B.pinv *ᵥ (Matrix.diagonal w *ᵥ (B *ᵥ u)) = 0 := by
        simpa [M_w, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hMu
      have hBT_z : Bᵀ *ᵥ (Matrix.diagonal w *ᵥ (B *ᵥ u)) = 0 := by
        rw [hBT_pinv, ← Matrix.mulVec_mulVec, hpinv_z, Matrix.mulVec_zero]
      have hquad : (B *ᵥ u) ⬝ᵥ (Matrix.diagonal w *ᵥ (B *ᵥ u)) = 0 := by
        have h0 : u ⬝ᵥ (Bᵀ *ᵥ (Matrix.diagonal w *ᵥ (B *ᵥ u))) = 0 := by
          rw [hBT_z, dotProduct_zero]
        rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
      have hsum : ∑ e : G.edgeSet, w e * ((B *ᵥ u) e) ^ 2 = 0 := by
        rw [dotProduct] at hquad
        refine (Finset.sum_congr rfl fun e _ ↦ ?_).symm.trans hquad
        simp only [Matrix.mulVec_diagonal]
        ring
      have hterm : ∀ e : G.edgeSet, w e * ((B *ᵥ u) e) ^ 2 = 0 := fun e ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
          mul_nonneg (hw e').le (sq_nonneg _)).mp hsum e (Finset.mem_univ e)
      have hBu : B *ᵥ u = 0 := by
        ext e
        have hsq : ((B *ᵥ u) e) ^ 2 = 0 :=
          (mul_eq_zero.mp (hterm e)).resolve_left (hw e).ne'
        exact sq_eq_zero_iff.mp hsq
      rw [← hPu]
      simp only [P, ← Matrix.mulVec_mulVec, hBu, Matrix.mulVec_zero]
    exact Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ heq ↦
      sub_eq_zero.mp (hkerA (u₁ - u₂) (by rw [Matrix.mulVec_sub, heq, sub_self]))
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
  have hMP : M_w * (P * A⁻¹) = P := by
    calc M_w * (P * A⁻¹) = (A * P) * (P * A⁻¹) := by rw [hAP]
      _ = A * ((P * P) * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * (A⁻¹ * P) := by rw [hPidem, hcomm_inv]
      _ = (A * A⁻¹) * P := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hA_inv_r, Matrix.one_mul]
  have hPM : (P * A⁻¹) * M_w = P := by
    calc (P * A⁻¹) * M_w = (P * A⁻¹) * (A * P) := by rw [hAP]
      _ = P * (A⁻¹ * A) * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [hA_inv_l, Matrix.mul_one]
      _ = P := hPidem
  have hpinv : M_w.pinv = P * A⁻¹ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · calc M_w * (P * A⁻¹) * M_w = P * M_w := by rw [hMP]
        _ = P * (P + E) := by rw [hM_eq]
        _ = P * P + P * E := Matrix.mul_add P P E
        _ = P + E := by rw [hPidem, hPE]
        _ = M_w := hM_eq.symm
    · calc (P * A⁻¹) * M_w * (P * A⁻¹) = P * (P * A⁻¹) := by rw [hPM]
        _ = (P * P) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * A⁻¹ := by rw [hPidem]
    · rw [hMP]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPsymm
    · rw [hPM]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPsymm
  exact ⟨hA_unit, hpinv, hpinv ▸ hMP⟩

end PerturbationExpansion

section UniformPerturbationExpansion

universe u

/-- **Proposition 4.4 (`prop:perturb`)**: For given positive weight bounds `0 < w_min`, `w_max`,
maximum degree bound `Δ`, and parameters `β > 0`, `ζ > 0`, there exist constants `h₂ > 0` and
`h₃ > 0` **independent of both `ε` and `n = |V|`** such that on every simple connected weighted
graph `N` on `V` with `E ≠ ∅`, edge weights in `[w_min, w_max]`, maximum vertex degree `≤ Δ`, and
starting vertex `s ∈ V`, letting `x₀ = c - (1 / n) q` be the `p = 2` minimal least-squares
solution, there exist `x(ε) = x₀ + ε x₁ + O(ε²)` (with
`x₁ = (1 / 2) B⁺ (ln((B x₀)^∘2 + ζ q) ⊙ B x₀)`) satisfying for all `ε ∈ [0, 1]`,
`‖β r - T B⁺ (((B x₀)^∘2 + ζ q)^∘(-ε/2) ⊙ B x(ε))‖₂ ≤ h₁ / √n + (h₂ / √n) ε + h₃ ε²`,
where `h₁ = (β + 1) + √((w_max / w_min) Δ)`. -/
theorem exists_perturbed_npr_expansion
    {w_min w_max : ℝ} (hw_min : 0 < w_min) {Δ : ℕ}
    {β ζ : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) :
    let h₁ := (β + 1) + Real.sqrt ((w_max / w_min) * (Δ : ℝ))
    ∃ h₂ > 0, ∃ h₃ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (N : ElectricalNetwork.ResistorNetwork V) [DecidableRel N.supportGraph.Adj],
        N.Connected → N.supportGraph.edgeSet.Nonempty →
        ∀ {orient : N.supportGraph.edgeSet → V × V},
          IsEdgeOrientation N.supportGraph orient →
          (∀ u v : V, N.supportGraph.Adj u v →
            w_min ≤ N.conductance u v ∧ N.conductance u v ≤ w_max) →
          (∀ v : V, N.supportGraph.degree v ≤ Δ) →
          ∀ (s : V),
            let c := (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s)
            let x₀ := c - ((Fintype.card V : ℝ)⁻¹) • onesVec V
            let y : N.supportGraph.edgeSet → ℝ :=
              fun e ↦ Real.log (((orientedIncMatrix N.supportGraph orient *ᵥ x₀) e) ^ 2 + ζ)
            let x₁ : V → ℝ := (1 / 2 : ℝ) •
              ((orientedIncMatrix N.supportGraph orient).pinv *ᵥ
                hadamardMul y (orientedIncMatrix N.supportGraph orient *ᵥ x₀))
            ∃ (x : ℝ → V → ℝ) (C : ℝ),
              0 ≤ C ∧
              (∀ ε ∈ Set.Icc (0 : ℝ) 1, ‖WithLp.toLp 2 (x ε - (x₀ + ε • x₁))‖ ≤ C * ε ^ 2) ∧
              (∀ ε ∈ Set.Icc (0 : ℝ) 1,
                ‖WithLp.toLp 2 (perturbedNprResidualAt N orient β ζ s x₀ ε (x ε))‖ ≤
                  h₁ / Real.sqrt (Fintype.card V) +
                    (h₂ / Real.sqrt (Fintype.card V)) * ε + h₃ * ε ^ 2) := by
  intro h₁
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  intro V _ _ N _ hconn hedge orient horient hw_bounds hdeg_le s c x₀ y x₁
  have : Nonempty V := hconn.nonempty
  have : Nonempty N.supportGraph.edgeSet := hedge.to_subtype
  obtain ⟨hBBc, hnpr2, _, _⟩ := p2_min_norm_leastSquares_sol N hconn hedge horient hβ s ζ
  let B := orientedIncMatrix N.supportGraph orient
  let P := B.pinv * B
  let z₀ := B *ᵥ x₀
  have hBBc' : x₀ = P *ᵥ c := hBBc
  have hPx₀ : P *ᵥ x₀ = x₀ := by
    rw [hBBc', Matrix.mulVec_mulVec]
    have hP2 : P * P = P := by
      calc P * P = (B.pinv * B * B.pinv) * B := by simp only [P, Matrix.mul_assoc]
        _ = P := by rw [Matrix.pinv_mul_self_mul_pinv]
    rw [hP2]
  let w_fn : ℝ → N.supportGraph.edgeSet → ℝ := fun ε ↦
    hadamardRpow (hadamardPow z₀ 2 + ζ • onesVec N.supportGraph.edgeSet) (-ε / 2)
  let M_fn : ℝ → Matrix V V ℝ := fun ε ↦ B.pinv * Matrix.diagonal (w_fn ε) * B
  let E_fn : ℝ → Matrix V V ℝ := fun ε ↦
    B.pinv * Matrix.diagonal (w_fn ε - onesVec N.supportGraph.edgeSet) * B
  let x : ℝ → V → ℝ := fun ε ↦ (M_fn ε).pinv *ᵥ x₀
  have hw_pos : ∀ (ε : ℝ) (e : N.supportGraph.edgeSet), 0 < w_fn ε e := by
    intro ε e
    simp only [w_fn, hadamardRpow_apply, Pi.add_apply, hadamardPow_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))) _
  have hres_exact : ∀ ε : ℝ, perturbedNprResidualAt N orient β ζ s x₀ ε (x ε) =
      ((Fintype.card V : ℝ)⁻¹) • (pagerankLinearOperator N β *ᵥ onesVec V) := by
    intro ε
    obtain ⟨_, _, hMP⟩ :=
      pinv_perturbed_edgeWeight_op_eq (N.connected_iff.mp hconn) (hw_pos ε)
    have hMx : M_fn ε *ᵥ x ε = x₀ := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, hMP, hPx₀]
    have hadamard_eq :
        hadamardMul (w_fn ε) (B *ᵥ x ε) = Matrix.diagonal (w_fn ε) *ᵥ (B *ᵥ x ε) := by
      ext e
      simp [Matrix.mulVec_diagonal]
    have hpinv_term : B.pinv *ᵥ hadamardMul (w_fn ε) (B *ᵥ x ε) = x₀ := by
      rw [hadamard_eq]
      simpa [M_fn, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hMx
    have hterm0 : pagerankLinearOperator N β *ᵥ x₀ =
        β • teleportVec s -
          ((Fintype.card V : ℝ)⁻¹) • (pagerankLinearOperator N β *ᵥ onesVec V) := by
      have hB4 : B.pinv *ᵥ (B *ᵥ x₀) = x₀ := by
        simpa [P, Matrix.mulVec_mulVec] using hPx₀
      have h2 : nprOperator N orient β 2 ζ x₀ =
          β • teleportVec s -
            ((Fintype.card V : ℝ)⁻¹) • (pagerankLinearOperator N β *ᵥ onesVec V) := hnpr2
      rw [nprOperator_two_eq] at h2
      change pagerankLinearOperator N β *ᵥ (B.pinv *ᵥ (B *ᵥ x₀)) = _ at h2
      rwa [hB4] at h2
    dsimp only [perturbedNprResidualAt]
    change β • teleportVec s -
      pagerankLinearOperator N β *ᵥ (B.pinv *ᵥ hadamardMul (w_fn ε) (B *ᵥ x ε)) = _
    rw [hpinv_term, hterm0]
    abel
  let M_const : ℝ := max 1 (ζ ^ (-(1 : ℝ) / 2))
  let R : ℝ := ζ + (∑ e : N.supportGraph.edgeSet, z₀ e ^ 2) + 1
  let L : ℝ := max |Real.log ζ| |Real.log R|
  have hlog_le : ∀ e : N.supportGraph.edgeSet, |y e| ≤ L := by
    intro e
    have hge : ζ ≤ z₀ e ^ 2 + ζ := le_add_of_nonneg_left (sq_nonneg _)
    have hle : z₀ e ^ 2 + ζ ≤ R := by
      have hterm : z₀ e ^ 2 ≤ ∑ e' : N.supportGraph.edgeSet, z₀ e' ^ 2 :=
        Finset.single_le_sum (fun e' _ ↦ sq_nonneg (z₀ e')) (Finset.mem_univ e)
      dsimp only [R]
      linarith
    have hpos : 0 < z₀ e ^ 2 + ζ := lt_of_lt_of_le hζ hge
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : Real.log ζ ≤ Real.log (z₀ e ^ 2 + ζ) := Real.log_le_log hζ hge
      have h2 : -L ≤ -|Real.log ζ| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (Real.log ζ)]
    · have h1 : Real.log (z₀ e ^ 2 + ζ) ≤ Real.log R := Real.log_le_log hpos hle
      exact h1.trans ((le_abs_self _).trans (le_max_right _ _))
  have hsum_cont_aux : ∀ {ι : Type u} (s_fin : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s_fin, Continuous (f i)) → Continuous (fun a ↦ ∑ i ∈ s_fin, f i a) := by
    intro ι s_fin f hf
    classical
    induction s_fin using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s_fin hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s_fin)
      have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      exact Continuous.congr (h1.add h2) fun a ↦ (Finset.sum_insert (f := fun j ↦ f j a) hi).symm
  have hA_cont : Continuous (fun ε : ℝ ↦
      Real.sqrt (∑ i : V, ∑ j : V, (((1 : Matrix V V ℝ) + E_fn ε)⁻¹ i j) ^ 2)) := by
    have hE_entry_cont : ∀ i j : V, Continuous (fun ε : ℝ ↦ E_fn ε i j) := by
      intro i j
      have heq : (fun ε : ℝ ↦ E_fn ε i j) = fun ε : ℝ ↦
          ∑ e : N.supportGraph.edgeSet, B.pinv i e * (w_fn ε e - 1) * B e j := by
        ext ε
        simp only [E_fn, Matrix.mul_apply, Matrix.diagonal_apply, Pi.sub_apply, onesVec_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      rw [heq]
      refine hsum_cont_aux Finset.univ _ fun e _ ↦ ?_
      refine ((continuous_const.mul ?_).mul continuous_const)
      refine Continuous.sub ?_ continuous_const
      have hbase_pos : 0 < z₀ e ^ 2 + ζ := lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))
      have hw_eq : (fun ε : ℝ ↦ w_fn ε e) = fun ε : ℝ ↦ (z₀ e ^ 2 + ζ) ^ (-ε / 2) := by
        ext ε
        simp [w_fn]
      rw [hw_eq]
      exact Continuous.rpow continuous_const ((continuous_id (X := ℝ)).neg.div_const 2)
        (fun _ ↦ Or.inl hbase_pos.ne')
    have hA_mat_cont : Continuous (fun ε : ℝ ↦ (1 : Matrix V V ℝ) + E_fn ε) := by
      change Continuous (fun ε : ℝ ↦ fun i j : V ↦ ((1 : Matrix V V ℝ) + E_fn ε) i j)
      rw [continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro j
      exact continuous_const.add (hE_entry_cont i j)
    refine Continuous.sqrt (hsum_cont_aux Finset.univ _ fun i _ ↦
      hsum_cont_aux Finset.univ _ fun j _ ↦ ?_)
    have hij_cont : Continuous (fun ε : ℝ ↦ ((1 : Matrix V V ℝ) + E_fn ε)⁻¹ i j) := by
      rw [continuous_iff_continuousAt]
      intro ε
      have hdet : ((1 : Matrix V V ℝ) + E_fn ε).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (pinv_perturbed_edgeWeight_op_eq (N.connected_iff.mp hconn) (hw_pos ε)).1).ne_zero
      exact (hA_mat_cont.continuousAt).matrix_inv_apply hdet i j
    exact hij_cont.pow 2
  obtain ⟨ε_max, _, hA_max⟩ := IsCompact.exists_isMaxOn isCompact_Icc
    (Set.nonempty_Icc.mpr zero_le_one) hA_cont.continuousOn
  let K_inv : ℝ := Real.sqrt (∑ i : V, ∑ j : V, (((1 : Matrix V V ℝ) + E_fn ε_max)⁻¹ i j) ^ 2)
  let Frob_pinv : ℝ := Real.sqrt (∑ i : V, ∑ e : N.supportGraph.edgeSet, (B.pinv i e) ^ 2)
  let C_rem : ℝ := K_inv * Frob_pinv *
    (((L / 2) ^ 2 * M_const) * ‖WithLp.toLp 2 z₀‖ +
      (L / 2 * M_const) * ‖WithLp.toLp 2 (B *ᵥ x₁)‖)
  have hC_nonneg : 0 ≤ C_rem := by
    have hM_nn : 0 ≤ M_const := le_trans zero_le_one (le_max_left _ _)
    have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  refine ⟨x, C_rem, hC_nonneg, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨hA_unit, hpinv, _⟩ :=
      pinv_perturbed_edgeWeight_op_eq (N.connected_iff.mp hconn) (hw_pos ε)
    let A := (1 : Matrix V V ℝ) + E_fn ε
    have hA_inv_l : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
    have hcomm_inv : P * A⁻¹ = A⁻¹ * P := by
      have hPE : P * E_fn ε = E_fn ε := by
        calc P * E_fn ε = (B.pinv * B * B.pinv) * Matrix.diagonal (w_fn ε - onesVec _) * B := by
              simp only [P, E_fn, Matrix.mul_assoc]
          _ = E_fn ε := by rw [Matrix.pinv_mul_self_mul_pinv]
      have hEP : E_fn ε * P = E_fn ε := by
        calc E_fn ε * P = B.pinv * Matrix.diagonal (w_fn ε - onesVec _) * (B * B.pinv * B) := by
              simp only [P, E_fn, Matrix.mul_assoc]
          _ = E_fn ε := by rw [Matrix.mul_pinv_mul_self]
      have hPA_AP : P * A = A * P := by
        simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hPE, hEP]
      have hA_inv_r : A * A⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
      calc P * A⁻¹ = A⁻¹ * (A * P) * A⁻¹ := by
            rw [← Matrix.mul_assoc A⁻¹ A, hA_inv_l, Matrix.one_mul]
        _ = A⁻¹ * (P * A) * A⁻¹ := by rw [hPA_AP]
        _ = A⁻¹ * P * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * P := by rw [hA_inv_r, Matrix.mul_one]
    have hx_eq : x ε = A⁻¹ *ᵥ x₀ := by
      dsimp only [x]
      rw [hpinv, hcomm_inv, ← Matrix.mulVec_mulVec, hPx₀]
    let r_ε : N.supportGraph.edgeSet → ℝ := fun e ↦ w_fn ε e - (1 - (ε / 2) * y e)
    have hdiff_A : A *ᵥ (x₀ + ε • x₁) - x₀ =
        B.pinv *ᵥ (hadamardMul r_ε z₀ +
          ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)) := by
      have hA_expand : A *ᵥ (x₀ + ε • x₁) - x₀ =
          E_fn ε *ᵥ x₀ + ε • x₁ + ε • (E_fn ε *ᵥ x₁) := by
        simp only [A, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
          smul_add]
        abel
      have hdiag_vec : ∀ v : V → ℝ,
          E_fn ε *ᵥ v = B.pinv *ᵥ hadamardMul (w_fn ε - onesVec _) (B *ᵥ v) := by
        intro v
        have hd : Matrix.diagonal (w_fn ε - onesVec _) *ᵥ (B *ᵥ v) =
            hadamardMul (w_fn ε - onesVec _) (B *ᵥ v) := by
          ext e
          simp [Matrix.mulVec_diagonal]
        simpa [E_fn, Matrix.mul_assoc, Matrix.mulVec_mulVec] using congrArg (B.pinv *ᵥ ·) hd
      rw [hA_expand, hdiag_vec x₀, hdiag_vec x₁]
      have hx₁_eq : ε • x₁ = B.pinv *ᵥ ((ε / 2) • hadamardMul y z₀) := by
        change ε • ((1 / 2 : ℝ) • (B.pinv *ᵥ hadamardMul y z₀)) =
          B.pinv *ᵥ ((ε / 2) • hadamardMul y z₀)
        rw [smul_smul, ← Matrix.mulVec_smul]
        congr 2
        ring
      rw [hx₁_eq, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
      congr 1
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hadamardMul_apply, onesVec_apply,
        smul_eq_mul, r_ε, z₀]
      ring
    have hx_sub : x ε - (x₀ + ε • x₁) =
        -(A⁻¹ *ᵥ (B.pinv *ᵥ (hadamardMul r_ε z₀ +
          ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)))) := by
      have h1 : A⁻¹ *ᵥ (A *ᵥ (x₀ + ε • x₁) - x₀) = (x₀ + ε • x₁) - x ε := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hA_inv_l, Matrix.one_mulVec, hx_eq]
      rw [hdiff_A] at h1
      rw [h1, neg_sub]
    have hM_nn : 0 ≤ M_const := le_trans zero_le_one (le_max_left _ _)
    have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
    have hr_norm : ‖WithLp.toLp 2 (hadamardMul r_ε z₀)‖ ≤
        ((L / 2) ^ 2 * M_const) * ε ^ 2 * ‖WithLp.toLp 2 z₀‖ := by
      have hsq : ‖WithLp.toLp 2 (hadamardMul r_ε z₀)‖ ^ 2 ≤
          (((L / 2) ^ 2 * M_const) * ε ^ 2 * ‖WithLp.toLp 2 z₀‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs, hadamardMul_apply]
        have hb := (rpow_neg_half_taylor_bounds hζ (le_add_of_nonneg_left (sq_nonneg (z₀ e)))
          (hlog_le e) hε.1 hε.2).2
        have hre : |r_ε e| ≤ ((L / 2) ^ 2 * M_const) * ε ^ 2 := by
          simpa [r_ε, w_fn, hadamardRpow_apply, hadamardPow_apply, onesVec_apply, y, B, z₀,
            M_const] using hb
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (hre.trans (le_abs_self _))) (sq_nonneg _)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    have hw1_norm : ‖WithLp.toLp 2 (hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))‖ ≤
        (L / 2 * M_const) * ε * ‖WithLp.toLp 2 (B *ᵥ x₁)‖ := by
      have hnonneg_w1 : 0 ≤ (L / 2 * M_const) * ε * ‖WithLp.toLp 2 (B *ᵥ x₁)‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hL_nn two_pos.le) hM_nn) hε.1)
          (norm_nonneg _)
      have hsq : ‖WithLp.toLp 2 (hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))‖ ^ 2 ≤
          ((L / 2 * M_const) * ε * ‖WithLp.toLp 2 (B *ᵥ x₁)‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs, hadamardMul_apply, Pi.sub_apply, onesVec_apply]
        have hb := (rpow_neg_half_taylor_bounds hζ (le_add_of_nonneg_left (sq_nonneg (z₀ e)))
          (hlog_le e) hε.1 hε.2).1
        have hwe : |w_fn ε e - 1| ≤ (L / 2 * M_const) * ε := by
          simpa [w_fn, hadamardRpow_apply, hadamardPow_apply, onesVec_apply, M_const] using hb
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (hwe.trans (le_abs_self _))) (sq_nonneg _)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg_w1] at hsqrt
    have hsum_vec_norm :
        ‖WithLp.toLp 2 (hadamardMul r_ε z₀ +
          ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))‖ ≤
          (((L / 2) ^ 2 * M_const) * ‖WithLp.toLp 2 z₀‖ +
            (L / 2 * M_const) * ‖WithLp.toLp 2 (B *ᵥ x₁)‖) * ε ^ 2 := by
      have hvec_eq : WithLp.toLp 2 (hadamardMul r_ε z₀ +
          ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)) =
          WithLp.toLp 2 (hadamardMul r_ε z₀) +
            ε • WithLp.toLp 2 (hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)) := by
        apply WithLp.ofLp_injective 2
        rfl
      rw [hvec_eq]
      have htri := norm_add_le (WithLp.toLp 2 (hadamardMul r_ε z₀))
        (ε • WithLp.toLp 2 (hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1] at htri
      have hmul_ε := mul_le_mul_of_nonneg_left hw1_norm hε.1
      nlinarith
    have hK_le : Real.sqrt (∑ i : V, ∑ j : V, (A⁻¹ i j) ^ 2) ≤ K_inv := hA_max hε
    have hneg_norm : ‖WithLp.toLp 2 (x ε - (x₀ + ε • x₁))‖ =
        ‖WithLp.toLp 2 (A⁻¹ *ᵥ (B.pinv *ᵥ (hadamardMul r_ε z₀ +
          ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))))‖ := by
      have hvec_neg : WithLp.toLp 2 (x ε - (x₀ + ε • x₁)) =
          -WithLp.toLp 2 (A⁻¹ *ᵥ (B.pinv *ᵥ (hadamardMul r_ε z₀ +
            ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)))) := by
        apply WithLp.ofLp_injective 2
        simpa using hx_sub
      rw [hvec_neg, norm_neg]
    rw [hneg_norm]
    calc ‖WithLp.toLp 2 (A⁻¹ *ᵥ (B.pinv *ᵥ (hadamardMul r_ε z₀ +
            ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))))‖
        ≤ Real.sqrt (∑ i : V, ∑ j : V, (A⁻¹ i j) ^ 2) *
            ‖WithLp.toLp 2 (B.pinv *ᵥ (hadamardMul r_ε z₀ +
              ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁)))‖ :=
          frobenius_mulVec_norm_le A⁻¹ _
      _ ≤ K_inv * (Frob_pinv *
            ‖WithLp.toLp 2 (hadamardMul r_ε z₀ +
              ε • hadamardMul (w_fn ε - onesVec _) (B *ᵥ x₁))‖) :=
          mul_le_mul hK_le (frobenius_mulVec_norm_le B.pinv _) (norm_nonneg _)
            (le_trans (Real.sqrt_nonneg _) hK_le)
      _ ≤ K_inv * (Frob_pinv *
            ((((L / 2) ^ 2 * M_const) * ‖WithLp.toLp 2 z₀‖ +
              (L / 2 * M_const) * ‖WithLp.toLp 2 (B *ᵥ x₁)‖) * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_vec_norm (Real.sqrt_nonneg _))
            (le_trans (Real.sqrt_nonneg _) hK_le)
      _ = C_rem * ε ^ 2 := by dsimp only [C_rem]; ring
  · rw [hres_exact ε]
    have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hterm1 :
        ‖WithLp.toLp 2 (((Fintype.card V : ℝ)⁻¹) •
          (pagerankLinearOperator N β *ᵥ onesVec V))‖ ≤
          h₁ / Real.sqrt (Fintype.card V) := by
      have hvec_smul : WithLp.toLp 2 (((Fintype.card V : ℝ)⁻¹) •
          (pagerankLinearOperator N β *ᵥ onesVec V)) =
          ((Fintype.card V : ℝ)⁻¹) • WithLp.toLp 2 (pagerankLinearOperator N β *ᵥ onesVec V) := by
        apply WithLp.ofLp_injective 2
        rfl
      rw [hvec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
      have hTq :=
        norm_pagerankLinearOperator_mulVec_onesVec_le N hconn hedge hw_min hw_bounds hdeg_le hβ
      have hsq_card : Real.sqrt (Fintype.card V) / (Fintype.card V : ℝ) =
          1 / Real.sqrt (Fintype.card V) := by
        rw [div_eq_div_iff hn_pos.ne' (Real.sqrt_ne_zero'.mpr hn_pos), one_mul,
          Real.mul_self_sqrt hn_pos.le]
      calc (Fintype.card V : ℝ)⁻¹ * ‖WithLp.toLp 2 (pagerankLinearOperator N β *ᵥ onesVec V)‖
          ≤ (Fintype.card V : ℝ)⁻¹ * (h₁ * Real.sqrt (Fintype.card V)) :=
            mul_le_mul_of_nonneg_left hTq (inv_nonneg.mpr hn_pos.le)
        _ = h₁ * (Real.sqrt (Fintype.card V) / (Fintype.card V : ℝ)) := by ring
        _ = h₁ * (1 / Real.sqrt (Fintype.card V)) := by rw [hsq_card]
        _ = h₁ / Real.sqrt (Fintype.card V) := by ring
    have h1_nn : 0 ≤ (1 / Real.sqrt (Fintype.card V)) * ε :=
      mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) hε.1
    have h2_nn : 0 ≤ 1 * ε ^ 2 := by positivity
    linarith

end UniformPerturbationExpansion

end Papers.arxiv_2409_01834
