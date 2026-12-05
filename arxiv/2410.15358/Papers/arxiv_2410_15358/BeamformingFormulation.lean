module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import PaperLib.LinearAlgebra.Matrix.TraceInverse

/-!
# ISAC Beamforming Problem Formulation and Equality-Constraint Reformulation

This module formalizes the integrated sensing and communications (ISAC) beamforming design
problem, existence of optimal solutions from feasibility, the equality-constrained
reformulation, and the auxiliary-variable splitting reformulation under standard Lean axioms.

Given a base station with `N > 1` antennas serving `K` single-antenna communication users with
channel vectors `h_k ∈ ℂ^N` and SINR targets `Γ_k > 0` under noise power `σ_C^2 > 0` and total
transmit power budget `P_T > 0`, the Cramér-Rao bound (CRB) ISAC beamforming design problem
minimizes `tr((∑_{k=1}^{K+1} W_k)⁻¹)` over Hermitian positive semidefinite matrices
`W_1, ..., W_{K+1} ∈ ℍ_+^{N × N}` subject to `K` user SINR inequality constraints and the total
power budget inequality constraint `∑_{k=1}^{K+1} tr(W_k) ≤ P_T`.

We formalize:
1. Hermitian real-trace identities confirming that `hermInner`, `totalPower`, and `crbObjective`
   coincide with the complex matrix traces on Hermitian and positive definite matrices with zero
   imaginary part.
2. Existence of an optimal solution whenever the inequality-constrained problem is feasible
   (`exists_isBeamformingOptimal_of_exists_feasible`), proved via compactness of the spectral
   sublevel set and continuity of `Matrix.inv` on positive definite matrices.
3. The two-step proof that every optimal solution attains `P_T` with equality and that
   reallocating excess communication power into the `(K + 1)`-th block yields an optimal solution
   attaining all SINR and power budget constraints with equality
   (`thm_conv_exists_all_equalities`, `thm_conv`).
4. Equivalence with the equality-constrained formulation and the auxiliary-variable splitting
   formulation in `(W, Z)` with `Z = ∑_{k=1}^{K+1} W_k`.
5. A concrete non-degenerate `N = 2, K = 2` witness proved to be feasible and optimal for all
   three formulations via `Matrix.PosDef.card_sq_le_trace_mul_trace_inv`.

## Main declarations

* `Papers.arxiv_2410_15358.hermInner`, `channelMat`, `sinrFactor`: Matrix trace inner product,
  rank-one channel covariance `Q_k = h_k h_kᴴ`, and SINR factor `ρ_k = 1 + Γ_k⁻¹`.
* `Papers.arxiv_2410_15358.totalCov`, `totalPower`, `sinrLHS`, `crbObjective`: Total transmit
  covariance, total transmit power, SINR left-hand side, and CRB trace-inverse objective.
* `Papers.arxiv_2410_15358.IsBeamformingFeasible`, `IsBeamformingOptimal`: Feasibility and
  optimality for the inequality-constrained ISAC beamforming design problem.
* `Papers.arxiv_2410_15358.totalPower_eq_PT_of_isBeamformingOptimal`, `sinrScale`,
  `reallocateBeamforming`, `exists_isBeamformingOptimal_of_exists_feasible`,
  `thm_conv_exists_all_equalities`, `thm_conv`: Existence of optimal solutions and attainment of
  all SINR and power budget constraints with equality.
* `Papers.arxiv_2410_15358.beamformingSetW`, `IsProbEqFeasible`, `IsProbEqOptimal`, `opA`,
  `opB`, `traceInvObj`, `IsProb2Feasible`, `IsProb2Optimal`: Equality-constrained and
  auxiliary-variable splitting reformulations and equivalence theorems.
* `Papers.arxiv_2410_15358.beamformingWitnessChannel`, `beamformingWitnessW`,
  `beamformingWitness_isBeamformingOptimal`, `beamformingWitness_isProbEqOptimal`,
  `beamformingWitness_isProb2Optimal`: Concrete non-degenerate `N = 2, K = 2` optimal witness.

## Source correspondence

* Section I (Notation): `hermInner`, `Matrix.PosSemidef`.
* Section III-A, problem `(4)`: `channelMat`, `sinrFactor`, `totalCov`,
  `totalPower`, `sinrLHS`, `crbObjective`, `IsBeamformingFeasible`, `IsBeamformingOptimal`.
* Section III-A, Theorem 2 and Appendix A:
  `trace_inv_real_smul_re_of_posDef`, `powerScale`, `scaleToPowerBudget`,
  `totalPower_eq_PT_of_isBeamformingOptimal`, `sinrScale`, `reallocateBeamforming`,
  `totalCov_reallocateBeamforming`, `crbObjective_reallocateBeamforming`,
  `totalPower_reallocateBeamforming`, `posSemidef_reallocateBeamforming`,
  `sinrLHS_reallocateBeamforming`, `thm_conv_exists_all_equalities`,
  `exists_isBeamformingOptimal_of_exists_feasible`, `thm_conv`.
* Section III-A, problem `(5)`: `beamformingSetW`, `IsProbEqFeasible`,
  `IsProbEqOptimal`, `exists_probEqFeasible_crbObjective_le`,
  `IsProbEqOptimal.isBeamformingOptimal`, `isProbEqOptimal_iff_isBeamformingOptimal_and_sinr_eq`.
* Section III-B, problem `(6)`: `opA`, `opB`, `traceInvObj`,
  `IsProb2Feasible`, `IsProb2Optimal`, `isProb2Feasible_iff`, `isProb2Optimal_iff`.

## Formalization Notes

None. (In Appendix A, line 436, the scalar factor is written with a free subscript `k` as
`ϱ = P_T / tr(W_k^*)` instead of `ϱ = P_T / ∑_{k=1}^{K+1} tr(W_k^*)`, while the immediately
preceding and following lines 434 and 436 state `∑_{k=1}^{K+1} tr(W_k^*) < P_T` and
`∑_{k=1}^{K+1} tr(Ŵ_k^*) = P_T`; `powerScale` formalizes the intended ratio
`P_T / ∑_{k=1}^{K+1} tr(W_k^*)`.)
-/

public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2410_15358

variable {N K : ℕ}

/-! ### Matrix trace inner product, real-trace identities, and rank-one channel matrices -/

/-- The real part of the Frobenius trace inner product `Re(tr(Aᴴ B))` on `N × N` complex matrices,
which coincides with `⟨A, B⟩ = tr(Aᴴ B)` on Hermitian matrices. -/
def hermInner (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ := ((Aᴴ * B).trace).re

lemma hermInner_def (A B : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A B = ((Aᴴ * B).trace).re := by rfl

@[simp, grind =]
lemma hermInner_zero_right (A : Matrix (Fin N) (Fin N) ℂ) : hermInner A 0 = 0 := by
  simp [hermInner]

@[simp, grind =]
lemma hermInner_zero_left (B : Matrix (Fin N) (Fin N) ℂ) : hermInner 0 B = 0 := by
  simp [hermInner]

lemma hermInner_add_right (A B C : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A (B + C) = hermInner A B + hermInner A C := by
  simp [hermInner, mul_add, trace_add, Complex.add_re]

lemma hermInner_sub_right (A B C : Matrix (Fin N) (Fin N) ℂ) :
    hermInner A (B - C) = hermInner A B - hermInner A C := by
  simp [hermInner, mul_sub, trace_sub, Complex.sub_re]

lemma hermInner_smul_right (A B : Matrix (Fin N) (Fin N) ℂ) (c : ℝ) :
    hermInner A (c • B) = c * hermInner A B := by
  simp [hermInner, trace_smul]

lemma hermInner_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    hermInner A (∑ i ∈ s, B i) = ∑ i ∈ s, hermInner A (B i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, hermInner_add_right, ih, Finset.sum_cons]

/-- The trace of any complex Hermitian matrix has zero imaginary part. -/
lemma trace_im_eq_zero_of_isHermitian {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) :
    (W.trace).im = 0 := by
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  exact Complex.conj_eq_iff_im.mp hstar

/-- The complex trace of any Hermitian matrix equals the coercion of its real part. -/
lemma ofReal_trace_re_of_isHermitian {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) :
    ((W.trace).re : ℂ) = W.trace :=
  Complex.ext rfl (by simp [trace_im_eq_zero_of_isHermitian hW])

/-- The Frobenius trace inner product `tr(Aᴴ B)` of two Hermitian matrices has zero imaginary
part. -/
lemma trace_conjTranspose_mul_im_eq_zero_of_isHermitian {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((Aᴴ * B).trace).im = 0 := by
  have hstar : star (Aᴴ * B).trace = (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.trace_mul_comm, hA.eq]
  exact Complex.conj_eq_iff_im.mp hstar

/-- On Hermitian matrices, `hermInner A B` coincides with the full complex trace `tr(Aᴴ B)`. -/
lemma ofReal_hermInner_of_isHermitian {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (hermInner A B : ℂ) = (Aᴴ * B).trace :=
  Complex.ext rfl (by simp [trace_conjTranspose_mul_im_eq_zero_of_isHermitian hA hB])

/-- The trace of the inverse of a Hermitian positive definite matrix has zero imaginary part. -/
lemma trace_inv_im_eq_zero_of_posDef {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef) :
    ((Z⁻¹).trace).im = 0 :=
  trace_im_eq_zero_of_isHermitian hZ.inv.isHermitian

/-- The rank-one channel covariance matrix `Q = h hᴴ` for a channel vector `h ∈ ℂ^N`. -/
def channelMat (h : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec h.ofLp (star h.ofLp)

lemma channelMat_def (h : EuclideanSpace ℂ (Fin N)) :
    channelMat h = Matrix.vecMulVec h.ofLp (star h.ofLp) := by rfl

@[simp, grind =]
lemma channelMat_apply (h : EuclideanSpace ℂ (Fin N)) (i j : Fin N) :
    channelMat h i j = h.ofLp i * star (h.ofLp j) := by rfl

/-- Every rank-one channel matrix `Q = h hᴴ` is Hermitian positive semidefinite. -/
lemma posSemidef_channelMat (h : EuclideanSpace ℂ (Fin N)) : (channelMat h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star h.ofLp

/-- Every rank-one channel matrix `Q = h hᴴ` is Hermitian. -/
lemma isHermitian_channelMat (h : EuclideanSpace ℂ (Fin N)) : (channelMat h).IsHermitian :=
  (posSemidef_channelMat h).isHermitian

/-- For any complex matrix `W` and channel vector `h`, `tr((h hᴴ)ᴴ W) = hᴴ W h`. -/
lemma trace_conjTranspose_channelMat_mul (h : EuclideanSpace ℂ (Fin N))
    (W : Matrix (Fin N) (Fin N) ℂ) :
    ((channelMat h)ᴴ * W).trace = star h.ofLp ⬝ᵥ (W *ᵥ h.ofLp) := by
  rw [(isHermitian_channelMat h).eq, trace]
  simp only [diag_apply, Matrix.mul_apply, channelMat_apply, dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For any Hermitian matrix `W` and channel vector `h`, `tr((h hᴴ)ᴴ W)` has zero imaginary
part. -/
lemma trace_conjTranspose_channelMat_mul_im (h : EuclideanSpace ℂ (Fin N))
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) :
    ((channelMat h)ᴴ * W).trace.im = 0 :=
  trace_conjTranspose_mul_im_eq_zero_of_isHermitian (isHermitian_channelMat h) hW

/-- Evaluating `hermInner (channelMat h) W` yields the real quadratic form `Re(hᴴ W h)`. -/
lemma hermInner_channelMat_eq_re_dotProduct (h : EuclideanSpace ℂ (Fin N))
    (W : Matrix (Fin N) (Fin N) ℂ) :
    hermInner (channelMat h) W = (star h.ofLp ⬝ᵥ (W *ᵥ h.ofLp)).re := by
  rw [hermInner, trace_conjTranspose_channelMat_mul]

/-- The inner product `⟨Q_k, W⟩` of `Q_k = h_k h_kᴴ` with any positive semidefinite `W` is
nonnegative. -/
lemma hermInner_channelMat_nonneg (h : EuclideanSpace ℂ (Fin N))
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    0 ≤ hermInner (channelMat h) W := by
  rw [hermInner_channelMat_eq_re_dotProduct]
  exact hW.re_dotProduct_nonneg h.ofLp

/-- The trace of a rank-one channel matrix `Q = h hᴴ` equals `‖h‖^2`. -/
lemma trace_channelMat_re (h : EuclideanSpace ℂ (Fin N)) :
    ((channelMat h).trace).re = ‖h‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, trace]
  simp only [diag_apply, channelMat_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- The self inner product `⟨Q, Q⟩` of `Q = h hᴴ` equals `‖h‖^4`. -/
lemma hermInner_channelMat_self (h : EuclideanSpace ℂ (Fin N)) :
    hermInner (channelMat h) (channelMat h) = ‖h‖ ^ 4 := by
  have htr : ((channelMat h)ᴴ * channelMat h).trace =
      (channelMat h).trace * (channelMat h).trace := by
    rw [trace_conjTranspose_channelMat_mul, trace]
    simp only [diag_apply, dotProduct, mulVec, channelMat_apply, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have him : ((channelMat h).trace).im = 0 :=
    trace_im_eq_zero_of_isHermitian (isHermitian_channelMat h)
  rw [hermInner, htr, Complex.mul_re, him, mul_zero, sub_zero, trace_channelMat_re]
  ring

/-! ### SINR factor and ISAC beamforming functionals -/

/-- The SINR factor `ρ_k = 1 + Γ_k⁻¹` associated with user SINR target `Γ_k`. -/
noncomputable def sinrFactor (Γ : ℝ) : ℝ := 1 + Γ⁻¹

lemma sinrFactor_def (Γ : ℝ) : sinrFactor Γ = 1 + Γ⁻¹ := by rfl

@[simp, grind =]
lemma sinrFactor_sub_one (Γ : ℝ) : sinrFactor Γ - 1 = Γ⁻¹ := by simp [sinrFactor]

lemma one_lt_sinrFactor {Γ : ℝ} (hΓ : 0 < Γ) : 1 < sinrFactor Γ := by
  rw [sinrFactor, lt_add_iff_pos_right]; exact inv_pos.mpr hΓ

lemma sinrFactor_pos {Γ : ℝ} (hΓ : 0 < Γ) : 0 < sinrFactor Γ :=
  lt_trans zero_lt_one (one_lt_sinrFactor hΓ)

/-- Total transmit covariance matrix `∑_{i=1}^{K+1} W_i`. -/
def totalCov (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin (K + 1), W i

lemma totalCov_def (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalCov W = ∑ i : Fin (K + 1), W i := by rfl

@[simp]
lemma totalCov_smul (c : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalCov (fun i ↦ c • W i) = c • totalCov W := by
  simp [totalCov, Finset.smul_sum]

lemma posSemidef_totalCov {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ i : Fin (K + 1), (W i).PosSemidef) : (totalCov W).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦ hW i

/-- Total transmit power `∑_{i=1}^{K+1} Re(tr(W_i))`. -/
def totalPower (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin (K + 1), ((W i).trace).re

lemma totalPower_def (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalPower W = ∑ i : Fin (K + 1), ((W i).trace).re := by rfl

/-- Total transmit power equals the real trace of the total transmit covariance matrix. -/
lemma totalPower_eq_trace_totalCov (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalPower W = ((totalCov W).trace).re := by
  simp [totalPower, totalCov, trace_sum, Complex.re_sum]

/-- For Hermitian blocks, `totalPower W` coincides with the full complex sum of traces. -/
lemma ofReal_totalPower_of_isHermitian {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ i, (W i).IsHermitian) :
    (totalPower W : ℂ) = ∑ i : Fin (K + 1), (W i).trace := by
  rw [totalPower_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ofReal_trace_re_of_isHermitian (hW i)

@[simp]
lemma totalPower_smul (c : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalPower (fun i ↦ c • W i) = c * totalPower W := by
  simp [totalPower, trace_smul, ← Finset.mul_sum]

/-- Left-hand side `ρ_k ⟨Q_k, W_k⟩ - ∑_{i=1}^{K+1} ⟨Q_k, W_i⟩` of the `k`-th user's SINR
constraint, where block `Fin.last K` is the `(K + 1)`-th dedicated radar/auxiliary block. -/
noncomputable def sinrLHS (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) -
    ∑ i : Fin (K + 1), hermInner (channelMat (h k)) (W i)

lemma sinrLHS_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    sinrLHS h Γ W k =
      sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) -
        ∑ i : Fin (K + 1), hermInner (channelMat (h k)) (W i) := by rfl

/-- The SINR left-hand side expressed directly in terms of `totalCov W`. -/
lemma sinrLHS_eq_sub_totalCov (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    sinrLHS h Γ W k =
      sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) -
        hermInner (channelMat (h k)) (totalCov W) := by
  rw [sinrLHS, totalCov, hermInner_sum_right]

@[simp]
lemma sinrLHS_smul (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ) (c : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    sinrLHS h Γ (fun i ↦ c • W i) k = c * sinrLHS h Γ W k := by
  rw [sinrLHS_eq_sub_totalCov, sinrLHS_eq_sub_totalCov, totalCov_smul,
    hermInner_smul_right, hermInner_smul_right]
  ring

/-- The Cramér-Rao bound (CRB) objective `Re(tr((∑_{i=1}^{K+1} W_i)⁻¹))`. -/
noncomputable def crbObjective (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (((totalCov W)⁻¹).trace).re

lemma crbObjective_def (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    crbObjective W = (((totalCov W)⁻¹).trace).re := by rfl

/-- When `totalCov W` is positive definite, `crbObjective W` equals the full complex trace
`tr((totalCov W)⁻¹)`. -/
lemma ofReal_crbObjective_of_posDef {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hZ : (totalCov W).PosDef) : (crbObjective W : ℂ) = ((totalCov W)⁻¹).trace :=
  ofReal_trace_re_of_isHermitian hZ.inv.isHermitian

/-! ### Positive-definite trace and inverse-scaling lemmas -/

/-- The real trace of a positive definite `N × N` matrix is strictly positive when `N > 0`. -/
lemma trace_re_pos_of_posDef [NeZero N] {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef) :
    0 < (Z.trace).re := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  exact (Complex.pos_iff.mp hZ.trace_pos).1

/-- The real trace of the inverse of a positive definite `N × N` matrix is strictly positive when
`N > 0`. -/
lemma trace_inv_re_pos_of_posDef [NeZero N] {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef) :
    0 < ((Z⁻¹).trace).re :=
  trace_re_pos_of_posDef hZ.inv

/-- Positive real scaling of a Hermitian positive definite matrix remains positive definite. -/
lemma posDef_real_smul {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • Z).PosDef := by
  have hsmul : c • Z = (c : ℂ) • Z := by ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hZ.smul (Complex.pos_iff.mpr ⟨hc, Complex.ofReal_im c⟩)

/-- Nonnegative real scaling of a Hermitian positive semidefinite matrix remains positive
semidefinite. -/
lemma posSemidef_real_smul {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • Z).PosSemidef := by
  have hsmul : c • Z = (c : ℂ) • Z := by ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hZ.smul (Complex.nonneg_iff.mpr ⟨hc, Complex.ofReal_im c⟩)

/-- For a Hermitian positive definite matrix `Z` and nonzero real scalar `c`,
`(c • Z)⁻¹ = c⁻¹ • Z⁻¹`. -/
lemma inv_real_smul_of_posDef {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef)
    {c : ℝ} (hc : c ≠ 0) : (c • Z)⁻¹ = c⁻¹ • Z⁻¹ := by
  have hdet : IsUnit Z.det := (Z.isUnit_iff_isUnit_det).mp hZ.isUnit
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.nonsing_inv_mul Z hdet]

/-- Under nonzero real scaling of a positive definite matrix `Z`,
`Re(tr((c • Z)⁻¹)) = c⁻¹ * Re(tr(Z⁻¹))`. -/
lemma trace_inv_real_smul_re_of_posDef {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef)
    {c : ℝ} (hc : c ≠ 0) : (((c • Z)⁻¹).trace).re = c⁻¹ * ((Z⁻¹).trace).re := by
  rw [inv_real_smul_of_posDef hZ hc, trace_smul, Complex.smul_re, smul_eq_mul]

/-- Scaling all blocks of a tuple with positive definite total covariance by nonzero `c` scales
the CRB objective by `c⁻¹`. -/
lemma crbObjective_smul_of_posDef {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hZ : (totalCov W).PosDef) {c : ℝ} (hc : c ≠ 0) :
    crbObjective (fun i ↦ c • W i) = c⁻¹ * crbObjective W := by
  simp only [crbObjective, totalCov_smul]
  exact trace_inv_real_smul_re_of_posDef hZ hc

/-! ### Feasibility and optimality for the inequality-constrained beamforming problem -/

/-- Feasibility of `W = (W_1, ..., W_{K+1})` for the inequality-constrained ISAC beamforming
problem: each `W_i` is positive semidefinite, `totalCov W` is positive definite, every user SINR
constraint `σ_C^2 ≤ sinrLHS h Γ W k` holds, and `totalPower W ≤ P_T`. -/
def IsBeamformingFeasible (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ i : Fin (K + 1), (W i).PosSemidef) ∧ (totalCov W).PosDef ∧
    (∀ k : Fin K, σC2 ≤ sinrLHS h Γ W k) ∧ totalPower W ≤ PT

lemma isBeamformingFeasible_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    IsBeamformingFeasible h Γ σC2 PT W ↔
      (∀ i : Fin (K + 1), (W i).PosSemidef) ∧ (totalCov W).PosDef ∧
        (∀ k : Fin K, σC2 ≤ sinrLHS h Γ W k) ∧ totalPower W ≤ PT := Iff.rfl

/-- Optimality of `WStar` for the inequality-constrained ISAC beamforming design problem. -/
def IsBeamformingOptimal (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsBeamformingFeasible h Γ σC2 PT WStar ∧
    ∀ W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
      IsBeamformingFeasible h Γ σC2 PT W → crbObjective WStar ≤ crbObjective W

lemma isBeamformingOptimal_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    IsBeamformingOptimal h Γ σC2 PT WStar ↔
      IsBeamformingFeasible h Γ σC2 PT WStar ∧
        ∀ W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
          IsBeamformingFeasible h Γ σC2 PT W → crbObjective WStar ≤ crbObjective W := Iff.rfl

section FeasibilityLemmas

variable {h : Fin K → EuclideanSpace ℂ (Fin N)} {Γ : Fin K → ℝ} {σC2 PT : ℝ}
  {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}

/-- Any feasible beamforming tuple with `N > 1` antennas has strictly positive total power. -/
lemma totalPower_pos_of_isBeamformingFeasible (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) : 0 < totalPower W := by
  have : NeZero N := ⟨by omega⟩
  rw [totalPower_eq_trace_totalCov]
  exact trace_re_pos_of_posDef hFeas.2.1

/-- Any feasible beamforming tuple with `N > 1` antennas forces `0 < P_T`. -/
lemma PT_pos_of_isBeamformingFeasible (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) : 0 < PT :=
  lt_of_lt_of_le (totalPower_pos_of_isBeamformingFeasible hN hFeas) hFeas.2.2.2

/-- Any feasible beamforming tuple with `0 < σ_C^2` forces `0 < Γ_k` for every user `k`. -/
lemma Γ_pos_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) : 0 < Γ k := by
  have hle : hermInner (channelMat (h k)) (W k.castSucc) ≤
      ∑ i : Fin (K + 1), hermInner (channelMat (h k)) (W i) :=
    Finset.single_le_sum (fun i _ ↦ hermInner_channelMat_nonneg (h k) (hFeas.1 i))
      (Finset.mem_univ k.castSucc)
  have hsinr : σC2 ≤ sinrLHS h Γ W k := hFeas.2.2.1 k
  have hprod : 0 < (Γ k)⁻¹ * hermInner (channelMat (h k)) (W k.castSucc) := by
    rw [sinrLHS_def, sinrFactor_def] at hsinr; linarith
  have hnonneg := hermInner_channelMat_nonneg (h k) (hFeas.1 k.castSucc)
  rcases eq_or_lt_of_le hnonneg with hzero | _
  · rw [← hzero, mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)
  · exact inv_pos.mp (pos_of_mul_pos_left hprod hnonneg)

/-- Any feasible beamforming tuple with `N > 1` antennas has strictly positive CRB objective. -/
lemma crbObjective_pos_of_isBeamformingFeasible (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) : 0 < crbObjective W := by
  have : NeZero N := ⟨by omega⟩
  exact trace_inv_re_pos_of_posDef hFeas.2.1

end FeasibilityLemmas

/-! ### Step 1: Total transmit power constraint holds with equality at optimality -/

/-- The power-budget scaling factor `ϱ = P_T / ∑_{i=1}^{K+1} tr(W_i)`. -/
noncomputable def powerScale (PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  PT / totalPower W

lemma powerScale_def (PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    powerScale PT W = PT / totalPower W := by rfl

/-- Rescaling `W` by `powerScale PT W` so that its total transmit power equals `P_T`. -/
noncomputable def scaleToPowerBudget (PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun i ↦ (powerScale PT W) • W i

lemma scaleToPowerBudget_def (PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    scaleToPowerBudget PT W = fun i ↦ (powerScale PT W) • W i := by rfl

@[simp, grind =]
lemma scaleToPowerBudget_apply (PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (i : Fin (K + 1)) :
    scaleToPowerBudget PT W i = (powerScale PT W) • W i := by rfl

section PowerScaleLemmas

variable {h : Fin K → EuclideanSpace ℂ (Fin N)} {Γ : Fin K → ℝ} {σC2 PT : ℝ}
  {W WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}

lemma powerScale_pos_of_isBeamformingFeasible (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) : 0 < powerScale PT W :=
  div_pos (PT_pos_of_isBeamformingFeasible hN hFeas)
    (totalPower_pos_of_isBeamformingFeasible hN hFeas)

lemma one_le_powerScale_of_isBeamformingFeasible (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) : 1 ≤ powerScale PT W :=
  (one_le_div (totalPower_pos_of_isBeamformingFeasible hN hFeas)).mpr hFeas.2.2.2

lemma one_lt_powerScale_of_lt_PT (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (hLt : totalPower W < PT) :
    1 < powerScale PT W :=
  (one_lt_div (totalPower_pos_of_isBeamformingFeasible hN hFeas)).mpr hLt

lemma totalPower_scaleToPowerBudget (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) :
    totalPower (scaleToPowerBudget PT W) = PT := by
  rw [scaleToPowerBudget_def, totalPower_smul, powerScale,
    div_mul_cancel₀ _ (ne_of_gt (totalPower_pos_of_isBeamformingFeasible hN hFeas))]

/-- Rescaling any feasible beamforming tuple up to `P_T` preserves feasibility. -/
lemma isBeamformingFeasible_scaleToPowerBudget (hN : 1 < N) (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) :
    IsBeamformingFeasible h Γ σC2 PT (scaleToPowerBudget PT W) := by
  have hϱ_pos := powerScale_pos_of_isBeamformingFeasible hN hFeas
  have hϱ_ge := one_le_powerScale_of_isBeamformingFeasible hN hFeas
  refine ⟨fun i ↦ posSemidef_real_smul (hFeas.1 i) (le_of_lt hϱ_pos), ?_, ?_, ?_⟩
  · rw [scaleToPowerBudget_def, totalCov_smul]; exact posDef_real_smul hFeas.2.1 hϱ_pos
  · intro k
    rw [scaleToPowerBudget_def, sinrLHS_smul]
    have hsinr := hFeas.2.2.1 k
    calc
      σC2 = 1 * σC2 := (one_mul σC2).symm
      _ ≤ 1 * sinrLHS h Γ W k := mul_le_mul_of_nonneg_left hsinr zero_le_one
      _ ≤ powerScale PT W * sinrLHS h Γ W k :=
        mul_le_mul_of_nonneg_right hϱ_ge (le_trans (le_of_lt hσ) hsinr)
  · rw [totalPower_scaleToPowerBudget hN hFeas]

/-- Rescaling a feasible beamforming tuple up to `P_T` does not increase the CRB objective. -/
lemma crbObjective_scaleToPowerBudget_le (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) :
    crbObjective (scaleToPowerBudget PT W) ≤ crbObjective W := by
  have hϱ_pos := powerScale_pos_of_isBeamformingFeasible hN hFeas
  have hϱ_ge := one_le_powerScale_of_isBeamformingFeasible hN hFeas
  have hcrb_pos := crbObjective_pos_of_isBeamformingFeasible hN hFeas
  rw [scaleToPowerBudget_def, crbObjective_smul_of_posDef hFeas.2.1 (ne_of_gt hϱ_pos)]
  simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hϱ_ge) (le_of_lt hcrb_pos)

/-- If a feasible tuple uses strictly less than `P_T`, rescaling strictly lowers the objective. -/
lemma crbObjective_scaleToPowerBudget_lt_of_lt_PT (hN : 1 < N)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (hLt : totalPower W < PT) :
    crbObjective (scaleToPowerBudget PT W) < crbObjective W := by
  have hϱ_pos := powerScale_pos_of_isBeamformingFeasible hN hFeas
  have hϱ_gt := one_lt_powerScale_of_lt_PT hN hFeas hLt
  have hcrb_pos := crbObjective_pos_of_isBeamformingFeasible hN hFeas
  rw [scaleToPowerBudget_def, crbObjective_smul_of_posDef hFeas.2.1 (ne_of_gt hϱ_pos)]
  simpa using mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ hϱ_gt) hcrb_pos

/-- Every optimal solution `WStar` of the inequality-constrained ISAC beamforming design problem
satisfies the total power budget constraint with equality: `∑_{k=1}^{K+1} tr(WStar_k) = P_T`. -/
theorem totalPower_eq_PT_of_isBeamformingOptimal (hN : 1 < N) (hσ : 0 < σC2)
    (hOpt : IsBeamformingOptimal h Γ σC2 PT WStar) : totalPower WStar = PT := by
  rcases lt_or_eq_of_le hOpt.1.2.2.2 with hLt | hEq
  · exact absurd (hOpt.2 _ (isBeamformingFeasible_scaleToPowerBudget hN hσ hOpt.1))
      (not_le_of_gt (crbObjective_scaleToPowerBudget_lt_of_lt_PT hN hOpt.1 hLt))
  · exact hEq

end PowerScaleLemmas

/-! ### Step 2: Reallocation to SINR constraint equalities -/

/-- The SINR power-reallocation multiplier
`ϱ̂_k = (⟨Q_k, ∑_{i=1}^{K+1} W_i⟩ + σ_C^2) / (ρ_k ⟨Q_k, W_k⟩)` for user `k : Fin K`. -/
noncomputable def sinrScale (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  (hermInner (channelMat (h k)) (totalCov W) + σC2) /
    (sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc))

lemma sinrScale_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    sinrScale h Γ σC2 W k =
      (hermInner (channelMat (h k)) (totalCov W) + σC2) /
        (sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc)) := by rfl

/-- For any positive semidefinite beamforming tuple, `⟨Q_k, ∑_{i=1}^{K+1} W_i⟩ ≥ 0`. -/
lemma hermInner_channelMat_totalCov_nonneg (h : Fin K → EuclideanSpace ℂ (Fin N))
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ i, (W i).PosSemidef) (k : Fin K) :
    0 ≤ hermInner (channelMat (h k)) (totalCov W) :=
  hermInner_channelMat_nonneg (h k) (posSemidef_totalCov hW)

section SinrScaleLemmas

variable {h : Fin K → EuclideanSpace ℂ (Fin N)} {Γ : Fin K → ℝ} {σC2 PT : ℝ}
  {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}

/-- Positivity of the numerator `⟨Q_k, totalCov W⟩ + σ_C^2` of `sinrScale`. -/
lemma sinrScale_num_pos_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    0 < hermInner (channelMat (h k)) (totalCov W) + σC2 :=
  add_pos_of_nonneg_of_pos (hermInner_channelMat_totalCov_nonneg h hFeas.1 k) hσ

/-- Feasibility bound `⟨Q_k, totalCov W⟩ + σ_C^2 ≤ ρ_k ⟨Q_k, W_k⟩`. -/
lemma sinrScale_num_le_denom_of_isBeamformingFeasible
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    hermInner (channelMat (h k)) (totalCov W) + σC2 ≤
      sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) := by
  have hsinr := hFeas.2.2.1 k; rw [sinrLHS_eq_sub_totalCov] at hsinr; linarith

/-- Positivity of the denominator `ρ_k ⟨Q_k, W_k⟩` of `sinrScale`. -/
lemma sinrScale_denom_pos_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    0 < sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) :=
  lt_of_lt_of_le (sinrScale_num_pos_of_isBeamformingFeasible hσ hFeas k)
    (sinrScale_num_le_denom_of_isBeamformingFeasible hFeas k)

/-- Positivity `0 < sinrScale h Γ σC2 W k` for any feasible tuple with `0 < σ_C^2`. -/
lemma sinrScale_pos_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    0 < sinrScale h Γ σC2 W k :=
  div_pos (sinrScale_num_pos_of_isBeamformingFeasible hσ hFeas k)
    (sinrScale_denom_pos_of_isBeamformingFeasible hσ hFeas k)

/-- Upper bound `sinrScale h Γ σC2 W k ≤ 1` for any feasible tuple with `0 < σ_C^2`. -/
lemma sinrScale_le_one_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    sinrScale h Γ σC2 W k ≤ 1 :=
  (div_le_one (sinrScale_denom_pos_of_isBeamformingFeasible hσ hFeas k)).mpr
    (sinrScale_num_le_denom_of_isBeamformingFeasible hFeas k)

/-- Strict bound `sinrScale h Γ σC2 W k < 1` when the `k`-th SINR constraint is strict. -/
lemma sinrScale_lt_one_of_lt_sinrLHS (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) {k : Fin K} (hLt : σC2 < sinrLHS h Γ W k) :
    sinrScale h Γ σC2 W k < 1 := by
  rw [sinrLHS_eq_sub_totalCov] at hLt
  exact (div_lt_one (sinrScale_denom_pos_of_isBeamformingFeasible hσ hFeas k)).mpr (by linarith)

/-- Nonnegativity `0 ≤ 1 - sinrScale h Γ σC2 W k` for any feasible tuple with `0 < σ_C^2`. -/
lemma sub_sinrScale_nonneg_of_isBeamformingFeasible (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    0 ≤ 1 - sinrScale h Γ σC2 W k :=
  sub_nonneg.mpr (sinrScale_le_one_of_isBeamformingFeasible hσ hFeas k)

/-- Cancellation identity
`ρ_k * (sinrScale h Γ σC2 W k * ⟨Q_k, W_k⟩) = ⟨Q_k, totalCov W⟩ + σ_C^2`. -/
lemma sinrFactor_mul_sinrScale_mul (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    sinrFactor (Γ k) *
        (sinrScale h Γ σC2 W k * hermInner (channelMat (h k)) (W k.castSucc)) =
      hermInner (channelMat (h k)) (totalCov W) + σC2 := by
  have hden := ne_of_gt (sinrScale_denom_pos_of_isBeamformingFeasible hσ hFeas k)
  calc
    sinrFactor (Γ k) *
        (sinrScale h Γ σC2 W k * hermInner (channelMat (h k)) (W k.castSucc))
      = sinrScale h Γ σC2 W k *
          (sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc)) := by ring
    _ = hermInner (channelMat (h k)) (totalCov W) + σC2 := div_mul_cancel₀ _ hden

end SinrScaleLemmas

/-- Reallocated beamforming tuple `Ŵ` obtained by scaling each user block `W_k` (`k = 1, ..., K`)
by `sinrScale h Γ σC2 W k ∈ (0, 1]` and shifting `∑_{k=1}^K (1 - sinrScale h Γ σC2 W k) W_k` into
the `(K + 1)`-th radar/auxiliary block. -/
noncomputable def reallocateBeamforming (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  Fin.lastCases
    (W (Fin.last K) + ∑ k : Fin K, (1 - sinrScale h Γ σC2 W k) • W k.castSucc)
    (fun k ↦ (sinrScale h Γ σC2 W k) • W k.castSucc)

@[simp, grind =]
lemma reallocateBeamforming_castSucc (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    reallocateBeamforming h Γ σC2 W k.castSucc = (sinrScale h Γ σC2 W k) • W k.castSucc :=
  Fin.lastCases_castSucc k

@[simp, grind =]
lemma reallocateBeamforming_last (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    reallocateBeamforming h Γ σC2 W (Fin.last K) =
      W (Fin.last K) + ∑ k : Fin K, (1 - sinrScale h Γ σC2 W k) • W k.castSucc :=
  Fin.lastCases_last

/-- Reallocating excess communication power leaves `totalCov W` unchanged. -/
@[simp, grind =]
lemma totalCov_reallocateBeamforming (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalCov (reallocateBeamforming h Γ σC2 W) = totalCov W := by
  rw [totalCov, Fin.sum_univ_castSucc]
  simp only [reallocateBeamforming_castSucc, reallocateBeamforming_last]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  have hsum : (∑ k : Fin K, ((sinrScale h Γ σC2 W k) • W k.castSucc +
      (1 - sinrScale h Γ σC2 W k) • W k.castSucc)) = ∑ k : Fin K, W k.castSucc :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, add_sub_cancel, one_smul]
  rw [hsum, add_comm (W (Fin.last K)), ← Fin.sum_univ_castSucc, ← totalCov]

/-- Reallocating excess communication power leaves `crbObjective W` unchanged. -/
@[simp, grind =]
lemma crbObjective_reallocateBeamforming (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    crbObjective (reallocateBeamforming h Γ σC2 W) = crbObjective W := by
  simp [crbObjective]

/-- Reallocating excess communication power leaves `totalPower W` unchanged. -/
@[simp, grind =]
lemma totalPower_reallocateBeamforming (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Γ : Fin K → ℝ) (σC2 : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    totalPower (reallocateBeamforming h Γ σC2 W) = totalPower W := by
  rw [totalPower_eq_trace_totalCov, totalCov_reallocateBeamforming, ← totalPower_eq_trace_totalCov]

section ReallocateLemmas

variable {h : Fin K → EuclideanSpace ℂ (Fin N)} {Γ : Fin K → ℝ} {σC2 PT : ℝ}
  {W WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}

/-- Every block of `reallocateBeamforming h Γ σC2 W` is Hermitian positive semidefinite. -/
lemma posSemidef_reallocateBeamforming (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (i : Fin (K + 1)) :
    (reallocateBeamforming h Γ σC2 W i).PosSemidef := by
  refine i.lastCases ?_ (fun k ↦ ?_)
  · rw [reallocateBeamforming_last]
    exact (hFeas.1 (Fin.last K)).add <| Matrix.posSemidef_sum Finset.univ fun k _ ↦
      posSemidef_real_smul (hFeas.1 k.castSucc)
        (sub_sinrScale_nonneg_of_isBeamformingFeasible hσ hFeas k)
  · rw [reallocateBeamforming_castSucc]
    exact posSemidef_real_smul (hFeas.1 k.castSucc)
      (le_of_lt (sinrScale_pos_of_isBeamformingFeasible hσ hFeas k))

/-- `reallocateBeamforming h Γ σC2 W` satisfies every user's SINR constraint with equality. -/
lemma sinrLHS_reallocateBeamforming (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) (k : Fin K) :
    sinrLHS h Γ (reallocateBeamforming h Γ σC2 W) k = σC2 := by
  rw [sinrLHS_eq_sub_totalCov, reallocateBeamforming_castSucc, totalCov_reallocateBeamforming,
    hermInner_smul_right, sinrFactor_mul_sinrScale_mul hσ hFeas k, add_sub_cancel_left]

/-- `reallocateBeamforming h Γ σC2 W` remains feasible for the inequality-constrained problem. -/
lemma isBeamformingFeasible_reallocateBeamforming (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) :
    IsBeamformingFeasible h Γ σC2 PT (reallocateBeamforming h Γ σC2 W) := by
  refine ⟨posSemidef_reallocateBeamforming hσ hFeas, ?_, ?_, ?_⟩
  · rw [totalCov_reallocateBeamforming]; exact hFeas.2.1
  · intro k; rw [sinrLHS_reallocateBeamforming hσ hFeas k]
  · rw [totalPower_reallocateBeamforming]; exact hFeas.2.2.2

/-- If `WStar` is optimal, then `reallocateBeamforming h Γ σC2 WStar` is also optimal. -/
lemma isBeamformingOptimal_reallocateBeamforming (hσ : 0 < σC2)
    (hOpt : IsBeamformingOptimal h Γ σC2 PT WStar) :
    IsBeamformingOptimal h Γ σC2 PT (reallocateBeamforming h Γ σC2 WStar) := by
  refine ⟨isBeamformingFeasible_reallocateBeamforming hσ hOpt.1, fun W hW ↦ ?_⟩
  rw [crbObjective_reallocateBeamforming]; exact hOpt.2 W hW

/-- Given an optimal solution `WStar`, `reallocateBeamforming h Γ σC2 WStar` is an optimal solution
attaining all SINR and total transmit power constraints with equality. -/
theorem thm_conv_exists_all_equalities (hN : 1 < N) (hσ : 0 < σC2)
    (hOpt : IsBeamformingOptimal h Γ σC2 PT WStar) :
    ∃ W_eq : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
      IsBeamformingOptimal h Γ σC2 PT W_eq ∧
        (∀ k : Fin K, sinrLHS h Γ W_eq k = σC2) ∧ totalPower W_eq = PT := by
  refine ⟨reallocateBeamforming h Γ σC2 WStar,
    isBeamformingOptimal_reallocateBeamforming hσ hOpt,
    sinrLHS_reallocateBeamforming hσ hOpt.1, ?_⟩
  rw [totalPower_reallocateBeamforming]
  exact totalPower_eq_PT_of_isBeamformingOptimal hN hσ hOpt

end ReallocateLemmas

/-! ### Existence of an optimal solution from feasibility -/

private lemma posSemidef_iff_isHermitian_re_dotProduct_nonneg {A : Matrix (Fin N) (Fin N) ℂ} :
    A.PosSemidef ↔ A.IsHermitian ∧ ∀ x : Fin N → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, h⟩ ↦ ⟨hH, fun x ↦ (Complex.nonneg_iff.mp (h x)).1⟩, fun ⟨hH, hre⟩ ↦ ⟨hH, ?_⟩⟩
  intro x
  have him : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := Complex.conj_eq_iff_im.mp <| calc
    star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := (star_dotProduct (A *ᵥ x) x).symm
    _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_mulVec]
    _ = star x ⬝ᵥ (Aᴴ *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star x ⬝ᵥ (A *ᵥ x) := by rw [hH.eq]
  exact Complex.nonneg_iff.mpr ⟨hre x, him.symm⟩

private lemma isClosed_posSemidef (N : ℕ) :
    IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef} := by
  have heq : {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef} =
      {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} ∩
        ⋂ x : Fin N → ℂ, {A : Matrix (Fin N) (Fin N) ℂ | 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re} := by
    ext A; simp [posSemidef_iff_isHermitian_re_dotProduct_nonneg]
  rw [heq]
  exact Matrix.isClosed_setOfPred_isHermitian.inter <| isClosed_iInter fun x ↦
    isClosed_le continuous_const <| Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

private lemma diag_re_nonneg_of_posSemidef {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (i : Fin N) : 0 ≤ (A i i).re := by
  simpa [Matrix.mulVec_single_one, dotProduct_single] using
    hA.re_dotProduct_nonneg (Pi.single i (1 : ℂ))

private lemma diag_im_eq_zero_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i : Fin N) : (A i i).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq i) i

private lemma norm_entry_le_trace_re_of_posSemidef {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (i j : Fin N) : ‖A i j‖ ≤ (A.trace).re := by
  have hdiag : ∀ l : Fin N, 0 ≤ (A l l).re := diag_re_nonneg_of_posSemidef hA
  have htr : (A.trace).re = ∑ l : Fin N, (A l l).re := by simp [Matrix.trace, Complex.re_sum]
  by_cases hij : i = j
  · subst hij
    have hEq : A i i = ((A i i).re : ℂ) :=
      Complex.ext rfl (by simp [diag_im_eq_zero_of_isHermitian hA.isHermitian i])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg (hdiag i), htr]
    exact Finset.single_le_sum (fun l _ ↦ hdiag l) (Finset.mem_univ i)
  · by_cases hzero : A i j = 0
    · rw [hzero, norm_zero, htr]; exact Finset.sum_nonneg fun l _ ↦ hdiag l
    · set r : ℝ := ‖A i j‖
      have hr : 0 < r := norm_pos_iff.mpr hzero
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      set c : ℂ := -(star (A i j)) / (r : ℂ)
      set x : Fin N → ℂ := Pi.single i (1 : ℂ) + c • Pi.single j (1 : ℂ)
      have hquad : 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := hA.re_dotProduct_nonneg x
      have hAji : A j i = star (A i j) := by
        simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.isHermitian.eq j) i).symm
      have hmul : star (A i j) * A i j = ((r : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.conj_mul']
      have hcc : star c * c = 1 := by
        have hsc : star c = -(A i j) / (r : ℂ) := by simp [c]
        rw [hsc]; simp only [c, neg_div, neg_mul_neg, div_mul_div_comm]
        rw [mul_comm (A i j), hmul, sq]; exact div_self (mul_ne_zero hrC hrC)
      have hcA : c * A i j = -(r : ℂ) := by
        simp only [c, neg_div, neg_mul, div_mul_eq_mul_div, hmul, sq]
        rw [mul_div_cancel_right₀ _ hrC]
      have hscA : star c * A j i = -(r : ℂ) := by
        rw [hAji, ← star_mul, mul_comm, hcA]; simp
      have hexpand : star x ⬝ᵥ (A *ᵥ x) =
          A i i + star c * A j i + c * A i j + (star c * c) * A j j := by
        have hAx : A *ᵥ x = A.col i + c • A.col j := by
          simp [x, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hsx : star x = Pi.single i (1 : ℂ) + star c • Pi.single j (1 : ℂ) := by
          ext l; simp only [x, Pi.star_apply, Pi.add_apply, Pi.smul_apply, star_add, star_smul,
            Pi.single_apply]; split_ifs <;> simp
        rw [hsx, hAx, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
        simp only [single_dotProduct, one_mul, Matrix.col_apply, smul_eq_mul]; ring
      rw [hexpand, hscA, hcA, hcc, one_mul] at hquad
      have hle2 : 2 * r ≤ (A i i).re + (A j j).re := by
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hquad; linarith
      have hpair : (A i i).re + (A j j).re ≤ (A.trace).re := by
        rw [htr]; have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin N))) (fun l _ _ ↦ hdiag l)
        rwa [Finset.sum_pair hij] at hsum
      linarith

private lemma posSemidef_sub_inv_trace_inv_smul_one {Z : Matrix (Fin N) (Fin N) ℂ}
    (hZ : Z.PosDef) {M : ℝ} (hM : 0 < M) (hLe : ((Z⁻¹).trace).re ≤ M) :
    (Z - ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hZ.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let lam : Fin N → ℝ := hZ.isHermitian.eigenvalues
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hZ.isHermitian.eigenvectorUnitary
  have hspec : Z = U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hZ.isHermitian.spectral_theorem
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ hZ.eigenvalues_pos i
  have hZinv : Z⁻¹ = U * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hspec]
    calc
      (U * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * Uᴴ) * (U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by
            rw [hU_star_mul, Matrix.mul_one]
      _ = U * (1 : Matrix (Fin N) (Fin N) ℂ) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam_pos i)))
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have htr_inv : ((Z⁻¹).trace).re = ∑ i : Fin N, (lam i)⁻¹ := by
    have htrC : (Z⁻¹).trace = ∑ i : Fin N, ((lam i)⁻¹ : ℂ) := by
      rw [hZinv, Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htrC, Complex.re_sum]; simp
  have hMinv_le : ∀ i : Fin N, M⁻¹ ≤ lam i := fun i ↦ (inv_le_comm₀ hM (hlam_pos i)).mpr <|
    le_trans (Finset.single_le_sum (fun j _ ↦ le_of_lt (inv_pos.mpr (hlam_pos j)))
      (Finset.mem_univ i)) (htr_inv ▸ hLe)
  have hdiff : Z - ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      U * diagonal (fun i ↦ ((lam i - M⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    have hdiag_const : diagonal (fun _ : Fin N ↦ ((M⁻¹ : ℝ) : ℂ)) =
        ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hone : ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        U * diagonal (fun _ : Fin N ↦ ((M⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hspec, hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hdiff]
  have hdiag_psd : (diagonal (fun i : Fin N ↦ ((lam i - M⁻¹ : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hMinv_le i), rfl⟩
  exact hdiag_psd.mul_mul_conjTranspose_same U

private lemma continuous_sum_fin {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x ↦ by simp [Finset.sum_insert ha]

private lemma continuous_totalCov (N K : ℕ) :
    Continuous (totalCov : (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ) :=
  continuous_sum_fin Finset.univ fun i _ ↦ continuous_apply i

private lemma continuous_totalPower (N K : ℕ) :
    Continuous (totalPower : (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) → ℝ) :=
  continuous_sum_fin Finset.univ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply i).matrix_trace)

private lemma continuous_hermInner_left (A : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun B : Matrix (Fin N) (Fin N) ℂ ↦ hermInner A B :=
  Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)

private lemma continuous_sinrLHS (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (k : Fin K) :
    Continuous fun W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ ↦ sinrLHS h Γ W k :=
  (continuous_const.mul ((continuous_hermInner_left (channelMat (h k))).comp
      (continuous_apply k.castSucc))).sub <|
    continuous_sum_fin Finset.univ fun i _ ↦
      (continuous_hermInner_left (channelMat (h k))).comp (continuous_apply i)

private lemma continuousOn_crbObjective_of_posDef
    {T : Set (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)} (hT : ∀ W ∈ T, (totalCov W).PosDef) :
    ContinuousOn crbObjective T := by
  intro W hW
  have hdet_ne : (totalCov W).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hT W hW).isUnit)
  have hinv_at : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
      (totalCov W) :=
    continuousAt_matrix_inv (totalCov W) <| by
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne
  exact ((Complex.continuous_re.continuousAt.comp
    ((continuous_id.matrix_trace).continuousAt.comp hinv_at)).comp
    (continuous_totalCov N K).continuousAt).continuousWithinAt

/-- Whenever the inequality-constrained ISAC beamforming design problem is feasible with `N > 1`
antennas, it attains a global minimum over its feasible set. -/
theorem exists_isBeamformingOptimal_of_exists_feasible (hN : 1 < N)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ) {σC2 PT : ℝ}
    (hFeas : ∃ W₀, IsBeamformingFeasible h Γ σC2 PT W₀) :
    ∃ WStar, IsBeamformingOptimal h Γ σC2 PT WStar := by
  obtain ⟨W₀, hW₀⟩ := hFeas
  set M : ℝ := crbObjective W₀
  have hM : 0 < M := crbObjective_pos_of_isBeamformingFeasible hN hW₀
  let T : Set (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :=
    {W | (∀ i : Fin (K + 1), (W i).PosSemidef) ∧
         (totalCov W - ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef ∧
         (∀ k : Fin K, σC2 ≤ sinrLHS h Γ W k) ∧ totalPower W ≤ PT}
  have hW₀_mem : W₀ ∈ T :=
    ⟨hW₀.1, posSemidef_sub_inv_trace_inv_smul_one hW₀.2.1 hM le_rfl, hW₀.2.2.1, hW₀.2.2.2⟩
  have hT_posDef : ∀ W ∈ T, (totalCov W).PosDef := by
    intro W hW
    have hpd : (((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
      have : ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
          M⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by ext i j; simp [Complex.real_smul]
      rw [this]; exact posDef_real_smul Matrix.PosDef.one (inv_pos.mpr hM)
    rw [← add_sub_cancel (((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (totalCov W)]
    exact hpd.add_posSemidef hW.2.1
  have hT_closed : IsClosed T := by
    have h1 : IsClosed {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ |
        ∀ i : Fin (K + 1), (W i).PosSemidef} := by
      rw [show {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ |
          ∀ i : Fin (K + 1), (W i).PosSemidef} =
          ⋂ i : Fin (K + 1), (fun W ↦ W i) ⁻¹' {A | A.PosSemidef} by ext; simp]
      exact isClosed_iInter fun i ↦ (isClosed_posSemidef N).preimage (continuous_apply i)
    have h2 : IsClosed {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ |
        (totalCov W - ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef} :=
      (isClosed_posSemidef N).preimage ((continuous_totalCov N K).sub continuous_const)
    have h3 : IsClosed {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ |
        ∀ k : Fin K, σC2 ≤ sinrLHS h Γ W k} := by
      rw [show {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ |
          ∀ k : Fin K, σC2 ≤ sinrLHS h Γ W k} =
          ⋂ k : Fin K, {W | σC2 ≤ sinrLHS h Γ W k} by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_sinrLHS h Γ k)
    exact h1.inter (h2.inter (h3.inter (isClosed_le (continuous_totalPower N K) continuous_const)))
  let B : Set (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) PT
  have hT_sub_B : T ⊆ B := by
    intro W hW k _ i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr_nonneg : ∀ l : Fin (K + 1), 0 ≤ ((W l).trace).re := fun l ↦ by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun r _ ↦ diag_re_nonneg_of_posSemidef (hW.1 l) r
    exact le_trans (norm_entry_le_trace_re_of_posSemidef (hW.1 k) i j)
      (le_trans (Finset.single_le_sum (fun l _ ↦ htr_nonneg l) (Finset.mem_univ k)) hW.2.2.2)
  have hT_compact : IsCompact T :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : ℂ) PT).of_isClosed_subset hT_closed hT_sub_B
  obtain ⟨WStar, hWStar_mem, hWStar_min⟩ :=
    hT_compact.exists_isMinOn ⟨W₀, hW₀_mem⟩ (continuousOn_crbObjective_of_posDef hT_posDef)
  refine ⟨WStar, ⟨hWStar_mem.1, hT_posDef WStar hWStar_mem, hWStar_mem.2.2.1, hWStar_mem.2.2.2⟩,
    fun W hW ↦ ?_⟩
  by_cases hLe : crbObjective W ≤ M
  · exact hWStar_min ⟨hW.1, posSemidef_sub_inv_trace_inv_smul_one hW.2.1 hM hLe, hW.2.2.1, hW.2.2.2⟩
  · exact le_trans (hWStar_min hW₀_mem) (le_of_not_ge hLe)

/-- Whenever the inequality-constrained ISAC beamforming design problem is feasible with `N > 1`
antennas and positive noise power `σ_C^2 > 0`, there exists an optimal solution at which all SINR
inequality constraints and the total transmit power budget constraint hold with equality. (The
positivity conditions `0 < P_T` and `∀ k, 0 < Γ_k` follow automatically from feasibility together
with `1 < N` and `0 < σ_C^2`.) -/
theorem thm_conv (hN : 1 < N)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ) {σC2 PT : ℝ}
    (hσ : 0 < σC2) (hFeas : ∃ W₀, IsBeamformingFeasible h Γ σC2 PT W₀) :
    ∃ W_eq : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
      IsBeamformingOptimal h Γ σC2 PT W_eq ∧
        (∀ k : Fin K, sinrLHS h Γ W_eq k = σC2) ∧ totalPower W_eq = PT := by
  obtain ⟨WStar, hOpt⟩ := exists_isBeamformingOptimal_of_exists_feasible hN h Γ hFeas
  exact thm_conv_exists_all_equalities hN hσ hOpt

/-! ### Equality-constrained reformulation and equivalence -/

/-- The constraint set `𝒲 = {W | (∀ i, W_i ∈ ℍ_+^{N × N}) ∧ ∑_{i=1}^{K+1} tr(W_i) = P_T}`. -/
def beamformingSetW (PT : ℝ) : Set (Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :=
  {W | (∀ i : Fin (K + 1), (W i).PosSemidef) ∧ totalPower W = PT}

@[simp, grind =]
lemma mem_beamformingSetW_iff (PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    W ∈ beamformingSetW PT ↔
      (∀ i : Fin (K + 1), (W i).PosSemidef) ∧ totalPower W = PT := Iff.rfl

/-- Feasibility of `W` for the equality-constrained ISAC beamforming problem. -/
def IsProbEqFeasible (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  W ∈ beamformingSetW PT ∧ (totalCov W).PosDef ∧ ∀ k : Fin K, sinrLHS h Γ W k = σC2

lemma isProbEqFeasible_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    IsProbEqFeasible h Γ σC2 PT W ↔
      W ∈ beamformingSetW PT ∧ (totalCov W).PosDef ∧ ∀ k : Fin K, sinrLHS h Γ W k = σC2 :=
  Iff.rfl

/-- Optimality of `WStar` for the equality-constrained ISAC beamforming problem. -/
def IsProbEqOptimal (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsProbEqFeasible h Γ σC2 PT WStar ∧
    ∀ W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
      IsProbEqFeasible h Γ σC2 PT W → crbObjective WStar ≤ crbObjective W

lemma isProbEqOptimal_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    IsProbEqOptimal h Γ σC2 PT WStar ↔
      IsProbEqFeasible h Γ σC2 PT WStar ∧
        ∀ W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
          IsProbEqFeasible h Γ σC2 PT W → crbObjective WStar ≤ crbObjective W := Iff.rfl

section ProbEqLemmas

variable {h : Fin K → EuclideanSpace ℂ (Fin N)} {Γ : Fin K → ℝ} {σC2 PT : ℝ}
  {W WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}

/-- Every feasible solution of the equality-constrained problem is feasible for the
inequality-constrained problem. -/
lemma IsProbEqFeasible.isBeamformingFeasible (hFeas : IsProbEqFeasible h Γ σC2 PT W) :
    IsBeamformingFeasible h Γ σC2 PT W :=
  ⟨hFeas.1.1, hFeas.2.1, fun k ↦ le_of_eq (hFeas.2.2 k).symm, le_of_eq hFeas.1.2⟩

/-- Rescaling total power to `P_T` and reallocating excess user power turns any feasible tuple `W`
into an equality-feasible tuple `W'` with `crbObjective W' ≤ crbObjective W`. -/
theorem exists_probEqFeasible_crbObjective_le (hN : 1 < N) (hσ : 0 < σC2)
    (hFeas : IsBeamformingFeasible h Γ σC2 PT W) :
    ∃ W' : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ,
      IsProbEqFeasible h Γ σC2 PT W' ∧ crbObjective W' ≤ crbObjective W := by
  let WScaled := scaleToPowerBudget PT W
  have hScaledFeas := isBeamformingFeasible_scaleToPowerBudget hN hσ hFeas
  refine ⟨reallocateBeamforming h Γ σC2 WScaled, ?_, ?_⟩
  · refine ⟨⟨posSemidef_reallocateBeamforming hσ hScaledFeas, ?_⟩, ?_,
      sinrLHS_reallocateBeamforming hσ hScaledFeas⟩
    · rw [totalPower_reallocateBeamforming]; exact totalPower_scaleToPowerBudget hN hFeas
    · rw [totalCov_reallocateBeamforming]; exact hScaledFeas.2.1
  · rw [crbObjective_reallocateBeamforming]; exact crbObjective_scaleToPowerBudget_le hN hFeas

/-- Every optimal solution of the equality-constrained problem is optimal for the
inequality-constrained problem. -/
theorem IsProbEqOptimal.isBeamformingOptimal (hN : 1 < N) (hσ : 0 < σC2)
    (hOpt : IsProbEqOptimal h Γ σC2 PT WStar) :
    IsBeamformingOptimal h Γ σC2 PT WStar := by
  refine ⟨hOpt.1.isBeamformingFeasible, fun W hW ↦ ?_⟩
  obtain ⟨W', hW'Feas, hW'Le⟩ := exists_probEqFeasible_crbObjective_le hN hσ hW
  exact le_trans (hOpt.2 W' hW'Feas) hW'Le

/-- Reallocating an optimal solution of the inequality-constrained problem yields an optimal
solution of the equality-constrained problem. -/
theorem isProbEqOptimal_reallocateBeamforming_of_isBeamformingOptimal (hN : 1 < N) (hσ : 0 < σC2)
    (hOpt : IsBeamformingOptimal h Γ σC2 PT WStar) :
    IsProbEqOptimal h Γ σC2 PT (reallocateBeamforming h Γ σC2 WStar) := by
  refine ⟨⟨⟨posSemidef_reallocateBeamforming hσ hOpt.1, ?_⟩, ?_,
    sinrLHS_reallocateBeamforming hσ hOpt.1⟩, fun W hW ↦ ?_⟩
  · rw [totalPower_reallocateBeamforming]; exact totalPower_eq_PT_of_isBeamformingOptimal hN hσ hOpt
  · rw [totalCov_reallocateBeamforming]; exact hOpt.1.2.1
  · rw [crbObjective_reallocateBeamforming]; exact hOpt.2 W hW.isBeamformingFeasible

/-- `WStar` is optimal for the equality-constrained problem iff it is optimal for the
inequality-constrained problem and satisfies all SINR constraints with equality. -/
theorem isProbEqOptimal_iff_isBeamformingOptimal_and_sinr_eq (hN : 1 < N) (hσ : 0 < σC2) :
    IsProbEqOptimal h Γ σC2 PT WStar ↔
      IsBeamformingOptimal h Γ σC2 PT WStar ∧ ∀ k : Fin K, sinrLHS h Γ WStar k = σC2 := by
  refine ⟨fun hOpt ↦ ⟨hOpt.isBeamformingOptimal hN hσ, hOpt.1.2.2⟩, fun ⟨hOpt, hSinr⟩ ↦ ?_⟩
  exact ⟨⟨⟨hOpt.1.1, totalPower_eq_PT_of_isBeamformingOptimal hN hσ hOpt⟩, hOpt.1.2.1, hSinr⟩,
    fun W hW ↦ hOpt.2 W hW.isBeamformingFeasible⟩

end ProbEqLemmas

/-! ### Auxiliary-variable splitting reformulation -/

/-- The linear SINR operator `𝒜(W, Z)_k = ρ_k ⟨Q_k, W_k⟩ - ⟨Q_k, Z⟩`. -/
noncomputable def opA (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) -
    hermInner (channelMat (h k)) Z

lemma opA_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    opA h Γ W Z k =
      sinrFactor (Γ k) * hermInner (channelMat (h k)) (W k.castSucc) -
        hermInner (channelMat (h k)) Z := by rfl

/-- The linear consensus operator `ℬ(W, Z) = ∑_{i=1}^{K+1} W_i - Z`. -/
def opB (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  totalCov W - Z

lemma opB_def (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    opB W Z = totalCov W - Z := by rfl

@[simp, grind =]
lemma opB_eq_zero_iff (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) : opB W Z = 0 ↔ Z = totalCov W := by
  rw [opB, sub_eq_zero, eq_comm]

@[simp, grind =]
lemma opA_totalCov (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    opA h Γ W (totalCov W) k = sinrLHS h Γ W k := by
  rw [opA, sinrLHS_eq_sub_totalCov]

/-- The auxiliary-variable trace-inverse objective `h(Z) = Re(tr(Z⁻¹))`. -/
noncomputable def traceInvObj (Z : Matrix (Fin N) (Fin N) ℂ) : ℝ := ((Z⁻¹).trace).re

lemma traceInvObj_def (Z : Matrix (Fin N) (Fin N) ℂ) :
    traceInvObj Z = ((Z⁻¹).trace).re := by rfl

@[simp, grind =]
lemma traceInvObj_totalCov (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    traceInvObj (totalCov W) = crbObjective W := by rfl

/-- Feasibility of `(W, Z)` for the auxiliary-variable splitting problem:
`W ∈ 𝒲`, `Z ≻ 0`, `𝒜(W, Z) = σ_C^2 1`, and `ℬ(W, Z) = 0`. -/
def IsProb2Feasible (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    Prop :=
  W ∈ beamformingSetW PT ∧ Z.PosDef ∧ (∀ k : Fin K, opA h Γ W Z k = σC2) ∧ opB W Z = 0

lemma isProb2Feasible_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    IsProb2Feasible h Γ σC2 PT W Z ↔
      W ∈ beamformingSetW PT ∧ Z.PosDef ∧ (∀ k : Fin K, opA h Γ W Z k = σC2) ∧ opB W Z = 0 :=
  Iff.rfl

/-- Optimality of `(WStar, ZStar)` for the auxiliary-variable splitting problem. -/
def IsProb2Optimal (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZStar : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsProb2Feasible h Γ σC2 PT WStar ZStar ∧
    ∀ (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ),
      IsProb2Feasible h Γ σC2 PT W Z → traceInvObj ZStar ≤ traceInvObj Z

lemma isProb2Optimal_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZStar : Matrix (Fin N) (Fin N) ℂ) :
    IsProb2Optimal h Γ σC2 PT WStar ZStar ↔
      IsProb2Feasible h Γ σC2 PT WStar ZStar ∧
        ∀ (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ),
          IsProb2Feasible h Γ σC2 PT W Z → traceInvObj ZStar ≤ traceInvObj Z := Iff.rfl

/-- Equivalence of feasibility between the equality-constrained and splitting problems. -/
@[simp, grind =]
theorem isProb2Feasible_iff (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    IsProb2Feasible h Γ σC2 PT W Z ↔ IsProbEqFeasible h Γ σC2 PT W ∧ Z = totalCov W := by
  constructor
  · rintro ⟨hW, hZ, hA, hB⟩
    obtain rfl : Z = totalCov W := (opB_eq_zero_iff W Z).mp hB
    exact ⟨⟨hW, hZ, fun k ↦ by simpa [opA_totalCov] using hA k⟩, rfl⟩
  · rintro ⟨⟨hW, hCov, hSinr⟩, rfl⟩
    exact ⟨hW, hCov, fun k ↦ by simpa [opA_totalCov] using hSinr k,
      (opB_eq_zero_iff W (totalCov W)).mpr rfl⟩

/-- Equivalence of optimality between the equality-constrained and splitting problems. -/
theorem isProb2Optimal_iff (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (σC2 PT : ℝ) (WStar : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZStar : Matrix (Fin N) (Fin N) ℂ) :
    IsProb2Optimal h Γ σC2 PT WStar ZStar ↔
      IsProbEqOptimal h Γ σC2 PT WStar ∧ ZStar = totalCov WStar := by
  constructor
  · rintro ⟨hFeasStar, hMin⟩
    obtain ⟨hEqFeasStar, hZStar⟩ := (isProb2Feasible_iff h Γ σC2 PT WStar ZStar).mp hFeasStar
    refine ⟨⟨hEqFeasStar, fun W hW ↦ ?_⟩, hZStar⟩
    have hLe := hMin W (totalCov W) ((isProb2Feasible_iff h Γ σC2 PT W (totalCov W)).mpr ⟨hW, rfl⟩)
    rwa [hZStar, traceInvObj_totalCov, traceInvObj_totalCov] at hLe
  · rintro ⟨⟨hEqFeasStar, hMin⟩, rfl⟩
    refine ⟨(isProb2Feasible_iff h Γ σC2 PT WStar (totalCov WStar)).mpr ⟨hEqFeasStar, rfl⟩,
      fun W Z hFeas ↦ ?_⟩
    obtain ⟨hW, rfl⟩ := (isProb2Feasible_iff h Γ σC2 PT W Z).mp hFeas
    exact hMin W hW

/-! ### Non-degenerate intended-domain optimal witness (`N = 2, K = 2`) -/

/-- Orthogonal two-antenna channel vector `h_k = e_k ∈ ℂ^2` for user `k : Fin 2`. -/
noncomputable def beamformingWitnessChannel (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 0)

/-- Concrete `N = 2, K = 2` beamforming tuple assigning `W_0 = Q_0`, `W_1 = Q_1`, and
`W_2 = 0`, so that `totalCov W = I_2` is positive definite and all constraints are tight. -/
noncomputable def beamformingWitnessW : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.lastCases 0 (fun k : Fin 2 ↦ channelMat (beamformingWitnessChannel k))

@[simp]
private lemma beamformingWitnessW_castSucc (k : Fin 2) :
    beamformingWitnessW k.castSucc = channelMat (beamformingWitnessChannel k) :=
  Fin.lastCases_castSucc k

@[simp]
private lemma beamformingWitnessW_last : beamformingWitnessW (Fin.last 2) = 0 :=
  Fin.lastCases_last

private lemma channelMat_beamformingWitnessChannel_apply (k i j : Fin 2) :
    channelMat (beamformingWitnessChannel k) i j = if i = k ∧ j = k then (1 : ℂ) else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [beamformingWitnessChannel]

private lemma totalCov_beamformingWitnessW_eq_one :
    totalCov beamformingWitnessW = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [totalCov, Fin.sum_univ_three]
  change channelMat (beamformingWitnessChannel 0) i j +
      channelMat (beamformingWitnessChannel 1) i j + 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [channelMat_beamformingWitnessChannel_apply, channelMat_beamformingWitnessChannel_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma hermInner_witness_self (k : Fin 2) :
    hermInner (channelMat (beamformingWitnessChannel k))
      (channelMat (beamformingWitnessChannel k)) = 1 := by
  rw [hermInner_channelMat_eq_re_dotProduct]
  fin_cases k <;> simp [beamformingWitnessChannel, dotProduct, mulVec]

private lemma hermInner_witness_one (k : Fin 2) :
    hermInner (channelMat (beamformingWitnessChannel k)) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [hermInner_channelMat_eq_re_dotProduct]
  fin_cases k <;> simp [beamformingWitnessChannel, dotProduct]

/-- The concrete `N = 2, K = 2` witness is feasible for the equality-constrained problem with
`Γ_k = 1`, `σ_C^2 = 1`, and `P_T = 2`. -/
theorem beamformingWitness_isProbEqFeasible :
    IsProbEqFeasible beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW := by
  refine ⟨⟨fun i ↦ i.lastCases (by rw [beamformingWitnessW_last]; exact Matrix.PosSemidef.zero)
    (fun k ↦ by rw [beamformingWitnessW_castSucc]; exact posSemidef_channelMat _), ?_⟩, ?_, ?_⟩
  · rw [totalPower_eq_trace_totalCov, totalCov_beamformingWitnessW_eq_one]; simp [Matrix.trace]
  · rw [totalCov_beamformingWitnessW_eq_one]; exact Matrix.PosDef.one
  · intro k
    rw [sinrLHS_eq_sub_totalCov, totalCov_beamformingWitnessW_eq_one, beamformingWitnessW_castSucc,
      hermInner_witness_self k, hermInner_witness_one k]
    norm_num [sinrFactor]

/-- The concrete `N = 2, K = 2` witness is feasible for the inequality-constrained problem. -/
theorem beamformingWitness_isBeamformingFeasible :
    IsBeamformingFeasible beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW :=
  beamformingWitness_isProbEqFeasible.isBeamformingFeasible

/-- The concrete `N = 2, K = 2` witness is feasible for the splitting reformulation. -/
theorem beamformingWitness_isProb2Feasible :
    IsProb2Feasible beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW
      (totalCov beamformingWitnessW) :=
  (isProb2Feasible_iff _ _ _ _ _ _).mpr ⟨beamformingWitness_isProbEqFeasible, rfl⟩

/-- The concrete `N = 2, K = 2` witness attains the global minimum CRB objective value `2` over
all feasible tuples, proved via `N^2 ≤ tr(Z) tr(Z⁻¹)`. -/
theorem beamformingWitness_isBeamformingOptimal :
    IsBeamformingOptimal beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW := by
  refine ⟨beamformingWitness_isBeamformingFeasible, fun W hW ↦ ?_⟩
  have hobj : crbObjective beamformingWitnessW = 2 := by
    rw [crbObjective_def, totalCov_beamformingWitnessW_eq_one, inv_one]; simp [Matrix.trace]
  have hcs := Matrix.PosDef.card_sq_le_trace_mul_trace_inv hW.2.1
  have hcrb_pos := crbObjective_pos_of_isBeamformingFeasible (by decide) hW
  have htr : RCLike.re (totalCov W).trace ≤ 2 := by
    simpa [totalPower_eq_trace_totalCov] using hW.2.2.2
  have hmul : (4 : ℝ) ≤ 2 * crbObjective W := calc
    (4 : ℝ) = (Fintype.card (Fin 2) : ℝ) ^ 2 := by norm_num
    _ ≤ RCLike.re (totalCov W).trace * RCLike.re ((totalCov W)⁻¹).trace := hcs
    _ ≤ 2 * crbObjective W := mul_le_mul_of_nonneg_right htr (le_of_lt hcrb_pos)
  linarith

/-- The concrete `N = 2, K = 2` witness is optimal for the equality-constrained problem. -/
theorem beamformingWitness_isProbEqOptimal :
    IsProbEqOptimal beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW :=
  ⟨beamformingWitness_isProbEqFeasible,
    fun W hW ↦ beamformingWitness_isBeamformingOptimal.2 W hW.isBeamformingFeasible⟩

/-- The concrete `N = 2, K = 2` witness pair `(W, totalCov W)` is optimal for the splitting
reformulation. -/
theorem beamformingWitness_isProb2Optimal :
    IsProb2Optimal beamformingWitnessChannel (fun _ ↦ 1) 1 2 beamformingWitnessW
      (totalCov beamformingWitnessW) :=
  (isProb2Optimal_iff _ _ _ _ _ _).mpr ⟨beamformingWitness_isProbEqOptimal, rfl⟩

end Papers.arxiv_2410_15358
