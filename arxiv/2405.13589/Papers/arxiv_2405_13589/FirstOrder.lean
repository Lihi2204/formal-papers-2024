module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia
   B. Magann, Christian Arenz, "Hamiltonian simulation in Zeno subspaces", arXiv:2405.13589,
   https://arxiv.org/abs/2405.13589. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2405_13589.Defs
public import Papers.arxiv_2405_13589.Identities

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# First-Order Zeno Hamiltonian Simulation: Gate Error, Success Probability, and MUB Variant

Formalizes the general quantum Zeno bound and limit (Eq. `eq:ZenoLimit`, Appendix B.2), the
first-order Zeno Hamiltonian simulation gate error and state limit (Eqs. `eq:Zenosequence`,
`eq:ZenoError`), the single-step and `N`-step success probability lower bounds (Eqs.
`eq:stateZeno`, `eq:success`, Appendix B.1), Algorithm 1 correctness (Section 2.1), and the
mutually unbiased basis (MUB) measurement variant (Section 2.1, line 228) of *Hamiltonian
simulation in Zeno subspaces* (`arXiv:2405.13589`).

## Main definitions

* `Papers.arxiv_2405_13589.firstOrderZenoStep`: one projected Zeno step `P̃ Ũ(Δt) P̃`.
* `Papers.arxiv_2405_13589.zenoCircuitState`: pre-measurement state `|φ(Δt)⟩` (Eq.
  `eq:stateZeno`).
* `Papers.arxiv_2405_13589.firstOrderStepSuccessProb`: single-step projective measurement
  success probability `p_{succ,0}(Δt)`.
* `Papers.arxiv_2405_13589.mubExtendedHamiltonian`: extended Hamiltonian `H̃_a = ∑ h_j H̃_j`
  for the MUB variant.

## Main results

* `Papers.arxiv_2405_13589.general_zeno_error_bound`,
  `Papers.arxiv_2405_13589.tendsto_general_zeno`: general Zeno error bound and limit
  (Eq. `eq:ZenoLimit`, Appendix B.2).
* `Papers.arxiv_2405_13589.firstOrder_zeno_error_bound`,
  `Papers.arxiv_2405_13589.tendsto_firstOrder_zeno_state`: first-order gate error bound
  `t^2 λ^2 / N` and state limit (Eqs. `eq:ZenoError`, `eq:Zenosequence`).
* `Papers.arxiv_2405_13589.firstOrderStepSuccessProb_ge`,
  `Papers.arxiv_2405_13589.firstOrder_successProb_pow_ge`,
  `Papers.arxiv_2405_13589.firstOrder_multiStepSuccessProb_ge`: single-step and `N`-step
  success probability lower bounds (Eq. `eq:success`, Appendix B.1).
* `Papers.arxiv_2405_13589.algorithm_correctness`: Algorithm 1 precision and success guarantee.
* `Papers.arxiv_2405_13589.mub_zeno_error_bound`: MUB variant error bound `t^2 L^2 Λ^2 / N`.
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology

/-! ### General Quantum Zeno Bound, Limit, and Frozen Dynamics (Section 2, Appendix B.2) -/

/-- General quantum Zeno error bound (Appendix B.2, following Hahn et al. 2022):
`‖(P exp(-i H (t/N)) P)^N - exp(-i P H P t) P‖ ≤ t^2 ‖H‖^2 / N`. -/
theorem general_zeno_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : IsOrthogonalProj P)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(P * NormedSpace.exp ((-Complex.I * ((t / N : ℝ) : ℂ)) • H) * P) ^ N -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P‖ ≤
      t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set Δt : ℝ := t / (N : ℝ)
  set A : Matrix n n ℂ := P * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * P
  set B : Matrix n n ℂ := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (P * H * P)) * P
  have hPHP_herm : (P * H * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.isHermitian.eq,
      hH.eq, Matrix.mul_assoc]
  have hP_comm_PHP : Commute P (P * H * P) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_self,
      Matrix.mul_assoc (P * H), hP.mul_self]
  have hP_comm_exp : Commute (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (P * H * P))) P :=
    (hP_comm_PHP.symm.smul_left _).exp_left
  have hBN : B ^ N = NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P := by
    have hpow : B ^ N = (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (P * H * P))) ^ N * P ^ N :=
      hP_comm_exp.mul_pow N
    have hPN : P ^ N = P := hP.pow_eq_self hN
    have hexpN : (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (P * H * P))) ^ N =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) := by
      rw [← matrix_exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [Δt]
      push_cast
      field_simp [hNne]
    rw [hpow, hPN, hexpN]
  have hA_norm : ‖A‖ ≤ 1 := by
    calc ‖A‖ ≤ ‖P * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P‖ * ‖NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)‖) * ‖P‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by
          gcongr
          · exact hP.norm_le_one
          · exact norm_exp_neg_I_smul_le_one hH Δt
          · exact hP.norm_le_one
      _ = 1 := by ring
  have hB_norm : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (P * H * P))‖ * ‖P‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact norm_exp_neg_I_smul_le_one hPHP_herm Δt
          · exact hP.norm_le_one
      _ = 1 := by ring
  have htele : ‖A ^ N - B ^ N‖ ≤ (N : ℝ) * ‖A - B‖ :=
    norm_pow_sub_pow_le_mul Matrix.l2_opNorm_one_le hA_norm hB_norm N
  -- Cancel zeroth and first order in `A - B`.
  have hAB_eq : A - B =
      P * (NormedSpace.exp (Δt • ((-Complex.I) • H)) -
          ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))) * P -
      (NormedSpace.exp (Δt • ((-Complex.I) • (P * H * P))) -
          ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • (P * H * P)))) * P := by
    have hs1 : Δt • ((-Complex.I) • H) = (-Complex.I * (Δt : ℂ)) • H := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    have hs2 : Δt • ((-Complex.I) • (P * H * P)) = (-Complex.I * (Δt : ℂ)) • (P * H * P) := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    rw [hs1, hs2]
    simp only [A, B, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hP.mul_self, Matrix.mul_assoc]
    abel
  -- Bound the two Taylor remainders.
  have hrem1 : ‖NormedSpace.exp (Δt • ((-Complex.I) • H)) -
      ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
    have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • H) Δt 1 (M := ‖H‖ ^ 2) (fun s _ => by
      have hsc : s • ((-Complex.I) • H) = (-Complex.I * (s : ℂ)) • H := by
        ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
      rw [hsc]
      calc ‖((-Complex.I) • H) ^ 2 * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)‖
          ≤ ‖((-Complex.I) • H) ^ 2‖ * ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(-Complex.I) • H‖ ^ 2 * 1 := by
            gcongr
            · exact norm_pow_le' _ (by omega)
            · exact norm_exp_neg_I_smul_le_one hH s
        _ = ‖H‖ ^ 2 := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_one])
    simpa [Finset.sum_range_succ, sq_abs] using hbd
  have hPHP_norm : ‖P * H * P‖ ≤ ‖H‖ := by
    calc ‖P * H * P‖ ≤ ‖P * H‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P‖ * ‖H‖) * ‖P‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖H‖) * 1 := by gcongr <;> exact hP.norm_le_one
      _ = ‖H‖ := by ring
  have hrem2 : ‖NormedSpace.exp (Δt • ((-Complex.I) • (P * H * P))) -
      ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • (P * H * P)))‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
    have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • (P * H * P)) Δt 1 (M := ‖H‖ ^ 2)
      (fun s _ => by
        have hsc : s • ((-Complex.I) • (P * H * P)) = (-Complex.I * (s : ℂ)) • (P * H * P) := by
          ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
        rw [hsc]
        calc ‖((-Complex.I) • (P * H * P)) ^ 2 *
                NormedSpace.exp ((-Complex.I * (s : ℂ)) • (P * H * P))‖
            ≤ ‖((-Complex.I) • (P * H * P)) ^ 2‖ *
                ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • (P * H * P))‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ ‖(-Complex.I) • (P * H * P)‖ ^ 2 * 1 := by
              gcongr
              · exact norm_pow_le' _ (by omega)
              · exact norm_exp_neg_I_smul_le_one hPHP_herm s
          _ ≤ ‖H‖ ^ 2 := by
              rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_one]
              gcongr)
    simpa [Finset.sum_range_succ, sq_abs] using hbd
  have hAB_norm : ‖A - B‖ ≤ Δt ^ 2 * ‖H‖ ^ 2 := by
    rw [hAB_eq]
    refine (norm_sub_le _ _).trans ?_
    have ht1 : ‖P * (NormedSpace.exp (Δt • ((-Complex.I) • H)) -
        ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))) * P‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
      calc _ ≤ ‖P * (NormedSpace.exp (Δt • ((-Complex.I) • H)) -
              ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H)))‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖P‖ * ‖NormedSpace.exp (Δt • ((-Complex.I) • H)) -
              ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • H))‖) * ‖P‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * (Δt ^ 2 / 2 * ‖H‖ ^ 2)) * 1 := by
            gcongr
            · exact hP.norm_le_one
            · exact hP.norm_le_one
        _ = Δt ^ 2 / 2 * ‖H‖ ^ 2 := by ring
    have ht2 : ‖(NormedSpace.exp (Δt • ((-Complex.I) • (P * H * P))) -
        ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • (P * H * P)))) * P‖ ≤ Δt ^ 2 / 2 * ‖H‖ ^ 2 := by
      calc _ ≤ ‖NormedSpace.exp (Δt • ((-Complex.I) • (P * H * P))) -
              ((1 : Matrix n n ℂ) + Δt • ((-Complex.I) • (P * H * P)))‖ * ‖P‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (Δt ^ 2 / 2 * ‖H‖ ^ 2) * 1 := by gcongr; exact hP.norm_le_one
        _ = Δt ^ 2 / 2 * ‖H‖ ^ 2 := by ring
    linarith
  rw [← hBN]
  calc ‖A ^ N - B ^ N‖ ≤ (N : ℝ) * ‖A - B‖ := htele
    _ ≤ (N : ℝ) * (Δt ^ 2 * ‖H‖ ^ 2) := by gcongr
    _ = t ^ 2 * ‖H‖ ^ 2 / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        simp only [Δt]
        field_simp [hNne]

/-- General quantum Zeno limit (Section 2, Eq. `eq:ZenoLimit`):
`lim_{N → ∞} (P exp(-i H (t/N)) P)^N = exp(-i P H P t) P`. -/
theorem tendsto_general_zeno {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : IsOrthogonalProj P) (t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => (P * NormedSpace.exp ((-Complex.I * ((t / N : ℝ) : ℂ)) • H) * P) ^ N)
      Filter.atTop
      (𝓝 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun N : ℕ => t ^ 2 * ‖H‖ ^ 2 / (N : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using general_zeno_error_bound hH hP t hN
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := t ^ 2 * ‖H‖ ^ 2)).mul tendsto_inv_atTop_nhds_zero_nat

/-- Rank-1 Zeno dynamics freeze to a global phase (Section 2, line 128):
for `P = |φ⟩⟨φ|` with `‖φ‖ = 1`, `P H P = ⟨φ| H |φ⟩ P` and `exp(-i P H P t) P |φ⟩` is a phase
multiple of `|φ⟩`. -/
theorem frozen_zeno_dynamics {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) {φ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) (t : ℝ) :
    let P := Cslib.Quantum.pureState φ
    let e := inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H φ)
    P * H * P = e • P ∧
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P) φ =
        Complex.exp (-Complex.I * (t : ℂ) * e) • φ := by
  intro P e
  have hPHP : P * H * P = e • P := by
    ext i j
    simp only [P, e, Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply,
      smul_eq_mul, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, ← Complex.star_def]
    calc ∑ k : n, (∑ l : n, φ.ofLp i * star (φ.ofLp l) * H l k) * (φ.ofLp k * star (φ.ofLp j))
        = ∑ k : n, ∑ l : n,
            φ.ofLp i * star (φ.ofLp l) * H l k * (φ.ofLp k * star (φ.ofLp j)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ l : n, ∑ k : n,
            φ.ofLp i * star (φ.ofLp l) * H l k * (φ.ofLp k * star (φ.ofLp j)) :=
          Finset.sum_comm
      _ = (∑ l : n, (∑ k : n, H l k * φ.ofLp k) * star (φ.ofLp l)) *
            (φ.ofLp i * star (φ.ofLp j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hPHP, ?_⟩
  have hP2 : P * P = P := Cslib.Quantum.pureState_mul_self_of_norm_eq_one φ hφ
  have hPφ : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ = φ := by
    ext i
    simp only [P, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Cslib.Quantum.pureState_apply]
    have hsq : (∑ j : n, star (φ.ofLp j) * φ.ofLp j) = 1 := by
      have h1 : ∑ j : n, ‖φ.ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      have ht : ∀ j : n, star (φ.ofLp j) * φ.ofLp j = ((‖φ.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        intro j; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [ht]
      exact_mod_cast h1
    calc ∑ j : n, φ.ofLp i * star (φ.ofLp j) * φ.ofLp j
        = φ.ofLp i * ∑ j : n, star (φ.ofLp j) * φ.ofLp j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = φ.ofLp i := by rw [hsq, mul_one]
  have hexpP : NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P =
      Complex.exp (-Complex.I * (t : ℂ) * e) • P := by
    rw [hPHP, smul_smul]
    set z : ℂ := -Complex.I * (t : ℂ) * e
    have hpow : ∀ k : ℕ, (z • P) ^ k * P = (z ^ k) • P := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul,
          ← pow_succ']
    have hsumL : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (z • P) ^ k) * P)
        (NormedSpace.exp (z • P) * P) := by
      have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • P)).mul_right P
      refine h.congr_fun fun k => ?_
      simp [NormedSpace.expSeries_apply_eq]
    have hsumR : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • P)
        (Complex.exp z • P) := by
      let f : ℂ →L[ℂ] Matrix n n ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun c => c • P
            map_add' := fun a b => add_smul a b P
            map_smul' := fun a b => by simp [smul_smul] }
      have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z).map f f.continuous
      rw [← Complex.exp_eq_exp_ℂ] at h
      refine h.congr_fun fun k => ?_
      change ((k.factorial : ℂ)⁻¹ * z ^ k) • P =
        ((NormedSpace.expSeries ℂ ℂ k) (fun _ => z)) • P
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]
    have hsumL' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • P)
        (NormedSpace.exp (z • P) * P) := by
      refine hsumL.congr_fun fun k => ?_
      rw [Matrix.smul_mul, hpow k, smul_smul]
    exact hsumL'.unique hsumR
  rw [hexpP, map_smul, smul_apply, hPφ]

/-! ### First-Order Zeno Hamiltonian Simulation (Section 2, Appendix B) -/

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- One first-order projected Zeno step `P̃ Ũ(Δt) P̃` (Section 2, Eq. `eq:Zenosequence`). -/
noncomputable def firstOrderZenoStep (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  extendedProj h * selectUnitary h H Δt * extendedProj h

/-- Pre-measurement state `|φ(Δt)⟩ = (1 ⊗ V†) Ũ(Δt) (1 ⊗ V) (|ψ₀⟩ ⊗ |a₀⟩)`
(Section 2, Eq. `eq:stateZeno`). -/
noncomputable def zenoCircuitState (h : α → ℝ) (H : α → Matrix ι ι ℂ)
    (V : Matrix α α ℂ) (Δt : ℝ) (ψ₀ : EuclideanSpace ℂ ι) (a₀ : α) :
    EuclideanSpace ℂ (ι × α) :=
  Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
    (((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) * selectUnitary h H Δt * ((1 : Matrix ι ι ℂ) ⊗ₖ V))
    (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))

/-- Single-step measurement success probability
`p_{succ,0}(Δt) = ⟨ψ₀ ⊗ φ| e^{i λ H̃ Δt} P̃ e^{-i λ H̃ Δt} |ψ₀ ⊗ φ⟩` (Appendix B.1, Eq. `eq:a3`). -/
noncomputable def firstOrderStepSuccessProb (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ)
    (ψ₀ : EuclideanSpace ℂ ι) : ℝ :=
  (inner ℂ (Cslib.Quantum.prodState ψ₀ (prepareState h))
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      ((selectUnitary h H Δt)ᴴ * extendedProj h * selectUnitary h H Δt)
      (Cslib.Quantum.prodState ψ₀ (prepareState h)))).re

/-- First-order Zeno Hamiltonian simulation gate error bound (Section 2, Eq. `eq:ZenoError`;
Appendix B.2, Eq. 454):
`‖(P̃ e^{-i λ H̃ (t/N)} P̃)^N - e^{-i H t} ⊗ P‖ ≤ t^2 λ^2 / N`. -/
theorem firstOrder_zeno_error_bound {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(firstOrderZenoStep h H (t / (N : ℝ))) ^ N -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h‖ ≤
      t ^ 2 * totalWeight h ^ 2 / (N : ℝ) := by
  have hHtilde_herm : (extendedHamiltonian H).IsHermitian := extendedHamiltonian_isHermitian hH
  have hlamH_herm : ((totalWeight h : ℂ) • extendedHamiltonian H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hHtilde_herm.eq]; simp
  have hPtilde : IsOrthogonalProj (extendedProj (ι := ι) h) :=
    isOrthogonalProj_extendedProj hh hlam
  have hgen := general_zeno_error_bound hlamH_herm hPtilde t hN
  have hstep : firstOrderZenoStep h H (t / (N : ℝ)) =
      extendedProj h *
        NormedSpace.exp ((-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) •
          ((totalWeight h : ℂ) • extendedHamiltonian H)) *
        extendedProj h := by
    rw [firstOrderZenoStep, selectUnitary_eq_exp, smul_smul]
    have hc : -Complex.I * ((totalWeight h * (t / (N : ℝ)) : ℝ) : ℂ) =
        (-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) * (totalWeight h : ℂ) := by
      push_cast; ring
    rw [hc]
  have htarget :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) •
          (extendedProj h * ((totalWeight h : ℂ) • extendedHamiltonian H) * extendedProj h)) *
        extendedProj h =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
    rw [Matrix.mul_smul, Matrix.smul_mul,
      totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj hh hlam H,
      ← Matrix.smul_kronecker, extendedProj_eq_kronecker]
    exact exp_kronecker_idem_mul _ (isOrthogonalProj_ancillaProj hh hlam).mul_self
  rw [hstep, ← htarget]
  refine hgen.trans ?_
  have hnorm_lam : ‖(totalWeight h : ℂ) • extendedHamiltonian H‖ ≤ totalWeight h := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    simpa using mul_le_mul_of_nonneg_left (l2_opNorm_extendedHamiltonian_le hnorm) hlam.le
  gcongr

/-- First-order Zeno state evolution limit (Section 2, Eq. `eq:Zenosequence`):
`lim_{N → ∞} (P̃ e^{-i λ H̃ (t/N)} P̃)^N (|ψ₀⟩ ⊗ |φ⟩) = (e^{-i H t} |ψ₀⟩) ⊗ |φ⟩`. -/
theorem tendsto_firstOrder_zeno_state {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) (ψ₀ : EuclideanSpace ℂ ι) :
    Filter.Tendsto
      (fun N : ℕ =>
        Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N)
          (Cslib.Quantum.prodState ψ₀ (prepareState h)))
      Filter.atTop
      (𝓝 (Cslib.Quantum.prodState
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
        (prepareState h))) := by
  have htarget_vec :
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h)
          (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
        Cslib.Quantum.prodState
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H)) ψ₀)
          (prepareState h) := by
    ext p
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
      ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
      Matrix.ofLp_toEuclideanCLM]
  rw [← htarget_vec, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm'
    (a := fun N : ℕ => (t ^ 2 * totalWeight h ^ 2 / (N : ℝ)) *
      ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), ← sub_apply, ← map_sub]
    calc ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
            ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N -
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h)
            (Cslib.Quantum.prodState ψ₀ (prepareState h))‖
        ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
            ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N -
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h)‖ *
          ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (t ^ 2 * totalWeight h ^ 2 / (N : ℝ)) *
          ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          gcongr
          exact firstOrder_zeno_error_bound hh hlam hH hnorm t hN
  · have h1 : Filter.Tendsto (fun N : ℕ => t ^ 2 * totalWeight h ^ 2 / (N : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := t ^ 2 * totalWeight h ^ 2)).mul tendsto_inv_atTop_nhds_zero_nat
    simpa using h1.mul tendsto_const_nhds

/-! ### First-Order Success Probability Bounds (Section 2, Appendix B.1) -/

/-- Equivalence between `firstOrderStepSuccessProb` and the computational-basis ancilla measurement
probability `⟨φ(Δt)| (1 ⊗ |a₀⟩⟨a₀|) |φ(Δt)⟩` (Appendix B.1, Eq. `eq:a3`). -/
theorem firstOrderStepSuccessProb_eq_measProb {h : α → ℝ} (H : α → Matrix ι ι ℂ)
    (Δt : ℝ) (ψ₀ : EuclideanSpace ℂ ι) {V : Matrix α α ℂ} {a₀ : α}
    (hV_prep : V *ᵥ (Cslib.Quantum.ket a₀).ofLp = (prepareState h).ofLp) :
    firstOrderStepSuccessProb h H Δt ψ₀ =
      (inner ℂ (zenoCircuitState h H V Δt ψ₀ a₀)
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ))
          (zenoCircuitState h H V Δt ψ₀ a₀))).re := by
  have h1V_prep :
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ V)
          (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀)) =
        Cslib.Quantum.prodState ψ₀ (prepareState h) := by
    ext p
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec,
      hV_prep, Cslib.Quantum.prodState_apply]
  have hproj : ((1 : Matrix ι ι ℂ) ⊗ₖ V) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) = extendedProj h := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      conj_single_eq_ancillaProj hV_prep, extendedProj_eq_kronecker]
  let W : Matrix (ι × α) (ι × α) ℂ :=
    ((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) * selectUnitary h H Δt * ((1 : Matrix ι ι ℂ) ⊗ₖ V)
  have hinner :
      inner ℂ (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) W
          (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀)))
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ))
          (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) W
            (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀)))) =
      inner ℂ (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (Wᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * W)
          (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))) := by
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) W)
      (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))
      (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ))
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) W
          (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))))
    rw [← hadj, adjoint_toEuclideanCLM]
    simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hW_conj :
      Wᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * W =
        ((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) *
          ((selectUnitary h H Δt)ᴴ * extendedProj h * selectUnitary h H Δt) *
          ((1 : Matrix ι ι ℂ) ⊗ₖ V) := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc ((1 : Matrix ι ι ℂ) ⊗ₖ V),
      ← Matrix.mul_assoc (((1 : Matrix ι ι ℂ) ⊗ₖ V) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ))), hproj]
  rw [zenoCircuitState, show ((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) * selectUnitary h H Δt *
      ((1 : Matrix ι ι ℂ) ⊗ₖ V) = W from rfl, hinner, hW_conj]
  -- Move `(1 ⊗ Vᴴ)` back to the left of the inner product as `(1 ⊗ V)`.
  have hadj2 := ContinuousLinearMap.adjoint_inner_right
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ V))
    (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      ((selectUnitary h H Δt)ᴴ * extendedProj h * selectUnitary h H Δt)
      (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ V)
        (Cslib.Quantum.prodState ψ₀ (Cslib.Quantum.ket a₀))))
  have hadj2_eq : ContinuousLinearMap.adjoint
      (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ V)) =
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) := by
    rw [adjoint_toEuclideanCLM, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [firstOrderStepSuccessProb]
  congr 1
  symm
  rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hadj2_eq, hadj2, h1V_prep]

/-- `firstOrderStepSuccessProb` equals the squared norm `‖P̃ Ũ(Δt) P̃ (|ψ₀⟩ ⊗ |φ⟩)‖^2`. -/
theorem firstOrderStepSuccessProb_eq_norm_sq {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) (H : α → Matrix ι ι ℂ) (Δt : ℝ) (ψ₀ : EuclideanSpace ℂ ι) :
    firstOrderStepSuccessProb h H Δt ψ₀ =
      ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (firstOrderZenoStep h H Δt)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  set v := Cslib.Quantum.prodState ψ₀ (prepareState h)
  set A := firstOrderZenoStep h H Δt
  have hA_eq : A = extendedProj h * selectUnitary h H Δt * extendedProj h := rfl
  have hPv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v = v :=
    extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  have hAv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) A v =
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h * selectUnitary h H Δt) v := by
    rw [hA_eq, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPv]
  rw [hAv]
  have hnorm : (‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      (extendedProj h * selectUnitary h H Δt) v‖ ^ 2 : ℝ) =
      (inner ℂ (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedProj h * selectUnitary h H Δt) v)
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedProj h * selectUnitary h H Δt) v)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hnorm]
  have hadj := ContinuousLinearMap.adjoint_inner_right
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h * selectUnitary h H Δt))
    v
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h * selectUnitary h H Δt) v)
  have hmat : (extendedProj h * selectUnitary h H Δt)ᴴ * (extendedProj h * selectUnitary h H Δt) =
      (selectUnitary h H Δt)ᴴ * extendedProj h * selectUnitary h H Δt := by
    rw [Matrix.conjTranspose_mul, hP.isHermitian.eq, Matrix.mul_assoc (selectUnitary h H Δt)ᴴ,
      ← Matrix.mul_assoc (extendedProj h) (extendedProj h), hP.mul_self, Matrix.mul_assoc]
  rw [← hadj, adjoint_toEuclideanCLM, firstOrderStepSuccessProb]
  congr 2
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmat]

/-- `firstOrderStepSuccessProb` lies in `[0, 1]` for any unit target state `ψ₀`. -/
theorem firstOrderStepSuccessProb_mem_Icc {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian)
    (Δt : ℝ) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    0 ≤ firstOrderStepSuccessProb h H Δt ψ₀ ∧ firstOrderStepSuccessProb h H Δt ψ₀ ≤ 1 := by
  rw [firstOrderStepSuccessProb_eq_norm_sq hh hlam H Δt ψ₀]
  refine ⟨sq_nonneg _, ?_⟩
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hU_norm : ‖selectUnitary h H Δt‖ ≤ 1 := norm_selectUnitary_le_one h hH Δt
  have hA_norm : ‖firstOrderZenoStep h H Δt‖ ≤ 1 := by
    rw [firstOrderZenoStep]
    calc ‖extendedProj h * selectUnitary h H Δt * extendedProj h‖
        ≤ ‖extendedProj h * selectUnitary h H Δt‖ * ‖extendedProj h‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖extendedProj h‖ * ‖selectUnitary h H Δt‖) * ‖extendedProj h‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by gcongr <;> exact hP.norm_le_one
      _ = 1 := by ring
  have hv_norm : ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hψ₀, norm_prepareState hh hlam, mul_one]
  have hle : ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (firstOrderZenoStep h H Δt)
      (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ≤ 1 := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (firstOrderZenoStep h H Δt)‖ *
          ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]
          exact mul_le_mul_of_nonneg_right hA_norm zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (firstOrderZenoStep h H Δt)
    (Cslib.Quantum.prodState ψ₀ (prepareState h)))]

/-- First-order single-step success probability lower bound (Section 2, line 165;
Appendix B.1, Eq. 414):
`p_{succ,0}(Δt) ≥ 1 - 2 λ^2 Δt^2`. -/
theorem firstOrderStepSuccessProb_ge_of_step {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (Δt : ℝ) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 2 * totalWeight h ^ 2 * Δt ^ 2 ≤ firstOrderStepSuccessProb h H Δt ψ₀ := by
  set v := Cslib.Quantum.prodState ψ₀ (prepareState h)
  have hv : ‖v‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hψ₀, norm_prepareState hh hlam, mul_one]
  have hHtilde_herm : (extendedHamiltonian H).IsHermitian := extendedHamiltonian_isHermitian hH
  have hHtilde_norm : ‖extendedHamiltonian H‖ ≤ 1 := l2_opNorm_extendedHamiltonian_le hnorm
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hPv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v = v :=
    extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  -- Rewrite `Ũ(Δt)† P̃ Ũ(Δt)` as `exp ((λ Δt) • adOp H̃) P̃`.
  have hadj_exp :
      (selectUnitary h H Δt)ᴴ * extendedProj h * selectUnitary h H Δt =
        NormedSpace.exp ((totalWeight h * Δt) • adOp (extendedHamiltonian H)) (extendedProj h) := by
    rw [exp_smul_adOp_apply, selectUnitary_eq_exp, conjTranspose_exp_neg_I_smul hHtilde_herm]
  -- Evaluate zeroth and first order expectations on `v`.
  have h0 : inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v) = 1 := by
    rw [hPv, inner_self_eq_norm_sq_to_K, hv]; simp
  have h1 : inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      (adOp (extendedHamiltonian H) (extendedProj h)) v) = 0 := by
    rw [adOp_apply, map_smul, map_sub, map_mul, map_mul, smul_apply, sub_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPv, inner_smul_right,
      inner_sub_right]
    have hP_adj : inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v)) =
        inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v) := by
      have hself : ContinuousLinearMap.adjoint
          (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)) =
          Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) := by
        rw [adjoint_toEuclideanCLM, hP.isHermitian.eq]
      calc inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)
              (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v))
          = inner ℂ v (ContinuousLinearMap.adjoint
              (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h))
              (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v)) := by
            rw [hself]
        _ = inner ℂ (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v)
              (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v) :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
        _ = inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) v) := by
            rw [hPv]
    rw [hP_adj, sub_self, mul_zero]
  -- Compute `p_{succ,0} - 1` as expectation of the order-1 Taylor remainder.
  set rem : Matrix (ι × α) (ι × α) ℂ :=
    NormedSpace.exp ((totalWeight h * Δt) • adOp (extendedHamiltonian H)) (extendedProj h) -
      ∑ n ∈ Finset.range 2, (((totalWeight h * Δt) ^ n / (n.factorial : ℝ)) •
        (adOp (extendedHamiltonian H) ^ n) (extendedProj h))
  have hdiff : firstOrderStepSuccessProb h H Δt ψ₀ - 1 =
      (inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) rem v)).re := by
    rw [firstOrderStepSuccessProb, hadj_exp]
    have hsum2 :
        ∑ n ∈ Finset.range 2, (((totalWeight h * Δt) ^ n / (n.factorial : ℝ)) •
          (adOp (extendedHamiltonian H) ^ n) (extendedProj h)) =
        extendedProj h + (totalWeight h * Δt) • adOp (extendedHamiltonian H) (extendedProj h) := by
      simp [Finset.sum_range_succ]
    have hexp_rem :
        inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) rem v) =
          inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
            (NormedSpace.exp ((totalWeight h * Δt) • adOp (extendedHamiltonian H))
              (extendedProj h)) v) - 1 := by
      simp only [rem, hsum2, map_sub, map_add, sub_apply, add_apply, inner_sub_right,
        inner_add_right, h0]
      have hsmul : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          ((totalWeight h * Δt) • adOp (extendedHamiltonian H) (extendedProj h)) v =
          ((totalWeight h * Δt : ℝ) : ℂ) • Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
            (adOp (extendedHamiltonian H) (extendedProj h)) v := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_apply]
        rfl
      rw [hsmul, inner_smul_right, h1, mul_zero, add_zero]
    rw [hexp_rem, Complex.sub_re, Complex.one_re]
  -- Bound `‖rem‖ ≤ 2 λ^2 Δt^2`.
  have hrem_norm : ‖rem‖ ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 := by
    have hbd := norm_exp_smul_apply_sub_taylorSum_le
      (adOp (extendedHamiltonian H)) (extendedProj h) (totalWeight h * Δt) 1 (M := 4)
      (fun s _ => by
        have hrho_norm :
            ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h)‖ ≤ 1 := by
          rw [exp_smul_adOp_apply,
            norm_mul_unitary_right (exp_neg_I_smul_mem_unitaryGroup hHtilde_herm s),
            norm_mul_unitary_left (exp_I_smul_mem_unitaryGroup hHtilde_herm s)]
          exact hP.norm_le_one
        calc ‖(adOp (extendedHamiltonian H) ^ 2)
                (NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h))‖
            ≤ (2 * ‖extendedHamiltonian H‖) ^ 2 *
                ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h)‖ :=
              norm_adOp_pow_apply_le _ _ 2
          _ ≤ (2 * 1) ^ 2 * 1 := by gcongr
          _ = 4 := by norm_num)
    refine hbd.trans_eq ?_
    rw [sq_abs]
    norm_num
    ring
  have habs : |firstOrderStepSuccessProb h H Δt ψ₀ - 1| ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 := by
    rw [hdiff]
    exact (abs_re_inner_toEuclideanCLM_le rem hv).trans hrem_norm
  linarith [(abs_le.mp habs).1]

/-- First-order single-step success probability lower bound with `Δt = t / N`
(Section 2, line 165; Appendix B.1, Eq. 414). -/
theorem firstOrderStepSuccessProb_ge {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) (N : ℕ) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ^ 2 ≤
      firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀ := by
  have hstep := firstOrderStepSuccessProb_ge_of_step hh hlam hH hnorm (t / (N : ℝ)) hψ₀
  refine (le_of_eq ?_).trans hstep
  ring

/-- Bernoulli inequality for `p ∈ [0, 1]`: `1 - N (1 - p) ≤ p ^ N`. -/
theorem one_sub_mul_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * (1 - p) ≤ p ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 1 - ((N + 1 : ℕ) : ℝ) * (1 - p) = (1 - (N : ℝ) * (1 - p)) - (1 - p) := by
      push_cast; ring
    have h2 : p ^ (N + 1) = p ^ N * p := pow_succ p N
    have hpN : p ^ N ≤ 1 := pow_le_one₀ hp0 hp1
    have hstep : p ^ N - (1 - p) ≤ p ^ N * p := by nlinarith
    linarith

/-- Total first-order success probability lower bound `p_{succ,0}^N ≥ 1 - 2 λ^2 t^2 / N`
(Section 2, Eq. `eq:success`; Appendix B.1, Eq. 418). -/
theorem firstOrder_successProb_pow_ge {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ≤
      (firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ^ N := by
  have hmem := firstOrderStepSuccessProb_mem_Icc hh hlam hH (t / (N : ℝ)) hψ₀
  have h0 := firstOrderStepSuccessProb_ge hh hlam hH hnorm t N hψ₀
  have hbern := one_sub_mul_le_pow hmem.1 hmem.2 N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hfail : (N : ℝ) * (1 - firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ≤
      2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) := by
    calc (N : ℝ) * (1 - firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀)
        ≤ (N : ℝ) * (2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ^ 2) := by
          gcongr; linarith
      _ = 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) := by field_simp [hNne]
  linarith

/-- Actual `N`-step projective survival probability lower bound:
`‖(P̃ Ũ(t/N) P̃)^N (|ψ₀⟩ ⊗ |φ⟩)‖^2 ≥ 1 - 2 λ^2 t^2 / N` (accounting for state evolution across
the `N` consecutive projective measurements). -/
theorem firstOrder_multiStepSuccessProb_ge {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ≤
      ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  set Δt : ℝ := t / (N : ℝ)
  set M : Matrix ι ι ℂ := lcuStep h H Δt
  have hstep_pow : ∀ k : ℕ, 0 < k →
      (firstOrderZenoStep h H Δt) ^ k = (M ^ k) ⊗ₖ ancillaProj h := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      clear hk
      induction m with
      | zero =>
        simpa [firstOrderZenoStep, M] using
          extendedProj_mul_selectUnitary_mul_extendedProj hh H Δt
      | succ m ih =>
        rw [pow_succ, ih, show firstOrderZenoStep h H Δt = M ⊗ₖ ancillaProj h from
            extendedProj_mul_selectUnitary_mul_extendedProj hh H Δt,
          ← Matrix.mul_kronecker_mul, (isOrthogonalProj_ancillaProj hh hlam).mul_self, ← pow_succ]
  -- Prove uniform single-step norm preservation `‖M ψ‖^2 ≥ (1 - 2 λ^2 Δt^2) ‖ψ‖^2`.
  have hM_step : ∀ ψ : EuclideanSpace ℂ ι,
      (1 - 2 * totalWeight h ^ 2 * Δt ^ 2) * ‖ψ‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 := by
    intro ψ
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      let u : EuclideanSpace ℂ ι := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hsingle := firstOrderStepSuccessProb_ge_of_step hh hlam hH hnorm Δt hu
      rw [firstOrderStepSuccessProb_eq_norm_sq hh hlam H Δt u,
        show firstOrderZenoStep h H Δt = M ⊗ₖ ancillaProj h from
          extendedProj_mul_selectUnitary_mul_extendedProj hh H Δt] at hsingle
      have hvec : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (M ⊗ₖ ancillaProj h)
          (Cslib.Quantum.prodState u (prepareState h)) =
          Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M u)
            (prepareState h) := by
        ext p
        rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
          ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
          Matrix.ofLp_toEuclideanCLM]
      rw [hvec, Cslib.Quantum.norm_prodState, norm_prepareState hh hlam, mul_one] at hsingle
      have hscale : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M u‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
        simp only [u, map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_pow, inv_pow, div_eq_inv_mul]
      rw [hscale, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hsingle
      exact hsingle
  -- Induct `k` steps: `‖M^k ψ‖^2 ≥ max(0, 1 - 2 λ^2 Δt^2)^k ‖ψ‖^2`.
  set c : ℝ := max 0 (1 - 2 * totalWeight h ^ 2 * Δt ^ 2)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (totalWeight h), sq_nonneg Δt])
  have hind : ∀ k : ℕ, c ^ k * ‖ψ₀‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' M k, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hstep_c : c * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀)‖ ^ 2 := by
        rcases le_or_gt (1 - 2 * totalWeight h ^ 2 * Δt ^ 2) 0 with hneg | hpos
        · have hc_zero : c = 0 := max_eq_left hneg
          rw [hc_zero, zero_mul]
          exact sq_nonneg _
        · have hc_eq : c = 1 - 2 * totalWeight h ^ 2 * Δt ^ 2 := max_eq_right hpos.le
          rw [hc_eq]
          exact hM_step _
      calc c ^ (k + 1) * ‖ψ₀‖ ^ 2 = c * (c ^ k * ‖ψ₀‖ ^ 2) := by rw [pow_succ']; ring
        _ ≤ c * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ih hc0
        _ ≤ _ := hstep_c
  rw [hstep_pow N hN]
  have hvecN : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((M ^ N) ⊗ₖ ancillaProj h)
      (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
      Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ N) ψ₀)
        (prepareState h) := by
    ext p
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
      ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
      Matrix.ofLp_toEuclideanCLM]
  rw [hvecN, Cslib.Quantum.norm_prodState, norm_prepareState hh hlam, mul_one]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc 1 - 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ)
      = 1 - (N : ℝ) * (2 * totalWeight h ^ 2 * Δt ^ 2) := by
        simp only [Δt]; field_simp [hNne]
    _ ≤ 1 - (N : ℝ) * (1 - c) := by
        have hle : 1 - c ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 := by
          have : 1 - 2 * totalWeight h ^ 2 * Δt ^ 2 ≤ c := le_max_right _ _
          linarith
        nlinarith
    _ ≤ c ^ N := one_sub_mul_le_pow hc0 hc1 N
    _ = c ^ N * ‖ψ₀‖ ^ 2 := by rw [hψ₀, one_pow, mul_one]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ N) ψ₀‖ ^ 2 := hind N

/-- Step-count sufficiency for a target success probability (Section 2, line 172):
if `pTarget < 1` and `N ≥ 2 λ^2 t^2 / (1 - pTarget)`, then both the `N`-th power and the actual
`N`-step survival probability are at least `pTarget`. -/
theorem firstOrder_stepCount_of_successProb {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) {pTarget : ℝ} (hp : pTarget < 1) {N : ℕ} (hN : 0 < N)
    (hN_ge : 2 * totalWeight h ^ 2 * t ^ 2 / (1 - pTarget) ≤ (N : ℝ))
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    pTarget ≤ (firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ^ N ∧
      pTarget ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  have h1p : 0 < 1 - pTarget := sub_pos.mpr hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfrac : 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ≤ 1 - pTarget := by
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ h1p] at hN_ge
    linarith
  refine ⟨?_, ?_⟩
  · linarith [firstOrder_successProb_pow_ge hh hlam hH hnorm t hN hψ₀]
  · linarith [firstOrder_multiStepSuccessProb_ge hh hlam hH hnorm t hN hψ₀]

/-- Algorithm 1 correctness (Section 2.1, Algorithm pseudocode lines 208–224):
for desired precision `ε > 0`, choosing `N ≥ t^2 λ^2 / ε` (with `N ≥ 1`, e.g.
`N = max 1 ⌈t^2 λ^2 / ε⌉₊`) achieves gate error `≤ ε` and success probability `≥ 1 - 2 ε`. -/
theorem algorithm_correctness {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hN_ge : t ^ 2 * totalWeight h ^ 2 / ε ≤ (N : ℝ))
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    ‖(firstOrderZenoStep h H (t / (N : ℝ))) ^ N -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h‖ ≤ ε ∧
      1 - 2 * ε ≤ (firstOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ^ N ∧
      1 - 2 * ε ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((firstOrderZenoStep h H (t / (N : ℝ))) ^ N)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbound : t ^ 2 * totalWeight h ^ 2 / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hε] at hN_ge
    linarith
  refine ⟨(firstOrder_zeno_error_bound hh hlam hH hnorm t hN).trans hbound, ?_, ?_⟩
  · have hs := firstOrder_successProb_pow_ge hh hlam hH hnorm t hN hψ₀
    have h2 : 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ≤ 2 * ε := by
      have heq : 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) =
          2 * (t ^ 2 * totalWeight h ^ 2 / (N : ℝ)) := by ring
      linarith
    linarith
  · have hs := firstOrder_multiStepSuccessProb_ge hh hlam hH hnorm t hN hψ₀
    have h2 : 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) ≤ 2 * ε := by
      have heq : 2 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) =
          2 * (t ^ 2 * totalWeight h ^ 2 / (N : ℝ)) := by ring
      linarith
    linarith

/-! ### Mutually Unbiased Basis Projector Variant (Section 2.1, line 228) -/

/-- Extended Hamiltonian `H̃_a = ∑_j h_j (H_j ⊗ |j⟩⟨j|)` for the mutually unbiased basis (MUB)
projector variant (Section 2.1, line 228). -/
def mubExtendedHamiltonian (h : α → ℝ) (H : α → Matrix ι ι ℂ) : Matrix (ι × α) (ι × α) ℂ :=
  ∑ j : α, (h j : ℂ) • extendedTerm H j

/-- MUB Zeno subspace identity `L P̃_a H̃_a P̃_a = H ⊗ P_a` (Section 2.1, line 228), where
`|a⟩` satisfies `|⟨j|a⟩|^2 = 1/L` for all `j`. -/
theorem mub_zeno_subspace_eq [Nonempty α] (h : α → ℝ) (H : α → Matrix ι ι ℂ)
    {a : EuclideanSpace ℂ α} (ha : ∀ j : α, ‖a.ofLp j‖ ^ 2 = (Fintype.card α : ℝ)⁻¹) :
    let Pa := Cslib.Quantum.pureState a
    let Ptilde := (1 : Matrix ι ι ℂ) ⊗ₖ Pa
    ((Fintype.card α : ℕ) : ℂ) • (Ptilde * mubExtendedHamiltonian h H * Ptilde) =
      totalHamiltonian h H ⊗ₖ Pa := by
  intro Pa Ptilde
  have hcard_ne : ((Fintype.card α : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPa_single : ∀ j : α,
      Pa * Matrix.single j j (1 : ℂ) * Pa = (((Fintype.card α : ℕ) : ℂ)⁻¹) • Pa := by
    intro j
    ext x y
    simp only [Pa, Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.single_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte, mul_one]
        have hsq : star (a.ofLp j) * a.ofLp j = (((Fintype.card α : ℕ) : ℂ)⁻¹) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha j]
          push_cast; rfl
        calc a.ofLp x * star (a.ofLp j) * (a.ofLp j * star (a.ofLp y))
            = (star (a.ofLp j) * a.ofLp j) * (a.ofLp x * star (a.ofLp y)) := by ring
          _ = (((Fintype.card α : ℕ) : ℂ)⁻¹) * (a.ofLp x * star (a.ofLp y)) := by rw [hsq]
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hkj
      have : ∑ z : α, a.ofLp x * star (a.ofLp z) * (if j = z ∧ j = k then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        have : ¬ (j = z ∧ j = k) := fun hz => hkj hz.2.symm
        simp [this]
      rw [this, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [Ptilde, mubExtendedHamiltonian, extendedTerm_eq_kronecker, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [totalHamiltonian_eq_sum, sum_kronecker]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hPa_single j, Matrix.kronecker_smul, smul_smul, smul_smul,
    mul_comm ((Fintype.card α : ℕ) : ℂ) (h j : ℂ), mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one,
    Matrix.smul_kronecker]

/-- MUB Zeno error bound (Section 2.1, line 228):
with `Λ` bounding `|h_j|` for all `j`, `‖(P̃_a e^{-i L H̃_a (t/N)} P̃_a)^N - e^{-i H t} ⊗ P_a‖ ≤
t^2 L^2 Λ^2 / N`. -/
theorem mub_zeno_error_bound [Nonempty α] (h : α → ℝ) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {a : EuclideanSpace ℂ α} (ha : ∀ j : α, ‖a.ofLp j‖ ^ 2 = (Fintype.card α : ℝ)⁻¹)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hhΛ : ∀ j, |h j| ≤ Λ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    let Pa := Cslib.Quantum.pureState a
    let Ptilde := (1 : Matrix ι ι ℂ) ⊗ₖ Pa
    ‖(Ptilde *
        NormedSpace.exp ((-Complex.I * (((Fintype.card α : ℝ) * (t / (N : ℝ))) : ℂ)) •
          mubExtendedHamiltonian h H) *
        Ptilde) ^ N -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ Pa‖ ≤
      t ^ 2 * (Fintype.card α : ℝ) ^ 2 * Λ ^ 2 / (N : ℝ) := by
  intro Pa Ptilde
  have ha_norm : ‖a‖ = 1 := by
    have hsq : ‖a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [ha]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    nlinarith [norm_nonneg a]
  have hPa_proj : IsOrthogonalProj Pa := by
    rw [isOrthogonalProj_iff]
    refine ⟨?_, Cslib.Quantum.pureState_mul_self_of_norm_eq_one a ha_norm⟩
    ext x y
    simp [Pa, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, mul_comm]
  have hPtilde_proj : IsOrthogonalProj Ptilde := by
    rw [isOrthogonalProj_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        hPa_proj.isHermitian.eq]
    · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPa_proj.mul_self]
  have hHa_herm : (mubExtendedHamiltonian h H).IsHermitian := by
    rw [mubExtendedHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, (extendedTerm_isHermitian hH j).eq]
    simp
  have hLHa_herm : (((Fintype.card α : ℕ) : ℂ) • mubExtendedHamiltonian h H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hHa_herm.eq]; simp
  have hHa_eq : mubExtendedHamiltonian h H =
      ∑ j : α, ((h j : ℂ) • H j) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    rw [mubExtendedHamiltonian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extendedTerm_eq_kronecker, Matrix.smul_kronecker]
  have hHa_norm : ‖mubExtendedHamiltonian h H‖ ≤ Λ := by
    rw [hHa_eq]
    refine l2_opNorm_sum_kronecker_single_le (fun j => (h j : ℂ) • H j) hΛ fun j => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |h j| * ‖H j‖ ≤ Λ * 1 := mul_le_mul (hhΛ j) (hnorm j) (norm_nonneg _) hΛ
      _ = Λ := mul_one Λ
  have hgen := general_zeno_error_bound hLHa_herm hPtilde_proj t hN
  have hstep :
      Ptilde *
          NormedSpace.exp ((-Complex.I * (((Fintype.card α : ℝ) * (t / (N : ℝ))) : ℂ)) •
            mubExtendedHamiltonian h H) *
          Ptilde =
        Ptilde *
          NormedSpace.exp ((-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) •
            (((Fintype.card α : ℕ) : ℂ) • mubExtendedHamiltonian h H)) *
          Ptilde := by
    rw [smul_smul]
    have hc : -Complex.I * (((Fintype.card α : ℝ) * (t / (N : ℝ))) : ℂ) =
        (-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) * ((Fintype.card α : ℕ) : ℂ) := by
      push_cast; ring
    rw [hc]
  have htarget :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) •
          (Ptilde * (((Fintype.card α : ℕ) : ℂ) • mubExtendedHamiltonian h H) * Ptilde)) *
        Ptilde =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ Pa := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mub_zeno_subspace_eq h H ha, ← Matrix.smul_kronecker]
    exact exp_kronecker_idem_mul _ hPa_proj.mul_self
  rw [hstep, ← htarget]
  refine hgen.trans ?_
  have hnorm_L : ‖((Fintype.card α : ℕ) : ℂ) • mubExtendedHamiltonian h H‖ ≤
      (Fintype.card α : ℝ) * Λ := by
    rw [norm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hHa_norm (Nat.cast_nonneg _)
  calc t ^ 2 * ‖((Fintype.card α : ℕ) : ℂ) • mubExtendedHamiltonian h H‖ ^ 2 / (N : ℝ)
      ≤ t ^ 2 * ((Fintype.card α : ℝ) * Λ) ^ 2 / (N : ℝ) := by gcongr
    _ = t ^ 2 * (Fintype.card α : ℝ) ^ 2 * Λ ^ 2 / (N : ℝ) := by ring

end Papers.arxiv_2405_13589
