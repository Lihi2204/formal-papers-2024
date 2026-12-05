module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.WassersteinDuality
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Fidelity Bounds, Nielsen's Average Fidelity Formula, and Proposition 2

This module formalizes the fidelity–Wasserstein inequalities (Section 2.3 and Appendix A of
arXiv:2409.05849), Nielsen's average-fidelity formula (`eq:HST-Fbar_relatn`), and Proposition 2
(`prop:CEM-FBar`, `eq:CEM-FBar`):

- **Pure-state fidelity and exact trace distance**: `rootFidelity_pureState_eq`,
  `quantumFidelity_pureState_eq`, `traceNorm_pureState_sub_eq`, and `traceDistance_pureState_eq`.
- **Source discrepancy witness for Appendix A, `main.tex:659`**:
  `traceNorm_pureState_ne_sqrt_one_sub_fidelity` proves on `|0⟩, |1⟩` that the literal equation
  `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = √(1 - F(|ψ⟩, |φ⟩))` is missing a factor of `1 / 2` on the left-hand side,
  while the downstream inequalities in Appendix A (`main.tex:663, 667`) and Section 2.3
  (`main.tex:351, 356`) hold unconditionally.
- **Mixed-state and pure-state Wasserstein–fidelity bounds**: `fuchs_van_de_graaf`,
  `one_sub_quantumW1Dist_le_rootFidelity`, `one_sub_quantumW1Dist_sq_le_quantumFidelity`,
  `one_sub_two_mul_quantumW1Dist_le_quantumFidelity`,
  `sqrt_one_sub_pureFidelity_le_quantumW1Dist`, and `one_sub_pureFidelity_le_quantumW1Dist_sq`.
- **Fubini–Study unitary invariance & Nielsen's formula (`eq:HST-Fbar_relatn`)**:
  `map_applyUnitarySphere_fubiniStudyMeasure`, `averageFidelity_eq_trace_formula`,
  `averageFidelity_eq_trace_formula_qubits`, `averageFidelity_eq_of_hstCost`, and
  `averageFidelity_eq_one_iff`.
- **Proposition 2 (`prop:CEM-FBar`, `eq:CEM-FBar`)**: `one_sub_averageFidelity_le_qwcCost`,
  together with `qwcCost_nonneg`, `qwcCost_self`, `qwcCost_comm`, and faithfulness
  `qwcCost_eq_zero_iff`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2409_05849

open MeasureTheory Metric
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Part 1: Pure-state fidelity, exact pure-state trace distance, and Appendix A bounds -/

/-- For unit vectors `ψ, φ`, `Cslib.Quantum.rootFidelity (pureState ψ) (pureState φ)` equals
`|⟨ψ | φ⟩|`. -/
theorem rootFidelity_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.rootFidelity (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      ‖@inner ℂ _ _ ψ φ‖ := by
  have hsqrt_ψ : CFC.sqrt (Cslib.Quantum.pureState ψ) = Cslib.Quantum.pureState ψ :=
    CFC.sqrt_unique (Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ hψ)
      (Cslib.Quantum.isDensityMatrix_pureState hψ).posSemidef.nonneg
  have hsqrt_φ : CFC.sqrt (Cslib.Quantum.pureState φ) = Cslib.Quantum.pureState φ :=
    CFC.sqrt_unique (Cslib.Quantum.pureState_mul_self_of_norm_eq_one φ hφ)
      (Cslib.Quantum.isDensityMatrix_pureState hφ).posSemidef.nonneg
  unfold Cslib.Quantum.rootFidelity
  rw [hsqrt_ψ, hsqrt_φ]
  let c : ℂ := @inner ℂ _ _ ψ φ
  let A : Matrix ι ι ℂ := Matrix.vecMulVec ψ.ofLp (star φ.ofLp)
  have hprod : Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState φ = c • A := by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul,
      A, Matrix.vecMulVec_apply, Pi.star_apply, c, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hgram : Aᴴ * A = Cslib.Quantum.pureState φ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', star_star, Cslib.Quantum.pureState_apply]
    have hnorm : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
      rw [hψ, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simp only [dotProduct, Pi.star_apply] at h1
      norm_num at h1
      simpa only [mul_comm, ← Complex.star_def] using h1
    calc ∑ k : ι, (star (ψ.ofLp k) * φ.ofLp i) * (ψ.ofLp k * star (φ.ofLp j))
        = (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * (φ.ofLp i * star (φ.ofLp j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = φ.ofLp i * star (φ.ofLp j) := by rw [hnorm, one_mul]
  have hAnorm : A.traceNorm = 1 := by
    unfold Matrix.traceNorm
    rw [hgram, hsqrt_φ, (Cslib.Quantum.isDensityMatrix_pureState hφ).trace_eq_one,
      Complex.one_re]
  rw [hprod, Matrix.traceNorm_smul, hAnorm, mul_one]

/-- For unit vectors `ψ, φ`, `quantumFidelity (pureState ψ) (pureState φ) = pureFidelity ψ φ`. -/
theorem quantumFidelity_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    quantumFidelity (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      pureFidelity ψ φ := by
  rw [quantumFidelity_eq_rootFidelity_sq, pureFidelity_eq_norm_inner_sq,
    rootFidelity_pureState_eq hψ hφ]

/-- `pureFidelity ψ φ` is symmetric in `ψ` and `φ`. -/
theorem pureFidelity_comm {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity ψ φ = pureFidelity φ ψ := by
  rw [pureFidelity_eq_norm_inner_sq, pureFidelity_eq_norm_inner_sq,
    ← inner_conj_symm (𝕜 := ℂ) ψ φ, RCLike.norm_conj]

/-- `pureFidelity ψ φ ≤ 1` for unit vectors `ψ, φ`. -/
theorem pureFidelity_le_one {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureFidelity ψ φ ≤ 1 := by
  rw [pureFidelity_eq_norm_inner_sq]
  have hcs : ‖@inner ℂ _ _ ψ φ‖ ≤ 1 := by
    calc ‖@inner ℂ _ _ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  nlinarith [norm_nonneg (@inner ℂ _ _ ψ φ)]

/-- **Exact pure-state trace norm identity**: for any unit vectors `ψ, φ`,
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 √(1 - F(|ψ⟩, |φ⟩))`. -/
theorem traceNorm_pureState_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ).traceNorm =
      2 * Real.sqrt (1 - pureFidelity ψ φ) := by
  let c : ℂ := @inner ℂ _ _ ψ φ
  have hc_le : ‖c‖ ≤ 1 := by
    calc ‖c‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have h1c : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h1c
  have hsub_sq : ‖φ - c • ψ‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have hsq := norm_sub_sq (𝕜 := ℂ) φ (c • ψ)
    rw [hφ, norm_smul, hψ, mul_one, inner_smul_right] at hsq
    have hconj : @inner ℂ _ _ φ ψ = (starRingEnd ℂ) c := (inner_conj_symm (𝕜 := ℂ) φ ψ).symm
    have hcc : (c * (starRingEnd ℂ) c).re = ‖c‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hconj, RCLike.re_to_complex, hcc] at hsq
    linarith
  rw [pureFidelity_eq_norm_inner_sq]
  change (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ).traceNorm = 2 * s
  by_cases hs0 : s = 0
  · have hc1 : ‖c‖ = 1 := by
      have hsq1 : ‖c‖ ^ 2 = 1 := by nlinarith [hs_sq, hs0]
      nlinarith [norm_nonneg c]
    have hdiff : φ - c • ψ = 0 := by
      rw [← norm_eq_zero]
      exact sq_eq_zero_iff.mp (by nlinarith [hsub_sq, hc1])
    have hφ_eq : φ = c • ψ := sub_eq_zero.mp hdiff
    rw [hφ_eq, Cslib.Quantum.pureState_smul_of_norm_eq_one c hc1 ψ, sub_self,
      Matrix.traceNorm_zero, hs0, mul_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    let w : EuclideanSpace ℂ ι := φ - c • ψ
    have hψw : @inner ℂ _ _ ψ w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
      simp [c]
    have hw_sq : ‖w‖ ^ 2 = s ^ 2 := by linarith [hsub_sq, hs_sq]
    have hw_norm : ‖w‖ = s := by nlinarith [norm_nonneg w, hs_nonneg]
    let e₂ : EuclideanSpace ℂ ι := ((s : ℂ)⁻¹) • w
    have he₂_norm : ‖e₂‖ = 1 := by
      dsimp only [e₂]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_nonneg, hw_norm,
        inv_mul_cancel₀ hs_pos.ne']
    have hψe₂ : @inner ℂ _ _ ψ e₂ = 0 := by
      dsimp only [e₂]; rw [inner_smul_right, hψw, mul_zero]
    have he₂ψ : @inner ℂ _ _ e₂ ψ = 0 := by
      rw [← inner_conj_symm, hψe₂, map_zero]
    have hφ_decomp : φ = c • ψ + (s : ℂ) • e₂ := by
      dsimp only [e₂, w]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul]
      abel
    let X : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ
    let P : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ
    let Q : Matrix ι ι ℂ := Cslib.Quantum.pureState e₂
    let E₁₂ : Matrix ι ι ℂ := Matrix.vecMulVec ψ.ofLp (star e₂.ofLp)
    let E₂₁ : Matrix ι ι ℂ := Matrix.vecMulVec e₂.ofLp (star ψ.ofLp)
    have hX_herm : X.IsHermitian :=
      (Cslib.Quantum.isDensityMatrix_pureState hψ).posSemidef.isHermitian.sub
        (Cslib.Quantum.isDensityMatrix_pureState hφ).posSemidef.isHermitian
    have hX_expand : X = ((s ^ 2 : ℝ) : ℂ) • P - ((s ^ 2 : ℝ) : ℂ) • Q -
        ((s : ℂ) * c) • E₁₂ - ((s : ℂ) * star c) • E₂₁ := by
      ext i j
      simp only [X, P, Q, E₁₂, E₂₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have hφi : φ.ofLp i = c * ψ.ofLp i + (s : ℂ) * e₂.ofLp i := by simp [hφ_decomp]
      have hφj : star (φ.ofLp j) = star c * star (ψ.ofLp j) + (s : ℂ) * star (e₂.ofLp j) := by
        have := congrArg star (show φ.ofLp j = c * ψ.ofLp j + (s : ℂ) * e₂.ofLp j by
          simp [hφ_decomp])
        simpa [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm] using this
      have hcc_eq : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hs2 : ((s ^ 2 : ℝ) : ℂ) = 1 - c * star c := by
        rw [hs_sq, Complex.ofReal_sub, Complex.ofReal_one, hcc_eq]
      have hs_sq_c : (s : ℂ) * (s : ℂ) = 1 - c * star c := by
        rw [← Complex.ofReal_mul, ← sq, hs2]
      rw [hφi, hφj, hs2]
      linear_combination -(e₂.ofLp i * star (e₂.ofLp j)) * hs_sq_c
    have hdot : ∀ u v : EuclideanSpace ℂ ι,
        star u.ofLp ⬝ᵥ v.ofLp = @inner ℂ _ _ u v := by
      intro u v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hP_vec : P = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
      ext i j; simp [P, Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
    have hQ_vec : Q = Matrix.vecMulVec e₂.ofLp (star e₂.ofLp) := by
      ext i j; simp [Q, Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
    have hvv : ∀ a b u v : EuclideanSpace ℂ ι,
        Matrix.vecMulVec a.ofLp (star b.ofLp) * Matrix.vecMulVec u.ofLp (star v.ofLp) =
          (@inner ℂ _ _ b u) • Matrix.vecMulVec a.ofLp (star v.ofLp) := by
      intro a b u v
      rw [Matrix.vecMulVec_mul_vecMulVec, hdot]
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      ring
    have hψψ : @inner ℂ _ _ ψ ψ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have he₂e₂ : @inner ℂ _ _ e₂ e₂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he₂_norm]; norm_num
    have hPP : P * P = P := by rw [hP_vec, hvv, hψψ, one_smul]
    have hQQ : Q * Q = Q := by rw [hQ_vec, hvv, he₂e₂, one_smul]
    have hPQ : P * Q = 0 := by rw [hP_vec, hQ_vec, hvv, hψe₂, zero_smul]
    have hQP : Q * P = 0 := by rw [hQ_vec, hP_vec, hvv, he₂ψ, zero_smul]
    have hPE12 : P * E₁₂ = E₁₂ := by rw [hP_vec, hvv, hψψ, one_smul]
    have hPE21 : P * E₂₁ = 0 := by rw [hP_vec, hvv, hψe₂, zero_smul]
    have hQE12 : Q * E₁₂ = 0 := by rw [hQ_vec, hvv, he₂ψ, zero_smul]
    have hQE21 : Q * E₂₁ = E₂₁ := by rw [hQ_vec, hvv, he₂e₂, one_smul]
    have hE12P : E₁₂ * P = 0 := by rw [hP_vec, hvv, he₂ψ, zero_smul]
    have hE12Q : E₁₂ * Q = E₁₂ := by rw [hQ_vec, hvv, he₂e₂, one_smul]
    have hE21P : E₂₁ * P = E₂₁ := by rw [hP_vec, hvv, hψψ, one_smul]
    have hE21Q : E₂₁ * Q = 0 := by rw [hQ_vec, hvv, hψe₂, zero_smul]
    have hE12E12 : E₁₂ * E₁₂ = 0 := by rw [hvv, he₂ψ, zero_smul]
    have hE21E21 : E₂₁ * E₂₁ = 0 := by rw [hvv, hψe₂, zero_smul]
    have hE12E21 : E₁₂ * E₂₁ = P := by rw [hvv, he₂e₂, one_smul, ← hP_vec]
    have hE21E12 : E₂₁ * E₁₂ = Q := by rw [hvv, hψψ, one_smul, ← hQ_vec]
    have hX_sq : Xᴴ * X = ((s ^ 2 : ℝ) : ℂ) • (P + Q) := by
      rw [hX_herm.eq, hX_expand]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        hPP, hQQ, hPQ, hQP, hPE12, hPE21, hQE12, hQE21,
        hE12P, hE12Q, hE21P, hE21Q, hE12E12, hE21E21, hE12E21, hE21E12,
        smul_zero, sub_zero, zero_sub]
      have hcc_eq : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hcoef : ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) +
          ((s : ℂ) * c) * ((s : ℂ) * star c) = ((s ^ 2 : ℝ) : ℂ) := by
        have : ((s : ℂ) * c) * ((s : ℂ) * star c) = ((s ^ 2 : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [← hcc_eq, Complex.ofReal_pow, sq]; ring
        rw [this, ← mul_add, ← Complex.ofReal_add, hs_sq, sub_add_cancel, Complex.ofReal_one,
          mul_one]
      have hcoef2 : ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) +
          ((s : ℂ) * star c) * ((s : ℂ) * c) = ((s ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm ((s : ℂ) * star c) ((s : ℂ) * c), hcoef]
      linear_combination P i j * hcoef + Q i j * hcoef2
    let M : Matrix ι ι ℂ := (s : ℂ) • (P + Q)
    have hM_psd : M.PosSemidef :=
      ((Cslib.Quantum.isDensityMatrix_pureState hψ).posSemidef.add
        (Cslib.Quantum.isDensityMatrix_pureState he₂_norm).posSemidef).smul
        (Complex.zero_le_real.mpr hs_nonneg)
    have hM_sq : M * M = Xᴴ * X := by
      dsimp only [M]
      rw [hX_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        add_mul, mul_add, mul_add, hPP, hPQ, hQP, hQQ, add_zero, zero_add,
        ← Complex.ofReal_mul, ← sq]
    have hsqrt : CFC.sqrt (Xᴴ * X) = M := CFC.sqrt_unique hM_sq hM_psd.nonneg
    change X.traceNorm = 2 * s
    unfold Matrix.traceNorm
    rw [hsqrt]
    dsimp only [M]
    rw [Matrix.trace_smul, Matrix.trace_add,
      (Cslib.Quantum.isDensityMatrix_pureState hψ).trace_eq_one,
      (Cslib.Quantum.isDensityMatrix_pureState he₂_norm).trace_eq_one]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    ring

/-- **Exact pure-state trace distance identity**: for any unit vectors `ψ, φ`,
`(1 / 2) ‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = √(1 - F(|ψ⟩, |φ⟩))`. -/
theorem traceDistance_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      Real.sqrt (1 - pureFidelity ψ φ) := by
  unfold Cslib.Quantum.traceDistance
  rw [traceNorm_pureState_sub_eq hψ hφ]
  ring

/-- **Source discrepancy witness (Appendix A, `main.tex:659`)**:
Eq. `main.tex:659` omits the factor of `1 / 2`, writing
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = √(1 - F(|ψ⟩, |φ⟩))`. On orthogonal 1-qubit basis states `|0⟩, |1⟩`,
the left-hand side equals `2` whereas the right-hand side equals `1`. -/
theorem traceNorm_pureState_ne_sqrt_one_sub_fidelity :
    ∃ ψ φ : QubitSpace 1, ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧
      (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ).traceNorm ≠
        Real.sqrt (1 - pureFidelity ψ φ) := by
  let ψ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = false then 1 else 0
  let φ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = true then 1 else 0
  have hsum1 : ∀ f : QubitIndex 1 → ℝ,
      ∑ x : QubitIndex 1, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : QubitIndex 1 ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_bool]
    simp [e, add_comm]
  have hψ : ‖ψ‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg ψ])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖ψ.ofLp x‖ ^ 2 = 1
    rw [hsum1]
    simp [ψ]
  have hφ : ‖φ‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg φ])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖φ.ofLp x‖ ^ 2 = 1
    rw [hsum1]
    simp [φ]
  have hfid : pureFidelity ψ φ = 0 := by
    rw [pureFidelity_eq_norm_inner_sq, EuclideanSpace.inner_eq_star_dotProduct]
    have hinner : φ.ofLp ⬝ᵥ star ψ.ofLp = 0 := by
      simp only [dotProduct, Pi.star_apply]
      let e : QubitIndex 1 ≃ Bool :=
        { toFun := fun x ↦ x 0
          invFun := fun b _ ↦ b
          left_inv := fun x ↦ by funext i; fin_cases i; rfl
          right_inv := fun _ ↦ rfl }
      rw [← e.symm.sum_comp, Fintype.sum_bool]
      simp [e, ψ, φ]
    rw [hinner, norm_zero, sq, mul_zero]
  refine ⟨ψ, φ, hψ, hφ, ?_⟩
  rw [traceNorm_pureState_sub_eq hψ hφ, hfid]
  norm_num

/-- **Fuchs–van de Graaf inequalities** (Appendix A, `main.tex:645`):
`1 - √F(ρ, σ) ≤ (1 / 2) ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ))`. -/
theorem fuchs_van_de_graaf {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    1 - Cslib.Quantum.rootFidelity ρ σ ≤ (1 / 2 : ℝ) * (ρ - σ).traceNorm ∧
      (1 / 2 : ℝ) * (ρ - σ).traceNorm ≤ Real.sqrt (1 - quantumFidelity ρ σ) := by
  have h1 := Cslib.Quantum.one_sub_rootFidelity_le_traceDistance hρ hσ
  have h2 := Cslib.Quantum.traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  unfold Cslib.Quantum.traceDistance at h1 h2
  rw [quantumFidelity_eq_rootFidelity_sq]
  exact ⟨by linarith, by linarith⟩

/-- **Appendix A, `main.tex:649`**: `1 - W₁(ρ, σ) ≤ √F(ρ, σ)` for all `n`-qubit density matrices. -/
theorem one_sub_quantumW1Dist_le_rootFidelity {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    1 - quantumW1Dist ρ σ ≤ Cslib.Quantum.rootFidelity ρ σ := by
  have hfg := (fuchs_van_de_graaf hρ hσ).1
  have hw := (half_traceNorm_le_quantumW1Dist_le hρ hσ).1
  linarith

/-- **Appendix A, `main.tex:653` (left inequality)**: for `n`-qubit states with `W₁(ρ, σ) ≤ 1`,
`(1 - W₁(ρ, σ))² ≤ F(ρ, σ)`. -/
theorem one_sub_quantumW1Dist_sq_le_quantumFidelity {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hW : quantumW1Dist ρ σ ≤ 1) :
    (1 - quantumW1Dist ρ σ) ^ 2 ≤ quantumFidelity ρ σ := by
  have h1 : 0 ≤ 1 - quantumW1Dist ρ σ := by linarith
  have h2 := one_sub_quantumW1Dist_le_rootFidelity hρ hσ
  rw [quantumFidelity_eq_rootFidelity_sq]
  nlinarith [sq_nonneg (Cslib.Quantum.rootFidelity ρ σ - (1 - quantumW1Dist ρ σ))]

/-- **Section 2.3 (`main.tex:351`) & Appendix A (`main.tex:653` right inequality)**:
`1 - 2 W₁(ρ, σ) ≤ F(ρ, σ)`, equivalently `1 - F(ρ, σ) ≤ 2 W₁(ρ, σ)`, for all `n`-qubit states. -/
theorem one_sub_two_mul_quantumW1Dist_le_quantumFidelity {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    1 - 2 * quantumW1Dist ρ σ ≤ quantumFidelity ρ σ := by
  by_cases hW : quantumW1Dist ρ σ ≤ 1
  · have hsq := one_sub_quantumW1Dist_sq_le_quantumFidelity hρ hσ hW
    nlinarith [sq_nonneg (quantumW1Dist ρ σ)]
  · rw [quantumFidelity_eq_rootFidelity_sq]
    have hnonneg : 0 ≤ (Cslib.Quantum.rootFidelity ρ σ) ^ 2 := sq_nonneg _
    linarith

/-- **Appendix A, `main.tex:663`**: for any `n`-qubit pure states `|ψ⟩, |φ⟩`,
`√(1 - F(|ψ⟩, |φ⟩)) ≤ W₁(|ψ⟩⟨ψ|, |φ⟩⟨φ|)`. -/
theorem sqrt_one_sub_pureFidelity_le_quantumW1Dist {n : ℕ} {ψ φ : QubitSpace n}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Real.sqrt (1 - pureFidelity ψ φ) ≤
      quantumW1Dist (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) := by
  have hρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  have hσ := Cslib.Quantum.isDensityMatrix_pureState hφ
  have hw := (half_traceNorm_le_quantumW1Dist_le hρ hσ).1
  rw [traceNorm_pureState_sub_eq hψ hφ] at hw
  linarith

/-- **Section 2.3 (`eq:W1-to-Fidelity`, `main.tex:356`) & Appendix A (`main.tex:667`)**:
for any `n`-qubit pure states `|ψ⟩, |φ⟩`,
`1 - F(|ψ⟩, |φ⟩) ≤ W₁(|ψ⟩⟨ψ|, |φ⟩⟨φ|)²`. -/
theorem one_sub_pureFidelity_le_quantumW1Dist_sq {n : ℕ} {ψ φ : QubitSpace n}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    1 - pureFidelity ψ φ ≤
      (quantumW1Dist (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ)) ^ 2 := by
  have h1 : 0 ≤ 1 - pureFidelity ψ φ := by linarith [pureFidelity_le_one hψ hφ]
  have h2 := sqrt_one_sub_pureFidelity_le_quantumW1Dist hψ hφ
  calc 1 - pureFidelity ψ φ
      = (Real.sqrt (1 - pureFidelity ψ φ)) ^ 2 := (Real.sq_sqrt h1).symm
    _ ≤ (quantumW1Dist (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-! ### Part 2: Fubini–Study Unitary Invariance and Nielsen's Formula (`eq:HST-Fbar_relatn`) -/

private theorem inner_applyUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    @inner ℂ _ _ (applyUnitary U ψ) (applyUnitary U φ) = @inner ℂ _ _ ψ φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  simp only [applyUnitary_ofLp, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  calc ∑ i : ι,
        (∑ j : ι, (U : Matrix ι ι ℂ) i j * φ.ofLp j) *
          ∑ k : ι, star ((U : Matrix ι ι ℂ) i k) * star (ψ.ofLp k)
      = ∑ k : ι, ∑ j : ι,
          (∑ i : ι, star ((U : Matrix ι ι ℂ) i k) * (U : Matrix ι ι ℂ) i j) *
            (φ.ofLp j * star (ψ.ofLp k)) := by
        have h1' : ∑ i : ι,
            (∑ j : ι, (U : Matrix ι ι ℂ) i j * φ.ofLp j) *
              ∑ k : ι, star ((U : Matrix ι ι ℂ) i k) * star (ψ.ofLp k) =
            ∑ i : ι, ∑ j : ι, ∑ k : ι,
              star ((U : Matrix ι ι ℂ) i k) * (U : Matrix ι ι ℂ) i j *
                (φ.ofLp j * star (ψ.ofLp k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1', Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ k : ι, ∑ j : ι, (1 : Matrix ι ι ℂ) k j * (φ.ofLp j * star (ψ.ofLp k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hk := congrFun (congrFun hUU k) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hk
        rw [hk]
    _ = ∑ k : ι, φ.ofLp k * star (ψ.ofLp k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
        · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem continuous_pureFidelity_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)) := by
  have heq : (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)) =
      fun ψ ↦ ‖@inner ℂ _ _ (applyUnitary V ψ.1) (applyUnitary U ψ.1)‖ ^ 2 :=
    funext fun ψ ↦ pureFidelity_eq_norm_inner_sq _ _
  rw [heq]
  have hU : Continuous (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary U ψ) := by
    have h : (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary U ψ) =
        (U : Matrix ι ι ℂ).toEuclideanLin.toContinuousLinearMap := by ext ψ i; rfl
    rw [h]; exact ContinuousLinearMap.continuous _
  have hV : Continuous (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary V ψ) := by
    have h : (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary V ψ) =
        (V : Matrix ι ι ℂ).toEuclideanLin.toContinuousLinearMap := by ext ψ i; rfl
    rw [h]; exact ContinuousLinearMap.continuous _
  have hinner : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      @inner ℂ _ _ (applyUnitary V ψ.1) (applyUnitary U ψ.1)) :=
    (hV.comp continuous_subtype_val).inner (hU.comp continuous_subtype_val)
  exact (hinner.norm).pow 2

private noncomputable def unitaryRealEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun v := complexRealEquiv ι (applyUnitary U ((complexRealEquiv ι).symm v))
  invFun v := complexRealEquiv ι (applyUnitary U⁻¹ ((complexRealEquiv ι).symm v))
  left_inv v := by
    simp only [LinearIsometryEquiv.symm_apply_apply]
    have hmul : applyUnitary U⁻¹ (applyUnitary U ((complexRealEquiv ι).symm v)) =
        (complexRealEquiv ι).symm v := by
      ext i
      have hU : ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp U.2
      change (applyUnitary U⁻¹ (applyUnitary U ((complexRealEquiv ι).symm v))).ofLp i = _
      simp only [applyUnitary_ofLp, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [hmul, LinearIsometryEquiv.apply_symm_apply]
  right_inv v := by
    simp only [LinearIsometryEquiv.symm_apply_apply]
    have hmul : applyUnitary U (applyUnitary U⁻¹ ((complexRealEquiv ι).symm v)) =
        (complexRealEquiv ι).symm v := by
      ext i
      have hU : (U : Matrix ι ι ℂ) * ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp U.2
      change (applyUnitary U (applyUnitary U⁻¹ ((complexRealEquiv ι).symm v))).ofLp i = _
      simp only [applyUnitary_ofLp, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [hmul, LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := by
    have hadd : ∀ a b : EuclideanSpace ℂ ι,
        applyUnitary U (a + b) = applyUnitary U a + applyUnitary U b := by
      intro a b; ext i
      change ((U : Matrix ι ι ℂ) *ᵥ (a.ofLp + b.ofLp)) i =
        ((U : Matrix ι ι ℂ) *ᵥ a.ofLp) i + ((U : Matrix ι ι ℂ) *ᵥ b.ofLp) i
      rw [Matrix.mulVec_add]; rfl
    rw [map_add, hadd, map_add]
  map_smul' r x := by
    have hsmul : ∀ a : EuclideanSpace ℂ ι,
        applyUnitary U (r • a) = r • applyUnitary U a := by
      intro a; ext i
      change ((U : Matrix ι ι ℂ) *ᵥ ((r : ℂ) • a.ofLp)) i =
        (r : ℂ) * ((U : Matrix ι ι ℂ) *ᵥ a.ofLp) i
      rw [Matrix.mulVec_smul]; rfl
    rw [map_smul, hsmul, map_smul]; rfl
  norm_map' v := by
    change ‖complexRealEquiv ι (applyUnitary U ((complexRealEquiv ι).symm v))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map, norm_applyUnitary, LinearIsometryEquiv.norm_map]

/-- **Unitary invariance of the Fubini–Study measure** (Section 2.1, `main.tex:284`):
pushing `fubiniStudyMeasure ι` forward by any unitary operator `U` leaves it unchanged. -/
theorem map_applyUnitarySphere_fubiniStudyMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (fubiniStudyMeasure ι).map (applyUnitarySphere U) = fubiniStudyMeasure ι := by
  have hmeasU : Measurable (applyUnitarySphere U) := by
    have hcont : Continuous (applyUnitarySphere U) := by
      refine Continuous.subtype_mk ?_ _
      have hlin : Continuous (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary U ψ) := by
        have heq : (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary U ψ) =
            (U : Matrix ι ι ℂ).toEuclideanLin.toContinuousLinearMap := by ext ψ i; rfl
        rw [heq]; exact ContinuousLinearMap.continuous _
      exact hlin.comp continuous_subtype_val
    exact hcont.measurable
  have hmeasSymm : Measurable (complexRealSphereSymm ι) := measurable_complexRealSphereSymm ι
  have hcomp : applyUnitarySphere U ∘ complexRealSphereSymm ι =
      complexRealSphereSymm ι ∘
        Subtype.map (unitaryRealEquiv U) (fun x hx ↦ by simpa using hx) := by
    funext u
    apply Subtype.ext
    change applyUnitary U ((complexRealEquiv ι).symm u.1) =
      (complexRealEquiv ι).symm
        (complexRealEquiv ι (applyUnitary U ((complexRealEquiv ι).symm u.1)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [fubiniStudyMeasure_eq_map, Measure.map_map hmeasU hmeasSymm, hcomp,
    ← Measure.map_map hmeasSymm (((unitaryRealEquiv U).continuous.subtype_map _).measurable),
    LinearIsometryEquiv.map_uniformSphereMeasure (unitaryRealEquiv U)]

private noncomputable def sqAmp {ι : Type*} [Fintype ι]
    (ψ : sphere (0 : EuclideanSpace ℂ ι) 1) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ ‖ψ.1.ofLp i‖ ^ 2

private theorem measurable_sqAmp {ι : Type*} [Fintype ι] :
    Measurable (sqAmp (ι := ι)) := by
  unfold sqAmp
  fun_prop

private theorem map_sqAmp_fubiniStudyMeasure {ι : Type*} [Fintype ι] :
    (fubiniStudyMeasure ι).map (sqAmp (ι := ι)) =
      TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) := by
  classical
  have hmeasSymm : Measurable (complexRealSphereSymm ι) := measurable_complexRealSphereSymm ι
  let f : ι ⊕ ι → ι := Sum.elim id id
  have hf_surj : Function.Surjective f := fun i ↦ ⟨Sum.inl i, rfl⟩
  have hcomp : sqAmp ∘ complexRealSphereSymm ι =
      TauCeti.euclideanFiberSum f ∘
        (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
          WithLp.toLp 2 fun s : ι ⊕ ι ↦ (u.val s) ^ 2) := by
    funext u
    ext i
    simp only [Function.comp_apply, sqAmp, WithLp.ofLp_toLp, TauCeti.euclideanFiberSum_apply]
    have hfiber : (Finset.univ.filter fun s : ι ⊕ ι ↦ f s = i) = {Sum.inl i, Sum.inr i} := by
      ext s
      cases s with
      | inl j => simp [f]
      | inr j => simp [f]
    rw [hfiber, Finset.sum_pair (by simp)]
    change ‖((complexRealEquiv ι).symm u.1).ofLp i‖ ^ 2 =
      (u.1.ofLp (Sum.inl i)) ^ 2 + (u.1.ofLp (Sum.inr i)) ^ 2
    have hre : (((complexRealEquiv ι).symm u.1).ofLp i).re = u.1.ofLp (Sum.inl i) := by
      change ((u.1.ofLp (Sum.inl i) : ℂ) + (u.1.ofLp (Sum.inr i) : ℂ) * Complex.I).re = _
      simp
    have him : (((complexRealEquiv ι).symm u.1).ofLp i).im = u.1.ofLp (Sum.inr i) := by
      change ((u.1.ofLp (Sum.inl i) : ℂ) + (u.1.ofLp (Sum.inr i) : ℂ) * Complex.I).im = _
      simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have hmeasSq : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
      WithLp.toLp 2 fun s : ι ⊕ ι ↦ (u.val s) ^ 2) := by fun_prop
  rw [fubiniStudyMeasure_eq_map, Measure.map_map measurable_sqAmp hmeasSymm, hcomp,
    ← Measure.map_map (TauCeti.measurable_euclideanFiberSum f) hmeasSq,
    TauCeti.Probability.map_sq_uniformSphereMeasure,
    TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hf_surj (fun _ ↦ by norm_num)]
  congr 1
  funext i
  have hfiber : (Finset.univ.filter fun s : ι ⊕ ι ↦ f s = i) = {Sum.inl i, Sum.inr i} := by
    ext s
    cases s with
    | inl j => simp [f]
    | inr j => simp [f]
  rw [hfiber, Finset.sum_pair (by simp)]
  norm_num

private theorem integral_mul_dirichlet_ones {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j
        ∂TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) =
      if i = j then
        2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))
      else
        1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  have ha : ∀ k : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hsum : ∑ l : ι, (1 : ℝ) = (Fintype.card ι : ℝ) := by simp
  rw [TauCeti.Probability.integral_mul_eval_dirichletMeasure ha i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [ProbabilityTheory.covariance_self (by fun_prop),
      TauCeti.Probability.variance_eval_dirichletMeasure ha i, hsum]
    field_simp [hd_pos.ne', (by linarith : (Fintype.card ι : ℝ) + 1 ≠ 0)]
    ring
  · simp only [hij, ↓reduceIte]
    rw [TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hij, hsum]
    field_simp [hd_pos.ne', (by linarith : (Fintype.card ι : ℝ) + 1 ≠ 0)]
    ring

/-- **Nielsen's average fidelity formula** (general finite dimension `d = |ι|`,
Nielsen 2002; Khatri et al. 2019; `eq:HST-Fbar_relatn`):
`F̄(U, V) = (d + |Tr(Vᴴ U)|²) / (d² + d)`. -/
theorem averageFidelity_eq_trace_formula {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    averageFidelity U V =
      ((Fintype.card ι : ℝ) + ‖((V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)).trace‖ ^ 2) /
        ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ)) := by
  let W : Matrix ι ι ℂ := (V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)
  have hW_mem : W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem
      (by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp V.2)
      U.2
  have hW_normal : IsStarNormal W := by
    refine ⟨?_⟩
    change star W * W = W * star W
    rw [(Matrix.mem_unitaryGroup_iff').mp hW_mem, (Matrix.mem_unitaryGroup_iff).mp hW_mem]
  obtain ⟨Q, hQ, lam, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal W
  have hQ_unit : star Q * Q = 1 := (Matrix.mem_unitaryGroup_iff').mp hQ
  have hQ_unit' : Q * star Q = 1 := (Matrix.mem_unitaryGroup_iff).mp hQ
  have hdiag_mem : Matrix.diagonal lam ∈ Matrix.unitaryGroup ι ℂ := by
    rw [← hdiag]
    exact (Matrix.unitaryGroup ι ℂ).mul_mem
      ((Matrix.unitaryGroup ι ℂ).mul_mem
        (by
          rw [Matrix.mem_unitaryGroup_iff, star_star]
          exact hQ_unit)
        hW_mem)
      hQ
  have hlam_norm : ∀ i : ι, lam i * star (lam i) = 1 := by
    intro i
    have hmul := (Matrix.mem_unitaryGroup_iff).mp hdiag_mem
    have hij := congrFun (congrFun hmul i) i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using hij
  have htrW : W.trace = ∑ i : ι, lam i := by
    have h1 : (star Q * W * Q).trace = W.trace := by
      rw [Matrix.trace_mul_cycle, hQ_unit', Matrix.one_mul]
    rw [← h1, hdiag, Matrix.trace_diagonal]
  let Qgrp : Matrix.unitaryGroup ι ℂ := ⟨Q, hQ⟩
  let g : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ :=
    fun ψ ↦ pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)
  have hg_cont : Continuous g := continuous_pureFidelity_unitary U V
  have hmeasQ : Measurable (applyUnitarySphere Qgrp) := by
    have hcont : Continuous (applyUnitarySphere Qgrp) := by
      refine Continuous.subtype_mk ?_ _
      have hQlin : Continuous (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary Qgrp ψ) := by
        have heq : (fun ψ : EuclideanSpace ℂ ι ↦ applyUnitary Qgrp ψ) =
            (Qgrp : Matrix ι ι ℂ).toEuclideanLin.toContinuousLinearMap := by ext ψ i; rfl
        rw [heq]; exact ContinuousLinearMap.continuous _
      exact hQlin.comp continuous_subtype_val
    exact hcont.measurable
  have hstep1 : averageFidelity U V =
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        g (applyUnitarySphere Qgrp ψ) ∂fubiniStudyMeasure ι := by
    rw [averageFidelity_eq_integral]
    conv_lhs => rw [← map_applyUnitarySphere_fubiniStudyMeasure Qgrp]
    exact integral_map hmeasQ.aemeasurable hg_cont.aestronglyMeasurable
  have hstep2 : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      g (applyUnitarySphere Qgrp ψ) =
        ‖∑ i : ι, lam i * ((sqAmp ψ i : ℝ) : ℂ)‖ ^ 2 := by
    intro ψ
    change pureFidelity (applyUnitary V (applyUnitary Qgrp ψ.1))
        (applyUnitary U (applyUnitary Qgrp ψ.1)) = _
    rw [pureFidelity_applyUnitary_eq U V (applyUnitary Qgrp ψ.1)]
    congr 2
    have hmul : (V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = W := rfl
    rw [hmul]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hvec : W *ᵥ (applyUnitary Qgrp ψ.1).ofLp = (W * Q) *ᵥ ψ.1.ofLp := by
      simp [applyUnitary_ofLp, Qgrp, Matrix.mulVec_mulVec]
    rw [hvec]
    have hdot : ((W * Q) *ᵥ ψ.1.ofLp) ⬝ᵥ star (applyUnitary Qgrp ψ.1).ofLp =
        ((Qᴴ * W * Q) *ᵥ ψ.1.ofLp) ⬝ᵥ star ψ.1.ofLp := by
      have hstarQ : star (applyUnitary Qgrp ψ.1).ofLp = star ψ.1.ofLp ᵥ* Qᴴ := by
        ext j
        simp only [applyUnitary_ofLp, Qgrp, Pi.star_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [dotProduct_comm, hstarQ, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, dotProduct_comm]
    change ((W * Q) *ᵥ ψ.1.ofLp) ⬝ᵥ star (applyUnitary Qgrp ψ.1).ofLp = _
    rw [hdot]
    have hdiag' : Qᴴ * W * Q = Matrix.diagonal lam := hdiag
    rw [hdiag']
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, sqAmp, WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ψ.1.ofLp i * star (ψ.1.ofLp i) = ((‖ψ.1.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hsq]
  let h : EuclideanSpace ℝ ι → ℝ := fun x ↦ ‖∑ i : ι, lam i * (x i : ℂ)‖ ^ 2
  have hh_cont : Continuous h := by
    dsimp only [h]
    fun_prop
  have hstep3 : averageFidelity U V =
      ∫ x : EuclideanSpace ℝ ι, h x
        ∂TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) := by
    rw [hstep1]
    simp_rw [hstep2]
    rw [← map_sqAmp_fubiniStudyMeasure]
    exact (integral_map measurable_sqAmp.aemeasurable hh_cont.aestronglyMeasurable).symm
  have hh_expand : ∀ x : EuclideanSpace ℝ ι,
      h x = ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re * (x i * x j) := by
    intro x
    dsimp only [h]
    rw [← Complex.normSq_eq_norm_sq]
    have hns : ((Complex.normSq (∑ i : ι, lam i * (x i : ℂ)) : ℝ) : ℂ) =
        (∑ i : ι, lam i * (x i : ℂ)) * star (∑ j : ι, lam j * (x j : ℂ)) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    rw [hre, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hmul : lam i * (x i : ℂ) * (star (lam j) * (x j : ℂ)) =
        (lam i * star (lam j)) * ((x i * x j : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  let μ := TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ (1 : ℝ))
  have hint_prod : ∀ i j : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) μ := fun i j ↦
    (TauCeti.Probability.memLp_eval_dirichletMeasure i 2).integrable_mul
      (TauCeti.Probability.memLp_eval_dirichletMeasure j 2)
  rw [hstep3]
  simp_rw [hh_expand]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint_prod i j).const_mul _]
  have hsum_eval : ∑ i : ι, ∫ x : EuclideanSpace ℝ ι,
        (∑ j : ι, (lam i * star (lam j)).re * (x i * x j)) ∂μ =
      ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re *
        (if i = j then
          2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))
        else
          1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint_prod i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_dirichlet_ones i j]
  rw [hsum_eval]
  let d : ℝ := (Fintype.card ι : ℝ)
  have htr_sq : ‖W.trace‖ ^ 2 = ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re := by
    rw [htrW, ← Complex.normSq_eq_norm_sq]
    have hns : ((Complex.normSq (∑ i : ι, lam i) : ℝ) : ℂ) =
        (∑ i : ι, lam i) * star (∑ j : ι, lam j) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    rw [hre, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
  have hdiag_sum : ∑ i : ι, (lam i * star (lam i)).re = d := by
    have h1 : ∀ i : ι, (lam i * star (lam i)).re = 1 := fun i ↦ by rw [hlam_norm i, Complex.one_re]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    simp [d]
  have hsplit : ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re *
        (if i = j then 2 / (d * (d + 1)) else 1 / (d * (d + 1))) =
      (1 / (d * (d + 1))) *
        ((∑ i : ι, (lam i * star (lam i)).re) + ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re) := by
    rw [mul_add (1 / (d * (d + 1))), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hsplit_i : ∑ j : ι, (lam i * star (lam j)).re *
          (if i = j then 2 / (d * (d + 1)) else 1 / (d * (d + 1))) =
        (∑ j : ι, (lam i * star (lam j)).re * (1 / (d * (d + 1)))) +
          (lam i * star (lam i)).re * (1 / (d * (d + 1))) := by
      have hterm : ∀ j : ι, (lam i * star (lam j)).re *
            (if i = j then 2 / (d * (d + 1)) else 1 / (d * (d + 1))) =
          (lam i * star (lam j)).re * (1 / (d * (d + 1))) +
            if j = i then (lam i * star (lam i)).re * (1 / (d * (d + 1))) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; ring
        · simp [hji, Ne.symm hji]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hsplit_i]
    have hcomm : ∑ j : ι, (lam i * star (lam j)).re * (1 / (d * (d + 1))) =
        ∑ j : ι, 1 / (d * (d + 1)) * (lam i * star (lam j)).re :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  change ∑ i : ι, ∑ j : ι, (lam i * star (lam j)).re *
      (if i = j then 2 / (d * (d + 1)) else 1 / (d * (d + 1))) = (d + ‖W.trace‖ ^ 2) / (d ^ 2 + d)
  rw [hsplit, hdiag_sum, ← htr_sq]
  have hd_pos : 0 < d := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  field_simp [hd_pos.ne', (by linarith : d + 1 ≠ 0)]

/-- **Nielsen's average fidelity formula for `n`-qubit unitaries (`eq:HST-Fbar_relatn`)**:
`F̄(U, V) = (2^n + |Tr(Vᴴ U)|²) / (4^n + 2^n)`. -/
theorem averageFidelity_eq_trace_formula_qubits {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    averageFidelity U V =
      ((2 : ℝ) ^ n + ‖((V : QubitMatrix n)ᴴ * (U : QubitMatrix n)).trace‖ ^ 2) /
        ((4 : ℝ) ^ n + (2 : ℝ) ^ n) := by
  rw [averageFidelity_eq_trace_formula U V]
  have hcard : (Fintype.card (QubitIndex n) : ℝ) = (2 : ℝ) ^ n := by
    rw [card_qubitIndex]; push_cast; rfl
  have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hcard, h4]

/-- Relation between `averageFidelity` and `hstCost` (`eq:HST`, `eq:HST-Fbar_relatn`):
`F̄(U, V) = (1 + 2^n (1 - C_HST(U, V))) / (2^n + 1)`. -/
theorem averageFidelity_eq_of_hstCost {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    averageFidelity U V =
      (1 + (2 : ℝ) ^ n * (1 - hstCost U V)) / ((2 : ℝ) ^ n + 1) := by
  rw [averageFidelity_eq_trace_formula_qubits, hstCost_eq]
  have hcard : (Fintype.card (QubitIndex n) : ℝ) = (2 : ℝ) ^ n := by
    rw [card_qubitIndex]; push_cast; rfl
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hcard, h4]
  field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ n + 1 ≠ 0)]
  ring

/-- `averageFidelity U V ≤ 1` for all unitaries `U, V`. -/
theorem averageFidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    averageFidelity U V ≤ 1 := by
  rw [averageFidelity_eq_integral]
  have : IsProbabilityMeasure (fubiniStudyMeasure ι) := isProbabilityMeasure_fubiniStudyMeasure ι
  have hcont := continuous_pureFidelity_unitary U V
  calc ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) ∂fubiniStudyMeasure ι
      ≤ ∫ _ : sphere (0 : EuclideanSpace ℂ ι) 1, (1 : ℝ) ∂fubiniStudyMeasure ι := by
        refine MeasureTheory.integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const 1) fun ψ ↦ ?_
        have hψ : ‖ψ.1‖ = 1 := by simp
        exact pureFidelity_le_one (by rw [norm_applyUnitary, hψ]) (by rw [norm_applyUnitary, hψ])
    _ = 1 := by simp

/-- **Faithfulness of average fidelity**: `F̄(U, V) = 1` if and only if `U` and `V` agree up to a
global phase `c` with `|c| = 1`. -/
theorem averageFidelity_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    averageFidelity U V = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ (U : Matrix ι ι ℂ) = c • (V : Matrix ι ι ℂ) := by
  let W : Matrix ι ι ℂ := (V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)
  have hW_mem : W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem
      (by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp V.2)
      U.2
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  constructor
  · intro hF
    rw [averageFidelity_eq_trace_formula] at hF
    have htr_eq : ‖W.trace‖ ^ 2 = d ^ 2 := by
      have hden : d ^ 2 + d ≠ 0 := by positivity
      have h := (div_eq_iff hden).mp hF
      linarith
    have htr_norm : ‖W.trace‖ = d := by nlinarith [norm_nonneg W.trace, hd_pos]
    let c : ℂ := W.trace / (d : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, htr_norm, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
        div_self hd_pos.ne']
    have hW_eq : W = c • (1 : Matrix ι ι ℂ) := by
      have hW_unit : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW_mem
      have hdiff_tr : ((W - c • (1 : Matrix ι ι ℂ))ᴴ * (W - c • (1 : Matrix ι ι ℂ))).trace = 0 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          sub_mul, mul_sub, mul_sub, hW_unit,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_conjTranspose, Matrix.trace_one, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hcc : star c * c = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
          norm_num
        have hWtr : W.trace = c * (d : ℂ) := by
          dsimp only [c]; field_simp [Complex.ofReal_ne_zero.mpr hd_pos.ne']
        have hWtr' : star W.trace = star c * (d : ℂ) := by
          rw [hWtr, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
        rw [hWtr', hWtr]
        change (d : ℂ) - c * (star c * (d : ℂ)) -
          (star c * (c * (d : ℂ)) - (star c * c) * (d : ℂ)) = 0
        have hcc' : c * star c = 1 := by rw [mul_comm]; exact hcc
        calc (d : ℂ) - c * (star c * (d : ℂ)) -
              (star c * (c * (d : ℂ)) - (star c * c) * (d : ℂ))
            = (d : ℂ) - (c * star c) * (d : ℂ) -
              ((star c * c) * (d : ℂ) - (star c * c) * (d : ℂ)) := by
              ring
          _ = 0 := by rw [hcc, hcc']; ring
      have hre : ∑ i : ι, ∑ j : ι, ‖(W - c • (1 : Matrix ι ι ℂ)) j i‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hdiff_tr
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, Complex.zero_re] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : star ((W - c • 1) j i) * (W - c • 1) j i =
            ((‖(W - c • 1) j i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hmul, Complex.ofReal_re]
      have hentry : ∀ i j : ι, (W - c • (1 : Matrix ι ι ℂ)) j i = 0 := by
        intro i j
        have hi : ∑ j' : ι, ‖(W - c • (1 : Matrix ι ι ℂ)) j' i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ i)
        have hj : ‖(W - c • (1 : Matrix ι ι ℂ)) j i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      ext j i
      exact sub_eq_zero.mp (hentry i j)
    refine ⟨c, hc_norm, ?_⟩
    have hVV : (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp V.2
    calc (U : Matrix ι ι ℂ)
        = (V : Matrix ι ι ℂ) * W := by
          dsimp only [W]; rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
      _ = (V : Matrix ι ι ℂ) * (c • 1) := by rw [hW_eq]
      _ = c • (V : Matrix ι ι ℂ) := by rw [Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨c, hc, hUV⟩
    rw [averageFidelity_eq_trace_formula]
    have hVV : (V : Matrix ι ι ℂ)ᴴ * (V : Matrix ι ι ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp V.2
    have hW_eq : W = c • (1 : Matrix ι ι ℂ) := by
      dsimp only [W]
      rw [hUV, Matrix.mul_smul, hVV]
    change (d + ‖W.trace‖ ^ 2) / (d ^ 2 + d) = 1
    rw [hW_eq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, norm_mul, hc, one_mul,
      norm_natCast]
    have hden : d ^ 2 + d ≠ 0 := by positivity
    field_simp [hden]
    ring

/-! ### Part 3: Lipschitz continuity of `W₁` on pure states and Proposition 2 (`prop:CEM-FBar`) -/

/-- `ψ ↦ W₁(U|ψ⟩, V|ψ⟩)` is `2n`-Lipschitz on the unit sphere, hence continuous and integrable. -/
theorem abs_quantumW1Dist_pureState_sub_le {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (ψ φ : sphere (0 : QubitSpace n) 1) :
    |quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)) -
      quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U φ.1))
        (Cslib.Quantum.pureState (applyUnitary V φ.1))| ≤
      2 * (n : ℝ) * ‖ψ.1 - φ.1‖ := by
  have hψ : ‖ψ.1‖ = 1 := by simp
  have hφ : ‖φ.1‖ = 1 := by simp
  have hUψ : ‖applyUnitary U ψ.1‖ = 1 := by rw [norm_applyUnitary, hψ]
  have hVψ : ‖applyUnitary V ψ.1‖ = 1 := by rw [norm_applyUnitary, hψ]
  have hUφ : ‖applyUnitary U φ.1‖ = 1 := by rw [norm_applyUnitary, hφ]
  have hVφ : ‖applyUnitary V φ.1‖ = 1 := by rw [norm_applyUnitary, hφ]
  have hsqrt_le : Real.sqrt (1 - pureFidelity ψ.1 φ.1) ≤ ‖ψ.1 - φ.1‖ := by
    rw [pureFidelity_eq_norm_inner_sq]
    have hcs : ‖@inner ℂ _ _ ψ.1 φ.1‖ ≤ 1 := by
      calc ‖@inner ℂ _ _ ψ.1 φ.1‖ ≤ ‖ψ.1‖ * ‖φ.1‖ := norm_inner_le_norm ψ.1 φ.1
        _ = 1 := by rw [hψ, hφ, mul_one]
    have hre : (@inner ℂ _ _ ψ.1 φ.1).re ≤ ‖@inner ℂ _ _ ψ.1 φ.1‖ :=
      Complex.re_le_norm _
    have hnsq : ‖ψ.1 - φ.1‖ ^ 2 = 2 - 2 * (@inner ℂ _ _ ψ.1 φ.1).re := by
      have h := norm_sub_sq (𝕜 := ℂ) ψ.1 φ.1
      rw [hψ, hφ, RCLike.re_to_complex] at h
      linarith
    have h1 : 1 - ‖@inner ℂ _ _ ψ.1 φ.1‖ ^ 2 ≤ ‖ψ.1 - φ.1‖ ^ 2 := by
      have hfac : 1 - ‖@inner ℂ _ _ ψ.1 φ.1‖ ^ 2 =
          (1 - ‖@inner ℂ _ _ ψ.1 φ.1‖) * (1 + ‖@inner ℂ _ _ ψ.1 φ.1‖) := by ring
      rw [hfac, hnsq]
      nlinarith [norm_nonneg (@inner ℂ _ _ ψ.1 φ.1)]
    calc Real.sqrt (1 - ‖@inner ℂ _ _ ψ.1 φ.1‖ ^ 2)
        ≤ Real.sqrt (‖ψ.1 - φ.1‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = ‖ψ.1 - φ.1‖ := Real.sqrt_sq (norm_nonneg _)
  have hfidU : pureFidelity (applyUnitary U ψ.1) (applyUnitary U φ.1) = pureFidelity ψ.1 φ.1 := by
    rw [pureFidelity_eq_norm_inner_sq, pureFidelity_eq_norm_inner_sq,
      inner_applyUnitary_eq U ψ.1 φ.1]
  have hfidV : pureFidelity (applyUnitary V ψ.1) (applyUnitary V φ.1) = pureFidelity ψ.1 φ.1 := by
    rw [pureFidelity_eq_norm_inner_sq, pureFidelity_eq_norm_inner_sq,
      inner_applyUnitary_eq V ψ.1 φ.1]
  let ρ₁ := Cslib.Quantum.pureState (applyUnitary U ψ.1)
  let σ₁ := Cslib.Quantum.pureState (applyUnitary V ψ.1)
  let ρ₂ := Cslib.Quantum.pureState (applyUnitary U φ.1)
  let σ₂ := Cslib.Quantum.pureState (applyUnitary V φ.1)
  have hρ₁ := Cslib.Quantum.isDensityMatrix_pureState hUψ
  have hσ₁ := Cslib.Quantum.isDensityMatrix_pureState hVψ
  have hρ₂ := Cslib.Quantum.isDensityMatrix_pureState hUφ
  have hσ₂ := Cslib.Quantum.isDensityMatrix_pureState hVφ
  have hstep : ∀ (a b c d : QubitMatrix n),
      Cslib.Quantum.IsDensityMatrix a → Cslib.Quantum.IsDensityMatrix b →
      Cslib.Quantum.IsDensityMatrix c → Cslib.Quantum.IsDensityMatrix d →
      quantumW1Dist a b - quantumW1Dist c d ≤ quantumW1Dist a c + quantumW1Dist b d := by
    intro a b c d ha hb hc hd
    rw [quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub,
      quantumW1Dist_eq_norm_sub]
    have hsplit : a - b = (a - c) + ((c - d) + (d - b)) := by abel
    have h1 := quantumW1Norm_add_le
      (ha.posSemidef.isHermitian.sub hc.posSemidef.isHermitian)
      (by rw [Matrix.trace_sub, ha.trace_eq_one, hc.trace_eq_one, sub_self])
      ((hc.posSemidef.isHermitian.sub hd.posSemidef.isHermitian).add
        (hd.posSemidef.isHermitian.sub hb.posSemidef.isHermitian))
      (by
        rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          hc.trace_eq_one, hd.trace_eq_one, hb.trace_eq_one]
        ring)
    have h2 := quantumW1Norm_add_le
      (hc.posSemidef.isHermitian.sub hd.posSemidef.isHermitian)
      (by rw [Matrix.trace_sub, hc.trace_eq_one, hd.trace_eq_one, sub_self])
      (hd.posSemidef.isHermitian.sub hb.posSemidef.isHermitian)
      (by rw [Matrix.trace_sub, hd.trace_eq_one, hb.trace_eq_one, sub_self])
    have hcomm : quantumW1Norm (d - b) = quantumW1Norm (b - d) := by
      have := quantumW1Dist_comm hd hb
      rwa [quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub] at this
    rw [hsplit]
    linarith
  have hboundU : quantumW1Dist ρ₁ ρ₂ ≤ (n : ℝ) * ‖ψ.1 - φ.1‖ := by
    have h1 := (half_traceNorm_le_quantumW1Dist_le hρ₁ hρ₂).2
    rw [traceNorm_pureState_sub_eq hUψ hUφ, hfidU] at h1
    nlinarith [hsqrt_le, Nat.cast_nonneg (α := ℝ) n]
  have hboundV : quantumW1Dist σ₁ σ₂ ≤ (n : ℝ) * ‖ψ.1 - φ.1‖ := by
    have h1 := (half_traceNorm_le_quantumW1Dist_le hσ₁ hσ₂).2
    rw [traceNorm_pureState_sub_eq hVψ hVφ, hfidV] at h1
    nlinarith [hsqrt_le, Nat.cast_nonneg (α := ℝ) n]
  have hpos : quantumW1Dist ρ₁ σ₁ - quantumW1Dist ρ₂ σ₂ ≤ 2 * (n : ℝ) * ‖ψ.1 - φ.1‖ := by
    linarith [hstep ρ₁ σ₁ ρ₂ σ₂ hρ₁ hσ₁ hρ₂ hσ₂, hboundU, hboundV]
  have hneg : quantumW1Dist ρ₂ σ₂ - quantumW1Dist ρ₁ σ₁ ≤ 2 * (n : ℝ) * ‖ψ.1 - φ.1‖ := by
    have hU' : quantumW1Dist ρ₂ ρ₁ = quantumW1Dist ρ₁ ρ₂ := quantumW1Dist_comm hρ₂ hρ₁
    have hV' : quantumW1Dist σ₂ σ₁ = quantumW1Dist σ₁ σ₂ := quantumW1Dist_comm hσ₂ hσ₁
    linarith [hstep ρ₂ σ₂ ρ₁ σ₁ hρ₂ hσ₂ hρ₁ hσ₁, hU', hV', hboundU, hboundV]
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Continuity of `ψ ↦ W₁(U|ψ⟩, V|ψ⟩)²` on the unit sphere of `n`-qubit pure states. -/
theorem continuous_quantumW1Dist_pureState_sq {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    Continuous (fun ψ : sphere (0 : QubitSpace n) 1 ↦
      (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2) := by
  have h1 : Continuous (fun ψ : sphere (0 : QubitSpace n) 1 ↦
      quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1))) := by
    rw [Metric.continuous_iff]
    intro ψ ε hε
    refine ⟨ε / (2 * (n : ℝ) + 1), by positivity, fun φ hφ ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip := abs_quantumW1Dist_pureState_sub_le U V φ ψ
    have hdist : ‖φ.1 - ψ.1‖ < ε / (2 * (n : ℝ) + 1) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hφ
    have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    calc |quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U φ.1))
            (Cslib.Quantum.pureState (applyUnitary V φ.1)) -
          quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
            (Cslib.Quantum.pureState (applyUnitary V ψ.1))|
        ≤ 2 * (n : ℝ) * ‖φ.1 - ψ.1‖ := hlip
      _ ≤ (2 * (n : ℝ) + 1) * ‖φ.1 - ψ.1‖ := by nlinarith [norm_nonneg (φ.1 - ψ.1)]
      _ < (2 * (n : ℝ) + 1) * (ε / (2 * (n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hdist hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  exact h1.pow 2

/-- **Proposition 2 (`prop:CEM-FBar`, `eq:CEM-FBar`)**:
For any `n`-qubit unitaries `U, V`, the Quantum Wasserstein Compilation cost upper bounds
the average infidelity: `1 - F̄(U, V) ≤ C_{QW}(U, V)`. -/
theorem one_sub_averageFidelity_le_qwcCost {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    1 - averageFidelity U V ≤ qwcCost U V := by
  have : IsProbabilityMeasure (fubiniStudyMeasure (QubitIndex n)) :=
    isProbabilityMeasure_fubiniStudyMeasure (QubitIndex n)
  rw [averageFidelity_eq_integral, qwcCost_eq_integral]
  have hint_fid : Integrable (fun ψ : sphere (0 : QubitSpace n) 1 ↦
      pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1))
      (fubiniStudyMeasure (QubitIndex n)) :=
    (continuous_pureFidelity_unitary U V).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_qwc : Integrable (fun ψ : sphere (0 : QubitSpace n) 1 ↦
      (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2)
      (fubiniStudyMeasure (QubitIndex n)) :=
    (continuous_quantumW1Dist_pureState_sq U V).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : 1 - ∫ ψ : sphere (0 : QubitSpace n) 1,
        pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)
        ∂fubiniStudyMeasure (QubitIndex n) =
      ∫ ψ : sphere (0 : QubitSpace n) 1,
        (1 - pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1))
        ∂fubiniStudyMeasure (QubitIndex n) := by
    rw [integral_sub (integrable_const 1) hint_fid]
    simp
  rw [h1]
  refine MeasureTheory.integral_mono ((integrable_const 1).sub hint_fid) hint_qwc fun ψ ↦ ?_
  have hψ : ‖ψ.1‖ = 1 := by simp
  rw [pureFidelity_comm]
  exact one_sub_pureFidelity_le_quantumW1Dist_sq
    (by rw [norm_applyUnitary, hψ]) (by rw [norm_applyUnitary, hψ])

/-- `qwcCost U V` is always nonnegative. -/
theorem qwcCost_nonneg {n : ℕ} (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    0 ≤ qwcCost U V := by
  rw [qwcCost_eq_integral]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- `qwcCost U U = 0`. -/
theorem qwcCost_self {n : ℕ} (U : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    qwcCost U U = 0 := by
  rw [qwcCost_eq_integral]
  simp

/-- `qwcCost U V = qwcCost V U`. -/
theorem qwcCost_comm {n : ℕ} (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    qwcCost U V = qwcCost V U := by
  rw [qwcCost_eq_integral, qwcCost_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  dsimp only
  have hψ : ‖ψ.1‖ = 1 := by simp
  rw [quantumW1Dist_comm
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))]

/-- **Faithfulness of `qwcCost`**: `C_{QW}(U, V) = 0` if and only if `U` and `V` agree up to a
global phase `c` with `|c| = 1`. -/
theorem qwcCost_eq_zero_iff {n : ℕ} (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    qwcCost U V = 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ (U : QubitMatrix n) = c • (V : QubitMatrix n) := by
  constructor
  · intro h0
    have hle := one_sub_averageFidelity_le_qwcCost U V
    have hF1 : averageFidelity U V = 1 := by
      linarith [averageFidelity_le_one U V]
    exact (averageFidelity_eq_one_iff U V).mp hF1
  · rintro ⟨c, hc, hUV⟩
    rw [qwcCost_eq_integral]
    have h0 : ∀ ψ : sphere (0 : QubitSpace n) 1,
        (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 = 0 := by
      intro ψ
      have hvec : applyUnitary U ψ.1 = c • applyUnitary V ψ.1 := by
        ext i
        change ((U : QubitMatrix n) *ᵥ ψ.1.ofLp) i = c * ((V : QubitMatrix n) *ᵥ ψ.1.ofLp) i
        rw [hUV, Matrix.smul_mulVec]; rfl
      rw [hvec, Cslib.Quantum.pureState_smul_of_norm_eq_one c hc,
        quantumW1Dist_eq_norm_sub, sub_self,
        (quantumW1Norm_eq_zero_iff Matrix.isHermitian_zero
          (Matrix.trace_zero (QubitIndex n) ℂ)).mpr rfl]
      norm_num
    simp [h0]

end Papers.arxiv_2409_05849
