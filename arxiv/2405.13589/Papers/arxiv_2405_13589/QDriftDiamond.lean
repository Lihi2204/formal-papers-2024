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

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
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
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Relation to QDRIFT, Partial Trace Identity, Diamond Norm, and Diamond-Distance Bound

Formalizes Section 2.2 (Eq. `eq:CPTP`, lines 239–251), Appendix A.1 (diamond norm, lines 323–328),
and Appendix E (diamond-distance upper bound `4 λ^2 t^2 / N`, lines 669–699) of *Hamiltonian
simulation in Zeno subspaces* (`arXiv:2405.13589`).

## Main definitions

* `Papers.arxiv_2405_13589.tensorId`: stabilized superoperator `Φ ⊗ id_κ`.
* `Papers.arxiv_2405_13589.stabilizedTraceNorm`, `Papers.arxiv_2405_13589.diamondNorm`:
  completely bounded trace norm (diamond norm) `‖Φ‖_◇ = sup_k ‖Φ ⊗ id_k‖_{1→1}` built on
  `Matrix.traceNorm` from `CslibFrontier`.
* `Papers.arxiv_2405_13589.unitaryChannel`, `Papers.arxiv_2405_13589.targetUnitaryChannel`,
  `Papers.arxiv_2405_13589.qdriftChannel`: unitary channel `𝒰_t` and QDRIFT channel `ℳ_{Δt}`
  (Eq. `eq:CPTP`).
* `Papers.arxiv_2405_13589.zenoPostSelectState`: pre-measurement state `|ψ(Δt)⟩ = Ũ(Δt)|ψ₀⟩|φ⟩`
  (Eq. 248).

## Main results

* `Papers.arxiv_2405_13589.traceNorm_mul_le_l2_opNorm_mul_traceNorm`,
  `Papers.arxiv_2405_13589.traceNorm_kronecker`: trace-norm Hölder inequality and Kronecker
  multiplicativity.
* `Papers.arxiv_2405_13589.diamondNorm_add_le`, `Papers.arxiv_2405_13589.diamondNorm_mul_le`,
  `Papers.arxiv_2405_13589.diamondNorm_unitaryChannel_eq_one`,
  `Papers.arxiv_2405_13589.diamondNorm_adOp_le`: diamond-norm triangle inequality,
  submultiplicativity, unitary invariance, and commutator bound (Appendix A.1, E).
* `Papers.arxiv_2405_13589.partialTraceRight_zenoPostSelectState_eq_qdrift`: tracing out the
  ancilla register recovers `ℳ_{Δt}(|ψ₀⟩⟨ψ₀|)` (Section 2.2, line 250).
* `Papers.arxiv_2405_13589.qdrift_diamondDistance_le`: QDRIFT diamond-distance bound
  `‖ℳ_{t/N}^N - 𝒰_t‖_◇ ≤ 4 λ^2 t^2 / N` (Section 2.2, line 246; Appendix E, Eq. 698).
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology MatrixOrder ComplexOrder

/-! ### Trace-Norm Hölder Inequality, Kronecker Multiplicativity, and Integral Bound -/

/-- Matrix Hölder inequality for trace norm and spectral norm: `‖A X‖₁ ≤ ‖A‖ · ‖X‖₁`. -/
theorem traceNorm_mul_le_l2_opNorm_mul_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A X : Matrix n n ℂ) :
    (A * X).traceNorm ≤ ‖A‖ * X.traceNorm := by
  obtain ⟨U, hU, hUtr, _⟩ := (A * X).traceNorm_eq_max_re_trace
  obtain ⟨V, hV, hVX⟩ := X.exists_unitary_polar
  set S : Matrix n n ℂ := CFC.sqrt (Xᴴ * X)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  let Q : Matrix n n ℂ := (hS_herm.eigenvectorUnitary : Matrix n n ℂ)
  have hQ : Q ∈ Matrix.unitaryGroup n ℂ := hS_herm.eigenvectorUnitary.2
  have hQ' : Qᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ
  let D : Matrix n n ℂ := Matrix.diagonal (Complex.ofReal ∘ hS_herm.eigenvalues)
  have hspec : S = Q * D * Qᴴ := by
    simpa [Q, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hS_herm.spectral_theorem
  let W : Matrix n n ℂ := Qᴴ * (Uᴴ * A * V) * Q
  have hW_norm : ‖W‖ = ‖A‖ := by
    simp only [W, norm_mul_unitary_right hQ, norm_mul_unitary_left hQ',
      norm_mul_unitary_right hV, norm_mul_unitary_left hU']
  have htr_eq : (Uᴴ * (A * X)).trace = (W * D).trace := by
    rw [← hVX, hspec]
    calc (Uᴴ * (A * (V * (Q * D * Qᴴ)))).trace
        = ((Uᴴ * A * V) * (Q * D) * Qᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᴴ * ((Uᴴ * A * V) * (Q * D))).trace := Matrix.trace_mul_comm _ Qᴴ
      _ = (W * D).trace := by simp only [W, Matrix.mul_assoc]
  have hWD_re : (W * D).trace.re = ∑ k : n, (W k k).re * hS_herm.eigenvalues k := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, D, Function.comp_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hS_tr : ∑ k : n, hS_herm.eigenvalues k = X.traceNorm := by
    have htrS : S.trace = ∑ k : n, (hS_herm.eigenvalues k : ℂ) := by
      have := hS_herm.trace_eq_sum_eigenvalues
      simpa using this
    have hre := congrArg Complex.re htrS
    simpa [Matrix.traceNorm, S] using hre.symm
  rw [← hUtr, htr_eq, hWD_re, ← hS_tr, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have heig : 0 ≤ hS_herm.eigenvalues k := hS_psd.eigenvalues_nonneg k
  have hWkk : (W k k).re ≤ ‖A‖ := by
    calc (W k k).re ≤ |(W k k).re| := le_abs_self _
      _ ≤ ‖W k k‖ := Complex.abs_re_le_norm _
      _ ≤ ‖W‖ := Matrix.norm_apply_le_l2_opNorm W k k
      _ = ‖A‖ := hW_norm
  exact mul_le_mul_of_nonneg_right hWkk heig

/-- Right-multiplication matrix Hölder inequality: `‖X A‖₁ ≤ ‖X‖₁ · ‖A‖`. -/
theorem traceNorm_mul_le_traceNorm_mul_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (X A : Matrix n n ℂ) :
    (X * A).traceNorm ≤ X.traceNorm * ‖A‖ := by
  calc (X * A).traceNorm = ((X * A)ᴴ).traceNorm := (Matrix.traceNorm_conjTranspose _).symm
    _ = (Aᴴ * Xᴴ).traceNorm := by rw [Matrix.conjTranspose_mul]
    _ ≤ ‖Aᴴ‖ * (Xᴴ).traceNorm := traceNorm_mul_le_l2_opNorm_mul_traceNorm Aᴴ Xᴴ
    _ = X.traceNorm * ‖A‖ := by
        rw [Matrix.l2_opNorm_conjTranspose, Matrix.traceNorm_conjTranspose, mul_comm]

/-- Trace norm is bounded by `dim · spectral norm`. -/
theorem traceNorm_le_card_mul_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : A.traceNorm ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  have h1 : (1 : Matrix n n ℂ).traceNorm = (Fintype.card n : ℝ) := by
    rw [Matrix.traceNorm, Matrix.conjTranspose_one, Matrix.mul_one, CFC.sqrt_one, Matrix.trace_one]
    simp
  calc A.traceNorm = (A * 1).traceNorm := by rw [Matrix.mul_one]
    _ ≤ ‖A‖ * (1 : Matrix n n ℂ).traceNorm := traceNorm_mul_le_l2_opNorm_mul_traceNorm A 1
    _ = (Fintype.card n : ℝ) * ‖A‖ := by rw [h1, mul_comm]

/-- Continuity of `Matrix.traceNorm` on finite complex matrices. -/
theorem continuous_traceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun A : Matrix n n ℂ => A.traceNorm) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε / ((Fintype.card n : ℝ) + 1), by positivity, fun B hBA => ?_⟩
  have h1 : B.traceNorm - A.traceNorm ≤ (B - A).traceNorm := by
    have htri := Matrix.traceNorm_add_le (B - A) A
    simpa [sub_add_cancel] using htri
  have h2 : A.traceNorm - B.traceNorm ≤ (B - A).traceNorm := by
    have htri := Matrix.traceNorm_add_le (A - B) B
    rw [sub_add_cancel, show A - B = -(B - A) by abel, Matrix.traceNorm_neg] at htri
    linarith
  have habs : |B.traceNorm - A.traceNorm| ≤ (B - A).traceNorm :=
    abs_le.mpr ⟨by linarith, h1⟩
  rw [Real.dist_eq]
  calc |B.traceNorm - A.traceNorm| ≤ (B - A).traceNorm := habs
    _ ≤ (Fintype.card n : ℝ) * ‖B - A‖ := traceNorm_le_card_mul_l2_opNorm _
    _ ≤ ((Fintype.card n : ℝ) + 1) * ‖B - A‖ := by
        have : 0 ≤ ‖B - A‖ := norm_nonneg _
        linarith
    _ < ((Fintype.card n : ℝ) + 1) * (ε / ((Fintype.card n : ℝ) + 1)) := by
        rw [dist_eq_norm] at hBA
        exact mul_lt_mul_of_pos_left hBA (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Kronecker product of two positive semidefinite matrices is positive semidefinite. -/
private theorem posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  set SA := CFC.sqrt A
  set SB := CFC.sqrt B
  have hSA : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hfac : (SA ⊗ₖ SB)ᴴ * (SA ⊗ₖ SB) = A ⊗ₖ B := by
    rw [Matrix.conjTranspose_kronecker, hSA.isHermitian.eq, hSB.isHermitian.eq,
      ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (SA ⊗ₖ SB)

/-- Trace norm is multiplicative under Kronecker products: `‖A ⊗ₖ B‖₁ = ‖A‖₁ · ‖B‖₁`. -/
theorem traceNorm_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  set SA := CFC.sqrt (Aᴴ * A)
  set SB := CFC.sqrt (Bᴴ * B)
  have hA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hSA : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSB : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = SA ⊗ₖ SB := by
    apply CFC.sqrt_unique _ (posSemidef_kronecker hSA hSB).nonneg
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ hA.nonneg,
      CFC.sqrt_mul_sqrt_self _ hB.nonneg, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have htr : (SA ⊗ₖ SB).trace = SA.trace * SB.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hSA_im : SA.trace.im = 0 := (Complex.nonneg_iff.mp hSA.trace_nonneg).2.symm
  have hSB_im : SB.trace.im = 0 := (Complex.nonneg_iff.mp hSB.trace_nonneg).2.symm
  rw [Matrix.traceNorm, hsqrt, htr, Complex.mul_re, hSA_im, hSB_im, mul_zero, sub_zero]
  rfl

/-- Trace norm of a matrix unit `|a⟩⟨b|` is `1`. -/
theorem traceNorm_single_one {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    (Matrix.single a b (1 : ℂ)).traceNorm = 1 := by
  have hsq : (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ) =
      Matrix.single b b (1 : ℂ) := by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  have hpsd : (Matrix.single b b (1 : ℂ)).PosSemidef := by
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsqrt : CFC.sqrt ((Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ)) =
      Matrix.single b b (1 : ℂ) := by
    rw [hsq]
    apply CFC.sqrt_unique _ hpsd.nonneg
    rw [Matrix.single_mul_single_same, mul_one]
  rw [Matrix.traceNorm, hsqrt, Matrix.trace_single_eq_same]
  simp

/-- Integral triangle inequality for `Matrix.traceNorm`. -/
theorem traceNorm_intervalIntegral_le {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) (F : ℝ → Matrix n n ℂ) (hF : Continuous F) :
    (∫ s in a..b, F s).traceNorm ≤ ∫ s in a..b, (F s).traceNorm := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨U, hU, htr, _⟩ := (∫ s in a..b, F s).traceNorm_eq_max_re_trace
  let φ : Matrix n n ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (Uᴴ * M).trace.re
        map_add' := fun X Y => by simp [mul_add]
        map_smul' := fun r X => by simp [Complex.real_smul] }
  have hcomm := φ.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hF.intervalIntegrable a b)
  rw [← htr]
  change φ (∫ s in a..b, F s) ≤ ∫ s in a..b, (F s).traceNorm
  rw [← hcomm]
  refine intervalIntegral.integral_mono_on hab
    ((φ.continuous.comp hF).intervalIntegrable a b)
    ((continuous_traceNorm.comp hF).intervalIntegrable a b) fun s _ => ?_
  exact Matrix.re_trace_conjTranspose_mul_le_traceNorm (F s) U hU

/-! ### Stabilized Superoperators `Φ ⊗ id_κ` and Completely Bounded Diamond Norm -/

/-- Stabilized superoperator `Φ ⊗ id_κ` acting blockwise on `Matrix (ι × κ) (ι × κ) ℂ`. -/
noncomputable def tensorId {ι : Type*} [Fintype ι]
    (κ : Type*) [Fintype κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Matrix.of fun p q =>
        Φ (Matrix.of fun i i' => X (i, p.2) (i', q.2)) p.1 q.1
      map_add' := fun X Y => by
        ext ⟨i, a⟩ ⟨i', b⟩
        have hblock : (Matrix.of fun r c => (X + Y) (r, a) (c, b)) =
            Matrix.of (fun r c => X (r, a) (c, b)) + Matrix.of (fun r c => Y (r, a) (c, b)) := by
          ext r c; rfl
        rw [Matrix.of_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, hblock, map_add,
          Matrix.add_apply]
      map_smul' := fun c X => by
        ext ⟨i, a⟩ ⟨i', b⟩
        have hblock : (Matrix.of fun r s => (c • X) (r, a) (s, b)) =
            c • Matrix.of (fun r s => X (r, a) (s, b)) := by
          ext r s; rfl
        rw [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, hblock, map_smul,
          Matrix.smul_apply] }

/-- Entry evaluation of `tensorId κ Φ`. -/
theorem tensorId_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) (i i' : ι) (a b : κ) :
    tensorId κ Φ X (i, a) (i', b) = Φ (Matrix.of fun r s => X (r, a) (s, b)) i i' := by
  rw [tensorId]; rfl

/-- Action of `tensorId κ Φ` on a Kronecker product: `(Φ ⊗ id_κ)(M ⊗ N) = Φ(M) ⊗ N`. -/
theorem tensorId_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) :
    tensorId κ Φ (M ⊗ₖ N) = Φ M ⊗ₖ N := by
  ext ⟨i, a⟩ ⟨i', b⟩
  have hblock : (Matrix.of fun r s => (M ⊗ₖ N) (r, a) (s, b)) = N a b • M := by
    ext r s; simp [mul_comm]
  rw [tensorId_apply, hblock, map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    mul_comm]

/-- `tensorId κ` preserves addition. -/
theorem tensorId_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ + Ψ) = tensorId κ Φ + tensorId κ Ψ := by
  ext X ⟨i, a⟩ ⟨i', b⟩
  simp [tensorId_apply]

/-- `tensorId κ` preserves subtraction. -/
theorem tensorId_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ - Ψ) = tensorId κ Φ - tensorId κ Ψ := by
  ext X ⟨i, a⟩ ⟨i', b⟩
  simp [tensorId_apply]

/-- `tensorId κ` preserves scalar multiplication. -/
theorem tensorId_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℂ) (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (c • Φ) = c • tensorId κ Φ := by
  ext X ⟨i, a⟩ ⟨i', b⟩
  simp [tensorId_apply]

/-- `tensorId κ` preserves real scalar multiplication. -/
theorem tensorId_real_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℝ) (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (r • Φ) = r • tensorId κ Φ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), tensorId_smul,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- `tensorId κ` preserves finite sums. -/
theorem tensorId_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset γ) (Φ : γ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (∑ j ∈ s, Φ j) = ∑ j ∈ s, tensorId κ (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext X ⟨i, a⟩ ⟨i', b⟩; simp [tensorId_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorId_add, ih]

/-- `tensorId κ` preserves composition/multiplication of superoperators. -/
theorem tensorId_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ * Ψ) = tensorId κ Φ * tensorId κ Ψ := by
  ext X ⟨i, a⟩ ⟨i', b⟩
  rw [tensorId_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, tensorId_apply]
  have hblk : (Matrix.of fun r s => tensorId κ Ψ X (r, a) (s, b)) =
      Ψ (Matrix.of fun r s => X (r, a) (s, b)) := by
    ext r s
    rw [Matrix.of_apply, tensorId_apply]
  rw [hblk]

/-- `tensorId κ` preserves powers of superoperators. -/
theorem tensorId_pow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (k : ℕ) :
    tensorId κ (Φ ^ k) = (tensorId κ Φ) ^ k := by
  induction k with
  | zero =>
    ext X ⟨i, a⟩ ⟨i', b⟩
    simp [tensorId_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, tensorId_mul, ih]

/-- `tensorId κ (adOp H) = adOp (H ⊗ₖ 1)`. -/
theorem tensorId_adOp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℂ) :
    tensorId κ (adOp H) = adOp (H ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  ext X ⟨i, a⟩ ⟨i', b⟩
  simp only [tensorId_apply, adOp_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  congr 1
  congr 1
  · symm
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · symm
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hxb; simp [hxb]
    · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Finite-sum triangle inequality for `Matrix.traceNorm`. -/
private theorem traceNorm_sum_le {n γ : Type*} [Fintype n] [DecidableEq n]
    (s : Finset γ) (f : γ → Matrix n n ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Each `(a, b)` block of a block matrix has trace norm at most the trace norm of the whole
matrix. -/
private theorem traceNorm_block_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix (ι × κ) (ι × κ) ℂ) (a b : ι) :
    (Matrix.of fun p q : κ => X (a, p) (b, q)).traceNorm ≤ X.traceNorm := by
  let Xblk : ι → ι → Matrix κ κ ℂ := fun c d => Matrix.of fun p q => X (c, p) (d, q)
  have hX_decomp : X = ∑ c : ι, ∑ d : ι, Matrix.single c d (1 : ℂ) ⊗ₖ Xblk c d := by
    ext ⟨i, p⟩ ⟨i', q⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Xblk,
      Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i']
      · simp
      · intro d _ hdi'; simp [hdi']
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
    · intro c _ hci
      refine Finset.sum_eq_zero fun d _ => ?_
      have : ¬ (c = i ∧ d = i') := fun h => hci h.1
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsand : (Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * X *
      (Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      Matrix.single a b (1 : ℂ) ⊗ₖ Xblk a b := by
    conv_lhs => rw [hX_decomp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_one]
      · intro d _ hdb
        rw [Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne _ _ _ _ hdb, Matrix.zero_kronecker]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hca
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hca.symm, Matrix.zero_mul, Matrix.zero_kronecker]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hPa_norm : ‖Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    have hproj : IsOrthogonalProj (Matrix.single a a (1 : ℂ)) := by
      rw [isOrthogonalProj_iff]
      exact ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one],
        by rw [Matrix.single_mul_single_same, mul_one]⟩
    exact (l2_opNorm_kronecker_one_le _).trans hproj.norm_le_one
  have hPb_norm : ‖Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    have hproj : IsOrthogonalProj (Matrix.single b b (1 : ℂ)) := by
      rw [isOrthogonalProj_iff]
      exact ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one],
        by rw [Matrix.single_mul_single_same, mul_one]⟩
    exact (l2_opNorm_kronecker_one_le _).trans hproj.norm_le_one
  have h1 := traceNorm_mul_le_traceNorm_mul_l2_opNorm
    ((Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * X)
    (Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))
  have h2 := traceNorm_mul_le_l2_opNorm_mul_traceNorm
    (Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) X
  have hXnn : 0 ≤ X.traceNorm := Matrix.traceNorm_nonneg X
  have h3 : ‖Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)‖ * X.traceNorm ≤ X.traceNorm := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hPa_norm hXnn
  have h4 : ((Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * X).traceNorm *
      ‖Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ X.traceNorm := by
    calc ((Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * X).traceNorm *
          ‖Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)‖
        ≤ X.traceNorm * 1 := mul_le_mul (h2.trans h3) hPb_norm (norm_nonneg _) hXnn
      _ = X.traceNorm := mul_one _
  calc (Xblk a b).traceNorm
      = (Matrix.single a b (1 : ℂ)).traceNorm * (Xblk a b).traceNorm := by
        rw [traceNorm_single_one, one_mul]
    _ = (Matrix.single a b (1 : ℂ) ⊗ₖ Xblk a b).traceNorm := (traceNorm_kronecker _ _).symm
    _ = ((Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * X *
          (Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))).traceNorm := by rw [hsand]
    _ ≤ X.traceNorm := h1.trans h4

/-- Uniform `κ`-independent trace-norm bound for `tensorId κ Φ`:
`‖(Φ ⊗ id_κ)(X)‖₁ ≤ (∑_{a,b} ‖Φ(|a⟩⟨b|)‖₁) · ‖X‖₁`. -/
theorem traceNorm_tensorId_le_uniform {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (tensorId κ Φ X).traceNorm ≤
      (∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm) * X.traceNorm := by
  let Xblk : ι → ι → Matrix κ κ ℂ := fun a b => Matrix.of fun p q => X (a, p) (b, q)
  have hX_decomp : X = ∑ a : ι, ∑ b : ι, Matrix.single a b (1 : ℂ) ⊗ₖ Xblk a b := by
    ext ⟨i, p⟩ ⟨i', q⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Xblk,
      Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i']
      · simp
      · intro b _ hbi'; simp [hbi']
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬ (a = i ∧ b = i') := fun h => hai h.1
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hΦX : tensorId κ Φ X = ∑ a : ι, ∑ b : ι, Φ (Matrix.single a b (1 : ℂ)) ⊗ₖ Xblk a b := by
    conv_lhs => rw [hX_decomp]
    simp only [map_sum, tensorId_kronecker]
  rw [hΦX, Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [traceNorm_kronecker]
  exact mul_le_mul_of_nonneg_left (traceNorm_block_le X a b) (Matrix.traceNorm_nonneg _)

/-- Stabilized `1 → 1` trace norm `‖Φ ⊗ id_κ‖_{1→1}` with ancilla index type `κ`. -/
noncomputable def stabilizedTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Type*) [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (ι × κ) (ι × κ) ℂ, X.traceNorm ≤ 1 ∧ r = (tensorId κ Φ X).traceNorm }

/-- Completely bounded trace norm (diamond norm) `‖Φ‖_◇ = sup_k ‖Φ ⊗ id_k‖_{1→1}`
(Appendix A.1, Eq. 324). -/
noncomputable def diamondNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) : ℝ :=
  ⨆ k : ℕ, stabilizedTraceNorm (Fin k) Φ

/-- The set defining `stabilizedTraceNorm` is nonempty. -/
private theorem stabilizedTraceNorm_set_nonempty {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    { r : ℝ | ∃ X : Matrix (ι × κ) (ι × κ) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorId κ Φ X).traceNorm }.Nonempty :=
  ⟨0, 0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩

/-- The set defining `stabilizedTraceNorm` is uniformly bounded above independently of `κ`. -/
private theorem stabilizedTraceNorm_set_bddAbove {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ X : Matrix (ι × κ) (ι × κ) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorId κ Φ X).traceNorm } := by
  refine ⟨∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hC : 0 ≤ ∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Matrix.traceNorm_nonneg _
  exact (traceNorm_tensorId_le_uniform Φ X).trans (by nlinarith)

/-- Nonnegativity of `stabilizedTraceNorm`. -/
theorem stabilizedTraceNorm_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    0 ≤ stabilizedTraceNorm κ Φ := by
  refine le_csSup (stabilizedTraceNorm_set_bddAbove Φ) ?_
  exact ⟨0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩

/-- Fundamental bound `‖(Φ ⊗ id_κ)(X)‖₁ ≤ ‖Φ ⊗ id_κ‖_{1→1} · ‖X‖₁`. -/
theorem traceNorm_tensorId_le_stabilizedTraceNorm_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (tensorId κ Φ X).traceNorm ≤ stabilizedTraceNorm κ Φ * X.traceNorm := by
  by_cases hX : X = 0
  · simp [hX, Matrix.traceNorm_zero]
  · have hpos : 0 < X.traceNorm :=
      lt_of_le_of_ne (Matrix.traceNorm_nonneg X)
        (Ne.symm (mt (Matrix.traceNorm_eq_zero_iff X).mp hX))
    let Y : Matrix (ι × κ) (ι × κ) ℂ := ((X.traceNorm⁻¹ : ℝ) : ℂ) • X
    have hY_norm : Y.traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hle : (tensorId κ Φ Y).traceNorm ≤ stabilizedTraceNorm κ Φ :=
      le_csSup (stabilizedTraceNorm_set_bddAbove Φ) ⟨Y, hY_norm, rfl⟩
    rw [map_smul, Matrix.traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos] at hle
    linarith

/-- Uniform upper bound on `stabilizedTraceNorm κ Φ` independent of `κ`. -/
theorem stabilizedTraceNorm_le_uniform {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    stabilizedTraceNorm κ Φ ≤ ∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm := by
  refine csSup_le (stabilizedTraceNorm_set_nonempty Φ) ?_
  rintro r ⟨X, hX, rfl⟩
  have hC : 0 ≤ ∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Matrix.traceNorm_nonneg _
  exact (traceNorm_tensorId_le_uniform Φ X).trans (by nlinarith)

/-- The range of `k ↦ stabilizedTraceNorm (Fin k) Φ` is bounded above. -/
private theorem bddAbove_range_stabilizedTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    BddAbove (Set.range fun k : ℕ => stabilizedTraceNorm (Fin k) Φ) := by
  refine ⟨∑ a : ι, ∑ b : ι, (Φ (Matrix.single a b (1 : ℂ))).traceNorm, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact stabilizedTraceNorm_le_uniform Φ

/-- Nonnegativity of `diamondNorm`. -/
theorem diamondNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) : 0 ≤ diamondNorm Φ :=
  (stabilizedTraceNorm_nonneg (κ := Fin 0) Φ).trans
    (le_ciSup (bddAbove_range_stabilizedTraceNorm Φ) 0)

/-- Characterization of upper bounds on `diamondNorm Φ`. -/
theorem diamondNorm_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
      (tensorId (Fin k) Φ X).traceNorm ≤ C * X.traceNorm) :
    diamondNorm Φ ≤ C := by
  refine ciSup_le fun k => csSup_le (stabilizedTraceNorm_set_nonempty Φ) ?_
  rintro r ⟨X, hX, rfl⟩
  exact (h k X).trans (by nlinarith)

/-- Fundamental inequality `‖(Φ ⊗ id_k)(X)‖₁ ≤ ‖Φ‖_◇ · ‖X‖₁`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ) :
    (tensorId (Fin k) Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  calc (tensorId (Fin k) Φ X).traceNorm
      ≤ stabilizedTraceNorm (Fin k) Φ * X.traceNorm :=
        traceNorm_tensorId_le_stabilizedTraceNorm_mul Φ X
    _ ≤ diamondNorm Φ * X.traceNorm :=
        mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_range_stabilizedTraceNorm Φ) k)
          (Matrix.traceNorm_nonneg X)

/-- Diamond-norm triangle inequality: `‖Φ + Ψ‖_◇ ≤ ‖Φ‖_◇ + ‖Ψ‖_◇` (Appendix A.1, line 327). -/
theorem diamondNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  refine diamondNorm_le_of_forall _ (add_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))
    fun k X => ?_
  rw [tensorId_add, add_apply]
  calc (tensorId (Fin k) Φ X + tensorId (Fin k) Ψ X).traceNorm
      ≤ (tensorId (Fin k) Φ X).traceNorm + (tensorId (Fin k) Ψ X).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ diamondNorm Φ * X.traceNorm + diamondNorm Ψ * X.traceNorm :=
        add_le_add (traceNorm_tensorId_le_diamondNorm_mul Φ k X)
          (traceNorm_tensorId_le_diamondNorm_mul Ψ k X)
    _ = (diamondNorm Φ + diamondNorm Ψ) * X.traceNorm := by ring

/-- Diamond-norm finite sum triangle inequality. -/
theorem diamondNorm_sum_le {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset γ) (Φ : γ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    diamondNorm (∑ j ∈ s, Φ j) ≤ ∑ j ∈ s, diamondNorm (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine diamondNorm_le_of_forall 0 le_rfl fun k X => ?_
    have h0 : tensorId (Fin k) (0 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) X = 0 := by
      ext ⟨i, a⟩ ⟨i', b⟩; simp [tensorId_apply]
    simp [h0, Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (diamondNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Diamond-norm scaling: `‖c • Φ‖_◇ ≤ ‖c‖ · ‖Φ‖_◇` (and equality). -/
theorem diamondNorm_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    diamondNorm (c • Φ) ≤ ‖c‖ * diamondNorm Φ := by
  refine diamondNorm_le_of_forall _ (mul_nonneg (norm_nonneg c) (diamondNorm_nonneg Φ))
    fun k X => ?_
  rw [tensorId_smul, smul_apply, Matrix.traceNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul Φ k X) (norm_nonneg c)

/-- Diamond-norm submultiplicativity: `‖Φ ∘ Ψ‖_◇ ≤ ‖Φ‖_◇ · ‖Ψ‖_◇` (Appendix A.1, line 327). -/
theorem diamondNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ * Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  refine diamondNorm_le_of_forall _ (mul_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))
    fun k X => ?_
  rw [tensorId_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  calc (tensorId (Fin k) Φ (tensorId (Fin k) Ψ X)).traceNorm
      ≤ diamondNorm Φ * (tensorId (Fin k) Ψ X).traceNorm :=
        traceNorm_tensorId_le_diamondNorm_mul Φ k _
    _ ≤ diamondNorm Φ * (diamondNorm Ψ * X.traceNorm) :=
        mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul Ψ k X)
          (diamondNorm_nonneg Φ)
    _ = diamondNorm Φ * diamondNorm Ψ * X.traceNorm := by ring

/-- Power bound for `diamondNorm`: if `‖Φ‖_◇ ≤ 1`, then `‖Φ^k‖_◇ ≤ 1` for all `k`. -/
theorem diamondNorm_pow_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ} (hΦ : diamondNorm Φ ≤ 1) (k : ℕ) :
    diamondNorm (Φ ^ k) ≤ 1 := by
  induction k with
  | zero =>
    refine diamondNorm_le_of_forall 1 zero_le_one fun m X => ?_
    have h1 : tensorId (Fin m) (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) X = X := by
      ext ⟨i, a⟩ ⟨i', b⟩; simp [tensorId_apply]
    simp [h1]
  | succ k ih =>
    rw [pow_succ]
    calc diamondNorm (Φ ^ k * Φ) ≤ diamondNorm (Φ ^ k) * diamondNorm Φ := diamondNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hΦ (diamondNorm_nonneg Φ) zero_le_one
      _ = 1 := one_mul 1

/-- Contractive telescoping inequality for the diamond norm (Appendix E, line 681):
if `‖Φ‖_◇ ≤ 1` and `‖Ψ‖_◇ ≤ 1`, then `‖Φ^N - Ψ^N‖_◇ ≤ N · ‖Φ - Ψ‖_◇`. -/
theorem diamondNorm_pow_sub_pow_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ Ψ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ} (hΦ : diamondNorm Φ ≤ 1) (hΨ : diamondNorm Ψ ≤ 1)
    (N : ℕ) :
    diamondNorm (Φ ^ N - Ψ ^ N) ≤ (N : ℝ) * diamondNorm (Φ - Ψ) := by
  rw [pow_sub_pow_eq_sum]
  refine (diamondNorm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, diamondNorm (Φ ^ k * (Φ - Ψ) * Ψ ^ (N - 1 - k))
      ≤ ∑ _k ∈ Finset.range N, diamondNorm (Φ - Ψ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc diamondNorm (Φ ^ k * (Φ - Ψ) * Ψ ^ (N - 1 - k))
            ≤ diamondNorm (Φ ^ k * (Φ - Ψ)) * diamondNorm (Ψ ^ (N - 1 - k)) :=
              diamondNorm_mul_le _ _
          _ ≤ (diamondNorm (Φ ^ k) * diamondNorm (Φ - Ψ)) * diamondNorm (Ψ ^ (N - 1 - k)) :=
              mul_le_mul_of_nonneg_right (diamondNorm_mul_le _ _) (diamondNorm_nonneg _)
          _ ≤ (1 * diamondNorm (Φ - Ψ)) * 1 := by
              have := diamondNorm_nonneg (Φ - Ψ)
              have := diamondNorm_nonneg (Ψ ^ (N - 1 - k))
              gcongr
              · exact diamondNorm_pow_le_one hΦ k
              · exact diamondNorm_pow_le_one hΨ (N - 1 - k)
          _ = diamondNorm (Φ - Ψ) := by ring
    _ = (N : ℝ) * diamondNorm (Φ - Ψ) := by simp

/-- Diamond norm of `adOp H` is at most `2 ‖H‖`. -/
theorem diamondNorm_adOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    diamondNorm (adOp H) ≤ 2 * ‖H‖ := by
  refine diamondNorm_le_of_forall _ (by positivity) fun k X => ?_
  rw [tensorId_adOp, adOp_apply, Matrix.traceNorm_smul, Complex.norm_I, one_mul]
  have hH1 : ‖H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ ‖H‖ := l2_opNorm_kronecker_one_le H
  calc ((H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X -
          X * (H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))).traceNorm
      = ((H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X +
          -(X * (H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ ((H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X).traceNorm +
          (-(X * (H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))).traceNorm := Matrix.traceNorm_add_le _ _
    _ = ((H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X).traceNorm +
          (X * (H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))).traceNorm := by rw [Matrix.traceNorm_neg]
    _ ≤ ‖H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)‖ * X.traceNorm +
          X.traceNorm * ‖H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)‖ :=
        add_le_add (traceNorm_mul_le_l2_opNorm_mul_traceNorm _ _)
          (traceNorm_mul_le_traceNorm_mul_l2_opNorm _ _)
    _ ≤ ‖H‖ * X.traceNorm + X.traceNorm * ‖H‖ := by
        have := Matrix.traceNorm_nonneg X
        gcongr
    _ = 2 * ‖H‖ * X.traceNorm := by ring

/-! ### Unitary Channels, QDRIFT CPTP Map, and Partial-Trace Identity (Section 2.2) -/

/-- Unitary conjugation quantum channel `ρ ↦ U ρ U†`. -/
noncomputable def unitaryChannel {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ => U * ρ * Uᴴ
      map_add' := fun ρ σ => by simp [mul_add, add_mul]
      map_smul' := fun c ρ => by simp }

/-- Evaluation formula for `unitaryChannel`. -/
theorem unitaryChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (U ρ : Matrix ι ι ℂ) :
    unitaryChannel U ρ = U * ρ * Uᴴ := by
  rw [unitaryChannel]; rfl

/-- Stabilization of `unitaryChannel U` is conjugation by `U ⊗ₖ 1`. -/
theorem tensorId_unitaryChannel_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (unitaryChannel U) X =
      (U ⊗ₖ (1 : Matrix κ κ ℂ)) * X * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
  ext ⟨i, a⟩ ⟨i', b⟩
  simp only [tensorId_apply, unitaryChannel_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  symm
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro x _ hxb; simp [hxb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- A unitary channel has diamond norm at most `1` (and equal to `1` on nonempty spaces;
Appendix E, line 675). -/
theorem diamondNorm_unitaryChannel_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    diamondNorm (unitaryChannel U) ≤ 1 := by
  refine diamondNorm_le_of_forall _ zero_le_one fun k X => ?_
  rw [tensorId_unitaryChannel_apply, one_mul]
  have hU1 : (U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ *
      (U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = 1 := by
    have hmem := kronecker_mem_unitaryGroup hU (Matrix.unitaryGroup (Fin k) ℂ).one_mem
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hmem
  exact (Matrix.traceNorm_isometry_conj hU1 X).le

/-- A unitary channel on a nonempty space has diamond norm exactly `1` (Appendix E, line 675). -/
theorem diamondNorm_unitaryChannel_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    diamondNorm (unitaryChannel U) = 1 := by
  refine le_antisymm (diamondNorm_unitaryChannel_le_one hU) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let X : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := Matrix.single (i₀, 0) (i₀, 0) 1
  have hX_norm : X.traceNorm = 1 := traceNorm_single_one (i₀, 0) (i₀, 0)
  have hU1 : (U ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      (U ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
    have hmem := kronecker_mem_unitaryGroup hU (Matrix.unitaryGroup (Fin 1) ℂ).one_mem
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hmem
  have hle := traceNorm_tensorId_le_diamondNorm_mul (unitaryChannel U) 1 X
  rw [tensorId_unitaryChannel_apply, Matrix.traceNorm_isometry_conj hU1 X, hX_norm, mul_one] at hle
  exact hle

/-- Target unitary evolution channel `𝒰_t(ρ) = e^{-i H t} ρ e^{i H t}` (Section 2.2, line 246). -/
noncomputable def targetUnitaryChannel {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  unitaryChannel (NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H))

/-- QDRIFT quantum channel `ℳ_{Δt}(ρ) = ∑_j p_j U_j(Δt) ρ U_j(Δt)†` (Section 2.2, Eq. `eq:CPTP`). -/
noncomputable def qdriftChannel {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  ∑ j : α, (prob h j : ℂ) • unitaryChannel (termUnitary h H Δt j)

/-- Pre-measurement joint state `|ψ(Δt)⟩ = Ũ(Δt) (|ψ₀⟩ ⊗ |φ⟩)` (Section 2.2, Eq. 248). -/
noncomputable def zenoPostSelectState {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ)
    (ψ₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × α) :=
  Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (selectUnitary h H Δt)
    (Cslib.Quantum.prodState ψ₀ (prepareState h))

/-- Explicit expansion `|ψ(Δt)⟩ = ∑_j √p_j (U_j(Δt) |ψ₀⟩) ⊗ |j⟩` (Section 2.2, Eq. 248). -/
theorem zenoPostSelectState_eq_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ)
    (ψ₀ : EuclideanSpace ℂ ι) :
    zenoPostSelectState h H Δt ψ₀ =
      ∑ j : α, (Real.sqrt (prob h j) : ℂ) •
        Cslib.Quantum.prodState
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termUnitary h H Δt j) ψ₀)
          (Cslib.Quantum.ket j) := by
  ext ⟨i, k⟩
  rw [zenoPostSelectState, Matrix.ofLp_toEuclideanCLM, selectUnitary_eq_sum_kronecker,
    Matrix.sum_mulVec, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cslib.Quantum.kronecker_mulVec_prodState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.prodState_apply, Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.ket_apply]
  have hsingle : (Matrix.single j j (1 : ℂ) *ᵥ (prepareState h).ofLp) k =
      if k = j then (Real.sqrt (prob h j) : ℂ) else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, prepareState_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    · intro x _ hxj; simp [hxj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  dsimp only
  rw [hsingle]
  split_ifs <;> ring

/-- Tracing out the ancilla register of `|ψ(Δt)⟩⟨ψ(Δt)|` yields the QDRIFT channel applied to
`|ψ₀⟩⟨ψ₀|`: `Tr_a(|ψ(Δt)⟩⟨ψ(Δt)|) = ℳ_{Δt}(|ψ₀⟩⟨ψ₀|)` (Section 2.2, line 250). -/
theorem partialTraceRight_zenoPostSelectState_eq_qdrift {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (H : α → Matrix ι ι ℂ)
    (Δt : ℝ) (ψ₀ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (zenoPostSelectState h H Δt ψ₀)) =
      qdriftChannel h H Δt (Cslib.Quantum.pureState ψ₀) := by
  ext i i'
  rw [Cslib.Quantum.partialTraceRight_apply, qdriftChannel, sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cslib.Quantum.pureState_apply, zenoPostSelectState_eq_sum]
  have hcoord : ∀ x : ι,
      (∑ k : α, (Real.sqrt (prob h k) : ℂ) •
        Cslib.Quantum.prodState
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termUnitary h H Δt k) ψ₀)
          (Cslib.Quantum.ket k)).ofLp (x, j) =
      (Real.sqrt (prob h j) : ℂ) *
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termUnitary h H Δt j) ψ₀).ofLp x := by
    intro x
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    · intro k _ hkj
      simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcoord i, hcoord i', smul_apply, Matrix.smul_apply, smul_eq_mul, unitaryChannel_apply]
  have hpure : termUnitary h H Δt j * Cslib.Quantum.pureState ψ₀ * (termUnitary h H Δt j)ᴴ =
      Cslib.Quantum.pureState
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termUnitary h H Δt j) ψ₀) := by
    ext a b
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hsr : star (Real.sqrt (prob h j) : ℂ) = (Real.sqrt (prob h j) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h j) : ℂ) = (prob h j : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (prob_nonneg hh j)
  rw [hpure, Cslib.Quantum.pureState_apply, star_mul', hsr]
  calc _ = ((Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h j) : ℂ)) *
          ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termUnitary h H Δt j) ψ₀).ofLp i *
            star ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (termUnitary h H Δt j) ψ₀).ofLp i')) := by
        ring
    _ = _ := by rw [hsq]

/-- QDRIFT channel preserves density matrices (CPTP property; Section 2.2, Eq. `eq:CPTP`). -/
theorem qdriftChannel_isDensityMatrix {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (qdriftChannel h H Δt ρ) := by
  have hterm_dm : ∀ j : α,
      Cslib.Quantum.IsDensityMatrix (unitaryChannel (termUnitary h H Δt j) ρ) := fun j => by
    rw [unitaryChannel_apply]
    exact hρ.conj_unitary (termUnitary_mem_unitaryGroup h hH Δt j)
  refine ⟨?_, ?_⟩
  · rw [qdriftChannel, sum_apply]
    have hpsd : ∀ s : Finset α,
        (∑ j ∈ s, (prob h j : ℂ) • unitaryChannel (termUnitary h H Δt j) ρ).PosSemidef := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha_psd : ((prob h a : ℂ) • unitaryChannel (termUnitary h H Δt a) ρ).PosSemidef := by
          have hsm : ((prob h a : ℂ) • unitaryChannel (termUnitary h H Δt a) ρ) =
              (prob h a : ℝ) • unitaryChannel (termUnitary h H Δt a) ρ := by
            ext r c; simp [Complex.real_smul]
          rw [hsm]
          exact (hterm_dm a).posSemidef.smul (prob_nonneg hh a)
        exact ha_psd.add ih
    simpa [smul_apply] using hpsd Finset.univ
  · rw [qdriftChannel, sum_apply, Matrix.trace_sum]
    calc ∑ j : α, ((prob h j : ℂ) • unitaryChannel (termUnitary h H Δt j) ρ).trace
        = ∑ j : α, (prob h j : ℂ) * (unitaryChannel (termUnitary h H Δt j) ρ).trace := by
          refine Finset.sum_congr rfl fun j _ => by simp
      _ = ∑ j : α, (prob h j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => by rw [(hterm_dm j).trace_eq_one, mul_one]
      _ = 1 := by exact_mod_cast sum_prob hlam

/-! ### Appendix E: Exponential Channel Representation and Diamond-Distance Bound -/

/-- Unitary channel generated by Hermitian `H` equals `exp ((-t) • adOp H)`. -/
theorem unitaryChannel_exp_eq_exp_adOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    unitaryChannel (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((-t) • adOp H) := by
  ext ρ r c
  rw [unitaryChannel_apply, exp_smul_adOp_apply, conjTranspose_exp_neg_I_smul hH t]
  have h1 : Complex.I * ((-t : ℝ) : ℂ) = -Complex.I * (t : ℂ) := by push_cast; ring
  have h2 : -Complex.I * ((-t : ℝ) : ℂ) = Complex.I * (t : ℂ) := by push_cast; ring
  rw [h1, h2]

/-- Exponential representation of the target unitary channel: `𝒰_t = exp ((-t) • adOp H)`
(Appendix E, line 674). -/
theorem targetUnitaryChannel_eq_exp_adOp {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    targetUnitaryChannel h H t = NormedSpace.exp ((-t) • adOp (totalHamiltonian h H)) :=
  unitaryChannel_exp_eq_exp_adOp (totalHamiltonian_isHermitian h hH) t

/-- Exponential representation of the QDRIFT channel:
`ℳ_{Δt} = ∑_j p_j • exp ((-(λ Δt)) • adOp (H j))` (Appendix E, line 674). -/
theorem qdriftChannel_eq_sum_exp_adOp {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    qdriftChannel h H Δt =
      ∑ j : α, (prob h j : ℂ) • NormedSpace.exp ((-(totalWeight h * Δt)) • adOp (H j)) := by
  rw [qdriftChannel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [termUnitary_eq_exp, unitaryChannel_exp_eq_exp_adOp (hH j)]

/-- `‖ℳ_{Δt}‖_◇ ≤ 1` (Appendix E, Eq. 677). -/
theorem diamondNorm_qdriftChannel_le_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    diamondNorm (qdriftChannel h H Δt) ≤ 1 := by
  rw [qdriftChannel]
  refine (diamondNorm_sum_le _ _).trans ?_
  calc ∑ j : α, diamondNorm ((prob h j : ℂ) • unitaryChannel (termUnitary h H Δt j))
      ≤ ∑ j : α, prob h j * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc diamondNorm ((prob h j : ℂ) • unitaryChannel (termUnitary h H Δt j))
            ≤ ‖(prob h j : ℂ)‖ * diamondNorm (unitaryChannel (termUnitary h H Δt j)) :=
              diamondNorm_smul_le _ _
          _ ≤ prob h j * 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (prob_nonneg hh j)]
              exact mul_le_mul_of_nonneg_left
                (diamondNorm_unitaryChannel_le_one (termUnitary_mem_unitaryGroup h hH Δt j))
                (prob_nonneg hh j)
    _ = 1 := by simpa using sum_prob hlam

/-- Diamond-norm bound on the second-order Taylor remainder of `exp ((-α) • adOp A)` for
Hermitian `A`: `‖exp ((-α) • adOp A) - 1 + α • adOp A‖_◇ ≤ 2 α^2 ‖A‖^2`
(Appendix E, Eqs. 694–696). -/
theorem diamondNorm_exp_neg_adOp_remainder_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (α : ℝ) :
    diamondNorm (NormedSpace.exp ((-α) • adOp A) -
        ((1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) + (-α) • adOp A)) ≤
      2 * α ^ 2 * ‖A‖ ^ 2 := by
  refine diamondNorm_le_of_forall _ (by positivity) fun k X => ?_
  let _ : NormedAlgebra ℝ (Matrix (ι × Fin k) (ι × Fin k) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hrem := exp_sub_taylorSum_eq_integral (adOp A) (-α) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_smul] at hrem
  let evalX_C : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →L[ℂ] Matrix (ι × Fin k) (ι × Fin k) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Φ => tensorId (Fin k) Φ X
        map_add' := fun Φ Ψ => by rw [tensorId_add, add_apply]
        map_smul' := fun c Φ => by rw [tensorId_smul, smul_apply]; rfl }
  let evalX : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →L[ℝ] Matrix (ι × Fin k) (ι × Fin k) ℂ :=
    evalX_C.restrictScalars ℝ
  have hcont_int : Continuous (fun s : ℝ =>
      (-α - s) • (adOp A ^ (1 + 1) * NormedSpace.exp (s • adOp A))) := by
    have hce : Continuous (fun s : ℝ => NormedSpace.exp (s • adOp A)) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul (adOp A) s).continuousAt
    fun_prop
  have h1 := congrArg evalX hrem
  rw [← evalX.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hcont_int.intervalIntegrable 0 (-α))] at h1
  have hlhs : evalX (NormedSpace.exp ((-α) • adOp A) - (1 + (-α) • adOp A)) =
      tensorId (Fin k) (NormedSpace.exp ((-α) • adOp A) - (1 + (-α) • adOp A)) X := rfl
  rw [← hlhs, h1]
  have hF_cont : Continuous (fun s : ℝ =>
      evalX ((-α - s) • (adOp A ^ (1 + 1) * NormedSpace.exp (s • adOp A)))) :=
    evalX.continuous.comp hcont_int
  have hpt : ∀ s : ℝ,
      (evalX ((-α - s) • (adOp A ^ (1 + 1) * NormedSpace.exp (s • adOp A)))).traceNorm ≤
        |-α - s| * (4 * ‖A‖ ^ 2 * X.traceNorm) := by
    intro s
    have hsmul : evalX ((-α - s) • (adOp A ^ (1 + 1) * NormedSpace.exp (s • adOp A))) =
        (((-α - s : ℝ) : ℂ)) •
          tensorId (Fin k) (adOp A ^ 2 * NormedSpace.exp (s • adOp A)) X := by
      change tensorId (Fin k)
          ((-α - s) • (adOp A ^ 2 * NormedSpace.exp (s • adOp A))) X = _
      rw [tensorId_real_smul, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [hsmul, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hexp_unit : NormedSpace.exp (s • adOp A) =
        unitaryChannel (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) := by
      have h := unitaryChannel_exp_eq_exp_adOp hA (-s)
      simpa using h.symm
    have hAd2 : diamondNorm (adOp A ^ 2) ≤ 4 * ‖A‖ ^ 2 := by
      rw [sq]
      calc diamondNorm (adOp A * adOp A) ≤ diamondNorm (adOp A) * diamondNorm (adOp A) :=
            diamondNorm_mul_le _ _
        _ ≤ (2 * ‖A‖) * (2 * ‖A‖) :=
            mul_le_mul (diamondNorm_adOp_le A) (diamondNorm_adOp_le A) (diamondNorm_nonneg _)
              (by positivity)
        _ = 4 * ‖A‖ ^ 2 := by ring
    have hprod : diamondNorm (adOp A ^ 2 * NormedSpace.exp (s • adOp A)) ≤ 4 * ‖A‖ ^ 2 := by
      rw [hexp_unit]
      calc diamondNorm (adOp A ^ 2 * unitaryChannel (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)))
          ≤ diamondNorm (adOp A ^ 2) *
              diamondNorm (unitaryChannel (NormedSpace.exp ((Complex.I * (s : ℂ)) • A))) :=
            diamondNorm_mul_le _ _
        _ ≤ (4 * ‖A‖ ^ 2) * 1 :=
            mul_le_mul hAd2
              (diamondNorm_unitaryChannel_le_one (exp_I_smul_mem_unitaryGroup hA s))
              (diamondNorm_nonneg _) (by positivity)
        _ = 4 * ‖A‖ ^ 2 := mul_one _
    calc (tensorId (Fin k) (adOp A ^ 2 * NormedSpace.exp (s • adOp A)) X).traceNorm
        ≤ diamondNorm (adOp A ^ 2 * NormedSpace.exp (s • adOp A)) * X.traceNorm :=
          traceNorm_tensorId_le_diamondNorm_mul _ k X
      _ ≤ (4 * ‖A‖ ^ 2) * X.traceNorm :=
          mul_le_mul_of_nonneg_right hprod (Matrix.traceNorm_nonneg X)
  have hbound_cont : Continuous (fun s : ℝ => |-α - s| * (4 * ‖A‖ ^ 2 * X.traceNorm)) := by
    fun_prop
  rcases le_total 0 (-α) with hα | hα
  · refine (traceNorm_intervalIntegral_le hα _ hF_cont).trans ?_
    have hmono := intervalIntegral.integral_mono_on hα
      ((continuous_traceNorm.comp hF_cont).intervalIntegrable (μ := MeasureTheory.volume) 0 (-α))
      (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (-α))
      (fun s _ => hpt s)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_mul_const]
    have heq : ∫ s in (0 : ℝ)..(-α), |-α - s| = ∫ s in (0 : ℝ)..(-α), (-α - s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hα] at hs
      exact abs_of_nonneg (sub_nonneg.mpr hs.2)
    rw [heq, intervalIntegral.integral_comp_sub_left (fun u => u) (-α)]
    simp only [sub_self, sub_zero, integral_id]
    ring
  · rw [intervalIntegral.integral_symm, Matrix.traceNorm_neg]
    refine (traceNorm_intervalIntegral_le hα _ hF_cont).trans ?_
    have hmono := intervalIntegral.integral_mono_on hα
      ((continuous_traceNorm.comp hF_cont).intervalIntegrable (μ := MeasureTheory.volume) (-α) 0)
      (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) (-α) 0)
      (fun s _ => hpt s)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_mul_const]
    have heq : ∫ s in (-α)..(0 : ℝ), |-α - s| = ∫ s in (-α)..(0 : ℝ), (s - (-α)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hα] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
    rw [heq, intervalIntegral.integral_comp_sub_right (fun u => u) (-α)]
    simp only [sub_self, zero_sub, neg_neg, integral_id]
    ring

/-- QDRIFT diamond-distance bound (Section 2.2, line 246; Appendix E, Eq. 698):
`‖ℳ_{t/N}^N - 𝒰_t‖_◇ ≤ 4 λ^2 t^2 / N`. -/
theorem qdrift_diamondDistance_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    diamondNorm (qdriftChannel h H (t / (N : ℝ)) ^ N - targetUnitaryChannel h H t) ≤
      4 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) := by
  set Δt : ℝ := t / (N : ℝ)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hH_herm := totalHamiltonian_isHermitian h hH
  have hH_norm := l2_opNorm_totalHamiltonian_le hh hnorm
  -- Step 1: `𝒰_{Δt}^N = 𝒰_t`.
  have hUN : targetUnitaryChannel h H Δt ^ N = targetUnitaryChannel h H t := by
    rw [targetUnitaryChannel_eq_exp_adOp h hH Δt, targetUnitaryChannel_eq_exp_adOp h hH t,
      ← clm_exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [Δt]; field_simp [hNne]
  -- Step 2: Telescoping `‖ℳ_{Δt}^N - 𝒰_t‖_◇ ≤ N ‖ℳ_{Δt} - 𝒰_{Δt}‖_◇`.
  have hM_le : diamondNorm (qdriftChannel h H Δt) ≤ 1 :=
    diamondNorm_qdriftChannel_le_one hh hlam hH Δt
  have hU_le : diamondNorm (targetUnitaryChannel h H Δt) ≤ 1 :=
    diamondNorm_unitaryChannel_le_one (exp_neg_I_smul_mem_unitaryGroup hH_herm Δt)
  have htele : diamondNorm (qdriftChannel h H Δt ^ N - targetUnitaryChannel h H t) ≤
      (N : ℝ) * diamondNorm (qdriftChannel h H Δt - targetUnitaryChannel h H Δt) := by
    rw [← hUN]
    exact diamondNorm_pow_sub_pow_le_mul hM_le hU_le N
  -- Step 3: Cancel orders 0 and 1 between `ℳ_{Δt}` and `𝒰_{Δt}`.
  let V2 : α → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := fun j =>
    NormedSpace.exp ((-(totalWeight h * Δt)) • adOp (H j)) -
      ((1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) + (-(totalWeight h * Δt)) • adOp (H j))
  let U2 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    NormedSpace.exp ((-Δt) • adOp (totalHamiltonian h H)) -
      ((1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) + (-Δt) • adOp (totalHamiltonian h H))
  have hstep_decomp :
      qdriftChannel h H Δt - targetUnitaryChannel h H Δt =
        (∑ j : α, (prob h j : ℂ) • V2 j) - U2 := by
    rw [qdriftChannel_eq_sum_exp_adOp h hH Δt, targetUnitaryChannel_eq_exp_adOp h hH Δt]
    have hsum_p : (∑ j : α, (prob h j : ℂ)) = 1 := by exact_mod_cast sum_prob hlam
    have hlin : ∑ j : α, (prob h j : ℂ) • ((-(totalWeight h * Δt)) • adOp (H j)) =
        (-Δt) • adOp (totalHamiltonian h H) := by
      ext X r c
      simp only [sum_apply, smul_apply, adOp_apply, totalHamiltonian_eq_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Complex.real_smul]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : (totalWeight h : ℂ) * (prob h j : ℂ) = (h j : ℂ) := by
        exact_mod_cast totalWeight_mul_prob hlam j
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      calc (prob h j : ℂ) *
            ((-(totalWeight h * Δt) : ℝ) * (Complex.I * ((H j * X) r c - (X * H j) r c)))
          = (-Δt : ℝ) * (Complex.I * (((totalWeight h : ℂ) * (prob h j : ℂ)) * (H j * X) r c -
              ((totalWeight h : ℂ) * (prob h j : ℂ)) * (X * H j) r c)) := by push_cast; ring
        _ = _ := by rw [hmul]
    simp only [V2, U2, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_smul, hsum_p, one_smul, hlin]
    abel
  have hstep_bd : diamondNorm (qdriftChannel h H Δt - targetUnitaryChannel h H Δt) ≤
      4 * totalWeight h ^ 2 * Δt ^ 2 := by
    rw [hstep_decomp, sub_eq_add_neg]
    have hneg : diamondNorm (-U2) ≤ diamondNorm U2 := by
      have : -U2 = (-1 : ℂ) • U2 := by simp
      rw [this]
      simpa using diamondNorm_smul_le (-1 : ℂ) U2
    have hV2_bd :
        diamondNorm (∑ j : α, (prob h j : ℂ) • V2 j) ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 := by
      refine (diamondNorm_sum_le _ _).trans ?_
      calc ∑ j : α, diamondNorm ((prob h j : ℂ) • V2 j)
          ≤ ∑ j : α, prob h j * (2 * totalWeight h ^ 2 * Δt ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc diamondNorm ((prob h j : ℂ) • V2 j)
                ≤ ‖(prob h j : ℂ)‖ * diamondNorm (V2 j) := diamondNorm_smul_le _ _
              _ ≤ prob h j * (2 * (totalWeight h * Δt) ^ 2 * ‖H j‖ ^ 2) := by
                  rw [Complex.norm_real, Real.norm_of_nonneg (prob_nonneg hh j)]
                  exact mul_le_mul_of_nonneg_left
                    (diamondNorm_exp_neg_adOp_remainder_le (hH j) (totalWeight h * Δt))
                    (prob_nonneg hh j)
              _ ≤ prob h j * (2 * totalWeight h ^ 2 * Δt ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hh j)
                  have h1 : ‖H j‖ ^ 2 ≤ 1 := by
                    simpa using pow_le_pow_left₀ (norm_nonneg _) (hnorm j) 2
                  nlinarith [sq_nonneg (totalWeight h * Δt)]
        _ = (∑ j : α, prob h j) * (2 * totalWeight h ^ 2 * Δt ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = 2 * totalWeight h ^ 2 * Δt ^ 2 := by rw [sum_prob hlam, one_mul]
    have hU2_bd : diamondNorm U2 ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 := by
      calc diamondNorm U2 ≤ 2 * Δt ^ 2 * ‖totalHamiltonian h H‖ ^ 2 :=
            diamondNorm_exp_neg_adOp_remainder_le hH_herm Δt
        _ ≤ 2 * Δt ^ 2 * totalWeight h ^ 2 := by gcongr
        _ = 2 * totalWeight h ^ 2 * Δt ^ 2 := by ring
    calc diamondNorm ((∑ j : α, (prob h j : ℂ) • V2 j) + -U2)
        ≤ diamondNorm (∑ j : α, (prob h j : ℂ) • V2 j) + diamondNorm (-U2) :=
          diamondNorm_add_le _ _
      _ ≤ 2 * totalWeight h ^ 2 * Δt ^ 2 + 2 * totalWeight h ^ 2 * Δt ^ 2 := by linarith
      _ = 4 * totalWeight h ^ 2 * Δt ^ 2 := by ring
  calc diamondNorm (qdriftChannel h H Δt ^ N - targetUnitaryChannel h H t)
      ≤ (N : ℝ) * diamondNorm (qdriftChannel h H Δt - targetUnitaryChannel h H Δt) := htele
    _ ≤ (N : ℝ) * (4 * totalWeight h ^ 2 * Δt ^ 2) := by gcongr
    _ = 4 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ) := by simp only [Δt]; field_simp [hNne]

/-- Convergence of repeated QDRIFT channel to the target unitary channel in diamond norm. -/
theorem tendsto_qdrift_diamondDistance {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => diamondNorm (qdriftChannel h H (t / (N : ℝ)) ^ N - targetUnitaryChannel h H t))
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ => 4 * totalWeight h ^ 2 * t ^ 2 / (N : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    rw [Real.norm_of_nonneg (diamondNorm_nonneg _)]
    exact qdrift_diamondDistance_le hh hlam hH hnorm t hN
  · have hlim : Filter.Tendsto (fun N : ℕ => 4 * totalWeight h ^ 2 * t ^ 2 * ((N : ℝ)⁻¹))
        Filter.atTop (𝓝 (4 * totalWeight h ^ 2 * t ^ 2 * 0)) :=
      (tendsto_const_nhds (x := 4 * totalWeight h ^ 2 * t ^ 2)).mul
        tendsto_inv_atTop_nhds_zero_nat
    rw [mul_zero] at hlim
    simpa [div_eq_mul_inv] using hlim

end Papers.arxiv_2405_13589
