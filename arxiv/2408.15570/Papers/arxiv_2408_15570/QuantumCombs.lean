module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.QuantumCombDefs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Comb-to-Tree Realization and Sequential Compactness of Quantum Computation Trees

Section 5 (`Proof_continuity.tex:190–204`) of Daiki Suruga, *Direct sum theorems beyond query
complexity* (`arXiv:2408.15570v1`):

## Main results

* `exists_limit_quantumTree`: given any sequence of classical-output quantum trees
  `ts : ℕ → QuantumTree Unit QIn QOut HOut (Fin mOut) 1` (`[Subsingleton HOut]`) of uniformly
  bounded query depth `(ts n).queryDepth ≤ rem`, there exists a subsequence `φ : ℕ → ℕ`
  (`StrictMono φ`) and a limit tree `tLim` (`tLim.queryDepth ≤ rem`) such that both `expectedCost`
  and `errorProb` along `ts (φ n)` converge to those of `tLim` for every CPTP oracle `Φ` and
  acceptance profile `bad`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker MatrixOrder NNReal

universe v v' z

/-! ### Comb-to-Tree Realization (`combToTree`) -/

private noncomputable def psdPinvSqrt {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) : Matrix P P ℂ :=
  let U : Matrix P P ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ)
  let ev := hM.isHermitian.eigenvalues
  U * Matrix.diagonal (fun i ↦ if ev i = 0 then 0 else ((Real.sqrt (ev i))⁻¹ : ℂ)) * Uᴴ

private noncomputable def psdProj {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) : Matrix P P ℂ :=
  let U : Matrix P P ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ)
  let ev := hM.isHermitian.eigenvalues
  U * Matrix.diagonal (fun i ↦ if ev i = 0 then 0 else (1 : ℂ)) * Uᴴ

private theorem cfc_sqrt_eq_spectral {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M =
      (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (hM.isHermitian.eigenvalues i) : ℂ)) *
        (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ)ᴴ := by
  let U : Matrix P P ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ)
  let D : Matrix P P ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (hM.isHermitian.eigenvalues i) : ℂ)
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  have hDh : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hpsd : (U * D * Uᴴ).PosSemidef := by
    let SD : Matrix P P ℂ :=
      Matrix.diagonal fun i ↦ (Real.sqrt (Real.sqrt (hM.isHermitian.eigenvalues i)) : ℂ)
    have hSDh : SDᴴ = SD := by
      ext i j
      by_cases h : i = j
      · subst h; simp [SD]
      · simp [SD, h, Ne.symm h]
    have hSD2 : SD * SD = D := by
      ext i j
      simp only [SD, D, diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      · simp [h]
    have heq : (SD * Uᴴ)ᴴ * (SD * Uᴴ) = U * D * Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hSDh]
      calc U * SD * (SD * Uᴴ) = U * (SD * SD) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * D * Uᴴ := by rw [hSD2]
    rw [← heq]
    exact posSemidef_conjTranspose_mul_self _
  have hsq : (U * D * Uᴴ) ^ 2 = (CFC.sqrt M) ^ 2 := by
    rw [sq, sq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
    have hD2 : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
      ext i j
      simp only [D, diagonal_mul_diagonal, Matrix.diagonal_apply, Function.comp_apply]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
        rfl
      · simp [h]
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = M := by
          rw [hD2]
          conv_rhs => rw [hM.isHermitian.spectral_theorem]
          simp [Unitary.conjStarAlgAut_apply, U, star_eq_conjTranspose, Matrix.mul_assoc]
  exact ((CFC.sq_eq_sq_iff (U * D * Uᴴ) (CFC.sqrt M) hpsd.nonneg (CFC.sqrt_nonneg M)).mp hsq).symm

private theorem transpose_hermitian {P : Type*} {A : Matrix P P ℂ} (hA : Aᴴ = A) :
    (Aᵀ)ᴴ = Aᵀ := by
  ext i j
  simpa [conjTranspose_apply, transpose_apply] using congrFun (congrFun hA j) i

private theorem psdPinvSqrt_hermitian {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) : (psdPinvSqrt hM)ᴴ = psdPinvSqrt hM := by
  have hd : (Matrix.diagonal fun i ↦ if hM.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else ((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℂ))ᴴ =
      Matrix.diagonal fun i ↦ if hM.isHermitian.eigenvalues i = 0 then (0 : ℂ)
        else ((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp; split_ifs <;> simp
    · simp [h, Ne.symm h]
  simp [psdPinvSqrt, conjTranspose_mul, hd, Matrix.mul_assoc]

private theorem psdProj_hermitian {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) : (psdProj hM)ᴴ = psdProj hM := by
  have hd : (Matrix.diagonal fun i ↦ if hM.isHermitian.eigenvalues i = 0 then (0 : ℂ) else 1)ᴴ =
      Matrix.diagonal fun i ↦ if hM.isHermitian.eigenvalues i = 0 then (0 : ℂ) else 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp [psdProj, conjTranspose_mul, hd, Matrix.mul_assoc]

private theorem psd_spectral_identities {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℂ} (hM : M.PosSemidef) :
    psdPinvSqrt hM * CFC.sqrt M = psdProj hM ∧
      CFC.sqrt M * psdPinvSqrt hM = psdProj hM ∧
      psdPinvSqrt hM * M * psdPinvSqrt hM = psdProj hM ∧
      (1 - psdProj hM) * CFC.sqrt M = 0 ∧
      CFC.sqrt M * (1 - psdProj hM) = 0 ∧
      (1 - psdProj hM) * (1 - psdProj hM) = 1 - psdProj hM ∧
      (1 - psdProj hM) * M * (1 - psdProj hM) = 0 := by
  let U : Matrix P P ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix P P ℂ)
  let ev := hM.isHermitian.eigenvalues
  let Pdiag : Matrix P P ℂ := Matrix.diagonal fun i ↦ if ev i = 0 then 0 else (1 : ℂ)
  let Sdiag : Matrix P P ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i) : ℂ)
  let Idiag : Matrix P P ℂ :=
    Matrix.diagonal fun i ↦ if ev i = 0 then 0 else ((Real.sqrt (ev i))⁻¹ : ℂ)
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  have hconj_mul : ∀ A B : Matrix P P ℂ, (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ :=
    fun A B ↦ by
      calc (U * A * Uᴴ) * (U * B * Uᴴ)
          = U * (A * (Uᴴ * U) * B) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (A * B) * Uᴴ := by rw [hU2, Matrix.mul_one]
  have hsqrt_ne : ∀ i, ev i ≠ 0 → (Real.sqrt (ev i) : ℂ) ≠ 0 := fun i hi ↦ by
    exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hM.eigenvalues_nonneg i) hi.symm)).ne'
  have hproj_idem : psdProj hM * psdProj hM = psdProj hM := by
    change (U * Pdiag * Uᴴ) * (U * Pdiag * Uᴴ) = U * Pdiag * Uᴴ
    rw [hconj_mul]
    congr 2
    ext i j
    simp only [Pdiag, diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]
  have h1 : psdPinvSqrt hM * CFC.sqrt M = psdProj hM := by
    rw [cfc_sqrt_eq_spectral hM]
    change (U * Idiag * Uᴴ) * (U * Sdiag * Uᴴ) = U * Pdiag * Uᴴ
    rw [hconj_mul]
    congr 2
    ext i j
    simp only [Idiag, Sdiag, Pdiag, diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases h : ev i = 0
      · simp [h]
      · simp [h, inv_mul_cancel₀ (hsqrt_ne i h)]
    · simp [hij]
  have h2 : CFC.sqrt M * psdPinvSqrt hM = psdProj hM := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq,
      psdPinvSqrt_hermitian, psdProj_hermitian] at this
  have h3 : psdPinvSqrt hM * M * psdPinvSqrt hM = psdProj hM := by
    have hfac : (psdPinvSqrt hM * CFC.sqrt M) * (CFC.sqrt M * psdPinvSqrt hM) =
        psdPinvSqrt hM * M * psdPinvSqrt hM := by
      calc (psdPinvSqrt hM * CFC.sqrt M) * (CFC.sqrt M * psdPinvSqrt hM)
          = psdPinvSqrt hM * (CFC.sqrt M * CFC.sqrt M) * psdPinvSqrt hM := by
            simp only [Matrix.mul_assoc]
        _ = psdPinvSqrt hM * M * psdPinvSqrt hM := by
            rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]
    rw [← hfac, h1, h2, hproj_idem]
  have h4 : (1 - psdProj hM) * CFC.sqrt M = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    have hself : psdProj hM * CFC.sqrt M = CFC.sqrt M := by
      rw [cfc_sqrt_eq_spectral hM]
      change (U * Pdiag * Uᴴ) * (U * Sdiag * Uᴴ) = U * Sdiag * Uᴴ
      rw [hconj_mul]
      congr 2
      ext i j
      simp only [Pdiag, Sdiag, diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases h : ev i = 0 <;> simp [h]
      · simp [hij]
    rw [hself, sub_self]
  have h5 : CFC.sqrt M * (1 - psdProj hM) = 0 := by
    have := congrArg conjTranspose h4
    rwa [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, psdProj_hermitian,
      (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq, conjTranspose_zero] at this
  have h6 : (1 - psdProj hM) * (1 - psdProj hM) = 1 - psdProj hM := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hproj_idem, sub_self,
      sub_zero]
  have h7 : (1 - psdProj hM) * M * (1 - psdProj hM) = 0 := by
    have hfac : ((1 - psdProj hM) * CFC.sqrt M) * (CFC.sqrt M * (1 - psdProj hM)) =
        (1 - psdProj hM) * M * (1 - psdProj hM) := by
      calc ((1 - psdProj hM) * CFC.sqrt M) * (CFC.sqrt M * (1 - psdProj hM))
          = (1 - psdProj hM) * (CFC.sqrt M * CFC.sqrt M) * (1 - psdProj hM) := by
            simp only [Matrix.mul_assoc]
        _ = (1 - psdProj hM) * M * (1 - psdProj hM) := by
            rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]
    rw [← hfac, h4, Matrix.zero_mul]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

attribute [irreducible] psdPinvSqrt psdProj

private theorem psdProj_mul_sqrt_eq_of_le {P : Type*} [Fintype P] [DecidableEq P]
    {M A : Matrix P P ℂ} (hM : M.PosSemidef) (hA : A.PosSemidef) (hMA : (M - A).PosSemidef) :
    psdProj hM * CFC.sqrt A = CFC.sqrt A ∧ psdProj hM * A * psdProj hM = A := by
  let Q := 1 - psdProj hM
  have hQh : Qᴴ = Q := by simp [Q, conjTranspose_sub, psdProj_hermitian]
  have hQM0 : Q * M * Q = 0 := (psd_spectral_identities hM).2.2.2.2.2.2
  have hQA_psd : (Q * A * Q).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same Q
    rwa [hQh] at h
  have hQMA_psd : (Q * (M - A) * Q).PosSemidef := by
    have h := hMA.mul_mul_conjTranspose_same Q
    rwa [hQh] at h
  have hsum : Q * (M - A) * Q + Q * A * Q = 0 := by
    calc Q * (M - A) * Q + Q * A * Q = Q * (M - A + A) * Q := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = Q * M * Q := by rw [sub_add_cancel]
      _ = 0 := hQM0
  have htr0 : (Q * A * Q).trace.re = 0 := by
    have h1 := posSemidef_trace_re_nonneg hQA_psd
    have h2 := posSemidef_trace_re_nonneg hQMA_psd
    have h3 : (Q * (M - A) * Q + Q * A * Q).trace.re = 0 := by rw [hsum]; simp
    rw [Matrix.trace_add, Complex.add_re] at h3
    linarith
  have hQA0 : Q * A * Q = 0 := (posSemidef_trace_re_eq_zero_iff hQA_psd).mp htr0
  have hQS0 : Q * CFC.sqrt A = 0 := by
    have hmul : (Q * CFC.sqrt A) * (Q * CFC.sqrt A)ᴴ = 0 := by
      rw [conjTranspose_mul, (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, hQh]
      calc Q * CFC.sqrt A * (CFC.sqrt A * Q)
          = Q * (CFC.sqrt A * CFC.sqrt A) * Q := by simp only [Matrix.mul_assoc]
        _ = Q * A * Q := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
        _ = 0 := hQA0
    have htr' : ((Q * CFC.sqrt A)ᴴ * (Q * CFC.sqrt A)).trace = 0 := by
      rw [Matrix.trace_mul_comm, hmul, Matrix.trace_zero]
    exact conjTranspose_mul_self_eq_zero.mp
      ((posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp htr')
  have hp1 : psdProj hM * CFC.sqrt A = CFC.sqrt A :=
    (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQS0)).symm
  refine ⟨hp1, ?_⟩
  have hpA : psdProj hM * A = A := by
    have hsqA : (psdProj hM * CFC.sqrt A) * CFC.sqrt A = psdProj hM * A := by
      rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [← hsqA, hp1, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  calc psdProj hM * A * psdProj hM = A * psdProj hM := by rw [hpA]
    _ = (psdProj hM * A)ᴴ := by
        rw [conjTranspose_mul, hA.isHermitian.eq, psdProj_hermitian]
    _ = A := by rw [hpA, hA.isHermitian.eq]

private theorem psdProj_kronecker_mul_sqrt_prep_eq {P QIn : Type*}
    [Fintype P] [DecidableEq P] [Fintype QIn] [DecidableEq QIn]
    {M go : Matrix P P ℂ} {prep : Matrix (P × QIn) (P × QIn) ℂ}
    (hM : M.PosSemidef) (hgo : go.PosSemidef) (hprep : prep.PosSemidef)
    (hpt : Cslib.Quantum.partialTraceRight prep = go) (hMgo : (M - go).PosSemidef) :
    (psdProj hM ⊗ₖ (1 : Matrix QIn QIn ℂ)) * CFC.sqrt prep = CFC.sqrt prep := by
  let Q := 1 - psdProj hM
  have hQh : Qᴴ = Q := by simp [Q, conjTranspose_sub, psdProj_hermitian]
  let Qin : Matrix (P × QIn) (P × QIn) ℂ := Q ⊗ₖ (1 : Matrix QIn QIn ℂ)
  have hQinh : Qinᴴ = Qin := by simp [Qin, conjTranspose_kronecker, hQh]
  have hQp_psd : (Qin * prep * Qin).PosSemidef := by
    have h := hprep.mul_mul_conjTranspose_same Qin
    rwa [hQinh] at h
  have hgo_eq := (psdProj_mul_sqrt_eq_of_le hM hgo hMgo).2
  have hQgo0 : Q * go * Q = 0 := by
    have h1 : Q * psdProj hM = 0 := by
      rw [← (psd_spectral_identities hM).2.1, ← Matrix.mul_assoc,
        (psd_spectral_identities hM).2.2.2.1, Matrix.zero_mul]
    rw [← hgo_eq]
    calc Q * (psdProj hM * go * psdProj hM) * Q
        = (Q * psdProj hM) * go * psdProj hM * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hpt_Qp : Cslib.Quantum.partialTraceRight (Qin * prep * Qin) = Q * go * Q := by
    ext p₁ p₂
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, Qin,
      kroneckerMap_apply, Matrix.one_apply]
    have hinner : ∀ x : QIn,
        (∑ p' : P, ∑ x₂ : QIn, (∑ p'' : P, ∑ x₁ : QIn,
            Q p₁ p'' * (if x = x₁ then 1 else 0) * prep (p'', x₁) (p', x₂)) *
          (Q p' p₂ * (if x₂ = x then 1 else 0))) =
        ∑ p' : P, (∑ p'' : P, Q p₁ p'' * prep (p'', x) (p', x)) * Q p' p₂ := fun x ↦ by
      refine sum_congr rfl fun p' _ ↦ ?_
      rw [sum_eq_single x (fun x₂ _ hx₂ ↦ by simp [hx₂]) (by simp)]
      simp only [↓reduceIte, mul_one]
      congr 1
      refine sum_congr rfl fun p'' _ ↦ ?_
      rw [sum_eq_single x (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁]) (by simp)]
      simp
    simp_rw [hinner]
    rw [sum_comm]
    refine sum_congr rfl fun p' _ ↦ ?_
    rw [← sum_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun p'' _ ↦ ?_
    rw [← mul_sum, ← hpt, Cslib.Quantum.partialTraceRight_apply]
  have htr0 : (Qin * prep * Qin).trace = 0 := by
    rw [← Cslib.Quantum.trace_partialTraceRight, hpt_Qp, hQgo0, Matrix.trace_zero]
  have hQp0 : Qin * prep * Qin = 0 := hQp_psd.trace_eq_zero_iff.mp htr0
  have hQS0 : Qin * CFC.sqrt prep = 0 := by
    have hmul : (Qin * CFC.sqrt prep) * (Qin * CFC.sqrt prep)ᴴ = 0 := by
      rw [conjTranspose_mul, (CFC.sqrt_nonneg prep).posSemidef.isHermitian.eq, hQinh]
      calc Qin * CFC.sqrt prep * (CFC.sqrt prep * Qin)
          = Qin * (CFC.sqrt prep * CFC.sqrt prep) * Qin := by simp only [Matrix.mul_assoc]
        _ = Qin * prep * Qin := by rw [CFC.sqrt_mul_sqrt_self prep hprep.nonneg]
        _ = 0 := hQp0
    have htr' : ((Qin * CFC.sqrt prep)ᴴ * (Qin * CFC.sqrt prep)).trace = 0 := by
      rw [Matrix.trace_mul_comm, hmul, Matrix.trace_zero]
    exact conjTranspose_mul_self_eq_zero.mp
      ((posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp htr')
  have hsub : (1 : Matrix (P × QIn) (P × QIn) ℂ) - psdProj hM ⊗ₖ (1 : Matrix QIn QIn ℂ) = Qin := by
    ext ⟨p₁, x₁⟩ ⟨p₂, x₂⟩
    simp only [Matrix.sub_apply, Qin, Q, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₁ = x₂ <;> by_cases hp : p₁ = p₂ <;> simp [hx, hp]
  rw [← hsub, Matrix.sub_mul, Matrix.one_mul] at hQS0
  exact (sub_eq_zero.mp hQS0).symm

private def singleOutcomeCP {α β : Type*} {anc : ℕ}
    (eIn : α ≃ Fin anc) (K : Matrix β α ℂ) : QuantumCPMap (Fin anc) β where
  rank := 1
  kraus _ := K.submatrix id eIn.symm

private theorem dualOne_singleOutcomeCP {α β : Type*} [Fintype β] {anc : ℕ}
    (eIn : α ≃ Fin anc) (K : Matrix β α ℂ) :
    (singleOutcomeCP eIn K).dualOne = Matrix.reindex eIn eIn (Kᴴ * K) := by
  rw [QuantumCPMap.dualOne_eq_sum]
  change ∑ _ : Fin 1, (K.submatrix id eIn.symm)ᴴ * K.submatrix id eIn.symm = _
  rw [Finset.univ_unique, sum_singleton]
  ext j₁ j₂
  simp [Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem apply_singleOutcomeCP_reindex {α β : Type*} [Fintype α] {anc : ℕ}
    (eIn : α ≃ Fin anc) (K : Matrix β α ℂ) (X : Matrix α α ℂ) :
    (singleOutcomeCP eIn K).apply (Matrix.reindex eIn eIn X) = K * X * Kᴴ := by
  rw [QuantumCPMap.apply_eq_sum]
  change ∑ _ : Fin 1, K.submatrix id eIn.symm * Matrix.reindex eIn eIn X *
    (K.submatrix id eIn.symm)ᴴ = _
  rw [Finset.univ_unique, sum_singleton]
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.reindex_apply,
    conjTranspose_apply]
  rw [← Equiv.sum_comp eIn]
  refine sum_congr rfl fun a₂ _ ↦ ?_
  rw [← Equiv.sum_comp eIn]
  simp

private noncomputable def effectToHOutCP {P HOut : Type*} [Fintype P] [DecidableEq HOut]
    (h₀ : HOut) {anc : ℕ} (eP : P ≃ Fin anc) (L : Matrix P P ℂ) :
    QuantumCPMap (Fin anc) HOut where
  rank := Fintype.card P
  kraus r := Matrix.of fun h j ↦
    if h = h₀ then L ((Fintype.equivFin P).symm r) (eP.symm j) else 0

private theorem dualOne_effectToHOutCP {P HOut : Type*} [Fintype P]
    [Fintype HOut] [DecidableEq HOut]
    (h₀ : HOut) {anc : ℕ} (eP : P ≃ Fin anc) (L : Matrix P P ℂ) :
    (effectToHOutCP h₀ eP L).dualOne = Matrix.reindex eP eP (Lᴴ * L) := by
  ext j₁ j₂
  simp only [QuantumCPMap.dualOne_eq_sum, effectToHOutCP, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin P).symm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_eq_single h₀ (fun h _ hh ↦ by simp [hh]) (by simp)]
  simp

private theorem trace_apply_effectToHOutCP {P HOut : Type*} [Fintype P]
    [Fintype HOut] [DecidableEq HOut]
    (h₀ : HOut) {anc : ℕ} (eP : P ≃ Fin anc) (L X : Matrix P P ℂ) :
    ((effectToHOutCP h₀ eP L).apply (Matrix.reindex eP eP X)).trace = (L * X * Lᴴ).trace := by
  rw [QuantumCPMap.trace_apply, dualOne_effectToHOutCP]
  have hmul : Matrix.reindex eP eP (Lᴴ * L) * Matrix.reindex eP eP X =
      Matrix.reindex eP eP ((Lᴴ * L) * X) := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eP]
    simp
  rw [hmul, trace_reindex_eq, Matrix.trace_mul_cycle L X Lᴴ]

private noncomputable def effectToInSpace {P QIn : Type*} [DecidableEq QIn]
    (x₀ : QIn) (L : Matrix P P ℂ) : Matrix ((P × QIn) × QIn) P ℂ :=
  Matrix.of fun q p ↦ if q.1.2 = x₀ ∧ q.2 = x₀ then L q.1.1 p else 0

private theorem conjTranspose_mul_effectToInSpace {P QIn : Type*}
    [Fintype P] [Fintype QIn] [DecidableEq QIn]
    (x₀ : QIn) (L : Matrix P P ℂ) :
    (effectToInSpace x₀ L)ᴴ * effectToInSpace x₀ L = Lᴴ * L := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, effectToInSpace,
    Matrix.of_apply]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_eq_single x₀ (fun x _ hx ↦ sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp),
    sum_eq_single x₀ (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

private theorem trace_effectToInSpace_conj {P QIn : Type*}
    [Fintype P] [Fintype QIn] [DecidableEq QIn]
    (x₀ : QIn) (L X : Matrix P P ℂ) :
    (effectToInSpace x₀ L * X * (effectToInSpace x₀ L)ᴴ).trace = (L * X * Lᴴ).trace := by
  rw [Matrix.trace_mul_cycle (effectToInSpace x₀ L) X, conjTranspose_mul_effectToInSpace,
    ← Matrix.trace_mul_cycle L X Lᴴ]

private noncomputable def ancState {P : Type*} [Fintype P] [DecidableEq P] {anc : ℕ}
    (eP : P ≃ Fin anc) (M G : Matrix P P ℂ) : Matrix (Fin anc) (Fin anc) ℂ :=
  Matrix.reindex eP eP ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ)

private theorem posSemidef_ancState {P : Type*} [Fintype P] [DecidableEq P] {anc : ℕ}
    (eP : P ≃ Fin anc) (M : Matrix P P ℂ) {G : Matrix P P ℂ} (hG : G.PosSemidef) :
    (ancState eP M G).PosSemidef := by
  refine posSemidef_reindex eP ?_
  have h1 := transpose_hermitian (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  simpa [h1] using hG.mul_mul_conjTranspose_same (CFC.sqrt M)ᵀ

private noncomputable def haltTreeOfComb {P QIn QOut HOut : Type*}
    [Fintype P] [DecidableEq P] [Fintype QIn] [Fintype QOut]
    [Fintype HOut] [Nonempty HOut] {mOut : ℕ} [NeZero mOut]
    {anc : ℕ} (eP : P ≃ Fin anc)
    {M : Matrix P P ℂ} (hM : M.PosSemidef)
    (haltNow : Fin mOut → Matrix P P ℂ)
    (hhalt : ∀ b, (haltNow b).PosSemidef)
    (hsum : ∑ b : Fin mOut, haltNow b = M) :
    QuantumTree Unit QIn QOut HOut (Fin mOut) anc := by
  let _ : DecidableEq HOut := Classical.decEq HOut
  let h₀ : HOut := Classical.arbitrary HOut
  let dflt : Fin mOut := ⟨0, NeZero.pos mOut⟩
  let eOut := Fintype.equivFin (Fin mOut ⊕ Unit)
  let L : Fin mOut ⊕ Unit → Matrix P P ℂ := fun s ↦
    match s with
    | Sum.inl b => (CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ
    | Sum.inr () => (1 - psdProj hM)ᵀ
  let op : Fin (Fintype.card (Fin mOut ⊕ Unit)) → QuantumCPMap (Fin anc) HOut :=
    fun k ↦ effectToHOutCP h₀ eP (L (eOut.symm k))
  let cout : Fin (Fintype.card (Fin mOut ⊕ Unit)) → Fin mOut := fun k ↦
    match eOut.symm k with
    | Sum.inl b => b
    | Sum.inr () => dflt
  refine .halt _ op ?_ cout
  change ∑ k, (op k).dualOne = 1
  simp_rw [op, dualOne_effectToHOutCP]
  ext j₁ j₂
  rw [Matrix.sum_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine (Equiv.sum_comp eOut.symm
    (fun s ↦ ((L s)ᴴ * L s) (eP.symm j₁) (eP.symm j₂))).trans ?_
  have hsumL : ∑ s : Fin mOut ⊕ Unit, (L s)ᴴ * L s = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique (α := Unit), sum_singleton]
    have hb_eq : ∀ b : Fin mOut, (L (Sum.inl b))ᴴ * L (Sum.inl b) =
        (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ := fun b ↦ by
      dsimp only [L]
      have hpinvT : ((psdPinvSqrt hM)ᵀ)ᴴ = (psdPinvSqrt hM)ᵀ :=
        transpose_hermitian (psdPinvSqrt_hermitian hM)
      rw [conjTranspose_mul,
        transpose_hermitian (CFC.sqrt_nonneg (haltNow b)).posSemidef.isHermitian.eq, hpinvT]
      calc (psdPinvSqrt hM)ᵀ * (CFC.sqrt (haltNow b))ᵀ *
            ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)
          = (psdPinvSqrt hM)ᵀ * ((CFC.sqrt (haltNow b) * CFC.sqrt (haltNow b))ᵀ) *
              (psdPinvSqrt hM)ᵀ := by simp only [Matrix.mul_assoc, transpose_mul]
        _ = (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ := by
            rw [CFC.sqrt_mul_sqrt_self (haltNow b) (hhalt b).nonneg]
            simp [transpose_mul, Matrix.mul_assoc]
    have hker_eq : (L (Sum.inr ()))ᴴ * L (Sum.inr ()) = (1 - psdProj hM)ᵀ := by
      dsimp only [L]
      have hQT : ((1 - psdProj hM)ᵀ)ᴴ = (1 - psdProj hM)ᵀ :=
        transpose_hermitian (by simp [conjTranspose_sub, psdProj_hermitian])
      rw [hQT, ← transpose_mul, (psd_spectral_identities hM).2.2.2.2.2.1]
    simp_rw [hb_eq, hker_eq]
    have htsum : (∑ b : Fin mOut, (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ) =
        (psdProj hM)ᵀ := by
      have : (∑ b : Fin mOut, psdPinvSqrt hM * haltNow b * psdPinvSqrt hM) = psdProj hM := by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, (psd_spectral_identities hM).2.2.1]
      rw [← this]
      ext p₁ p₂; simp only [Matrix.sum_apply, transpose_apply]
    rw [htsum, ← transpose_add, add_sub_cancel, transpose_one]
  have hent := congrFun (congrFun hsumL (eP.symm j₁)) (eP.symm j₂)
  simpa only [Matrix.sum_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using hent

private theorem haltTreeOfComb_spec {P QIn QOut HOut : Type*}
    [Fintype P] [DecidableEq P] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [Subsingleton HOut] [Nonempty HOut] {mOut : ℕ} [NeZero mOut]
    {anc : ℕ} (eP : P ≃ Fin anc)
    {M : Matrix P P ℂ} (hM : M.PosSemidef)
    (haltNow : Fin mOut → Matrix P P ℂ)
    (hhalt : ∀ b, (haltNow b).PosSemidef)
    (hsum : ∑ b : Fin mOut, haltNow b = M) :
    let t := haltTreeOfComb (QIn := QIn) (QOut := QOut) (HOut := HOut) eP hM haltNow hhalt hsum
    t.queryDepth = 0 ∧
      (∀ (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ),
        t.expectedCost (fun _ ↦ Φ) (ancState eP M G) = 0) ∧
      (∀ (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) (G : Matrix P P ℂ),
        G.PosSemidef →
        t.errorProb (fun _ ↦ Φ) {q | bad q.2 = false} (ancState eP M G) =
          ∑ b : Fin mOut, if bad b then pairMat G (haltNow b) else 0) := by
  let _ : DecidableEq HOut := Classical.decEq HOut
  refine ⟨rfl, fun _ _ ↦ by dsimp only [haltTreeOfComb]; exact QuantumTree.expectedCost_halt ..,
    fun Φ bad G hG ↦ ?_⟩
  let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
  let eOut := Fintype.equivFin (Fin mOut ⊕ Unit)
  dsimp only [haltTreeOfComb]
  rw [QuantumTree.errorProb_halt_subsingleton _ _ σ₀ _ _ _ _ (posSemidef_ancState eP M hG)]
  refine ((Fintype.equivFin (Fin mOut ⊕ Unit)).sum_comp _).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
    Finset.univ_unique (α := Unit), sum_singleton]
  have hker0 : (((effectToHOutCP (Classical.arbitrary HOut) eP (1 - psdProj hM)ᵀ).apply
      (ancState eP M G)).trace.re) = 0 := by
    have htr := trace_apply_effectToHOutCP (Classical.arbitrary HOut) eP (1 - psdProj hM)ᵀ
      ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ)
    change ((effectToHOutCP _ eP (1 - psdProj hM)ᵀ).apply
      (Matrix.reindex eP eP ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ))).trace.re = 0
    rw [htr]
    have hmul0 : (1 - psdProj hM)ᵀ * (CFC.sqrt M)ᵀ = 0 := by
      rw [← transpose_mul, (psd_spectral_identities hM).2.2.2.2.1, transpose_zero]
    have h0 : (1 - psdProj hM)ᵀ * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * ((1 - psdProj hM)ᵀ)ᴴ = 0 :=
      by rw [← Matrix.mul_assoc ((1 - psdProj hM)ᵀ), ← Matrix.mul_assoc ((1 - psdProj hM)ᵀ), hmul0,
        Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [h0]; simp
  have hker_ite : (if (σ₀, (⟨0, NeZero.pos mOut⟩ : Fin mOut)) ∈ {q | bad q.2 = false} then (0 : ℝ)
      else (((effectToHOutCP (Classical.arbitrary HOut) eP (1 - psdProj hM)ᵀ).apply
        (ancState eP M G)).trace.re)) = 0 := by
    rw [hker0]; split_ifs <;> rfl
  rw [hker_ite, add_zero]
  refine sum_congr rfl fun b _ ↦ ?_
  have hb_tr : (((effectToHOutCP (Classical.arbitrary HOut) eP
      ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)).apply (ancState eP M G)).trace.re) =
      pairMat G (haltNow b) := by
    have hMsub : (M - haltNow b).PosSemidef := by
      have : M - haltNow b = ∑ b' ∈ univ.erase b, haltNow b' := by
        rw [← hsum, ← add_sum_erase univ _ (mem_univ b), add_sub_cancel_left]
      rw [this]; exact posSemidef_sum _ fun b' _ ↦ hhalt b'
    have hdom := (psdProj_mul_sqrt_eq_of_le hM (hhalt b) hMsub).1
    have hLmul : ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) * (CFC.sqrt M)ᵀ =
        (CFC.sqrt (haltNow b))ᵀ := by
      rw [Matrix.mul_assoc, ← transpose_mul, (psd_spectral_identities hM).2.1, ← transpose_mul,
        hdom]
    have hRmul : (CFC.sqrt M)ᵀ * ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ =
        (CFC.sqrt (haltNow b))ᵀ := by
      have := congrArg conjTranspose hLmul
      rwa [conjTranspose_mul,
        transpose_hermitian (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq,
        transpose_hermitian (CFC.sqrt_nonneg (haltNow b)).posSemidef.isHermitian.eq] at this
    change ((effectToHOutCP _ eP _).apply (Matrix.reindex eP eP _)).trace.re = _
    rw [trace_apply_effectToHOutCP]
    have hmid : ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) *
        ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) *
        ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ =
        (CFC.sqrt (haltNow b))ᵀ * G * (CFC.sqrt (haltNow b))ᵀ := by
      calc _ = (((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) * (CFC.sqrt M)ᵀ) * G *
              ((CFC.sqrt M)ᵀ * ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt (haltNow b))ᵀ * G * (CFC.sqrt (haltNow b))ᵀ := by rw [hLmul, hRmul]
    rw [hmid, Matrix.trace_mul_cycle (CFC.sqrt (haltNow b))ᵀ G (CFC.sqrt (haltNow b))ᵀ,
      ← transpose_mul, CFC.sqrt_mul_sqrt_self (haltNow b) (hhalt b).nonneg,
      Matrix.trace_mul_comm (haltNow b)ᵀ G, ← pairMat_eq_trace_mul_transpose]
  rw [hb_tr]
  by_cases hb : bad b = true <;> simp [hb]

private noncomputable def eInStepEquiv (P QIn : Type*) [Fintype P] [Fintype QIn] :
    ((P × QIn) × QIn) ≃ Fin (Fintype.card (P × QIn) * Fintype.card QIn) :=
  (Equiv.prodCongr (Fintype.equivFin (P × QIn)) (Equiv.refl QIn)).trans
    (QuantumChannel.ancProdEquiv (Fintype.card (P × QIn)) QIn).symm

private noncomputable def eNextStepEquiv (P QIn QOut : Type*) [Fintype P] [Fintype QIn]
    [Fintype QOut] :
    ((P × QIn) × QOut) ≃ Fin (Fintype.card (P × QIn) * Fintype.card QOut) :=
  (Equiv.prodCongr (Fintype.equivFin (P × QIn)) (Equiv.refl QOut)).trans
    (QuantumChannel.ancProdEquiv (Fintype.card (P × QIn)) QOut).symm

private noncomputable def combToTree {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [DecidableEq QOut]
    [Fintype HOut] [Nonempty HOut] {mOut : ℕ} [NeZero mOut] :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P] [DecidableEq P] {anc : ℕ} (_ : P ≃ Fin anc)
      {M : Matrix P P ℂ} (_ : M.PosSemidef) (c : StopComb QIn QOut mOut rem P),
      c.IsValid M → QuantumTree Unit QIn QOut HOut (Fin mOut) anc
  | 0, _, _, _, _, eP, _, hM, .zero haltNow, hv =>
      haltTreeOfComb eP hM haltNow hv.1 hv.2
  | rem + 1, P, _, _, anc, eP, M, hM, .succ haltNow go prep child, hv => by
      have hhalt := hv.1
      have hgo := hv.2.1
      have hprep := hv.2.2.1
      have hsum := hv.2.2.2.1
      have hpt := hv.2.2.2.2.1
      have hchild := hv.2.2.2.2.2
      classical
      by_cases hPQ : Nonempty P ∧ Nonempty QIn
      · let x₀ : QIn := Classical.choice hPQ.2
        let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
        let dflt : Fin mOut := ⟨0, NeZero.pos mOut⟩
        let ancCall := Fintype.card (P × QIn)
        let ancIn := ancCall * Fintype.card QIn
        let eIn := eInStepEquiv P QIn
        let eNext := eNextStepEquiv P QIn QOut
        let hMnext : (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)).PosSemidef :=
          posSemidef_kronecker hprep Matrix.PosSemidef.one
        let childTree := combToTree (HOut := HOut) eNext hMnext child hchild
        let V : Matrix ((P × QIn) × QIn) P ℂ :=
          Matrix.of fun q p ↦ ∑ r : P, (CFC.sqrt prep) (r, q.2) q.1 * (psdPinvSqrt hM) p r
        let K : (Fin mOut ⊕ Bool) → Matrix ((P × QIn) × QIn) P ℂ := fun s ↦
          match s with
          | Sum.inl b => effectToInSpace x₀ ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)
          | Sum.inr false => effectToInSpace x₀ (1 - psdProj hM)ᵀ
          | Sum.inr true => V
        let eBr := Fintype.equivFin (Fin mOut ⊕ Bool)
        let op : Fin (Fintype.card (Fin mOut ⊕ Bool)) → QuantumCPMap (Fin anc) (Fin ancIn) :=
          fun k ↦ (singleOutcomeCP eP (K (eBr.symm k))).reindex (Equiv.refl _) eIn
        let nextFn : Fin (Fintype.card (Fin mOut ⊕ Bool)) →
            QuantumTree Unit QIn QOut HOut (Fin mOut) ancIn := fun k ↦
          match eBr.symm k with
          | Sum.inl b => QuantumTree.haltConst ancIn σ₀ b
          | Sum.inr false => QuantumTree.haltConst ancIn σ₀ dflt
          | Sum.inr true => .call ancCall () childTree
        refine .measure _ ancIn op ?_ nextFn
        change ∑ k, (op k).dualOne = 1
        simp_rw [op, QuantumCPMap.dualOne_reindex, reindex_refl_eq, dualOne_singleOutcomeCP]
        ext j₁ j₂
        rw [Matrix.sum_apply]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        refine (Equiv.sum_comp eBr.symm
          (fun s ↦ ((K s)ᴴ * K s) (eP.symm j₁) (eP.symm j₂))).trans ?_
        have hVdual : Vᴴ * V = (psdPinvSqrt hM * go * psdPinvSqrt hM)ᵀ := by
          ext p₁ p₂
          have hS_herm : ∀ a b, star ((CFC.sqrt prep) a b) = (CFC.sqrt prep) b a := fun a b ↦ by
            simpa [conjTranspose_apply] using
              congrFun (congrFun (CFC.sqrt_nonneg prep).posSemidef.isHermitian.eq b) a
          have hP_herm : ∀ a b, star ((psdPinvSqrt hM) a b) = (psdPinvSqrt hM) b a := fun a b ↦ by
            simpa [conjTranspose_apply] using congrFun (congrFun (psdPinvSqrt_hermitian hM) b) a
          conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [transpose_apply]
          dsimp only [V]
          simp only [conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', hS_herm, hP_herm]
          have hterm : ∀ (q₁ : P × QIn) (x : QIn),
              (∑ r₁ : P, (CFC.sqrt prep) q₁ (r₁, x) * (psdPinvSqrt hM) r₁ p₁) *
                (∑ r₂ : P, (CFC.sqrt prep) (r₂, x) q₁ * (psdPinvSqrt hM) p₂ r₂) =
              ∑ r₁ : P, ∑ r₂ : P,
                (psdPinvSqrt hM) r₁ p₁ * (psdPinvSqrt hM) p₂ r₂ *
                  ((CFC.sqrt prep) (r₂, x) q₁ * (CFC.sqrt prep) q₁ (r₁, x)) := fun q₁ x ↦ by
            simp_rw [sum_mul, mul_sum]
            exact sum_congr rfl fun r₁ _ ↦ sum_congr rfl fun r₂ _ ↦ by ring
          simp_rw [hterm]
          have hstep2 : ∀ (r₁ r₂ : P) (x : QIn),
              (∑ q₁ : P × QIn,
                (CFC.sqrt prep) (r₂, x) q₁ * (CFC.sqrt prep) q₁ (r₁, x)) =
              prep (r₂, x) (r₁, x) := fun r₁ r₂ x ↦ by
            simpa [Matrix.mul_apply] using
              congrFun (congrFun (CFC.sqrt_mul_sqrt_self prep hprep.nonneg) (r₂, x)) (r₁, x)
          calc (∑ q₁ : P × QIn, ∑ x : QIn, ∑ r₁ : P, ∑ r₂ : P,
                  (psdPinvSqrt hM) r₁ p₁ * (psdPinvSqrt hM) p₂ r₂ *
                    ((CFC.sqrt prep) (r₂, x) q₁ * (CFC.sqrt prep) q₁ (r₁, x)))
              = ∑ q₁ : P × QIn, ∑ x : QIn, ∑ r : P × P,
                  (psdPinvSqrt hM) r.1 p₁ * (psdPinvSqrt hM) p₂ r.2 *
                    ((CFC.sqrt prep) (r.2, x) q₁ * (CFC.sqrt prep) q₁ (r.1, x)) := by
                  simp only [Fintype.sum_prod_type]
            _ = ∑ q₁ : P × QIn, ∑ r : P × P, ∑ x : QIn,
                  (psdPinvSqrt hM) r.1 p₁ * (psdPinvSqrt hM) p₂ r.2 *
                    ((CFC.sqrt prep) (r.2, x) q₁ * (CFC.sqrt prep) q₁ (r.1, x)) :=
                  sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ r : P × P, ∑ q₁ : P × QIn, ∑ x : QIn,
                  (psdPinvSqrt hM) r.1 p₁ * (psdPinvSqrt hM) p₂ r.2 *
                    ((CFC.sqrt prep) (r.2, x) q₁ * (CFC.sqrt prep) q₁ (r.1, x)) := sum_comm
            _ = ∑ r : P × P, (psdPinvSqrt hM) r.1 p₁ * (psdPinvSqrt hM) p₂ r.2 *
                  ∑ x : QIn, ∑ q₁ : P × QIn,
                    (CFC.sqrt prep) (r.2, x) q₁ * (CFC.sqrt prep) q₁ (r.1, x) := by
                  refine sum_congr rfl fun r _ ↦ ?_
                  rw [sum_comm, mul_sum]
                  exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
            _ = ∑ r₁ : P, ∑ r₂ : P,
                  (psdPinvSqrt hM) r₁ p₁ * (psdPinvSqrt hM) p₂ r₂ * go r₂ r₁ := by
                  simp_rw [hstep2, ← hpt, Cslib.Quantum.partialTraceRight_apply]
                  rw [Fintype.sum_prod_type]
            _ = ((psdPinvSqrt hM * go * psdPinvSqrt hM) p₂ p₁) := by
                  simp only [Matrix.mul_apply, sum_mul]
                  exact sum_congr rfl fun r₁ _ ↦ sum_congr rfl fun r₂ _ ↦ by ring
        have hsumK : ∑ s : Fin mOut ⊕ Bool, (K s)ᴴ * K s = 1 := by
          rw [Fintype.sum_sum_type, Fintype.sum_bool]
          dsimp only [K]
          simp_rw [conjTranspose_mul_effectToInSpace, hVdual]
          have hb_eq : ∀ b : Fin mOut,
              ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ *
                ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) =
              (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ := fun b ↦ by
            have hpinvT : ((psdPinvSqrt hM)ᵀ)ᴴ = (psdPinvSqrt hM)ᵀ :=
              transpose_hermitian (psdPinvSqrt_hermitian hM)
            rw [conjTranspose_mul,
        transpose_hermitian (CFC.sqrt_nonneg (haltNow b)).posSemidef.isHermitian.eq, hpinvT]
            calc (psdPinvSqrt hM)ᵀ * (CFC.sqrt (haltNow b))ᵀ *
                  ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)
                = (psdPinvSqrt hM)ᵀ * ((CFC.sqrt (haltNow b) * CFC.sqrt (haltNow b))ᵀ) *
                    (psdPinvSqrt hM)ᵀ := by simp only [Matrix.mul_assoc, transpose_mul]
              _ = (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ := by
                  rw [CFC.sqrt_mul_sqrt_self (haltNow b) (hhalt b).nonneg]
                  simp [transpose_mul, Matrix.mul_assoc]
          have hker_eq : ((1 - psdProj hM)ᵀ)ᴴ * (1 - psdProj hM)ᵀ = (1 - psdProj hM)ᵀ := by
            have hQT : ((1 - psdProj hM)ᵀ)ᴴ = (1 - psdProj hM)ᵀ :=
              transpose_hermitian (by simp [conjTranspose_sub, psdProj_hermitian])
            rw [hQT, ← transpose_mul, (psd_spectral_identities hM).2.2.2.2.2.1]
          simp_rw [hb_eq, hker_eq]
          have htot : (∑ b : Fin mOut, (psdPinvSqrt hM * haltNow b * psdPinvSqrt hM)ᵀ) +
              (psdPinvSqrt hM * go * psdPinvSqrt hM)ᵀ = (psdProj hM)ᵀ := by
            have : (∑ b : Fin mOut, psdPinvSqrt hM * haltNow b * psdPinvSqrt hM) +
                psdPinvSqrt hM * go * psdPinvSqrt hM = psdProj hM := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add,
                add_comm _ go, hsum, (psd_spectral_identities hM).2.2.1]
            rw [← this, transpose_add]
            congr 1; ext p₁ p₂; simp only [Matrix.sum_apply, transpose_apply]
          rw [← add_assoc, htot, ← transpose_add, add_sub_cancel, transpose_one]
        have hent := congrFun (congrFun hsumK (eP.symm j₁)) (eP.symm j₂)
        simpa only [Matrix.sum_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using hent
      · have hgo0 : go = 0 := by
          rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hPQ
          rcases hPQ with hP | hQ
          · ext p₁; exact hP.elim p₁
          · rw [← hpt]; ext p₁ p₂; simp [Cslib.Quantum.partialTraceRight_apply]
        have hsum' : ∑ b : Fin mOut, haltNow b = M := by rwa [hgo0, zero_add] at hsum
        exact haltTreeOfComb eP hM haltNow hhalt hsum'

private theorem combToTree_spec {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [DecidableEq QOut]
    [Fintype HOut] [Subsingleton HOut] [Nonempty HOut] {mOut : ℕ} [NeZero mOut] :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P] [DecidableEq P] {anc : ℕ} (eP : P ≃ Fin anc)
      {M : Matrix P P ℂ} (hM : M.PosSemidef)
      (c : StopComb QIn QOut mOut rem P) (hc : c.IsValid M),
      let t := combToTree (HOut := HOut) eP hM c hc
      t.queryDepth ≤ rem ∧
        (∀ (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ),
          G.PosSemidef →
          t.expectedCost (fun _ ↦ Φ) (ancState eP M G) = c.combCost Φ G) ∧
        (∀ (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) (G : Matrix P P ℂ),
          G.PosSemidef →
          t.errorProb (fun _ ↦ Φ) {q | bad q.2 = false} (ancState eP M G) =
            c.combErr Φ bad G)
  | 0, _, _, _, _, eP, _, hM, .zero haltNow, hv => by
      obtain ⟨hd, hc, he⟩ := haltTreeOfComb_spec (QIn := QIn) (QOut := QOut) (HOut := HOut)
        eP hM haltNow hv.1 hv.2
      exact ⟨hd.le, fun Φ G _ ↦ hc Φ G, he⟩
  | rem + 1, P, _, _, anc, eP, M, hM, .succ haltNow go prep child, hv => by
      have hhalt := hv.1
      have hgo := hv.2.1
      have hprep := hv.2.2.1
      have hsum := hv.2.2.2.1
      have hpt := hv.2.2.2.2.1
      have hchild := hv.2.2.2.2.2
      classical
      by_cases hPQ : Nonempty P ∧ Nonempty QIn
      · have hMnext : (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)).PosSemidef :=
          posSemidef_kronecker hprep Matrix.PosSemidef.one
        obtain ⟨hd_c, hcost_c, herr_c⟩ := combToTree_spec (HOut := HOut)
          (eNextStepEquiv P QIn QOut) hMnext child hchild
        let x₀ : QIn := Classical.choice hPQ.2
        let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
        let dflt : Fin mOut := ⟨0, NeZero.pos mOut⟩
        let ancCall := Fintype.card (P × QIn)
        let ancIn := ancCall * Fintype.card QIn
        let eIn := eInStepEquiv P QIn
        let eNext := eNextStepEquiv P QIn QOut
        let V : Matrix ((P × QIn) × QIn) P ℂ :=
          Matrix.of fun q p ↦ ∑ r : P, (CFC.sqrt prep) (r, q.2) q.1 * (psdPinvSqrt hM) p r
        let eBr := Fintype.equivFin (Fin mOut ⊕ Bool)
        have hMgo : (M - go).PosSemidef := by
          have : M - go = ∑ b : Fin mOut, haltNow b := by rw [← hsum, add_sub_cancel_left]
          rw [this]; exact posSemidef_sum _ fun b _ ↦ hhalt b
        let Wp : Matrix ((P × QIn) × QIn) P ℂ :=
          Matrix.of fun q r ↦ (CFC.sqrt prep) (r, q.2) q.1
        have hVsqrt : V * (CFC.sqrt M)ᵀ = Wp := by
          ext ⟨⟨p', x'⟩, x⟩ r
          have hdom := psdProj_kronecker_mul_sqrt_prep_eq hM hgo hprep hpt hMgo
          have h1 := (psd_spectral_identities hM).2.1
          simp only [Matrix.mul_apply, V, Matrix.of_apply, transpose_apply, Wp]
          have hsum_r : (∑ p : P, (∑ q : P, (CFC.sqrt prep) (q, x) (p', x') *
              (psdPinvSqrt hM) p q) * (CFC.sqrt M) r p) =
              ∑ q : P, psdProj hM r q * (CFC.sqrt prep) (q, x) (p', x') := by
            calc (∑ p : P, (∑ q : P, (CFC.sqrt prep) (q, x) (p', x') *
                    (psdPinvSqrt hM) p q) * (CFC.sqrt M) r p)
                = ∑ p : P, ∑ q : P, (CFC.sqrt prep) (q, x) (p', x') *
                    (psdPinvSqrt hM) p q * (CFC.sqrt M) r p :=
                  sum_congr rfl fun p _ ↦ sum_mul _ _ _
              _ = ∑ q : P, ∑ p : P, (CFC.sqrt prep) (q, x) (p', x') *
                    (psdPinvSqrt hM) p q * (CFC.sqrt M) r p := sum_comm
              _ = ∑ q : P, (∑ p : P, (CFC.sqrt M) r p * (psdPinvSqrt hM) p q) *
                    (CFC.sqrt prep) (q, x) (p', x') :=
                  sum_congr rfl fun q _ ↦ by
                    rw [sum_mul]
                    exact sum_congr rfl fun p _ ↦ by ring
              _ = ∑ q : P, psdProj hM r q * (CFC.sqrt prep) (q, x) (p', x') :=
                  sum_congr rfl fun q _ ↦ congrArg (· * _)
                    (by simpa [Matrix.mul_apply] using congrFun (congrFun h1 r) q)
          rw [hsum_r]
          have hd_entry := congrFun (congrFun hdom (r, x)) (p', x')
          simpa [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
            using hd_entry
        have hVsqrt_adj : (CFC.sqrt M)ᵀ * Vᴴ = Wpᴴ := by
          have := congrArg conjTranspose hVsqrt
          rwa [conjTranspose_mul,
            transpose_hermitian (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq] at this
        have hVconj : ∀ G : Matrix P P ℂ,
            V * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Vᴴ = Wp * G * Wpᴴ := fun G ↦ by
          calc V * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Vᴴ
              = (V * (CFC.sqrt M)ᵀ) * G * ((CFC.sqrt M)ᵀ * Vᴴ) := by simp only [Matrix.mul_assoc]
            _ = Wp * G * Wpᴴ := by rw [hVsqrt, hVsqrt_adj]
        have hWp_dual : Wpᴴ * Wp = goᵀ := by
          ext r₁ r₂
          have hS_herm : ∀ a b, star ((CFC.sqrt prep) a b) = (CFC.sqrt prep) b a := fun a b ↦ by
            simpa [conjTranspose_apply] using
              congrFun (congrFun (CFC.sqrt_nonneg prep).posSemidef.isHermitian.eq b) a
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Wp,
            Matrix.of_apply, hS_herm, transpose_apply]
          have h1 : ∀ x : QIn,
              (∑ p' : P, ∑ x' : QIn,
                (CFC.sqrt prep) (r₂, x) (p', x') * (CFC.sqrt prep) (p', x') (r₁, x)) =
              prep (r₂, x) (r₁, x) := fun x ↦ by
            simpa [Matrix.mul_apply, Fintype.sum_prod_type] using
              congrFun (congrFun (CFC.sqrt_mul_sqrt_self prep hprep.nonneg) (r₂, x)) (r₁, x)
          have hswap : (∑ p' : P, ∑ x' : QIn, ∑ x : QIn,
              (CFC.sqrt prep) (p', x') (r₁, x) * (CFC.sqrt prep) (r₂, x) (p', x')) =
              ∑ x : QIn, ∑ p' : P, ∑ x' : QIn,
                (CFC.sqrt prep) (r₂, x) (p', x') * (CFC.sqrt prep) (p', x') (r₁, x) := by
            calc (∑ p' : P, ∑ x' : QIn, ∑ x : QIn,
                  (CFC.sqrt prep) (p', x') (r₁, x) * (CFC.sqrt prep) (r₂, x) (p', x'))
                = ∑ p' : P, ∑ x : QIn, ∑ x' : QIn,
                    (CFC.sqrt prep) (p', x') (r₁, x) * (CFC.sqrt prep) (r₂, x) (p', x') :=
                  sum_congr rfl fun p' _ ↦ sum_comm
              _ = ∑ x : QIn, ∑ p' : P, ∑ x' : QIn,
                    (CFC.sqrt prep) (p', x') (r₁, x) * (CFC.sqrt prep) (r₂, x) (p', x') :=
                  sum_comm
              _ = ∑ x : QIn, ∑ p' : P, ∑ x' : QIn,
                    (CFC.sqrt prep) (r₂, x) (p', x') * (CFC.sqrt prep) (p', x') (r₁, x) :=
                  sum_congr rfl fun x _ ↦ sum_congr rfl fun p' _ ↦
                    sum_congr rfl fun x' _ ↦ mul_comm _ _
          rw [hswap]
          simp_rw [h1, ← hpt, Cslib.Quantum.partialTraceRight_apply]
        have hVtr : ∀ G : Matrix P P ℂ,
            (Matrix.reindex eIn eIn (V * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Vᴴ)).trace.re =
              pairMat G go := fun G ↦ by
          rw [trace_reindex_eq, hVconj, Matrix.trace_mul_cycle Wp G Wpᴴ, hWp_dual,
            Matrix.trace_mul_comm, ← pairMat_eq_trace_mul_transpose]
        have hVamp : ∀ (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ),
            (Φ.amplified ancCall).apply
              (Matrix.reindex eIn eIn (V * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Vᴴ)) =
            ancState eNext (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)) (nextHist Φ G) := fun Φ G ↦ by
          rw [hVconj, QuantumChannel.apply_amplified_eq]
          dsimp only [ancState]
          have hkr_sqrt : CFC.sqrt (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)) =
              CFC.sqrt prep ⊗ₖ (1 : Matrix QOut QOut ℂ) := by
            have hpsd : (CFC.sqrt prep ⊗ₖ (1 : Matrix QOut QOut ℂ)).PosSemidef :=
              posSemidef_kronecker (CFC.sqrt_nonneg prep).posSemidef Matrix.PosSemidef.one
            have hA1 : (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)).PosSemidef :=
              posSemidef_kronecker hprep Matrix.PosSemidef.one
            have hsq : (CFC.sqrt prep ⊗ₖ (1 : Matrix QOut QOut ℂ)) ^ 2 =
                (CFC.sqrt (prep ⊗ₖ (1 : Matrix QOut QOut ℂ))) ^ 2 := by
              rw [sq, sq, ← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self prep hprep.nonneg,
                Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ hA1.nonneg]
            exact ((CFC.sq_eq_sq_iff _ _ hpsd.nonneg (CFC.sqrt_nonneg _)).mp hsq).symm
          rw [hkr_sqrt]
          ext k₁ k₂
          rcases hk₁ : QuantumChannel.ancProdEquiv ancCall QOut k₁ with ⟨j₁, y₁'⟩
          rcases hk₂ : QuantumChannel.ancProdEquiv ancCall QOut k₂ with ⟨j₂, y₂'⟩
          let px₁ := (Fintype.equivFin (P × QIn)).symm j₁
          let px₂ := (Fintype.equivFin (P × QIn)).symm j₂
          have heN₁ : eNext.symm k₁ = (px₁, y₁') := by
            change ((Fintype.equivFin (P × QIn)).symm
              (QuantumChannel.ancProdEquiv ancCall QOut k₁).1,
              (QuantumChannel.ancProdEquiv ancCall QOut k₁).2) = (px₁, y₁')
            rw [hk₁]
          have heN₂ : eNext.symm k₂ = (px₂, y₂') := by
            change ((Fintype.equivFin (P × QIn)).symm
              (QuantumChannel.ancProdEquiv ancCall QOut k₂).1,
              (QuantumChannel.ancProdEquiv ancCall QOut k₂).2) = (px₂, y₂')
            rw [hk₂]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hk₁, hk₂,
            heN₁, heN₂, Matrix.of_apply]
          have heI : ∀ x : QIn, eIn.symm ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₁, x)) =
              (px₁, x) ∧
              eIn.symm ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₂, x)) = (px₂, x) :=
            fun x ↦ by
              refine ⟨?_, ?_⟩
              · change ((Fintype.equivFin (P × QIn)).symm
                  (QuantumChannel.ancProdEquiv ancCall QIn
                    ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₁, x))).1,
                  (QuantumChannel.ancProdEquiv ancCall QIn
                    ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₁, x))).2) = (px₁, x)
                rw [Equiv.apply_symm_apply]
              · change ((Fintype.equivFin (P × QIn)).symm
                  (QuantumChannel.ancProdEquiv ancCall QIn
                    ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₂, x))).1,
                  (QuantumChannel.ancProdEquiv ancCall QIn
                    ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₂, x))).2) = (px₂, x)
                rw [Equiv.apply_symm_apply]
          have hblk : (Matrix.of fun x₁ x₂ : QIn ↦
              (Wp * G * Wpᴴ)
                (eIn.symm ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₁, x₁)))
                (eIn.symm ((QuantumChannel.ancProdEquiv ancCall QIn).symm (j₂, x₂)))) =
              ∑ x₁ : QIn, ∑ x₂ : QIn,
                (Wp * G * Wpᴴ) (px₁, x₁) (px₂, x₂) • Matrix.single x₁ x₂ (1 : ℂ) := by
            ext u₁ u₂
            simp only [Matrix.of_apply, (heI u₁).1, (heI u₂).2, Matrix.sum_apply,
              Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            rw [sum_eq_single u₁ (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
              sum_eq_single u₂ (fun _ _ h ↦ by simp [h]) (by simp)]
            simp
          rw [hblk]
          simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          have hS_herm : ∀ a b, star ((CFC.sqrt prep) a b) = (CFC.sqrt prep) b a := fun a b ↦ by
            simpa [conjTranspose_apply] using
              congrFun (congrFun (CFC.sqrt_nonneg prep).posSemidef.isHermitian.eq b) a
          have hlhs : ∀ x₁ x₂ : QIn, (Wp * G * Wpᴴ) (px₁, x₁) (px₂, x₂) =
              ∑ r₁ : P, ∑ r₂ : P,
                (CFC.sqrt prep) (r₁, x₁) px₁ * G r₁ r₂ * (CFC.sqrt prep) px₂ (r₂, x₂) :=
            fun x₁ x₂ ↦ by
              simp only [Matrix.mul_apply, conjTranspose_apply, Wp, Matrix.of_apply, hS_herm,
                sum_mul]
              rw [sum_comm]
          simp_rw [hlhs]
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, kroneckerMap_apply,
            Matrix.one_apply, nextHist_apply, QuantumChannel.apply_eq_cpApply]
          have hrhs : (∑ p₂ : P, ∑ x₂ : QIn, ∑ y₂ : QOut,
              (∑ p₁ : P, ∑ x₁ : QIn, ∑ y₁ : QOut,
                ((CFC.sqrt prep) (p₁, x₁) px₁ * (if y₁ = y₁' then 1 else 0)) *
                  (G p₁ p₂ * (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁ y₂)) *
                ((CFC.sqrt prep) px₂ (p₂, x₂) * (if y₂' = y₂ then 1 else 0))) =
              ∑ x₁ : QIn, ∑ x₂ : QIn,
                (∑ r₁ : P, ∑ r₂ : P,
                  (CFC.sqrt prep) (r₁, x₁) px₁ * G r₁ r₂ * (CFC.sqrt prep) px₂ (r₂, x₂)) *
                  (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁' y₂' := by
            have hin : ∀ p₂ x₂,
                (∑ y₂ : QOut,
                  (∑ p₁ : P, ∑ x₁ : QIn, ∑ y₁ : QOut,
                    ((CFC.sqrt prep) (p₁, x₁) px₁ * (if y₁ = y₁' then 1 else 0)) *
                      (G p₁ p₂ * (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁ y₂)) *
                    ((CFC.sqrt prep) px₂ (p₂, x₂) * (if y₂' = y₂ then 1 else 0))) =
                ∑ p₁ : P, ∑ x₁ : QIn,
                  ((CFC.sqrt prep) (p₁, x₁) px₁ * G p₁ p₂ * (CFC.sqrt prep) px₂ (p₂, x₂)) *
                    (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁' y₂' := fun p₂ x₂ ↦ by
              rw [sum_eq_single y₂' (fun y₂ _ hy₂ ↦ by simp [Ne.symm hy₂]) (by simp)]
              simp only [↓reduceIte, mul_one, sum_mul]
              refine sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
              rw [sum_eq_single y₁' (fun y₁ _ hy₁ ↦ by simp [hy₁]) (by simp)]
              simp only [↓reduceIte, mul_one]; ring
            simp_rw [hin]
            let term : P → P → QIn → QIn → ℂ := fun p₁ p₂ x₁ x₂ ↦
              ((CFC.sqrt prep) (p₁, x₁) px₁ * G p₁ p₂ * (CFC.sqrt prep) px₂ (p₂, x₂)) *
                (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁' y₂'
            calc (∑ p₂ : P, ∑ x₂ : QIn, ∑ p₁ : P, ∑ x₁ : QIn, term p₁ p₂ x₁ x₂)
                = ∑ p₂ : P, ∑ p₁ : P, ∑ x₂ : QIn, ∑ x₁ : QIn, term p₁ p₂ x₁ x₂ :=
                  sum_congr rfl fun p₂ _ ↦ sum_comm
              _ = ∑ p₁ : P, ∑ p₂ : P, ∑ x₁ : QIn, ∑ x₂ : QIn, term p₁ p₂ x₁ x₂ := by
                  rw [sum_comm]
                  exact sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun p₂ _ ↦ sum_comm
              _ = ∑ q₁ : P × P, ∑ q₂ : QIn × QIn, term q₁.1 q₁.2 q₂.1 q₂.2 := by
                  simp only [Fintype.sum_prod_type]
              _ = ∑ q₂ : QIn × QIn, ∑ q₁ : P × P, term q₁.1 q₁.2 q₂.1 q₂.2 := sum_comm
              _ = ∑ x₁ : QIn, ∑ x₂ : QIn, ∑ r₁ : P, ∑ r₂ : P, term r₁ r₂ x₁ x₂ := by
                  simp only [Fintype.sum_prod_type]
              _ = ∑ x₁ : QIn, ∑ x₂ : QIn,
                    (∑ r₁ : P, ∑ r₂ : P,
                      (CFC.sqrt prep) (r₁, x₁) px₁ * G r₁ r₂ * (CFC.sqrt prep) px₂ (r₂, x₂)) *
                      (Φ.toQuantumCPMap.apply (Matrix.single x₁ x₂ 1)) y₁' y₂' := by
                  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
                  simp only [term, sum_mul]
          rw [hrhs]
        refine ⟨?_, fun Φ G hG ↦ ?_, fun Φ bad G hG ↦ ?_⟩
        · rw [combToTree, dite_eq_left_of_eq_true (eq_true hPQ)]
          simp only [QuantumTree.queryDepth_measure]
          refine Finset.sup_le fun k _ ↦ ?_
          rcases (Fintype.equivFin (Fin mOut ⊕ Bool)).symm k with b | (_ | _)
          · simp
          · simp
          · simp only [QuantumTree.queryDepth_call]; omega
        · rw [combToTree, dite_eq_left_of_eq_true (eq_true hPQ)]
          simp only [QuantumTree.expectedCost_measure]
          refine ((Fintype.equivFin (Fin mOut ⊕ Bool)).sum_comp _).symm.trans ?_
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
            Fintype.sum_bool, QuantumTree.expectedCost_haltConst, QuantumTree.expectedCost_call,
            sum_const_zero, add_zero, zero_add]
          have happV : (((singleOutcomeCP eP V).reindex (Equiv.refl _) eIn).apply
              (ancState eP M G)) =
              Matrix.reindex eIn eIn (V * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Vᴴ) := by
            rw [QuantumCPMap.apply_reindex, Equiv.refl_symm, reindex_refl_eq]
            congr 1; exact apply_singleOutcomeCP_reindex eP V _
          rw [happV, hVtr G, hVamp Φ G, hcost_c Φ (nextHist Φ G) (posSemidef_nextHist Φ hG)]
          rfl
        · rw [combToTree, dite_eq_left_of_eq_true (eq_true hPQ)]
          simp only [QuantumTree.errorProb_measure]
          refine ((Fintype.equivFin (Fin mOut ⊕ Bool)).sum_comp _).symm.trans ?_
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_bool]
          have happK : ∀ L : Matrix ((P × QIn) × QIn) P ℂ,
              (((singleOutcomeCP eP L).reindex (Equiv.refl _) eIn).apply (ancState eP M G)) =
              Matrix.reindex eIn eIn (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ) := fun L ↦ by
            rw [QuantumCPMap.apply_reindex, Equiv.refl_symm, reindex_refl_eq]
            congr 1; exact apply_singleOutcomeCP_reindex eP L _
          have hpsd_mid : ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ).PosSemidef := by
            have h1 := transpose_hermitian (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
            simpa [h1] using hG.mul_mul_conjTranspose_same (CFC.sqrt M)ᵀ
          have hpsd_conj : ∀ L : Matrix ((P × QIn) × QIn) P ℂ,
              (Matrix.reindex eIn eIn (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ)).PosSemidef :=
            fun L ↦ posSemidef_reindex eIn (hpsd_mid.mul_mul_conjTranspose_same L)
          have hhaltConst_err : ∀ (b₀ : Fin mOut) (L : Matrix ((P × QIn) × QIn) P ℂ),
              QuantumTree.errorProb (Idx := Unit) (QIn := QIn) (QOut := QOut) (fun _ ↦ Φ)
                {q | bad q.2 = false} (QuantumTree.haltConst ancIn σ₀ b₀)
                (Matrix.reindex eIn eIn (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ)) =
              if bad b₀ then (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ).trace.re else 0 :=
            fun b₀ L ↦ by
              rw [QuantumTree.haltConst_eq,
                QuantumTree.errorProb_halt_subsingleton _ _ σ₀ _ _ _ _ (hpsd_conj L)]
              simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
              have htr : (((QuantumChannel.constState (Fin ancIn) σ₀).toQuantumCPMap).apply
                  (Matrix.reindex eIn eIn
                    (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ))).trace.re =
                  (L * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) * Lᴴ).trace.re := by
                change ((QuantumChannel.constState (Fin ancIn) σ₀).apply _).trace.re = _
                rw [QuantumChannel.apply_constState, trace_reindex_eq, Matrix.trace_smul,
                  σ₀.isDensity.trace_eq_one, smul_eq_mul, mul_one]
              rw [htr]
              by_cases hb : bad b₀ = true <;> simp [hb]
          have hker_err : QuantumTree.errorProb (Idx := Unit) (QIn := QIn) (QOut := QOut)
              (fun _ ↦ Φ) {q | bad q.2 = false} (QuantumTree.haltConst ancIn σ₀ dflt)
              (((singleOutcomeCP eP (effectToInSpace x₀ (1 - psdProj hM)ᵀ)).reindex
                (Equiv.refl _) eIn).apply (ancState eP M G)) = 0 := by
            rw [happK, hhaltConst_err, trace_effectToInSpace_conj]
            have hmul0 : (1 - psdProj hM)ᵀ * (CFC.sqrt M)ᵀ = 0 := by
              rw [← transpose_mul, (psd_spectral_identities hM).2.2.2.2.1, transpose_zero]
            have h0 : (1 - psdProj hM)ᵀ * ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) *
                ((1 - psdProj hM)ᵀ)ᴴ = 0 := by
              rw [← Matrix.mul_assoc ((1 - psdProj hM)ᵀ), ← Matrix.mul_assoc ((1 - psdProj hM)ᵀ),
                hmul0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
            rw [h0]; simp
          have hb_err : ∀ b : Fin mOut,
              QuantumTree.errorProb (Idx := Unit) (QIn := QIn) (QOut := QOut)
                (fun _ ↦ Φ) {q | bad q.2 = false} (QuantumTree.haltConst ancIn σ₀ b)
                (((singleOutcomeCP eP
                  (effectToInSpace x₀ ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ))).reindex
                  (Equiv.refl _) eIn).apply (ancState eP M G)) =
              if bad b then pairMat G (haltNow b) else 0 := fun b ↦ by
            rw [happK, hhaltConst_err, trace_effectToInSpace_conj]
            have hMsub : (M - haltNow b).PosSemidef := by
              have : M - haltNow b = go + ∑ b' ∈ univ.erase b, haltNow b' := by
                rw [← hsum, ← add_sum_erase univ _ (mem_univ b), add_left_comm,
                  add_sub_cancel_left]
              rw [this]; exact hgo.add (posSemidef_sum _ fun b' _ ↦ hhalt b')
            have hdom := (psdProj_mul_sqrt_eq_of_le hM (hhalt b) hMsub).1
            have hLmul : ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) * (CFC.sqrt M)ᵀ =
                (CFC.sqrt (haltNow b))ᵀ := by
              rw [Matrix.mul_assoc, ← transpose_mul, (psd_spectral_identities hM).2.1,
                ← transpose_mul, hdom]
            have hRmul : (CFC.sqrt M)ᵀ * ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ =
                (CFC.sqrt (haltNow b))ᵀ := by
              have := congrArg conjTranspose hLmul
              rwa [conjTranspose_mul,
                transpose_hermitian (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq,
                transpose_hermitian (CFC.sqrt_nonneg (haltNow b)).posSemidef.isHermitian.eq] at this
            have hmid : ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) *
                ((CFC.sqrt M)ᵀ * G * (CFC.sqrt M)ᵀ) *
                ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ =
                (CFC.sqrt (haltNow b))ᵀ * G * (CFC.sqrt (haltNow b))ᵀ := by
              calc _ = (((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ) * (CFC.sqrt M)ᵀ) * G *
                      ((CFC.sqrt M)ᵀ * ((CFC.sqrt (haltNow b))ᵀ * (psdPinvSqrt hM)ᵀ)ᴴ) := by
                    simp only [Matrix.mul_assoc]
                _ = (CFC.sqrt (haltNow b))ᵀ * G * (CFC.sqrt (haltNow b))ᵀ := by rw [hLmul, hRmul]
            rw [hmid, Matrix.trace_mul_cycle (CFC.sqrt (haltNow b))ᵀ G (CFC.sqrt (haltNow b))ᵀ,
              ← transpose_mul, CFC.sqrt_mul_sqrt_self (haltNow b) (hhalt b).nonneg,
              Matrix.trace_mul_comm (haltNow b)ᵀ G, ← pairMat_eq_trace_mul_transpose]
          have hcont_err : QuantumTree.errorProb (fun _ ↦ Φ) {q | bad q.2 = false}
              (QuantumTree.call ancCall ()
                (combToTree (HOut := HOut) eNext hMnext child hchild))
              (((singleOutcomeCP eP V).reindex (Equiv.refl _) eIn).apply (ancState eP M G)) =
              child.combErr Φ bad (nextHist Φ G) := by
            rw [QuantumTree.errorProb_call, happK V, hVamp Φ G]
            exact herr_c Φ bad (nextHist Φ G) (posSemidef_nextHist Φ hG)
          exact congrArg₂ (· + ·) (sum_congr rfl fun b _ ↦ hb_err b)
            ((congrArg₂ (· + ·) hcont_err hker_err).trans (add_zero _))
      · have hPQ' := hPQ
        rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hPQ'
        have hgo0 : go = 0 := by
          rcases hPQ' with hP | hQ
          · ext p₁; exact hP.elim p₁
          · rw [← hpt]; ext p₁ p₂; simp [Cslib.Quantum.partialTraceRight_apply]
        have hsum' : ∑ b : Fin mOut, haltNow b = M := by rwa [hgo0, zero_add] at hsum
        have hemptyNext : IsEmpty ((P × QIn) × QOut) := by
          rcases hPQ' with hP | hQ <;> infer_instance
        have hchild_cost0 : ∀ {r : ℕ} {Q : Type (max v v')} [Fintype Q] [IsEmpty Q]
            (Φ : QuantumChannel QIn QOut) (d : StopComb QIn QOut mOut r Q) (H : Matrix Q Q ℂ),
            d.combCost Φ H = 0 := by
          intro r
          induction r with
          | zero => intro _ _ _ _ d _; cases d; rfl
          | succ r ih =>
            intro Q _ _ Φ d H
            cases d with
            | succ _ g _ ch =>
              have hp0 : pairMat H g = 0 := by simp [pairMat_eq_re_sum]
              simp [hp0, ih Φ ch (nextHist Φ H)]
        have hchild_err0 : ∀ {r : ℕ} {Q : Type (max v v')} [Fintype Q] [IsEmpty Q]
            (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool)
            (d : StopComb QIn QOut mOut r Q) (H : Matrix Q Q ℂ),
            d.combErr Φ bad H = 0 := by
          intro r
          induction r with
          | zero =>
            intro _ _ _ _ _ d H
            cases d with
            | zero hn =>
              have hp0 : ∀ b, pairMat H (hn b) = 0 := fun _ ↦ by simp [pairMat_eq_re_sum]
              simp [hp0]
          | succ r ih =>
            intro Q _ _ Φ bad d H
            cases d with
            | succ hn _ _ ch =>
              have hp0 : ∀ b, pairMat H (hn b) = 0 := fun _ ↦ by simp [pairMat_eq_re_sum]
              simp [hp0, ih Φ bad ch (nextHist Φ H)]
        obtain ⟨hd0, hc0, he0⟩ := haltTreeOfComb_spec (QIn := QIn) (QOut := QOut) (HOut := HOut)
          eP hM haltNow hhalt hsum'
        refine ⟨?_, fun Φ G _ ↦ ?_, fun Φ bad G hG ↦ ?_⟩
        · rw [combToTree, dite_eq_right_of_eq_false (eq_false hPQ), hd0]
          exact Nat.zero_le _
        · rw [combToTree, dite_eq_right_of_eq_false (eq_false hPQ), hc0]
          simp [hgo0, pairMat_zero, hchild_cost0 Φ child (nextHist Φ G)]
        · rw [combToTree, dite_eq_right_of_eq_false (eq_false hPQ), he0 Φ bad G hG]
          simp [hchild_err0 Φ bad child (nextHist Φ G)]

/-! ### Sequential Compactness of Valid `StopComb`s and `exists_limit_quantumTree` -/

private theorem posSemidef_entry_norm_le_trace_re {Q : Type*} [Fintype Q]
    {A : Matrix Q Q ℂ} (hA : A.PosSemidef) (i j : Q) :
    ‖A i j‖ ≤ A.trace.re := by
  classical
  obtain ⟨S, hSh, hS2⟩ := exists_conjTranspose_mul_self_of_posSemidef hA
  have hS2' : Sᴴ * S = A := by rw [hSh, hS2]
  have hdiag : ∀ k : Q, ∑ q : Q, ‖S q k‖ ^ 2 = (A k k).re := fun k ↦ by
    have hkk : (Sᴴ * S) k k = A k k := congrFun (congrFun hS2' k) k
    have hre := congrArg Complex.re hkk
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum] at hre
    rw [← hre]
    refine sum_congr rfl fun q _ ↦ ?_
    let z : ℂ := S q k
    change ‖z‖ ^ 2 = (star z * z).re
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiag_le : ∀ k : Q, (A k k).re ≤ A.trace.re := fun k ↦ by
    have htr : A.trace.re = ∑ q : Q, (A q q).re := by simp [Matrix.trace]
    rw [htr]
    exact single_le_sum (fun q _ ↦ (Complex.nonneg_iff.mp (hA.diag_nonneg (i := q))).1)
      (mem_univ k)
  have hAij : A i j = ∑ q : Q, star (S q i) * S q j := by
    simpa [Matrix.mul_apply] using (congrFun (congrFun hS2' i) j).symm
  have hnorm2 : 2 * ‖A i j‖ ≤ ∑ q : Q, (‖S q i‖ ^ 2 + ‖S q j‖ ^ 2) := by
    calc 2 * ‖A i j‖
        ≤ 2 * ∑ q : Q, ‖star (S q i) * S q j‖ := by
          rw [hAij]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ = ∑ q : Q, 2 * (‖S q i‖ * ‖S q j‖) := by
          rw [mul_sum]; exact sum_congr rfl fun q _ ↦ by rw [norm_mul, norm_star]
      _ ≤ ∑ q : Q, (‖S q i‖ ^ 2 + ‖S q j‖ ^ 2) :=
          sum_le_sum fun q _ ↦ by rw [← mul_assoc]; exact two_mul_le_add_sq _ _
  rw [sum_add_distrib, hdiag i, hdiag j] at hnorm2
  linarith [hdiag_le i, hdiag_le j]

private theorem exists_matrix_subseq {Q : Type*} [Finite Q]
    (A : ℕ → Matrix Q Q ℂ) {R : ℝ} (_ : 0 ≤ R) (hbd : ∀ n i j, ‖A n i j‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (L : Matrix Q Q ℂ), StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 L) := by
  let S : Set (Q → Q → ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) R
  have hS_comp : IsCompact S :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  have hmem : ∀ n, (fun i j ↦ A n i j) ∈ S := fun n i _ j _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd n i j
  obtain ⟨L₀, _, φ, hφ, hlim⟩ := hS_comp.tendsto_subseq hmem
  refine ⟨φ, Matrix.of L₀, hφ,
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

private theorem exists_fin_matrix_subseq {Q : Type*} [Finite Q] {R : ℝ} (hR : 0 ≤ R) :
    ∀ (m : ℕ) (f : ℕ → Fin m → Matrix Q Q ℂ),
      (∀ n b i j, ‖f n b i j‖ ≤ R) →
      ∃ (φ : ℕ → ℕ) (L : Fin m → Matrix Q Q ℂ),
        StrictMono φ ∧ ∀ b, Tendsto (fun n ↦ f (φ n) b) atTop (𝓝 (L b))
  | 0, _, _ => ⟨id, Fin.elim0, strictMono_id, fun b ↦ Fin.elim0 b⟩
  | m + 1, f, hbd => by
      obtain ⟨φ₁, L₀, hφ₁, hlim₀⟩ := exists_matrix_subseq (fun n ↦ f n 0) hR (fun n ↦ hbd n 0)
      obtain ⟨φ₂, Lrest, hφ₂, hlim_rest⟩ := exists_fin_matrix_subseq hR m
        (fun n i ↦ f (φ₁ n) i.succ) (fun n i ↦ hbd (φ₁ n) i.succ)
      refine ⟨φ₁ ∘ φ₂, Fin.cons L₀ Lrest, hφ₁.comp hφ₂, fun b ↦ ?_⟩
      refine Fin.cases ?_ (fun i ↦ ?_) b
      · exact hlim₀.comp hφ₂.tendsto_atTop
      · exact hlim_rest i

private def StopComb.TendstoSeq {QIn : Type v} {QOut : Type v'}
    [Fintype QIn] [Fintype QOut] {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P],
      (ℕ → StopComb QIn QOut mOut rem P) → StopComb QIn QOut mOut rem P → Prop
  | 0, _, _, cs, .zero hL =>
      ∀ b, Tendsto (fun n ↦ match cs n with | .zero hn => hn b) atTop (𝓝 (hL b))
  | _ + 1, _, _, cs, .succ hL gL pL cL =>
      (∀ b, Tendsto (fun n ↦ match cs n with | .succ hn _ _ _ => hn b) atTop (𝓝 (hL b))) ∧
        Tendsto (fun n ↦ match cs n with | .succ _ gn _ _ => gn) atTop (𝓝 gL) ∧
        Tendsto (fun n ↦ match cs n with | .succ _ _ pn _ => pn) atTop (𝓝 pL) ∧
        StopComb.TendstoSeq (fun n ↦ match cs n with | .succ _ _ _ cn => cn) cL

private theorem exists_valid_comb_subseq {QIn : Type v} {QOut : Type v'}
    [Fintype QIn] [Fintype QOut] [DecidableEq QOut] {mOut : ℕ} :
    ∀ (rem : ℕ) {P : Type (max v v')} [Fintype P] (M : ℕ → Matrix P P ℂ) (MLim : Matrix P P ℂ)
      {R : ℝ} (_ : 0 ≤ R) (_ : ∀ n, (M n).PosSemidef ∧ (M n).trace.re ≤ R)
      (_ : Tendsto M atTop (𝓝 MLim))
      (cs : ℕ → StopComb QIn QOut mOut rem P)
      (_ : ∀ n, (cs n).IsValid (M n)),
      ∃ (φ : ℕ → ℕ) (cLim : StopComb QIn QOut mOut rem P),
        StrictMono φ ∧ cLim.IsValid MLim ∧ StopComb.TendstoSeq (cs ∘ φ) cLim
  | 0, P, _, M, MLim, R, hR, hMbd, hMlim, cs, hval => by
      let hnOf : ℕ → Fin mOut → Matrix P P ℂ := fun n b ↦ match cs n with | .zero hn => hn b
      have hbd : ∀ n b i j, ‖hnOf n b i j‖ ≤ R := fun n b i j ↦ by
        obtain ⟨hhn, hsum⟩ := (by
          cases h : cs n with
          | zero hn => simpa [hnOf, StopComb.isValid_zero_iff, h] using hval n :
          (∀ b, (hnOf n b).PosSemidef) ∧ ∑ b, hnOf n b = M n)
        have htr_le : (hnOf n b).trace.re ≤ (M n).trace.re := by
          rw [← hsum, Matrix.trace_sum, Complex.re_sum]
          exact single_le_sum (fun b' _ ↦ posSemidef_trace_re_nonneg (hhn b')) (mem_univ b)
        exact (posSemidef_entry_norm_le_trace_re (hhn b) i j).trans (htr_le.trans (hMbd n).2)
      obtain ⟨φ, hL, hφ, hlim⟩ := exists_fin_matrix_subseq hR mOut hnOf hbd
      refine ⟨φ, .zero hL, hφ, ⟨fun b ↦ ?_, ?_⟩, hlim⟩
      · refine isClosed_setOfPred_posSemidef.mem_of_tendsto (hlim b)
          (Eventually.of_forall fun n ↦ ?_)
        cases h : cs (φ n) with | zero hn =>
          have hv := hval (φ n); rw [h] at hv
          simpa [hnOf, StopComb.isValid_zero_iff, h] using hv.1 b
      · have hsum_lim : Tendsto (fun n ↦ ∑ b : Fin mOut, hnOf (φ n) b) atTop
            (𝓝 (∑ b : Fin mOut, hL b)) := tendsto_finsetSum _ fun b _ ↦ hlim b
        have heq : (fun n ↦ ∑ b : Fin mOut, hnOf (φ n) b) = M ∘ φ :=
          funext fun n ↦ by
            cases h : cs (φ n) with | zero hn =>
              have hv := hval (φ n); rw [h] at hv
              simpa [hnOf, StopComb.isValid_zero_iff, h] using hv.2
        exact tendsto_nhds_unique (heq ▸ hsum_lim) (hMlim.comp hφ.tendsto_atTop)
  | rem + 1, P, _, M, MLim, R, hR, hMbd, hMlim, cs, hval => by
      let hnOf : ℕ → Fin mOut → Matrix P P ℂ := fun n b ↦ match cs n with | .succ hn _ _ _ => hn b
      let goOf : ℕ → Matrix P P ℂ := fun n ↦ match cs n with | .succ _ gn _ _ => gn
      let prepOf : ℕ → Matrix (P × QIn) (P × QIn) ℂ := fun n ↦
        match cs n with | .succ _ _ pn _ => pn
      let chOf : ℕ → StopComb QIn QOut mOut rem ((P × QIn) × QOut) := fun n ↦
        match cs n with | .succ _ _ _ cn => cn
      have hspec : ∀ n, (∀ b, (hnOf n b).PosSemidef) ∧ (goOf n).PosSemidef ∧
          (prepOf n).PosSemidef ∧ goOf n + ∑ b, hnOf n b = M n ∧
          Cslib.Quantum.partialTraceRight (prepOf n) = goOf n ∧
          (chOf n).IsValid (prepOf n ⊗ₖ (1 : Matrix QOut QOut ℂ)) := fun n ↦ by
        cases h : cs n with | succ hn gn pn cn =>
          have hv := hval n; rw [h] at hv
          simpa [hnOf, goOf, prepOf, chOf, StopComb.isValid_succ_iff, h] using hv
      have hhn_bd : ∀ n b i j, ‖hnOf n b i j‖ ≤ R := fun n b i j ↦ by
        obtain ⟨hhn, hgo, _, hsum, _, _⟩ := hspec n
        have htr : (hnOf n b).trace.re ≤ (M n).trace.re := by
          rw [← hsum, Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum]
          have := single_le_sum (fun b' _ ↦ posSemidef_trace_re_nonneg (hhn b')) (mem_univ b)
          linarith [posSemidef_trace_re_nonneg hgo]
        exact (posSemidef_entry_norm_le_trace_re (hhn b) i j).trans (htr.trans (hMbd n).2)
      have hgo_bd : ∀ n i j, ‖goOf n i j‖ ≤ R := fun n i j ↦ by
        obtain ⟨hhn, hgo, _, hsum, _, _⟩ := hspec n
        have htr : (goOf n).trace.re ≤ (M n).trace.re := by
          rw [← hsum, Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum]
          have := sum_nonneg fun b' (_ : b' ∈ univ) ↦ posSemidef_trace_re_nonneg (hhn b')
          linarith
        exact (posSemidef_entry_norm_le_trace_re hgo i j).trans (htr.trans (hMbd n).2)
      have hprep_bd : ∀ n i j, ‖prepOf n i j‖ ≤ R := fun n i j ↦ by
        obtain ⟨hhn, _, hprep, hsum, hpt, _⟩ := hspec n
        have htr : (prepOf n).trace.re ≤ (M n).trace.re := by
          have hp_re : (prepOf n).trace.re = (goOf n).trace.re :=
            congrArg Complex.re (by rw [← hpt, Cslib.Quantum.trace_partialTraceRight])
          have hsum_re : (goOf n).trace.re + ∑ b, (hnOf n b).trace.re = (M n).trace.re := by
            rw [← Complex.re_sum, ← Matrix.trace_sum, ← Complex.add_re, ← Matrix.trace_add, hsum]
          have := sum_nonneg fun b' (_ : b' ∈ univ) ↦ posSemidef_trace_re_nonneg (hhn b')
          linarith
        exact (posSemidef_entry_norm_le_trace_re hprep i j).trans (htr.trans (hMbd n).2)
      obtain ⟨φ₁, hL, hφ₁, hlim_h⟩ := exists_fin_matrix_subseq hR mOut hnOf hhn_bd
      obtain ⟨φ₂, gL, hφ₂, hlim_g⟩ := exists_matrix_subseq (goOf ∘ φ₁) hR
        (fun n ↦ hgo_bd (φ₁ n))
      obtain ⟨φ₃, pL, hφ₃, hlim_p⟩ := exists_matrix_subseq (prepOf ∘ φ₁ ∘ φ₂) hR
        (fun n ↦ hprep_bd (φ₁ (φ₂ n)))
      let ψ := φ₁ ∘ φ₂ ∘ φ₃
      have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
      have hlim_h' : ∀ b, Tendsto (fun n ↦ hnOf (ψ n) b) atTop (𝓝 (hL b)) :=
        fun b ↦ (hlim_h b).comp (hφ₂.comp hφ₃).tendsto_atTop
      have hlim_g' : Tendsto (goOf ∘ ψ) atTop (𝓝 gL) := hlim_g.comp hφ₃.tendsto_atTop
      have hlim_p' : Tendsto (prepOf ∘ ψ) atTop (𝓝 pL) := hlim_p
      let R' : ℝ := R * (Fintype.card QOut : ℝ)
      have hR' : 0 ≤ R' := mul_nonneg hR (Nat.cast_nonneg _)
      let Mchild : ℕ → Matrix ((P × QIn) × QOut) ((P × QIn) × QOut) ℂ :=
        fun n ↦ prepOf (ψ n) ⊗ₖ (1 : Matrix QOut QOut ℂ)
      have hMc_bd : ∀ n, (Mchild n).PosSemidef ∧ (Mchild n).trace.re ≤ R' := fun n ↦ by
        obtain ⟨hhn, _, hprep, hsum, hpt, _⟩ := hspec (ψ n)
        refine ⟨posSemidef_kronecker hprep Matrix.PosSemidef.one, ?_⟩
        have htr : (Mchild n).trace.re = (prepOf (ψ n)).trace.re * Fintype.card QOut := by
          dsimp only [Mchild]
          rw [trace_kronecker_eq, Matrix.trace_one, Complex.mul_re]
          simp
        rw [htr]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hp_re : (prepOf (ψ n)).trace.re = (goOf (ψ n)).trace.re :=
          congrArg Complex.re (by rw [← hpt, Cslib.Quantum.trace_partialTraceRight])
        have hsum_re : (goOf (ψ n)).trace.re + ∑ b, (hnOf (ψ n) b).trace.re =
            (M (ψ n)).trace.re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Complex.add_re, ← Matrix.trace_add, hsum]
        have := sum_nonneg fun b' (_ : b' ∈ univ) ↦ posSemidef_trace_re_nonneg (hhn b')
        linarith [(hMbd (ψ n)).2]
      have hMc_lim : Tendsto Mchild atTop (𝓝 (pL ⊗ₖ (1 : Matrix QOut QOut ℂ))) := by
        refine tendsto_pi_nhds.mpr fun q₁ ↦ tendsto_pi_nhds.mpr fun q₂ ↦ ?_
        simp only [Mchild, kroneckerMap_apply]
        exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_p' q₁.1) q₂.1).mul tendsto_const_nhds
      obtain ⟨φ₄, cL, hφ₄, hcL_val, hcL_lim⟩ :=
        exists_valid_comb_subseq rem Mchild (pL ⊗ₖ (1 : Matrix QOut QOut ℂ)) hR' hMc_bd hMc_lim
          (chOf ∘ ψ) (fun n ↦ (hspec (ψ n)).2.2.2.2.2)
      let φ := ψ ∘ φ₄
      have hφ : StrictMono φ := hψ.comp hφ₄
      have hlim_hf : ∀ b, Tendsto (fun n ↦ hnOf (φ n) b) atTop (𝓝 (hL b)) :=
        fun b ↦ (hlim_h' b).comp hφ₄.tendsto_atTop
      have hlim_gf : Tendsto (goOf ∘ φ) atTop (𝓝 gL) := hlim_g'.comp hφ₄.tendsto_atTop
      have hlim_pf : Tendsto (prepOf ∘ φ) atTop (𝓝 pL) := hlim_p'.comp hφ₄.tendsto_atTop
      refine ⟨φ, .succ hL gL pL cL, hφ, ⟨fun b ↦ ?_, ?_, ?_, ?_, ?_, hcL_val⟩,
        ⟨hlim_hf, hlim_gf, hlim_pf, hcL_lim⟩⟩
      · exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hlim_hf b)
          (Eventually.of_forall fun n ↦ (hspec (φ n)).1 b)
      · exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim_gf
          (Eventually.of_forall fun n ↦ (hspec (φ n)).2.1)
      · exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim_pf
          (Eventually.of_forall fun n ↦ (hspec (φ n)).2.2.1)
      · have hsum_lim : Tendsto (fun n ↦ goOf (φ n) + ∑ b : Fin mOut, hnOf (φ n) b) atTop
            (𝓝 (gL + ∑ b : Fin mOut, hL b)) :=
          hlim_gf.add (tendsto_finsetSum _ fun b _ ↦ hlim_hf b)
        have heq : (fun n ↦ goOf (φ n) + ∑ b : Fin mOut, hnOf (φ n) b) = M ∘ φ :=
          funext fun n ↦ (hspec (φ n)).2.2.2.1
        exact tendsto_nhds_unique (heq ▸ hsum_lim) (hMlim.comp hφ.tendsto_atTop)
      · have hpt_lim : Tendsto (fun n ↦ Cslib.Quantum.partialTraceRight (prepOf (φ n))) atTop
            (𝓝 (Cslib.Quantum.partialTraceRight pL)) := by
          refine tendsto_pi_nhds.mpr fun p₁ ↦ tendsto_pi_nhds.mpr fun p₂ ↦ ?_
          simp only [Cslib.Quantum.partialTraceRight_apply]
          exact tendsto_finsetSum _ fun x _ ↦
            tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_pf (p₁, x)) (p₂, x)
        have heq : (fun n ↦ Cslib.Quantum.partialTraceRight (prepOf (φ n))) = goOf ∘ φ :=
          funext fun n ↦ (hspec (φ n)).2.2.2.2.1
        exact tendsto_nhds_unique (heq ▸ hpt_lim) hlim_gf

private theorem StopComb.tendsto_combCost {QIn : Type v} {QOut : Type v'}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] {mOut : ℕ}
    (Φ : QuantumChannel QIn QOut) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P]
      {cs : ℕ → StopComb QIn QOut mOut rem P} {cL : StopComb QIn QOut mOut rem P},
      StopComb.TendstoSeq cs cL →
      ∀ G : Matrix P P ℂ, Tendsto (fun n ↦ (cs n).combCost Φ G) atTop (𝓝 (cL.combCost Φ G))
  | 0, _, _, cs, .zero _, _, G => by
      have heq : (fun n ↦ (cs n).combCost Φ G) = fun _ ↦ (0 : ℝ) :=
        funext fun n ↦ by cases cs n; rfl
      rw [heq]; exact tendsto_const_nhds
  | _ + 1, _, _, cs, .succ _ gL _ cL, hlim, G => by
      obtain ⟨_, hg, _, hc⟩ := hlim
      have heq : (fun n ↦ (cs n).combCost Φ G) = fun n ↦
          pairMat G (match cs n with | .succ _ gn _ _ => gn) +
            (match cs n with | .succ _ _ _ cn => cn).combCost Φ (nextHist Φ G) :=
        funext fun n ↦ by cases cs n; rfl
      rw [heq]
      exact (((continuous_pairMat_right G).tendsto gL).comp hg).add
        (StopComb.tendsto_combCost Φ hc (nextHist Φ G))

private theorem StopComb.tendsto_combErr {QIn : Type v} {QOut : Type v'}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] {mOut : ℕ}
    (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P]
      {cs : ℕ → StopComb QIn QOut mOut rem P} {cL : StopComb QIn QOut mOut rem P},
      StopComb.TendstoSeq cs cL →
      ∀ G : Matrix P P ℂ, Tendsto (fun n ↦ (cs n).combErr Φ bad G) atTop (𝓝 (cL.combErr Φ bad G))
  | 0, _, _, cs, .zero hL, hh, G => by
      have heq : (fun n ↦ (cs n).combErr Φ bad G) = fun n ↦
          ∑ b : Fin mOut, if bad b then
            pairMat G (match cs n with | .zero hn => hn b) else 0 :=
        funext fun n ↦ by cases cs n; rfl
      rw [heq]
      refine tendsto_finsetSum _ fun b _ ↦ ?_
      by_cases hb : bad b = true
      · simp only [hb, ↓reduceIte]
        exact ((continuous_pairMat_right G).tendsto (hL b)).comp (hh b)
      · simp [hb]
  | _ + 1, _, _, cs, .succ hL _ _ cL, hlim, G => by
      obtain ⟨hh, _, _, hc⟩ := hlim
      have heq : (fun n ↦ (cs n).combErr Φ bad G) = fun n ↦
          (∑ b : Fin mOut, if bad b then
            pairMat G (match cs n with | .succ hn _ _ _ => hn b) else 0) +
            (match cs n with | .succ _ _ _ cn => cn).combErr Φ bad (nextHist Φ G) :=
        funext fun n ↦ by cases cs n; rfl
      rw [heq]
      refine (tendsto_finsetSum _ fun b _ ↦ ?_).add
        (StopComb.tendsto_combErr Φ bad hc (nextHist Φ G))
      by_cases hb : bad b = true
      · simp only [hb, ↓reduceIte]
        exact ((continuous_pairMat_right G).tendsto (hL b)).comp (hh b)
      · simp [hb]

/-- **Compactness of Bounded-Depth Classical-Output Quantum Trees**: any sequence of quantum trees
`ts : ℕ → QuantumTree Unit QIn QOut HOut (Fin mOut) 1` (`[Subsingleton HOut]`) of uniformly bounded
query depth `≤ rem` admits a subsequence `φ` (`StrictMono φ`) and a limit tree `tLim` of depth
`≤ rem` to which both `expectedCost` and `errorProb` converge for every CPTP oracle `Φ` and bad
bucket profile `bad : Fin mOut → Bool`. -/
theorem exists_limit_quantumTree {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [Subsingleton HOut] [Nonempty HOut] {mOut : ℕ} [NeZero mOut]
    (rem : ℕ)
    (ts : ℕ → QuantumTree Unit QIn QOut HOut (Fin mOut) 1)
    (hrem : ∀ n, (ts n).queryDepth ≤ rem) :
    ∃ (φ : ℕ → ℕ) (tLim : QuantumTree Unit QIn QOut HOut (Fin mOut) 1),
      StrictMono φ ∧ tLim.queryDepth ≤ rem ∧
        (∀ Φ : QuantumChannel QIn QOut,
          Tendsto (fun n ↦ (ts (φ n)).expectedCost (fun _ ↦ Φ) initAncilla)
            atTop (𝓝 (tLim.expectedCost (fun _ ↦ Φ) initAncilla))) ∧
        (∀ (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool),
          Tendsto (fun n ↦ (ts (φ n)).errorProb (fun _ ↦ Φ) {q | bad q.2 = false} initAncilla)
            atTop (𝓝 (tLim.errorProb (fun _ ↦ Φ) {q | bad q.2 = false} initAncilla))) := by
  let _ : DecidableEq QOut := Classical.decEq QOut
  let P₀ : Type (max v v') := PUnit.{max v v' + 1}
  let Ω₀ : Matrix (P₀ × Fin 1) (P₀ × Fin 1) ℂ := 1
  have hΩ₀ : Ω₀.PosSemidef := Matrix.PosSemidef.one
  have hpt₀ : Cslib.Quantum.partialTraceRight Ω₀ = (1 : Matrix P₀ P₀ ℂ) := by
    ext ⟨⟩ ⟨⟩; simp [Cslib.Quantum.partialTraceRight_apply, Ω₀]
  have hst₀ : stateOf Ω₀ (1 : Matrix P₀ P₀ ℂ) = initAncilla := by
    ext i j; cases Subsingleton.elim i 0; cases Subsingleton.elim j 0
    simp [stateOf_apply, Ω₀, initAncilla_eq_one]
  let cs : ℕ → StopComb QIn QOut mOut rem P₀ := fun n ↦ treeToComb (ts n) (hrem n) Ω₀
  have hcs_spec := fun n ↦ treeToComb_spec (ts n) (hrem n) hΩ₀
  have hcs_val : ∀ n, (cs n).IsValid (1 : Matrix P₀ P₀ ℂ) := fun n ↦ hpt₀ ▸ (hcs_spec n).1
  have hM1_tr : (1 : Matrix P₀ P₀ ℂ).trace.re ≤ 1 := by simp [P₀]
  obtain ⟨φ, cLim, hφ, hcLim_val, hcLim_tend⟩ :=
    exists_valid_comb_subseq rem (fun _ ↦ (1 : Matrix P₀ P₀ ℂ)) 1 zero_le_one
      (fun _ ↦ ⟨Matrix.PosSemidef.one, hM1_tr⟩) tendsto_const_nhds cs hcs_val
  let eU : P₀ ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit
      left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun i ↦ Subsingleton.elim 0 i }
  let tLim := combToTree (HOut := HOut) eU Matrix.PosSemidef.one cLim hcLim_val
  obtain ⟨hd_lim, hcost_lim, herr_lim⟩ :=
    combToTree_spec (HOut := HOut) eU Matrix.PosSemidef.one cLim hcLim_val
  have hanc₀ : ancState eU (1 : Matrix P₀ P₀ ℂ) (1 : Matrix P₀ P₀ ℂ) = initAncilla := by
    dsimp only [ancState]
    rw [CFC.sqrt_one, transpose_one, Matrix.mul_one, Matrix.mul_one]
    ext i j; cases Subsingleton.elim i 0; cases Subsingleton.elim j 0; simp [initAncilla_eq_one]
  refine ⟨φ, tLim, hφ, hd_lim, fun Φ ↦ ?_, fun Φ bad ↦ ?_⟩
  · have h1 := StopComb.tendsto_combCost Φ hcLim_tend (1 : Matrix P₀ P₀ ℂ)
    dsimp only [Function.comp_def] at h1
    have hfn : (fun n ↦ (cs (φ n)).combCost Φ 1) =
        fun n ↦ (ts (φ n)).expectedCost (fun _ ↦ Φ) initAncilla :=
      funext fun n ↦ ((hcs_spec (φ n)).2.1 Φ 1).trans (by rw [hst₀])
    rw [hfn, ← hcost_lim Φ 1 Matrix.PosSemidef.one, hanc₀] at h1
    exact h1
  · have h1 := StopComb.tendsto_combErr Φ bad hcLim_tend (1 : Matrix P₀ P₀ ℂ)
    dsimp only [Function.comp_def] at h1
    have hfn : (fun n ↦ (cs (φ n)).combErr Φ bad 1) =
        fun n ↦ (ts (φ n)).errorProb (fun _ ↦ Φ) {q | bad q.2 = false} initAncilla :=
      funext fun n ↦ ((hcs_spec (φ n)).2.2 Φ bad 1 Matrix.PosSemidef.one).trans (by rw [hst₀])
    rw [hfn, ← herr_lim Φ bad 1 Matrix.PosSemidef.one, hanc₀] at h1
    exact h1

end Papers.arxiv_2408_15570
