module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garazi Muguruza, Florian Speelman,
   "Port-Based State Preparation and Applications", arXiv:2402.18356,
   https://arxiv.org/abs/2402.18356, DOI: https://doi.org/10.22331/q-2024-12-18-1573. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18356.PBSP

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Universal Programmable Quantum and Hybrid Processors

Formalizes Sections 2.4 and 4 of Garazi Muguruza and Florian Speelman,
*Port-Based State Preparation and Applications* (`arXiv:2402.18356`):

## Main definitions

* `Papers.arxiv_2402_18356.IsUPQP`: Definition 2.5 (`main.tex:336-341`), exact universal
  programmable quantum processor.
* `Papers.arxiv_2402_18356.IsApproxUPQP`: Definition 2.6 (`eq:aUPQP`, `main.tex:365-369`),
  approximate universal programmable quantum processor in diamond norm.
* `Papers.arxiv_2402_18356.IsApproxUPHP`: Definition 4.1 (`main.tex:596-601`), approximate
  universal programmable hybrid processor with pure program states.
* `Papers.arxiv_2402_18356.IsMixedApproxUPHP`: mixed-program-state relaxation of `IsApproxUPHP`,
  used to reduce arbitrary deterministic PBSP protocols to UPHPs.
* `Papers.arxiv_2402_18356.pbspProcessor`: the UPHP processor family constructed from any
  deterministic PBSP protocol.

## Main results

* `Papers.arxiv_2402_18356.IsApproxUPQP.toApproxUPHP`: every `ε`-UPQP restricts to an `ε`-UPHP.
* `Papers.arxiv_2402_18356.det_pbsp_to_mixed_uphp`: any `(d, N)` deterministic PBSP protocol with
  worst-case fidelity at least `F` induces a `d`-dimensional `√(1 - F)`-`IsMixedApproxUPHP` of
  memory dimension `d ^ (2 * N)`.
* `Papers.arxiv_2402_18356.eprDetPBSP_to_uphp`: the EPR deterministic PBSP protocol induces a
  pure-program `d`-dimensional `(1 - 1/d)^N`-UPHP of memory dimension `d ^ (2 * N)`.
* `Papers.arxiv_2402_18356.uphp_construction`: **Theorem 4.1 (`thm:construction_uphp`,
  `main.tex:670-717`)** — for every `d ≥ 1` and `ε ∈ (0, 1]`, there exists a `d`-dimensional
  `ε`-UPHP with memory dimension `1 ≤ m ≤ (1 / ε) ^ (4 * d * Real.log d)`.
-/

public section

namespace Papers.arxiv_2402_18356

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Channel Building Blocks and Exact Trace-Distance Formulas -/

section Helpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reindexing a `UnitVec` along an equivalence `e : ι ≃ κ`. -/
noncomputable def UnitVec.reindex (e : ι ≃ κ) (ψ : UnitVec ι) : UnitVec κ where
  val := WithLp.toLp 2 fun k ↦ ψ.val.ofLp (e.symm k)
  norm_eq_one := by
    have hsq :
        ‖(WithLp.toLp 2 fun k : κ ↦ ψ.val.ofLp (e.symm k) : EuclideanSpace ℂ κ)‖ ^ 2 =
        ‖ψ.val‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp fun i ↦ ‖ψ.val.ofLp i‖ ^ 2
    have hnn1 :
        0 ≤ ‖(WithLp.toLp 2 fun k : κ ↦ ψ.val.ofLp (e.symm k) : EuclideanSpace ℂ κ)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ‖ψ.val‖ := norm_nonneg _
    rw [← ψ.norm_eq_one]
    nlinarith

/-- Entrywise evaluation of `UnitVec.reindex`. -/
@[simp] theorem UnitVec.reindex_val_apply (e : ι ≃ κ) (ψ : UnitVec ι) (k : κ) :
    (ψ.reindex e).val.ofLp k = ψ.val.ofLp (e.symm k) := by
  rfl

/-- Unitary reindexing channel `ρ ↦ Matrix.reindex e e ρ`. -/
def QuantumChannel.reindex [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) : QuantumChannel ι κ :=
  let U : Matrix κ ι ℂ := Matrix.of fun k i ↦ if e i = k then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (e i₁)]
    · by_cases h : i₁ = i₂
      · subst h; simp
      · have he : e i₂ ≠ e i₁ := fun h' ↦ h (e.injective h').symm
        simp [h, he]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  QuantumChannel.ofKraus {()} (fun _ ↦ U) (by rw [Finset.sum_singleton]; exact hU)

/-- Action of `QuantumChannel.reindex e`: entry `(k₁, k₂)` is `ρ (e.symm k₁) (e.symm k₂)`. -/
@[simp] theorem QuantumChannel.reindex_apply [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    QuantumChannel.reindex e ρ k₁ k₂ = ρ (e.symm k₁) (e.symm k₂) := by
  simp only [QuantumChannel.reindex, QuantumChannel.ofKraus_apply, Finset.sum_singleton]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm k₂)]
  · rw [Finset.sum_eq_single (e.symm k₁)]
    · simp
    · intro i _ hi
      have hne : e i ≠ k₁ := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · simp
  · intro i _ hi
    have hne : e i ≠ k₂ := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- `QuantumChannel.reindex e` sends `|ψ⟩⟨ψ|` to `|(ψ.reindex e)⟩⟨(ψ.reindex e)|`. -/
theorem QuantumChannel.reindex_pureState [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (ψ : UnitVec ι) :
    QuantumChannel.reindex e ψ.pureState = (ψ.reindex e).pureState := by
  ext k₁ k₂
  rw [QuantumChannel.reindex_apply, UnitVec.pureState_apply, UnitVec.pureState_apply]
  rfl

/-- `QuantumChannel.reindex e.symm` is the left inverse of `QuantumChannel.reindex e`. -/
theorem QuantumChannel.reindex_symm_reindex [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    QuantumChannel.reindex e.symm (QuantumChannel.reindex e ρ) = ρ := by
  ext i₁ i₂
  simp

/-- Appending a fixed density matrix `σ` on the left: `ρ ↦ σ ⊗ₖ ρ`. -/
def QuantumChannel.appendLeft (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ) :
    QuantumChannel κ (ι × κ) where
  toLinearMap :=
    { toFun := fun X ↦ σ ⊗ₖ X
      map_add' := fun X Y ↦ Matrix.kronecker_add σ X Y
      map_smul' := fun c X ↦ Matrix.kronecker_smul c σ X }
  isCP k X hX := by
    let e : (Fin k × (ι × κ)) ≃ (ι × (Fin k × κ)) :=
      (Equiv.prodAssoc (Fin k) ι κ).symm.trans
        (((Equiv.prodComm (Fin k) ι).prodCongr (Equiv.refl κ)).trans
          (Equiv.prodAssoc ι (Fin k) κ))
    have hrew : tensorIdLeft (Fin k)
        { toFun := fun X ↦ σ ⊗ₖ X
          map_add' := fun X Y ↦ Matrix.kronecker_add σ X Y
          map_smul' := fun c X ↦ Matrix.kronecker_smul c σ X } X =
        (σ ⊗ₖ X).submatrix e e := by
      ext ⟨a, i, r⟩ ⟨b, j, s⟩
      rw [tensorIdLeft_apply, submatrix_apply]
      simp [blockLeft_apply, kroneckerMap_apply, e]
    rw [hrew]
    exact (hσ.posSemidef.kronecker hX).submatrix e
  trace_map X := by
    change (σ ⊗ₖ X).trace = X.trace
    rw [Matrix.trace_kronecker, hσ.trace_eq_one, one_mul]

/-- Evaluation of `QuantumChannel.appendLeft`. -/
@[simp] theorem QuantumChannel.appendLeft_apply (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ)
    (X : Matrix κ κ ℂ) :
    QuantumChannel.appendLeft σ hσ X = σ ⊗ₖ X := by
  rfl

omit [Fintype ι] in
/-- Right partial trace of a Kronecker product `A ⊗ₖ B` equals `Tr(B) • A`. -/
theorem partialTraceRight_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Trace distance is invariant under unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem traceDistance_conjUnitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ρ σ : Matrix ι ι ℂ) :
    traceDistance
        ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ)
        ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ) =
      traceDistance ρ σ := by
  apply le_antisymm
  · simpa [QuantumChannel.conjUnitary_apply] using
      (QuantumChannel.conjUnitary U).traceDistance_le ρ σ
  · have h := (QuantumChannel.conjUnitary U⁻¹).traceDistance_le
      ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ)
    simp only [QuantumChannel.conjUnitary_apply] at h
    have hinv (X : Matrix ι ι ℂ) :
        ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
          ((U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ) *
          ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ = X := by
      have hUinv : ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ)ᴴ := rfl
      have h1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp U.2
      rw [hUinv, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
        Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    rwa [hinv ρ, hinv σ] at h

/-- Exact trace norm of a real linear combination `a |φ⟩⟨φ| + b (I - |φ⟩⟨φ|)` with `a ≤ 0 ≤ b`. -/
theorem traceNorm_pureState_sub_combo {d : ℕ} (φ : UnitVec (Fin d))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ((a : ℂ) • φ.pureState + (b : ℂ) • (1 - φ.pureState)).traceNorm =
      (-a) + ((d : ℝ) - 1) * b := by
  let P : Matrix (Fin d) (Fin d) ℂ := φ.pureState
  let Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  have hP_psd : P.PosSemidef := φ.posSemidef_pureState
  have hP_herm : Pᴴ = P := hP_psd.isHermitian.eq
  have hP_sq : P * P = P := φ.pureState_mul_self
  have hQ_herm : Qᴴ = Q := by simp [Q, hP_herm]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]
    abel
  have hQ_psd : Q.PosSemidef := by
    simpa only [hQ_herm, hQ_sq] using posSemidef_conjTranspose_mul_self Q
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP_sq]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP_sq]
  let X : Matrix (Fin d) (Fin d) ℂ := (a : ℂ) • P + (b : ℂ) • Q
  let Y : Matrix (Fin d) (Fin d) ℂ := ((-a : ℝ) : ℂ) • P + (b : ℂ) • Q
  have hY_psd : Y.PosSemidef := by
    have h1 : (((-a : ℝ) : ℂ) • P).PosSemidef := by
      have hsm : (((-a : ℝ) : ℂ) • P) = (-a) • P := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hP_psd.smul (by linarith)
    have h2 : ((b : ℂ) • Q).PosSemidef := by
      have hsm : ((b : ℂ) • Q) = b • Q := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hQ_psd.smul hb
    exact h1.add h2
  have hX_herm : Xᴴ = X := by
    simp [X, conjTranspose_add, conjTranspose_smul, hP_herm, hQ_herm]
  have hXsq : Xᴴ * X = ((a * a : ℝ) : ℂ) • P + ((b * b : ℝ) : ℂ) • Q := by
    rw [hX_herm]
    simp only [X, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hP_sq, hQ_sq, hPQ, hQP, smul_zero, add_zero, zero_add]
    push_cast
    rfl
  have hYsq : Y * Y = Xᴴ * X := by
    rw [hXsq]
    simp only [Y, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hP_sq, hQ_sq, hPQ, hQP, smul_zero, add_zero, zero_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hsqrt : CFC.sqrt (Xᴴ * X) = Y := CFC.sqrt_unique hYsq hY_psd.nonneg
  change (CFC.sqrt (Xᴴ * X)).trace.re = _
  rw [hsqrt]
  simp only [Y, trace_add, trace_smul, smul_eq_mul, Q, trace_sub, trace_one, Fintype.card_fin,
    P, φ.isDensityMatrix_pureState.trace_eq_one, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.natCast_re, Complex.one_re,
    Complex.sub_im, Complex.natCast_im, Complex.one_im]
  ring

/-- The maximally mixed state `d⁻¹ • I_d` is a valid density matrix for `0 < d`. -/
theorem isDensityMatrix_maxMixed {d : ℕ} (hd : 0 < d) :
    IsDensityMatrix (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  constructor
  · have hsm : ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((d : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d))
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Exact trace distance between the maximally mixed state `d⁻¹ • I_d` and any pure state `|φ⟩⟨φ|`
is `1 - 1 / d`. -/
theorem traceDistance_maxMixed_pureState {d : ℕ} (hd : 0 < d) (φ : UnitVec (Fin d)) :
    traceDistance (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) φ.pureState =
      1 - (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv_le : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge
  have hdiff :
      ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) - φ.pureState =
        (((-(1 - (d : ℝ)⁻¹) : ℝ) : ℂ) • φ.pureState) +
          (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 - φ.pureState) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold traceDistance
  rw [hdiff, traceNorm_pureState_sub_combo φ (by linarith) (inv_nonneg.mpr hd_pos.le)]
  field_simp [hd_pos.ne']
  ring

/-- Exact trace distance between `(eprDetPBSP d N hd hN).outputState ψ` and `|ψ⟩⟨ψ|` is
`(1 - 1 / d) ^ N`. -/
theorem traceDistance_eprDetPBSP_outputState {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (ψ : UnitVec (Fin d)) :
    traceDistance ((eprDetPBSP d N hd hN).outputState ψ) ψ.pureState =
      (1 - (d : ℝ)⁻¹) ^ N := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_nn : 0 ≤ 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge
    linarith
  have hdiff :
      (eprDetPBSP d N hd hN).outputState ψ - ψ.pureState =
        (((-((1 - (d : ℝ)⁻¹) ^ N) : ℝ) : ℂ) • ψ.pureState) +
          ((((d : ℝ)⁻¹ * (1 - (d : ℝ)⁻¹) ^ (N - 1) : ℝ) : ℂ) • (1 - ψ.pureState)) := by
    rw [eprDetPBSP_outputState hd hN ψ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold traceDistance
  rw [hdiff, traceNorm_pureState_sub_combo ψ (by linarith [pow_nonneg hq_nn N])
    (mul_nonneg (inv_nonneg.mpr hd_pos.le) (pow_nonneg hq_nn (N - 1)))]
  have hpow : (1 - (d : ℝ)⁻¹) ^ N = (1 - (d : ℝ)⁻¹) * (1 - (d : ℝ)⁻¹) ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have hdm : ((d : ℝ) - 1) * (d : ℝ)⁻¹ = 1 - (d : ℝ)⁻¹ := by
    field_simp [hd_pos.ne']
  rw [← mul_assoc, hdm, ← hpow]
  ring

end Helpers

/-! ### Universal Programmable Quantum and Hybrid Processors (Definitions 2.5, 2.6, 4.1) -/

/-- The effective data-register channel `ρ ↦ Tr_M[P(ρ ⊗ |φ⟩⟨φ|)]` induced by fixing program state
`|φ⟩` in a programmable quantum processor `P ∈ CPTP(H_D ⊗ H_M)`. -/
noncomputable def upqpInducedChannel {d m : ℕ}
    (P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)) (φ : UnitVec (Fin m)) :
    QuantumChannel (Fin d) (Fin d) :=
  QuantumChannel.partialTraceRight.comp
    (P.comp (QuantumChannel.appendRight φ.pureState φ.isDensityMatrix_pureState))

/-- Evaluation of `upqpInducedChannel`. -/
@[simp] theorem upqpInducedChannel_apply {d m : ℕ}
    (P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)) (φ : UnitVec (Fin m))
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    upqpInducedChannel P φ ρ = partialTraceRight (P (ρ ⊗ₖ φ.pureState)) := by
  simp [upqpInducedChannel]

/-- **Definition 2.5 (UPQP, `main.tex:336-341`)**: a channel `P ∈ CPTP(H_d ⊗ H_m)` is a
`d`-dimensional Universal Programmable Quantum Processor if every unitary `U ∈ U(H_d)` has a pure
program state `|φ_U⟩` implementing `ρ ↦ U ρ Uᴴ` exactly on all density matrices `ρ`. -/
@[expose] def IsUPQP (d m : ℕ) (P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∃ φ : UnitVec (Fin m),
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      partialTraceRight (P (ρ ⊗ₖ φ.pureState)) =
        (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- **Definition 2.6 (Approximate UPQP, `eq:aUPQP`, `main.tex:365-369`)**: a channel
`P ∈ CPTP(H_d ⊗ H_m)` is a `d`-dimensional `ε`-UPQP if every unitary `U ∈ U(H_d)` has a pure
program state `|φ_U⟩` achieving diamond-norm error at most `ε`:
`½ ‖Tr_M[P(· ⊗ |φ_U⟩⟨φ_U|)] - U (·) Uᴴ‖_◇ ≤ ε`. -/
@[expose] def IsApproxUPQP (d m : ℕ) (ε : ℝ)
    (P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∃ φ : UnitVec (Fin m),
    (1 / 2 : ℝ) *
      diamondNorm
        ((upqpInducedChannel P φ).toLinearMap - (QuantumChannel.conjUnitary U).toLinearMap) ≤ ε

/-- **Definition 4.1 (`ε`-UPHP, `main.tex:596-601`)**: a family of channels
`P = {P_ψ}_ψ ⊂ CPTP(H_m, H_d ⊗ H_m)` is a `d`-dimensional `ε`-Universal Programmable Hybrid
Processor if every unitary `U ∈ U(H_d)` has a pure program state `|φ_U⟩ ∈ H_m` such that
`½ ‖Tr_M[P_ψ(|φ_U⟩⟨φ_U|)] - U |ψ⟩⟨ψ| Uᴴ‖₁ ≤ ε` for every input state `|ψ⟩`. -/
@[expose] def IsApproxUPHP (d m : ℕ) (ε : ℝ)
    (P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∃ φ : UnitVec (Fin m),
    ∀ ψ : UnitVec (Fin d),
      traceDistance
        (partialTraceRight (P ψ φ.pureState))
        ((U : Matrix (Fin d) (Fin d) ℂ) * ψ.pureState *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤ ε

/-- Relaxation of `IsApproxUPHP` allowing mixed program density matrices `ρ_U ∈ D(H_m)`. -/
@[expose] def IsMixedApproxUPHP (d m : ℕ) (ε : ℝ)
    (P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∃ ρ : Matrix (Fin m) (Fin m) ℂ,
    IsDensityMatrix ρ ∧
    ∀ ψ : UnitVec (Fin d),
      traceDistance
        (partialTraceRight (P ψ ρ))
        ((U : Matrix (Fin d) (Fin d) ℂ) * ψ.pureState *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤ ε

/-- Every pure-program `ε`-UPHP is a mixed-program `ε`-UPHP. -/
theorem IsApproxUPHP.toMixed {d m : ℕ} {ε : ℝ}
    {P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)}
    (hP : IsApproxUPHP d m ε P) : IsMixedApproxUPHP d m ε P := by
  intro U
  obtain ⟨φ, hφ⟩ := hP U
  exact ⟨φ.pureState, φ.isDensityMatrix_pureState, hφ⟩

/-- Every `ε`-UPQP yields an `ε`-UPHP by preparing the classical input `|ψ⟩⟨ψ|` on the data
register (`main.tex:780`). -/
theorem IsApproxUPQP.toApproxUPHP {d m : ℕ} {ε : ℝ}
    {P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)}
    (hP : IsApproxUPQP d m ε P) :
    IsApproxUPHP d m ε (fun ψ ↦ P.comp (QuantumChannel.appendLeft ψ.pureState
      ψ.isDensityMatrix_pureState)) := by
  intro U
  obtain ⟨φ, hφ⟩ := hP U
  refine ⟨φ, fun ψ ↦ ?_⟩
  have hle := traceNorm_le_diamondNorm
    ((upqpInducedChannel P φ).toLinearMap - (QuantumChannel.conjUnitary U).toLinearMap)
    ψ.isDensityMatrix_pureState
  have hdiff :
      ((upqpInducedChannel P φ).toLinearMap - (QuantumChannel.conjUnitary U).toLinearMap)
        ψ.pureState =
      partialTraceRight ((P.comp (QuantumChannel.appendLeft ψ.pureState
        ψ.isDensityMatrix_pureState)) φ.pureState) -
      (U : Matrix (Fin d) (Fin d) ℂ) * ψ.pureState * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simp only [LinearMap.sub_apply]
    change upqpInducedChannel P φ ψ.pureState - QuantumChannel.conjUnitary U ψ.pureState = _
    simp
  rw [hdiff] at hle
  unfold traceDistance
  linarith

/-- Every exact UPQP is a `0`-UPQP. -/
theorem IsUPQP.toApproxUPQP_zero {d m : ℕ}
    {P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)}
    (hP : IsUPQP d m P) : IsApproxUPQP d m 0 P := by
  intro U
  obtain ⟨φ, hφ⟩ := hP U
  refine ⟨φ, ?_⟩
  have heq : (upqpInducedChannel P φ).toLinearMap = (QuantumChannel.conjUnitary U).toLinearMap := by
    ext ρ i j
    have hbasis (a b : Fin d) :
        upqpInducedChannel P φ (Matrix.single a b (1 : ℂ)) =
          QuantumChannel.conjUnitary U (Matrix.single a b (1 : ℂ)) := by
      -- Every matrix is a complex linear combination of density matrices (pure states).
      have hvec (v : EuclideanSpace ℂ (Fin d)) :
          upqpInducedChannel P φ (pureState v) = QuantumChannel.conjUnitary U (pureState v) := by
        by_cases hv : v = 0
        · subst hv
          have hz : pureState (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
            ext r s; simp [pureState_apply]
          rw [hz, map_zero, map_zero]
        · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : UnitVec (Fin d) :=
            ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
                inv_mul_cancel₀ hn.ne']⟩
          have hscale : pureState v = ((‖v‖ ^ 2 : ℝ) : ℂ) • u.pureState := by
            ext r s
            simp only [pureState_apply, UnitVec.pureState_apply, u, Matrix.smul_apply,
              smul_eq_mul, PiLp.smul_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
            have hmul : ((‖v‖ ^ 2 : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ)) = 1 := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sq, ← mul_assoc,
                mul_assoc ‖v‖ ‖v‖ ‖v‖⁻¹, mul_inv_cancel₀ hn.ne', mul_one,
                mul_inv_cancel₀ hn.ne', Complex.ofReal_one]
            calc
              v.ofLp r * (starRingEnd ℂ) (v.ofLp s) =
                  1 * (v.ofLp r * (starRingEnd ℂ) (v.ofLp s)) := (one_mul _).symm
              _ = ((‖v‖ ^ 2 : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ)) *
                    (v.ofLp r * (starRingEnd ℂ) (v.ofLp s)) := by rw [hmul]
              _ = _ := by ring
          rw [hscale, map_smul, map_smul]
          congr 1
          simpa [upqpInducedChannel_apply, QuantumChannel.conjUnitary_apply] using
            hφ u.pureState u.isDensityMatrix_pureState
      -- Polarization: `|a⟩⟨b| = ½(|a+b⟩⟨a+b| + i|a+ib⟩⟨a+ib| - (1+i)|a⟩⟨a| - (1+i)|b⟩⟨b|)`.
      let ea : EuclideanSpace ℂ (Fin d) := ket a
      let eb : EuclideanSpace ℂ (Fin d) := ket b
      have hpol :
          Matrix.single a b (1 : ℂ) =
            (2⁻¹ : ℂ) • pureState (ea + eb) +
            ((2⁻¹ : ℂ) * Complex.I) • pureState (ea + Complex.I • eb) -
            ((2⁻¹ : ℂ) * (1 + Complex.I)) • pureState ea -
            ((2⁻¹ : ℂ) * (1 + Complex.I)) • pureState eb := by
        ext r s
        simp only [Matrix.single_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, pureState_apply, PiLp.add_apply, PiLp.smul_apply, ea, eb,
          Cslib.Quantum.ket_apply, star_add, star_mul', Complex.star_def, Complex.conj_I]
        have hconj (p q : Fin d) :
            (starRingEnd ℂ) (if p = q then (1 : ℂ) else 0) = if p = q then 1 else 0 := by
          split_ifs <;> simp
        rw [hconj s a, hconj s b]
        have hsing : (if a = r ∧ b = s then (1 : ℂ) else 0) =
            (if r = a then (1 : ℂ) else 0) * (if s = b then 1 else 0) := by
          by_cases h1 : r = a <;> by_cases h2 : s = b <;> simp [h1, h2, Ne.symm]
        rw [hsing]
        set x : ℂ := if r = a then 1 else 0
        set y : ℂ := if r = b then 1 else 0
        set u : ℂ := if s = a then 1 else 0
        set v : ℂ := if s = b then 1 else 0
        linear_combination (2⁻¹ : ℂ) * (x * v - y * u + Complex.I * y * v) * Complex.I_sq
      rw [hpol]
      simp only [map_sub, map_add, map_smul, hvec]
    have hρ : ρ = ∑ a : Fin d, ∑ b : Fin d, ρ a b • Matrix.single a b (1 : ℂ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · simp
    change (upqpInducedChannel P φ ρ) i j = (QuantumChannel.conjUnitary U ρ) i j
    conv_lhs => rw [hρ]
    conv_rhs => rw [hρ]
    simp only [map_sum, map_smul, hbasis]
  rw [heq, sub_self, diamondNorm_zero, mul_zero]

/-! ### Constructing a UPHP from any Deterministic PBSP Protocol -/

section PBSPToUPHP

/-- Cyclic identity for `portTraceOut`:
`Tr_{A B_{\bar{x}}}((Lᴴ L ⊗ I) ρ) = Tr_{A B_{\bar{x}}}((L ⊗ I) ρ (L ⊗ I)ᴴ)`. -/
private theorem portTraceOut_conj_eq_mul {d N : ℕ} (x : Fin N)
    (L : Matrix (PortReg d N) (PortReg d N) ℂ)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    portTraceOut x (((Lᴴ * L) ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) =
      portTraceOut x ((L ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ *
        (L ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ))ᴴ) := by
  let σ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ :=
    (L ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ
  ext b₁ b₂
  simp only [portTraceOut_apply, conjTranspose_kronecker, conjTranspose_one]
  have hmul : (((Lᴴ * L) ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) =
      ((Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * σ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hmul]
  change (∑ a : PortReg d N, ∑ w : PortReg d N,
      if w x = b₁ then
        ((Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * σ)
          (a, w) (a, Function.update w x b₂)
      else 0) =
    ∑ a : PortReg d N, ∑ w : PortReg d N,
      if w x = b₁ then
        (σ * (Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)))
          (a, w) (a, Function.update w x b₂)
      else 0
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwx : w x = b₁
  · simp only [hwx, ↓reduceIte]
    have hl :
        (∑ a : PortReg d N, ∑ a' : PortReg d N, ∑ w' : PortReg d N,
          (if w = w' then Lᴴ a a' else 0) * σ (a', w') (a, Function.update w x b₂)) =
        ∑ a : PortReg d N, ∑ a' : PortReg d N,
          Lᴴ a a' * σ (a', w) (a, Function.update w x b₂) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'; simp [Ne.symm hw']
      · simp
    have hr :
        (∑ a : PortReg d N, ∑ a' : PortReg d N, ∑ w' : PortReg d N,
          if w' = Function.update w x b₂ then σ (a, w) (a', w') * Lᴴ a' a else 0) =
        ∑ a : PortReg d N, ∑ a' : PortReg d N,
          σ (a, w) (a', Function.update w x b₂) * Lᴴ a' a := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single (Function.update w x b₂)]
      · simp
      · intro w' _ hw'; simp [hw']
      · simp
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ mul_comm _ _
  · simp [hwx]

/-- Helper: `(I_k ⊗ (X ↦ A * X * Aᴴ))(Y) = (I_k ⊗ A) * Y * (I_k ⊗ A)ᴴ`. -/
private theorem tensorIdLeft_conj {ι κ : Type*} [Fintype ι]
    (k : ℕ) (A : Matrix κ ι ℂ) (Y : Matrix (Fin k × ι) (Fin k × ι) ℂ) :
    tensorIdLeft (Fin k)
        { toFun := fun X ↦ A * X * Aᴴ
          map_add' := fun X₁ X₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X ↦ by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] } Y =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A) * Y *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A)ᴴ := by
  classical
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  simp only [tensorIdLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    conjTranspose_apply, blockLeft_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b₂]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hx]
    · simp
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
  · simp

/-- Helper: left Kronecker product distributes over finite sums. -/
private theorem sum_kronecker_left_u {α ι κ : Type*}
    (s : Finset α) (f : α → Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply, Finset.sum_mul]

/-- The measure-and-select quantum channel `ρ ↦ ∑_x Tr_{A B_{\bar{x}}}((M_x(ψ) ⊗ I_B) ρ)`
associated to a deterministic PBSP protocol `P` and classical input `ψ`. -/
def pbspMeasureSelectChannel {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) :
    QuantumChannel (PortReg d N × PortReg d N) (Fin d) where
  toLinearMap :=
    { toFun := fun ρ ↦ ∑ x : Fin N, portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * ρ)
      map_add' := fun ρ₁ ρ₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mul_add, portTraceOut_add]
      map_smul' := fun c ρ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mul_smul, portTraceOut_smul] }
  isCP k X hX := by
    let L (x : Fin N) : Matrix (PortReg d N) (PortReg d N) ℂ :=
      CFC.sqrt ((P.measure ψ).effect x)
    have hL_eq (x : Fin N) : (L x)ᴴ * L x = (P.measure ψ).effect x := by
      have hpsd : (L x).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      rw [hpsd.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self _ ((P.measure ψ).posSemidef x).nonneg
    let conjMap (x : Fin N) :
        Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ →ₗ[ℂ]
          Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ :=
      { toFun := fun ρ ↦ (L x ⊗ₖ 1) * ρ * (L x ⊗ₖ 1)ᴴ
        map_add' := fun ρ₁ ρ₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c ρ ↦ by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
    have hrew :
        tensorIdLeft (Fin k)
          { toFun := fun ρ ↦ ∑ x : Fin N, portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * ρ)
            map_add' := fun ρ₁ ρ₂ ↦ by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mul_add, portTraceOut_add]
            map_smul' := fun c ρ ↦ by
              rw [RingHom.id_apply, Finset.smul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mul_smul, portTraceOut_smul] } X =
        ∑ x : Fin N,
          tensorIdLeft (Fin k) (portTraceOutChannel d N x).toLinearMap
            (tensorIdLeft (Fin k) (conjMap x) X) := by
      ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
      simp only [tensorIdLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← hL_eq x, portTraceOut_conj_eq_mul x (L x)]
      have hblk : blockLeft (tensorIdLeft (Fin k) (conjMap x) X) b₁ b₂ =
          (L x ⊗ₖ 1) * blockLeft X b₁ b₂ * (L x ⊗ₖ 1)ᴴ := by
        ext p q
        rw [blockLeft_apply, tensorIdLeft_apply]
        rfl
      rw [hblk]
      exact (congrFun (congrFun (portTraceOutChannel_apply d N x _).symm r₁) r₂)
    rw [hrew]
    refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
    refine (portTraceOutChannel d N x).isCP k _ ?_
    rw [tensorIdLeft_conj k (L x ⊗ₖ 1) X]
    exact hX.mul_mul_conjTranspose_same _
  trace_map ρ := by
    change (∑ x : Fin N, portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * ρ)).trace = ρ.trace
    rw [trace_sum]
    simp_rw [trace_portTraceOut]
    rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker_left_u, (P.measure ψ).sum_effect,
      Matrix.one_kronecker_one, Matrix.one_mul]

/-- Evaluation of `pbspMeasureSelectChannel`. -/
@[simp] theorem pbspMeasureSelectChannel_apply {d N : ℕ} (P : DeterministicPBSP d N)
    (ψ : UnitVec (Fin d)) (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    pbspMeasureSelectChannel P ψ ρ =
      ∑ x : Fin N, portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * ρ) := by
  rfl

/-- Canonical equivalence identifying the bipartite port space `A B = (Fin N → Fin d)²` with
`Fin (d ^ (2 * N))`. -/
noncomputable def portPairEquiv (d N : ℕ) :
    PortReg d N × PortReg d N ≃ Fin (d ^ (2 * N)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      ← two_mul])

/-- The UPHP processor family `P_ψ ∈ CPTP(H_{d^{2N}}, H_d ⊗ H_{d^{2N}})` built from any
deterministic PBSP protocol `P` (`main.tex:676-705`). -/
noncomputable def pbspProcessor {d N : ℕ} (P : DeterministicPBSP d N) (hd : 0 < d) :
    UnitVec (Fin d) → QuantumChannel (Fin (d ^ (2 * N))) (Fin d × Fin (d ^ (2 * N))) :=
  let m0 : Fin (d ^ (2 * N)) := ⟨0, pow_pos hd (2 * N)⟩
  let σ₀ := (UnitVec.ket m0).pureState
  let hσ₀ := (UnitVec.ket m0).isDensityMatrix_pureState
  fun ψ ↦
    (QuantumChannel.appendRight σ₀ hσ₀).comp
      ((pbspMeasureSelectChannel P ψ).comp (QuantumChannel.reindex (portPairEquiv d N).symm))

/-- Tracing out the memory register after `pbspProcessor P hd ψ` yields `pbspMeasureSelectChannel`.
-/
theorem partialTraceRight_pbspProcessor {d N : ℕ} (P : DeterministicPBSP d N) (hd : 0 < d)
    (ψ : UnitVec (Fin d)) (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    partialTraceRight (pbspProcessor P hd ψ (QuantumChannel.reindex (portPairEquiv d N) ρ)) =
      pbspMeasureSelectChannel P ψ ρ := by
  simp only [pbspProcessor, QuantumChannel.comp_apply, QuantumChannel.appendRight_apply,
    QuantumChannel.reindex_symm_reindex, partialTraceRight_kronecker,
    (UnitVec.ket _).isDensityMatrix_pureState.trace_eq_one, one_smul]

/-- The bipartite unitary `I_A ⊗ U^{⊗N}` acting on Bob's `N` ports (`main.tex:698`). -/
def bobPortsUnitary (d N : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.unitaryGroup (PortReg d N × PortReg d N) ℂ :=
  ⟨(1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ
      tensorFamily (fun _ : Fin N ↦ (U : Matrix (Fin d) (Fin d) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff']
    have hUN : (tensorFamily (fun _ : Fin N ↦ (U : Matrix (Fin d) (Fin d) ℂ)))ᴴ *
        tensorFamily (fun _ : Fin N ↦ (U : Matrix (Fin d) (Fin d) ℂ)) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (tensorFamily_mem_unitaryGroup (fun _ ↦ U.2))
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUN, Matrix.one_kronecker_one]⟩

/-- Action of `pbspMeasureSelectChannel P ψ` on the unitary-rotated resource state
`(I_A ⊗ U^{⊗N}) ρ_{AB} (I_A ⊗ U^{⊗N})ᴴ` equals `U * P.outputState ψ * Uᴴ`. -/
theorem pbspMeasureSelectChannel_bobPortsUnitary {d N : ℕ} (P : DeterministicPBSP d N)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : UnitVec (Fin d)) :
    pbspMeasureSelectChannel P ψ
        ((bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
            (PortReg d N × PortReg d N) ℂ) *
          P.resource *
          (bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
            (PortReg d N × PortReg d N) ℂ)ᴴ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * P.outputState ψ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  rw [pbspMeasureSelectChannel_apply, P.outputState_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [P.unnormPortState_eq]
  exact portTraceOut_conj_unitary_ports x U ((P.measure ψ).effect x) P.resource

/-- **General PBSP-to-UPHP reduction (`main.tex:793`)**: any `(d, N)` deterministic PBSP protocol
(with arbitrary bipartite resource state `P.resource`, pure or mixed) whose worst-case fidelity is
at least `F` induces a `d`-dimensional `√(1 - F)`-`IsMixedApproxUPHP` of memory dimension
`d ^ (2 * N)`. -/
theorem det_pbsp_to_mixed_uphp {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N) {F : ℝ}
    (hF : F ≤ P.worstCaseFidelity) :
    IsMixedApproxUPHP d (d ^ (2 * N)) (Real.sqrt (1 - F)) (pbspProcessor P hd) := by
  intro U
  let ρ_rot : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ :=
    QuantumChannel.conjUnitary (bobPortsUnitary d N U) P.resource
  have hρ_rot : IsDensityMatrix ρ_rot :=
    (QuantumChannel.conjUnitary (bobPortsUnitary d N U)).map_isDensityMatrix P.isDensity_resource
  let ρ_U : Matrix (Fin (d ^ (2 * N))) (Fin (d ^ (2 * N))) ℂ :=
    QuantumChannel.reindex (portPairEquiv d N) ρ_rot
  refine ⟨ρ_U, (QuantumChannel.reindex (portPairEquiv d N)).map_isDensityMatrix hρ_rot,
    fun ψ ↦ ?_⟩
  rw [partialTraceRight_pbspProcessor P hd ψ ρ_rot]
  have hout : pbspMeasureSelectChannel P ψ ρ_rot =
      (U : Matrix (Fin d) (Fin d) ℂ) * P.outputState ψ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simp only [ρ_rot, QuantumChannel.conjUnitary_apply]
    exact pbspMeasureSelectChannel_bobPortsUnitary P U ψ
  rw [hout, traceDistance_conjUnitary U (P.outputState ψ) ψ.pureState]
  have hfid_le : F ≤ fidelity (P.outputState ψ) ψ.pureState :=
    (P.le_worstCaseFidelity_iff hd F).mp hF ψ
  calc
    traceDistance (P.outputState ψ) ψ.pureState
        ≤ Real.sqrt (1 - fidelity (P.outputState ψ) ψ.pureState) :=
          fuchs_van_de_graaf_upper (P.isDensityMatrix_outputState ψ) ψ.isDensityMatrix_pureState
    _ ≤ Real.sqrt (1 - F) := Real.sqrt_le_sqrt (by linarith)

/-- **EPR PBSP-to-UPHP construction (`main.tex:676-705`)**: the canonical `(d, N)` deterministic
PBSP protocol using `N` maximally entangled pairs induces a pure-program `d`-dimensional
`((1 - 1 / d) ^ N)`-UPHP with memory dimension `d ^ (2 * N)`. -/
theorem eprDetPBSP_to_uphp {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    IsApproxUPHP d (d ^ (2 * N)) ((1 - (d : ℝ)⁻¹) ^ N)
      (pbspProcessor (eprDetPBSP d N hd hN) hd) := by
  intro U
  let φ_U : UnitVec (Fin (d ^ (2 * N))) :=
    ((eprResourceVec d N hd).unitaryAct (bobPortsUnitary d N U)).reindex (portPairEquiv d N)
  refine ⟨φ_U, fun ψ ↦ ?_⟩
  have hpure :
      φ_U.pureState =
        QuantumChannel.reindex (portPairEquiv d N)
          ((bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
              (PortReg d N × PortReg d N) ℂ) *
            eprResourceState d N hd *
            (bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
              (PortReg d N × PortReg d N) ℂ)ᴴ) := by
    rw [← QuantumChannel.reindex_pureState, UnitVec.pureState_unitaryAct,
      eprResourceState_eq_pureState]
  rw [hpure, partialTraceRight_pbspProcessor]
  have hout :
      pbspMeasureSelectChannel (eprDetPBSP d N hd hN) ψ
          ((bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
              (PortReg d N × PortReg d N) ℂ) *
            eprResourceState d N hd *
            (bobPortsUnitary d N U : Matrix (PortReg d N × PortReg d N)
              (PortReg d N × PortReg d N) ℂ)ᴴ) =
        (U : Matrix (Fin d) (Fin d) ℂ) * (eprDetPBSP d N hd hN).outputState ψ *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa only [eprDetPBSP_resource] using
      pbspMeasureSelectChannel_bobPortsUnitary (eprDetPBSP d N hd hN) U ψ
  rw [hout, traceDistance_conjUnitary U, traceDistance_eprDetPBSP_outputState hd hN ψ]

/-- Trivial `1`-dimensional-memory UPHP outputting the maximally mixed state `d⁻¹ • I_d` on the
data register; achieves accuracy `1 - 1 / d`. -/
noncomputable def maxMixedUPHP (d : ℕ) (hd : 0 < d) :
    UnitVec (Fin d) → QuantumChannel (Fin 1) (Fin d × Fin 1) :=
  fun _ ↦ QuantumChannel.appendLeft (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (isDensityMatrix_maxMixed hd)

/-- `maxMixedUPHP d hd` is a valid `d`-dimensional `ε`-UPHP whenever `1 - 1 / d ≤ ε`. -/
theorem isApproxUPHP_maxMixedUPHP {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 1 - (d : ℝ)⁻¹ ≤ ε) :
    IsApproxUPHP d 1 ε (maxMixedUPHP d hd) := by
  intro U
  refine ⟨UnitVec.ket 0, fun ψ ↦ ?_⟩
  simp only [maxMixedUPHP, QuantumChannel.appendLeft_apply, partialTraceRight_kronecker,
    (UnitVec.ket (0 : Fin 1)).isDensityMatrix_pureState.trace_eq_one, one_smul]
  rw [← UnitVec.pureState_unitaryAct U ψ, traceDistance_maxMixed_pureState hd (ψ.unitaryAct U)]
  exact hε

/-- **Theorem 4.1 (`thm:construction_uphp`, `main.tex:670-717`)**:
for every dimension `d ≥ 1` and accuracy `ε ∈ (0, 1]`, there exists a `d`-dimensional `ε`-UPHP
with memory dimension `m ≥ 1` satisfying `m ≤ (1 / ε) ^ (4 * d * Real.log d)`. -/
theorem uphp_construction (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (m : ℕ), 1 ≤ m ∧ (m : ℝ) ≤ (1 / ε) ^ (4 * (d : ℝ) * Real.log (d : ℝ)) ∧
      ∃ P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m),
        IsApproxUPHP d m ε P := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1_le_inv : (1 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0, one_mul]
    exact hε1
  by_cases htriv : 1 - (d : ℝ)⁻¹ ≤ ε
  · refine ⟨1, le_rfl, ?_, maxMixedUPHP d hd, isApproxUPHP_maxMixedUPHP hd htriv⟩
    have hexp_nn : 0 ≤ 4 * (d : ℝ) * Real.log (d : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) (Real.log_nonneg hd_ge1)
    simpa using Real.one_le_rpow h1_le_inv hexp_nn
  · push Not at htriv
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      subst hd1
      norm_num at htriv
      linarith
    have hq_pos : 0 < 1 - (d : ℝ)⁻¹ := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      have : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      linarith
    have hlog_q_lt : Real.log (1 - (d : ℝ)⁻¹) < -(d : ℝ)⁻¹ := by
      have hexp_lt : 1 - (d : ℝ)⁻¹ < Real.exp (-(d : ℝ)⁻¹) := by
        have hne : (-(d : ℝ)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hd_pos.ne')
        linarith [Real.add_one_lt_exp hne]
      calc
        Real.log (1 - (d : ℝ)⁻¹) < Real.log (Real.exp (-(d : ℝ)⁻¹)) :=
          Real.log_lt_log hq_pos hexp_lt
        _ = -(d : ℝ)⁻¹ := Real.log_exp _
    have hlog_eps_lt : Real.log ε < -(d : ℝ)⁻¹ :=
      (Real.log_lt_log hε0 htriv).trans hlog_q_lt
    let x : ℝ := (d : ℝ) * Real.log (1 / ε)
    have hx_gt1 : 1 < x := by
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
        rw [one_div, Real.log_inv]
      have h1 : (d : ℝ)⁻¹ < Real.log (1 / ε) := by linarith
      have h2 : (d : ℝ) * (d : ℝ)⁻¹ < (d : ℝ) * Real.log (1 / ε) :=
        mul_lt_mul_of_pos_left h1 hd_pos
      rwa [mul_inv_cancel₀ hd_pos.ne'] at h2
    let N : ℕ := Nat.ceil x
    have hN_ge_x : x ≤ (N : ℝ) := Nat.le_ceil x
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this
    have hN_lt_2x : (N : ℝ) < 2 * x := by
      have hceil : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have herr : (1 - (d : ℝ)⁻¹) ^ N ≤ ε := by
      have hbase : 1 - (d : ℝ)⁻¹ ≤ Real.exp (-(d : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp (-(d : ℝ)⁻¹)]
      calc
        (1 - (d : ℝ)⁻¹) ^ N
            ≤ (Real.exp (-(d : ℝ)⁻¹)) ^ N := pow_le_pow_left₀ hq_pos.le hbase N
        _ = Real.exp ((N : ℝ) * (-(d : ℝ)⁻¹)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (x * (-(d : ℝ)⁻¹)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [inv_pos.mpr hd_pos]
        _ = Real.exp (-Real.log (1 / ε)) := by
              congr 1
              simp only [x]
              field_simp [hd_pos.ne']
        _ = ε := by
              rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε0), one_div, inv_inv]
    have hm_le : ((d ^ (2 * N) : ℕ) : ℝ) ≤ (1 / ε) ^ (4 * (d : ℝ) * Real.log (d : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_def_of_pos (div_pos one_pos hε0)]
      have hpow_exp : (d : ℝ) ^ (2 * N) = Real.exp ((2 * (N : ℝ)) * Real.log (d : ℝ)) := by
        rw [← Real.rpow_natCast (d : ℝ) (2 * N), Real.rpow_def_of_pos hd_pos, Nat.cast_mul,
          Nat.cast_ofNat, mul_comm]
      rw [hpow_exp]
      apply Real.exp_le_exp.mpr
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
      have h2N_le : 2 * (N : ℝ) ≤ 4 * (d : ℝ) * Real.log (1 / ε) := by
        simp only [x] at hN_lt_2x
        linarith
      calc
        2 * (N : ℝ) * Real.log (d : ℝ)
            ≤ (4 * (d : ℝ) * Real.log (1 / ε)) * Real.log (d : ℝ) :=
              mul_le_mul_of_nonneg_right h2N_le hlogd_nn
        _ = Real.log (1 / ε) * (4 * (d : ℝ) * Real.log (d : ℝ)) := by ring
    refine ⟨d ^ (2 * N), Nat.succ_le_of_lt (pow_pos hd (2 * N)), hm_le,
      pbspProcessor (eprDetPBSP d N hd hN_pos) hd, ?_⟩
    intro U
    obtain ⟨φ, hφ⟩ := eprDetPBSP_to_uphp hd hN_pos U
    exact ⟨φ, fun ψ ↦ (hφ ψ).trans herr⟩

end PBSPToUPHP

end Papers.arxiv_2402_18356
