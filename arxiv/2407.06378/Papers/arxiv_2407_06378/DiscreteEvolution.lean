module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v2),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Discrete-Time Quantum State Evolution and Multi-Ancilla Dilation

Formalization of Section 2.1 (`main.tex`, ll. 183–257) of John E. Gough and Nina H. Amini, *An
Exact Formula for Quantum Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v2`),
establishing the discrete-time repeated-interaction and repeated-measurement quantum trajectory
model on `Matrix s s ℂ` with bundled `QuantumChannel` and `QuantumInstrument` bridges:

- **Section 2.1.1 (Unconditional state evolution)**: `uncondStep`, `uncondChannel`, `uncondState`,
  CPTP and density-matrix preservation.
- **Section 2.1.2 (Conditional state evolution)**: `IsMeasurementFamily`, `condStepMap`,
  `condInstrument`, `stepProb`, `condStepState`, and ensemble mixture recovery.
- **Section 2.1.3 (Repeated measurements & multi-ancilla dilation)**: `prefixRecord`, `trajMap`,
  `trajProb`, `predState`, `filteredState`, infinite-record wrappers, and multi-ancilla operators
  `ancillaTensorState`, `embedCoupling`, `embedMeas`, `totalCouplingUnitary`, `measProdOp`, and
  `interleavedDilationOp` with commutation and partial-trace dilation identities.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2407_06378

/-! ### Private matrix and CP-bridge helpers -/

private lemma partialTraceRight_conj_kronecker_eq_sum_kraus {s a : Type*} [Fintype s] [Fintype a]
    (W : Matrix (s × a) (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) :
    ∃ K : (a × a) → Matrix s s ℂ, ∀ ρ : Matrix s s ℂ,
      (W * (ρ ⊗ₖ σ) * Wᴴ).partialTraceRight = ∑ p : a × a, K p * ρ * (K p)ᴴ := by
  classical
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  let S : Matrix a a ℂ := Rᴴ
  have hS : σ = S * Sᴴ := by simpa [S, Matrix.star_eq_conjTranspose] using hR
  let Z : Matrix (s × a) (s × a) ℂ := W * ((1 : Matrix s s ℂ) ⊗ₖ S)
  refine ⟨fun p ↦ Matrix.of fun i j ↦ Z (i, p.1) (j, p.2), fun ρ ↦ ?_⟩
  have hkron : ρ ⊗ₖ (S * Sᴴ) =
      ((1 : Matrix s s ℂ) ⊗ₖ S) * (ρ ⊗ₖ (1 : Matrix a a ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ S)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]; simp
  have hconj : W * (ρ ⊗ₖ σ) * Wᴴ = Z * (ρ ⊗ₖ (1 : Matrix a a ℂ)) * Zᴴ := by
    rw [hS, hkron]; simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj]; ext i₁ i₂
  simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun c₂ _ ↦ congrArg (· * star (Z (i₂, b) (j₂, c₂))) <|
      Finset.sum_congr rfl fun j₁ _ ↦ ?_).trans Finset.sum_comm
  rw [Finset.sum_eq_single c₂]
  · simp
  · intro c₁ _ hc₁; simp [hc₁]
  · intro hc₂; exact absurd (Finset.mem_univ c₂) hc₂

private lemma isTracePreserving_toCStarMatrixEnd {s : Type*} [Fintype s]
    {Φ : Module.End ℂ (Matrix s s ℂ)} (hΦ : Matrix.IsTracePreserving Φ) :
    QuantumInformation.IsTracePreserving (Matrix.toCStarMatrixEnd Φ) := fun X ↦ by
  rw [Matrix.toCStarMatrixEnd_apply, CStarMatrix.trace_ofMatrix, hΦ, CStarMatrix.trace_def]

private lemma partialTraceRight_sum_one_kronecker_conj {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a] [Fintype Y]
    {M : Y → Matrix a a ℂ} (hM : ∑ y : Y, (M y)ᴴ * M y = 1) (Z : Matrix (s × a) (s × a) ℂ) :
    ∑ y : Y, (((1 : Matrix s s ℂ) ⊗ₖ M y) * Z * ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).partialTraceRight =
      Z.partialTraceRight := by
  ext i j; simp only [Matrix.sum_apply, Matrix.partialTraceRight_apply]
  let Zij : Matrix a a ℂ := Matrix.of fun b₁ b₂ ↦ Z (i, b₁) (j, b₂)
  have htr (y : Y) :
      ∑ b : a, (((1 : Matrix s s ℂ) ⊗ₖ M y) * Z * ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ) (i, b) (j, b) =
        ((M y)ᴴ * M y * Zij).trace := by
    have hentry (b : a) :
        (((1 : Matrix s s ℂ) ⊗ₖ M y) * Z * ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ) (i, b) (j, b) =
          (M y * Zij * (M y)ᴴ) b b := by
      simp [Zij, Matrix.mul_apply, Matrix.conjTranspose_kronecker, Fintype.sum_prod_type,
        Matrix.one_apply]
    simp_rw [hentry]; change (M y * Zij * (M y)ᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [htr, ← Matrix.trace_sum, ← Finset.sum_mul, hM, Matrix.one_mul]; rfl

/-! ### Section 2.1.1: Unconditional State Evolution -/

section UnconditionalEvolution

variable {s a : Type*} [Fintype s] [Fintype a]

/-- Unconditional evolution $\mathcal{V}_s \rho = \mathrm{tr}_a(V(\rho\otimes\sigma)V^*)$. -/
def uncondStep (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) :
    Module.End ℂ (Matrix s s ℂ) where
  toFun ρ := (V * (ρ ⊗ₖ σ) * Vᴴ).partialTraceRight
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add]
  map_smul' c ρ := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceRight_smul,
      RingHom.id_apply]

theorem uncondStep_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) :
    ⇑(uncondStep V σ) = fun ρ ↦ (V * (ρ ⊗ₖ σ) * Vᴴ).partialTraceRight := by rfl

@[simp, grind =] theorem uncondStep_apply (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (ρ : Matrix s s ℂ) : uncondStep V σ ρ = (V * (ρ ⊗ₖ σ) * Vᴴ).partialTraceRight := by rfl

theorem isCompletelyPositive_uncondStep {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) : Matrix.IsCompletelyPositive (uncondStep V σ) := by
  obtain ⟨K, hK⟩ := partialTraceRight_conj_kronecker_eq_sum_kraus V hσ
  exact Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose K hK

theorem posSemidef_uncondStep {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    {ρ : Matrix s s ℂ} (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    (uncondStep V σ ρ).PosSemidef := (isCompletelyPositive_uncondStep hσ).posSemidef hρ

theorem isTracePreserving_uncondStep [DecidableEq s] [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ}
    (hσ : σ.IsDensityMatrix) : Matrix.IsTracePreserving (uncondStep V σ) := fun ρ ↦ by
  rw [uncondStep_apply, Matrix.trace_partialTraceRight,
    Matrix.trace_conj_of_conjTranspose_mul_self (Matrix.mem_unitaryGroup_iff'.mp hV),
    Matrix.trace_kronecker, hσ.trace, mul_one]

theorem isCPTP_uncondStep [DecidableEq s] [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ}
    (hσ : σ.IsDensityMatrix) : Matrix.IsCPTP (uncondStep V σ) :=
  ⟨isCompletelyPositive_uncondStep hσ.posSemidef, isTracePreserving_uncondStep hV hσ⟩

theorem isDensityMatrix_uncondStep [DecidableEq s] [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) {σ : Matrix a a ℂ}
    (hσ : σ.IsDensityMatrix) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    (uncondStep V σ ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_uncondStep hσ.posSemidef hρ.posSemidef,
    (isTracePreserving_uncondStep hV hσ ρ).trans hρ.trace⟩

/-- $\mathcal{V}_s$ bundled as a `QuantumInformation.QuantumChannel s s`. -/
def uncondChannel [DecidableEq s] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    (σ : Matrix a a ℂ) (hσ : σ.IsDensityMatrix) : QuantumInformation.QuantumChannel s s :=
  QuantumInformation.QuantumChannel.mk
    { toLinearMap := Matrix.toCStarMatrixEnd (uncondStep V σ)
      map_cstarMatrix_nonneg' := isCompletelyPositive_uncondStep hσ.posSemidef }
    (isTracePreserving_toCStarMatrixEnd (isTracePreserving_uncondStep hV hσ))

@[simp, grind =] theorem uncondChannel_apply [DecidableEq s] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    (σ : Matrix a a ℂ) (hσ : σ.IsDensityMatrix) (X : CStarMatrix s s ℂ) :
    uncondChannel V hV σ hσ X =
      CStarMatrix.ofMatrix (uncondStep V σ (CStarMatrix.ofMatrix.symm X)) := by rfl

/-- Unconditional system state $\rho_n = \mathcal{V}_s^n \rho_0$ after $n$ steps. -/
def uncondState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : Matrix s s ℂ := (uncondStep V σ)^[n] ρ₀

theorem uncondState_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (n : ℕ)
    (ρ₀ : Matrix s s ℂ) : uncondState V σ n ρ₀ = (uncondStep V σ)^[n] ρ₀ := by rfl

@[simp, grind =] theorem uncondState_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (ρ₀ : Matrix s s ℂ) : uncondState V σ 0 ρ₀ = ρ₀ := by rfl

@[simp, grind =] theorem uncondState_succ (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (n : ℕ) (ρ₀ : Matrix s s ℂ) :
    uncondState V σ (n + 1) ρ₀ = uncondStep V σ (uncondState V σ n ρ₀) :=
  Function.iterate_succ_apply' (uncondStep V σ) n ρ₀

theorem uncondState_add (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (m k : ℕ)
    (ρ₀ : Matrix s s ℂ) :
    uncondState V σ (m + k) ρ₀ = (uncondStep V σ)^[m] (uncondState V σ k ρ₀) :=
  Function.iterate_add_apply (uncondStep V σ) m k ρ₀

theorem posSemidef_uncondState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (n : ℕ) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (uncondState V σ n ρ₀).PosSemidef := by
  induction n with
  | zero => exact uncondState_zero V σ ρ₀ ▸ hρ₀
  | succ n ih => exact uncondState_succ V σ n ρ₀ ▸ posSemidef_uncondStep hσ ih

theorem isDensityMatrix_uncondState [DecidableEq s] [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) (n : ℕ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    (uncondState V σ n ρ₀).IsDensityMatrix := by
  induction n with
  | zero => exact uncondState_zero V σ ρ₀ ▸ hρ₀
  | succ n ih => exact uncondState_succ V σ n ρ₀ ▸ isDensityMatrix_uncondStep hV hσ ih

end UnconditionalEvolution

/-! ### Section 2.1.2: Conditional State Evolution -/

section ConditionalEvolution

/-- Completeness relation $\sum_y M_y^* M_y = I_a$ for ancilla measurement operators $\{M_y\}$. -/
def IsMeasurementFamily {a Y : Type*} [Fintype a] [DecidableEq a] [Fintype Y]
    (M : Y → Matrix a a ℂ) : Prop := ∑ y : Y, (M y)ᴴ * M y = 1

theorem isMeasurementFamily_def {a Y : Type*} [Fintype a] [DecidableEq a] [Fintype Y]
    (M : Y → Matrix a a ℂ) : IsMeasurementFamily M = (∑ y : Y, (M y)ᴴ * M y = 1) := by rfl

@[simp, grind =] theorem isMeasurementFamily_iff {a Y : Type*} [Fintype a] [DecidableEq a]
    [Fintype Y] {M : Y → Matrix a a ℂ} :
    IsMeasurementFamily M ↔ ∑ y : Y, (M y)ᴴ * M y = 1 := by rfl

variable {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]

/-- Conditional map $\mathcal{M}_y \rho = \mathrm{tr}_a(M_y V(\rho\otimes\sigma)V^* M_y^*)$. -/
def condStepMap (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (y : Y) : Module.End ℂ (Matrix s s ℂ) where
  toFun ρ := (((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
    ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).partialTraceRight
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.partialTraceRight_add]
  map_smul' c ρ := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.partialTraceRight_smul, RingHom.id_apply]

theorem condStepMap_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (y : Y) :
    ⇑(condStepMap V σ M y) = fun ρ ↦
      (((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
        ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).partialTraceRight := by rfl

@[simp, grind =] theorem condStepMap_apply (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (y : Y) (ρ : Matrix s s ℂ) :
    condStepMap V σ M y ρ =
      (((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
        ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).partialTraceRight := by rfl

theorem isCompletelyPositive_condStepMap {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (y : Y) :
    Matrix.IsCompletelyPositive (condStepMap V σ M y) := by
  let W : Matrix (s × a) (s × a) ℂ := ((1 : Matrix s s ℂ) ⊗ₖ M y) * V
  obtain ⟨K, hK⟩ := partialTraceRight_conj_kronecker_eq_sum_kraus W hσ
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose K fun ρ ↦ ?_
  have hconj : ((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
      ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ = W * (ρ ⊗ₖ σ) * Wᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [condStepMap_apply, hconj, hK ρ]

theorem posSemidef_condStepMap {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (y : Y) {ρ : Matrix s s ℂ}
    (hρ : ρ.PosSemidef) : (condStepMap V σ M y ρ).PosSemidef :=
  (isCompletelyPositive_condStepMap hσ M y).posSemidef hρ

theorem sum_condStepMap_eq_uncondStep [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) (ρ : Matrix s s ℂ) :
    ∑ y : Y, condStepMap V σ M y ρ = uncondStep V σ ρ := by
  have hassoc (y : Y) :
      ((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ * ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ =
        ((1 : Matrix s s ℂ) ⊗ₖ M y) * (V * (ρ ⊗ₖ σ) * Vᴴ) * ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ := by
    simp only [Matrix.mul_assoc]
  simp_rw [condStepMap_apply, hassoc]
  exact partialTraceRight_sum_one_kronecker_conj (isMeasurementFamily_iff.mp hM) _

theorem sum_condStepMap [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) : ∑ y : Y, condStepMap V σ M y = uncondStep V σ := by
  ext ρ i j; simpa only [LinearMap.sum_apply, Matrix.sum_apply] using
    congrArg (fun A : Matrix s s ℂ ↦ A i j) (sum_condStepMap_eq_uncondStep V σ hM ρ)

/-- $\{\mathcal{M}_y\}_{y \in Y}$ bundled as a `QuantumInformation.QuantumInstrument s s Y`. -/
def condInstrument [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    (σ : Matrix a a ℂ) (hσ : σ.IsDensityMatrix)
    (M : Y → Matrix a a ℂ) (hM : IsMeasurementFamily M) :
    QuantumInformation.QuantumInstrument s s Y :=
  QuantumInformation.QuantumInstrument.mk
    (fun y ↦ { toLinearMap := Matrix.toCStarMatrixEnd (condStepMap V σ M y)
               map_cstarMatrix_nonneg' := isCompletelyPositive_condStepMap hσ.posSemidef M y })
    (fun X ↦ by
      rw [CompletelyPositiveMap.toLinearMap_sumCP, LinearMap.sum_apply, CStarMatrix.trace_sum]
      simp_rw [Matrix.toCStarMatrixEnd_apply, CStarMatrix.trace_ofMatrix]
      rw [← Matrix.trace_sum, sum_condStepMap_eq_uncondStep V σ hM]
      simpa [Matrix.toCStarMatrixEnd_apply] using
        isTracePreserving_toCStarMatrixEnd (isTracePreserving_uncondStep hV hσ) X)

@[simp, grind =] theorem condInstrument_apply [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    (σ : Matrix a a ℂ) (hσ : σ.IsDensityMatrix)
    (M : Y → Matrix a a ℂ) (hM : IsMeasurementFamily M) (y : Y) (X : CStarMatrix s s ℂ) :
    condInstrument V hV σ hσ M hM y X =
      CStarMatrix.ofMatrix (condStepMap V σ M y (CStarMatrix.ofMatrix.symm X)) := by rfl

@[simp] theorem totalChannel_condInstrument [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    (σ : Matrix a a ℂ) (hσ : σ.IsDensityMatrix)
    (M : Y → Matrix a a ℂ) (hM : IsMeasurementFamily M) :
    (condInstrument V hV σ hσ M hM).totalChannel = uncondChannel V hV σ hσ := by
  ext X i j
  rw [QuantumInformation.QuantumInstrument.totalChannel_apply, uncondChannel_apply]
  simp only [condInstrument_apply, CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply,
    ← sum_condStepMap_eq_uncondStep V σ hM (CStarMatrix.ofMatrix.symm X), Matrix.sum_apply]

/-- One-step Born probability $p(y) = \mathrm{Re}\,\mathrm{tr}_s(\mathcal{M}_y \rho)$. -/
def stepProb (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (ρ : Matrix s s ℂ) (y : Y) : ℝ := RCLike.re (condStepMap V σ M y ρ).trace

theorem stepProb_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) :
    stepProb V σ M ρ = fun y ↦ RCLike.re (condStepMap V σ M y ρ).trace := by rfl

@[simp, grind =] theorem stepProb_apply (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) (y : Y) :
    stepProb V σ M ρ y = RCLike.re (condStepMap V σ M y ρ).trace := by rfl

theorem trace_condStepMap_eq_joint_trace (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) (y : Y) :
    (condStepMap V σ M y ρ).trace =
      (((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
        ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).trace := by
  rw [condStepMap_apply, Matrix.trace_partialTraceRight]

theorem stepProb_eq_re_joint_trace (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) (y : Y) :
    stepProb V σ M ρ y =
      RCLike.re ((((1 : Matrix s s ℂ) ⊗ₖ M y) * V * (ρ ⊗ₖ σ) * Vᴴ *
        ((1 : Matrix s s ℂ) ⊗ₖ M y)ᴴ).trace) := by
  rw [stepProb_apply, trace_condStepMap_eq_joint_trace]

theorem trace_condStepMap_eq_ofReal_stepProb {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) (y : Y) :
    (condStepMap V σ M y ρ).trace = (stepProb V σ M ρ y : ℂ) := by
  have hH := (posSemidef_condStepMap (V := V) hσ M y hρ).isHermitian
  have hconj : star (condStepMap V σ M y ρ).trace = (condStepMap V σ M y ρ).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  rw [stepProb_apply]
  exact Complex.ext rfl ((Complex.conj_eq_iff_im.mp hconj).trans (Complex.ofReal_im _).symm)

theorem stepProb_nonneg {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) (y : Y) :
    0 ≤ stepProb V σ M ρ y := by
  simpa [stepProb_apply] using (posSemidef_condStepMap (V := V) hσ M y hρ).trace_nonneg.1

theorem sum_stepProb_eq_one [DecidableEq a] [Fintype Y]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ y : Y, stepProb V σ M ρ y = 1 := by
  simp only [stepProb_apply, ← map_sum, ← Matrix.trace_sum,
    sum_condStepMap_eq_uncondStep V σ hM ρ]
  exact (isDensityMatrix_uncondStep hV hσ hρ).re_trace

theorem condStepMap_eq_zero_iff_stepProb_eq_zero {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ}
    (hρ : ρ.PosSemidef) (y : Y) :
    condStepMap V σ M y ρ = 0 ↔ stepProb V σ M ρ y = 0 := by
  rw [stepProb_apply]; exact (posSemidef_condStepMap (V := V) hσ M y hρ).re_trace_eq_zero_iff.symm

/-- One-step conditioned state $\widehat{\rho}(y) = p(y)^{-1} \mathcal{M}_y \rho$. -/
def condStepState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (ρ : Matrix s s ℂ) (y : Y) : Matrix s s ℂ :=
  (stepProb V σ M ρ y)⁻¹ • condStepMap V σ M y ρ

theorem condStepState_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) :
    condStepState V σ M ρ = fun y ↦ (stepProb V σ M ρ y)⁻¹ • condStepMap V σ M y ρ := by rfl

@[simp, grind =] theorem condStepState_apply (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (ρ : Matrix s s ℂ) (y : Y) :
    condStepState V σ M ρ y = (stepProb V σ M ρ y)⁻¹ • condStepMap V σ M y ρ := by rfl

theorem condStepState_eq_zero_of_stepProb_eq_zero {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} {M : Y → Matrix a a ℂ} {ρ : Matrix s s ℂ} {y : Y}
    (hp : stepProb V σ M ρ y = 0) : condStepState V σ M ρ y = 0 := by
  rw [condStepState_apply, hp, inv_zero, zero_smul]

theorem posSemidef_condStepState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) (y : Y) :
    (condStepState V σ M ρ y).PosSemidef := by
  have hp : 0 ≤ (stepProb V σ M ρ y)⁻¹ := inv_nonneg.mpr (stepProb_nonneg hσ M hρ y)
  have hsmul : ((stepProb V σ M ρ y)⁻¹ : ℝ) • condStepMap V σ M y ρ =
      (((stepProb V σ M ρ y)⁻¹ : ℝ) : ℂ) • condStepMap V σ M y ρ := by ext; simp [Complex.real_smul]
  rw [condStepState_apply, hsmul]; exact (posSemidef_condStepMap hσ M y hρ).smul (by simpa using hp)

theorem isDensityMatrix_condStepState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) {y : Y}
    (hp : 0 < stepProb V σ M ρ y) : (condStepState V σ M ρ y).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_condStepState hσ M hρ y, ?_⟩
  rw [condStepState_apply, Matrix.trace_smul, trace_condStepMap_eq_ofReal_stepProb hσ M hρ y,
    Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

theorem stepProb_smul_condStepState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) (y : Y) :
    stepProb V σ M ρ y • condStepState V σ M ρ y = condStepMap V σ M y ρ := by
  by_cases hp : stepProb V σ M ρ y = 0
  · rw [hp, zero_smul, (condStepMap_eq_zero_iff_stepProb_eq_zero hσ M hρ y).mpr hp]
  · rw [condStepState_apply, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem sum_stepProb_smul_condStepState [DecidableEq a] [Fintype Y]
    {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {ρ : Matrix s s ℂ} (hρ : ρ.PosSemidef) :
    ∑ y : Y, stepProb V σ M ρ y • condStepState V σ M ρ y = uncondStep V σ ρ := by
  simp_rw [stepProb_smul_condStepState hσ M hρ]; exact sum_condStepMap_eq_uncondStep V σ hM ρ

end ConditionalEvolution

/-! ### Section 2.1.3: Repeated Measurements and Quantum Filtering -/

section RepeatedMeasurements

private lemma iterate_linearMap_real_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Module.End ℂ E) (k : ℕ) (c : ℝ) (x : E) :
    (⇑f)^[k] ((c : ℂ) • x) = (c : ℂ) • (⇑f)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- Prefix restriction $\mathbf{y}[m] = (y_1, \ldots, y_m)$ of $\mathbf{y} : \mathbb{N} \to Y$. -/
def prefixRecord {Y : Type*} (m : ℕ) (y : ℕ → Y) : Fin m → Y := fun j ↦ y j.1

theorem prefixRecord_def {Y : Type*} (m : ℕ) (y : ℕ → Y) :
    prefixRecord m y = fun j ↦ y j.1 := by rfl

@[simp, grind =] theorem prefixRecord_apply {Y : Type*} (m : ℕ) (y : ℕ → Y) (j : Fin m) :
    prefixRecord m y j = y j.1 := by rfl

theorem prefixRecord_congr {Y : Type*} {m : ℕ} {y₁ y₂ : ℕ → Y}
    (h : ∀ j < m, y₁ j = y₂ j) : prefixRecord m y₁ = prefixRecord m y₂ := funext fun j ↦ h j.1 j.2

variable {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]

/-- Iterated trajectory operation $\mathcal{M}_{y_m} \circ \cdots \circ \mathcal{M}_{y_1}$. -/
def trajMap (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) :
    (m : ℕ) → (Fin m → Y) → Module.End ℂ (Matrix s s ℂ)
  | 0, _ => LinearMap.id
  | m + 1, w => condStepMap V σ M (w (Fin.last m)) ∘ₗ trajMap V σ M m (Fin.init w)

@[simp, grind =] theorem trajMap_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (w : Fin 0 → Y) : trajMap V σ M 0 w = LinearMap.id := by rfl

theorem trajMap_succ (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (m : ℕ) (w : Fin (m + 1) → Y) :
    trajMap V σ M (m + 1) w =
      condStepMap V σ M (w (Fin.last m)) ∘ₗ trajMap V σ M m (Fin.init w) := by rfl

theorem trajMap_succ_apply (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin (m + 1) → Y) (ρ₀ : Matrix s s ℂ) :
    trajMap V σ M (m + 1) w ρ₀ =
      condStepMap V σ M (w (Fin.last m)) (trajMap V σ M m (Fin.init w) ρ₀) := by rfl

@[simp, grind =] theorem trajMap_snoc (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y) (y : Y) :
    trajMap V σ M (m + 1) (Fin.snoc w y) = condStepMap V σ M y ∘ₗ trajMap V σ M m w := by
  rw [trajMap_succ, Fin.snoc_last, Fin.init_snoc]

theorem isCompletelyPositive_trajMap {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y) :
    Matrix.IsCompletelyPositive (trajMap V σ M m w) := by
  induction m with
  | zero => rw [trajMap_zero]; exact Matrix.isCompletelyPositive_id
  | succ m ih =>
    rw [trajMap_succ]
    exact (isCompletelyPositive_condStepMap hσ M (w (Fin.last m))).comp (ih (Fin.init w))

theorem posSemidef_trajMap {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (trajMap V σ M m w ρ₀).PosSemidef := (isCompletelyPositive_trajMap hσ M m w).posSemidef hρ₀

theorem sum_last_trajMap [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) (m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    ∑ y : Y, trajMap V σ M (m + 1) (Fin.snoc w y) ρ₀ =
      uncondStep V σ (trajMap V σ M m w ρ₀) := by
  simp only [trajMap_snoc, LinearMap.comp_apply]
  exact sum_condStepMap_eq_uncondStep V σ hM (trajMap V σ M m w ρ₀)

theorem sum_trajMap_eq_uncondState [DecidableEq a] [Fintype Y]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) (m : ℕ) (ρ₀ : Matrix s s ℂ) :
    ∑ w : Fin m → Y, trajMap V σ M m w ρ₀ = uncondState V σ m ρ₀ := by
  induction m with
  | zero => simp [Finset.univ_unique]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Y)), Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]; rw [Finset.sum_comm]
    simp_rw [sum_last_trajMap V σ hM m _ ρ₀, ← map_sum, ih, uncondState_succ]

/-- Probability $p(y_1, \ldots, y_m)$ of observing finite record $w : \mathrm{Fin}\,m \to Y$. -/
def trajProb {m : ℕ} (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) : ℝ := RCLike.re (trajMap V σ M m w ρ₀).trace

theorem trajProb_def {m : ℕ} (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    trajProb V σ M w ρ₀ = RCLike.re (trajMap V σ M m w ρ₀).trace := by rfl

@[simp, grind =] theorem trajProb_zero (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (w : Fin 0 → Y) (ρ₀ : Matrix s s ℂ) :
    trajProb V σ M w ρ₀ = RCLike.re ρ₀.trace := by simp [trajProb_def]

@[simp, grind =] theorem trajProb_snoc {m : ℕ} (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (w : Fin m → Y) (y : Y) (ρ₀ : Matrix s s ℂ) :
    trajProb V σ M (Fin.snoc w y) ρ₀ = stepProb V σ M (trajMap V σ M m w ρ₀) y := by
  simp [trajProb_def]

theorem trace_trajMap_eq_ofReal_trajProb {m : ℕ} {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (trajMap V σ M m w ρ₀).trace = (trajProb V σ M w ρ₀ : ℂ) := by
  have hH := (posSemidef_trajMap (V := V) hσ M m w hρ₀).isHermitian
  have hconj : star (trajMap V σ M m w ρ₀).trace = (trajMap V σ M m w ρ₀).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  rw [trajProb_def]
  exact Complex.ext rfl ((Complex.conj_eq_iff_im.mp hconj).trans (Complex.ofReal_im _).symm)

theorem trajProb_nonneg {m : ℕ} {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : 0 ≤ trajProb V σ M w ρ₀ := by
  simpa [trajProb_def] using (posSemidef_trajMap (V := V) hσ M m w hρ₀).trace_nonneg.1

theorem sum_last_trajProb [DecidableEq a] [Fintype Y] {m : ℕ}
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    ∑ y : Y, trajProb V σ M (Fin.snoc w y) ρ₀ = trajProb V σ M w ρ₀ := by
  simp only [trajProb_def, ← map_sum, ← Matrix.trace_sum, sum_last_trajMap V σ hM m w ρ₀]
  rw [isTracePreserving_uncondStep hV hσ]

theorem sum_trajProb_eq_one [DecidableEq a] [Fintype Y] {m : ℕ}
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) {M : Y → Matrix a a ℂ}
    (hM : IsMeasurementFamily M) {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    ∑ w : Fin m → Y, trajProb V σ M w ρ₀ = 1 := by
  simp only [trajProb_def, ← map_sum, ← Matrix.trace_sum, sum_trajMap_eq_uncondState V σ hM m ρ₀]
  exact (isDensityMatrix_uncondState hV hσ m hρ₀).re_trace

theorem trajMap_eq_zero_iff_trajProb_eq_zero {m : ℕ} {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    trajMap V σ M m w ρ₀ = 0 ↔ trajProb V σ M w ρ₀ = 0 := by
  rw [trajProb_def]; exact (posSemidef_trajMap (V := V) hσ M m w hρ₀).re_trace_eq_zero_iff.symm

/-- Conditional state $\widehat{\rho}_{n|m}(w)$ at step $n$ given $w : \mathrm{Fin}\,m \to Y$. -/
def predState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) : Matrix s s ℂ :=
  (trajProb V σ M w ρ₀)⁻¹ • (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀)

theorem predState_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    predState V σ M n m w ρ₀ =
      (trajProb V σ M w ρ₀)⁻¹ • (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) := by rfl

/-- Filtered quantum state $\widehat{\rho}_m(w) = \widehat{\rho}_{m|m}(w)$. -/
def filteredState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) : Matrix s s ℂ := predState V σ M m m w ρ₀

theorem filteredState_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    filteredState V σ M m w ρ₀ = predState V σ M m m w ρ₀ := by rfl

theorem filteredState_eq_inv_smul_trajMap (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    filteredState V σ M m w ρ₀ = (trajProb V σ M w ρ₀)⁻¹ • trajMap V σ M m w ρ₀ := by
  rw [filteredState_def, predState_def, Nat.sub_self, Function.iterate_zero_apply]

theorem predState_eq_iterate_filteredState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n m : ℕ) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    predState V σ M n m w ρ₀ = (uncondStep V σ)^[n - m] (filteredState V σ M m w ρ₀) := by
  have hsmul (X : Matrix s s ℂ) :
      (trajProb V σ M w ρ₀)⁻¹ • X = (((trajProb V σ M w ρ₀)⁻¹ : ℝ) : ℂ) • X := by
    ext; simp [Complex.real_smul]
  rw [predState_def, filteredState_eq_inv_smul_trajMap, hsmul, hsmul, iterate_linearMap_real_smul]

theorem predState_succ_left (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    predState V σ M (n + 1) m w ρ₀ = uncondStep V σ (predState V σ M n m w ρ₀) := by
  rw [predState_eq_iterate_filteredState, predState_eq_iterate_filteredState, Nat.succ_sub hm,
    Function.iterate_succ_apply']

theorem predState_eq_zero_of_trajProb_eq_zero {V : Matrix (s × a) (s × a) ℂ}
    {σ : Matrix a a ℂ} {M : Y → Matrix a a ℂ} (n : ℕ) {m : ℕ} {w : Fin m → Y}
    {ρ₀ : Matrix s s ℂ} (hp : trajProb V σ M w ρ₀ = 0) : predState V σ M n m w ρ₀ = 0 := by
  rw [predState_def, hp, inv_zero, zero_smul]

theorem posSemidef_predState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (n m : ℕ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : (predState V σ M n m w ρ₀).PosSemidef := by
  have hp : 0 ≤ (trajProb V σ M w ρ₀)⁻¹ := inv_nonneg.mpr (trajProb_nonneg hσ M w hρ₀)
  have hiter :=
    posSemidef_uncondState (V := V) hσ (n - m) (posSemidef_trajMap (V := V) hσ M m w hρ₀)
  have hsmul : (trajProb V σ M w ρ₀)⁻¹ • (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) =
      (((trajProb V σ M w ρ₀)⁻¹ : ℝ) : ℂ) • (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) := by
    ext; simp [Complex.real_smul]
  rw [predState_def, hsmul]; exact hiter.smul (by simpa using hp)

theorem posSemidef_filteredState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (m : ℕ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) : (filteredState V σ M m w ρ₀).PosSemidef :=
  posSemidef_predState hσ M m m w hρ₀

theorem isDensityMatrix_filteredState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) {m : ℕ} {w : Fin m → Y}
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) (hp : 0 < trajProb V σ M w ρ₀) :
    (filteredState V σ M m w ρ₀).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_filteredState hσ M m w hρ₀, ?_⟩
  rw [filteredState_eq_inv_smul_trajMap, Matrix.trace_smul,
    trace_trajMap_eq_ofReal_trajProb hσ M w hρ₀, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

theorem isDensityMatrix_predState [DecidableEq a]
    {V : Matrix (s × a) (s × a) ℂ} (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.IsDensityMatrix) (M : Y → Matrix a a ℂ) (n : ℕ) {m : ℕ}
    {w : Fin m → Y} {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) (hp : 0 < trajProb V σ M w ρ₀) :
    (predState V σ M n m w ρ₀).IsDensityMatrix := by
  rw [predState_eq_iterate_filteredState, ← uncondState_def]
  exact isDensityMatrix_uncondState hV hσ (n - m)
    (isDensityMatrix_filteredState hσ.posSemidef M hρ₀ hp)

theorem trajProb_smul_predState {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (M : Y → Matrix a a ℂ) (n m : ℕ) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    trajProb V σ M w ρ₀ • predState V σ M n m w ρ₀ =
      (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) := by
  by_cases hp : trajProb V σ M w ρ₀ = 0
  · have hz := (trajMap_eq_zero_iff_trajProb_eq_zero (V := V) hσ M w hρ₀).mpr hp
    have h0 : (0 : Matrix s s ℂ) = ((0 : ℝ) : ℂ) • (0 : Matrix s s ℂ) := by simp
    rw [hp, zero_smul, hz, h0, iterate_linearMap_real_smul]; simp
  · rw [predState_def, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem sum_trajProb_smul_predState [DecidableEq a] [Fintype Y]
    {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    ∑ w : Fin m → Y, trajProb V σ M w ρ₀ • predState V σ M n m w ρ₀ = uncondState V σ n ρ₀ := by
  have hlin (k : ℕ) :
      ∑ w : Fin m → Y, (uncondStep V σ)^[k] (trajMap V σ M m w ρ₀) =
        (uncondStep V σ)^[k] (∑ w : Fin m → Y, trajMap V σ M m w ρ₀) := by
    induction k with
    | zero => rfl
    | succ k ih => simp_rw [Function.iterate_succ_apply']; rw [← map_sum, ih]
  simp_rw [trajProb_smul_predState hσ M n m _ hρ₀]
  rw [hlin (n - m), sum_trajMap_eq_uncondState V σ hM m ρ₀, ← uncondState_add,
    Nat.sub_add_cancel hm]

theorem posSemidef_sub_trajProb_smul_predState [DecidableEq a] [Fintype Y]
    {V : Matrix (s × a) (s × a) ℂ} {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    {M : Y → Matrix a a ℂ} (hM : IsMeasurementFamily M) {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (uncondState V σ n ρ₀ - trajProb V σ M w ρ₀ • predState V σ M n m w ρ₀).PosSemidef := by
  classical
  rw [← sum_trajProb_smul_predState hσ hM hm hρ₀,
    ← Finset.add_sum_erase Finset.univ
      (fun u : Fin m → Y ↦ trajProb V σ M u ρ₀ • predState V σ M n m u ρ₀) (Finset.mem_univ w),
    add_sub_cancel_left]
  refine Matrix.posSemidef_sum _ fun u _ ↦ ?_
  rw [trajProb_smul_predState hσ M n m u hρ₀, ← uncondState_def]
  exact posSemidef_uncondState hσ (n - m) (posSemidef_trajMap hσ M m u hρ₀)

/-- Record probability $p_m(\mathbf{y}) = p(\mathbf{y}[m])$ for $\mathbf{y} : \mathbb{N} \to Y$. -/
def recordProb (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) : ℝ := trajProb V σ M (prefixRecord m y) ρ₀

theorem recordProb_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    recordProb V σ M m y ρ₀ = trajProb V σ M (prefixRecord m y) ρ₀ := by rfl

@[simp, grind =] theorem recordProb_eq_trajProb (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    recordProb V σ M m y ρ₀ = trajProb V σ M (prefixRecord m y) ρ₀ := by rfl

/-- Predicted state $\widehat{\rho}_{n|m}(\mathbf{y}) = \widehat{\rho}_{n|m}(\mathbf{y}[m])$. -/
def recordPredState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    (n m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) : Matrix s s ℂ :=
  predState V σ M n m (prefixRecord m y) ρ₀

theorem recordPredState_def (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    recordPredState V σ M n m y ρ₀ = predState V σ M n m (prefixRecord m y) ρ₀ := by rfl

@[simp, grind =] theorem recordPredState_eq_predState (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (n m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    recordPredState V σ M n m y ρ₀ = predState V σ M n m (prefixRecord m y) ρ₀ := by rfl

/-- Filtered state $\widehat{\rho}_m(\mathbf{y}) = \widehat{\rho}_{m|m}(\mathbf{y})$. -/
def recordFilteredState (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) : Matrix s s ℂ :=
  filteredState V σ M m (prefixRecord m y) ρ₀

@[simp, grind =] theorem recordFilteredState_eq_filteredState (V : Matrix (s × a) (s × a) ℂ)
    (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ) (m : ℕ) (y : ℕ → Y) (ρ₀ : Matrix s s ℂ) :
    recordFilteredState V σ M m y ρ₀ = filteredState V σ M m (prefixRecord m y) ρ₀ := by rfl

theorem recordProb_congr_of_prefix_eq (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) {m : ℕ} {y₁ y₂ : ℕ → Y} (h : ∀ j < m, y₁ j = y₂ j)
    (ρ₀ : Matrix s s ℂ) : recordProb V σ M m y₁ ρ₀ = recordProb V σ M m y₂ ρ₀ := by
  rw [recordProb_eq_trajProb, recordProb_eq_trajProb, prefixRecord_congr h]

theorem recordPredState_congr_of_prefix_eq (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ)
    (M : Y → Matrix a a ℂ) (n : ℕ) {m : ℕ} {y₁ y₂ : ℕ → Y} (h : ∀ j < m, y₁ j = y₂ j)
    (ρ₀ : Matrix s s ℂ) : recordPredState V σ M n m y₁ ρ₀ = recordPredState V σ M n m y₂ ρ₀ := by
  rw [recordPredState_eq_predState, recordPredState_eq_predState, prefixRecord_congr h]

end RepeatedMeasurements

/-! ### Multi-Ancilla Tensor Dilation -/

section MultiAncillaDilation

private def ancillaSplitEquiv (s a : Type*) (n : ℕ) (k : Fin n) :
    s × (Fin n → a) ≃ (s × a) × ({j : Fin n // j ≠ k} → a) :=
  ((Equiv.prodCongrRight fun _ : s ↦
      (Matrix.piSplitRight k (fun _ : Fin n ↦ a)).trans (Equiv.prodComm _ _)).trans
    (Equiv.prodAssoc s a ({j : Fin n // j ≠ k} → a)).symm)

private lemma submatrix_equiv_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix β β ℂ) : A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun z ↦ A (e x) z * B z (e y)

/-- Tensor-power ancilla state $\sigma^{\otimes n}$ on $\mathrm{Fin}\,n \to a$. -/
def ancillaTensorState {a : Type*} (n : ℕ) (σ : Matrix a a ℂ) :
    Matrix (Fin n → a) (Fin n → a) ℂ := Matrix.piKronecker fun _ : Fin n ↦ σ

theorem ancillaTensorState_def {a : Type*} (n : ℕ) (σ : Matrix a a ℂ) :
    ancillaTensorState n σ = Matrix.piKronecker fun _ : Fin n ↦ σ := by rfl

@[simp, grind =] theorem ancillaTensorState_apply {a : Type*} (n : ℕ) (σ : Matrix a a ℂ)
    (f g : Fin n → a) : ancillaTensorState n σ f g = ∏ k : Fin n, σ (f k) (g k) := by
  simp [ancillaTensorState_def]

@[simp] theorem ancillaTensorState_zero {a : Type*} [DecidableEq a] (σ : Matrix a a ℂ) :
    ancillaTensorState 0 σ = 1 := by
  ext f g; simp [Subsingleton.elim f g, ancillaTensorState_apply, Matrix.one_apply]

theorem isDensityMatrix_ancillaTensorState {a : Type*} [Fintype a] (n : ℕ) {σ : Matrix a a ℂ}
    (hσ : σ.IsDensityMatrix) : (ancillaTensorState n σ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hσ.posSemidef, ?_⟩
  rw [ancillaTensorState_def, Matrix.trace_piKronecker]; simp [hσ.trace]

/-- Embedding $V_k$ coupling the system to ancilla $k$ and acting as $I$ on all $j \neq k$. -/
def embedCoupling {s a : Type*} [DecidableEq a] (n : ℕ) (k : Fin n)
    (V : Matrix (s × a) (s × a) ℂ) : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ :=
  (V ⊗ₖ (1 : Matrix ({j : Fin n // j ≠ k} → a) ({j : Fin n // j ≠ k} → a) ℂ)).submatrix
    (ancillaSplitEquiv s a n k) (ancillaSplitEquiv s a n k)

@[simp, grind =] theorem embedCoupling_apply {s a : Type*} [DecidableEq a] (n : ℕ) (k : Fin n)
    (V : Matrix (s × a) (s × a) ℂ) (p q : s × (Fin n → a)) :
    embedCoupling n k V p q =
      if ∀ j : Fin n, j ≠ k → p.2 j = q.2 j then V (p.1, p.2 k) (q.1, q.2 k) else 0 := by
  have hfun : ((fun j : {j : Fin n // j ≠ k} ↦ p.2 j.1) =
      (fun j : {j : Fin n // j ≠ k} ↦ q.2 j.1)) ↔ ∀ j : Fin n, j ≠ k → p.2 j = q.2 j := by
    simp [funext_iff]
  simp [embedCoupling, ancillaSplitEquiv, Matrix.piSplitRight_def, Matrix.one_apply, hfun]

theorem embedCoupling_def {s a : Type*} [DecidableEq a] (n : ℕ) (k : Fin n)
    (V : Matrix (s × a) (s × a) ℂ) :
    embedCoupling n k V = Matrix.of fun p q ↦
      if ∀ j : Fin n, j ≠ k → p.2 j = q.2 j then V (p.1, p.2 k) (q.1, q.2 k) else 0 := by
  ext p q; exact embedCoupling_apply n k V p q

@[simp] theorem embedCoupling_one {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ)
    (k : Fin n) : embedCoupling n k (1 : Matrix (s × a) (s × a) ℂ) = 1 := by
  ext p q; simp [embedCoupling, Matrix.one_apply]

@[simp] theorem embedCoupling_mul {s a : Type*} [Fintype s] [Fintype a] [DecidableEq a] (n : ℕ)
    (k : Fin n) (V₁ V₂ : Matrix (s × a) (s × a) ℂ) :
    embedCoupling n k (V₁ * V₂) = embedCoupling n k V₁ * embedCoupling n k V₂ := by
  simp only [embedCoupling, submatrix_equiv_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

@[simp] theorem embedCoupling_conjTranspose {s a : Type*} [DecidableEq a] (n : ℕ) (k : Fin n)
    (V : Matrix (s × a) (s × a) ℂ) : (embedCoupling n k V)ᴴ = embedCoupling n k Vᴴ := by
  ext p q; simp only [Matrix.conjTranspose_apply, embedCoupling_apply, apply_ite star, star_zero]
  congr 1; exact propext ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩

theorem embedCoupling_mem_unitaryGroup {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] (n : ℕ) (k : Fin n) {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) :
    embedCoupling n k V ∈ Matrix.unitaryGroup (s × (Fin n → a)) ℂ := by
  have h1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, embedCoupling_conjTranspose,
    ← embedCoupling_mul, h1, embedCoupling_one]

/-- Embedding $M_{y_j}$ of a single-ancilla measurement operator on ancilla factor $j$. -/
def embedMeas {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ) (j : Fin n)
    (My : Matrix a a ℂ) : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ :=
  (1 : Matrix s s ℂ) ⊗ₖ Matrix.subsystemLift j My

theorem embedMeas_def {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ) (j : Fin n)
    (My : Matrix a a ℂ) :
    embedMeas (s := s) n j My = (1 : Matrix s s ℂ) ⊗ₖ Matrix.subsystemLift j My := by rfl

@[simp, grind =] theorem embedMeas_apply {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ)
    (j : Fin n) (My : Matrix a a ℂ) (p q : s × (Fin n → a)) :
    embedMeas n j My p q =
      if p.1 = q.1 ∧ (∀ r : Fin n, r ≠ j → p.2 r = q.2 r) then My (p.2 j) (q.2 j) else 0 := by
  by_cases hp : p.1 = q.1 <;> by_cases hf : ∀ r : Fin n, r ≠ j → p.2 r = q.2 r <;>
    simp [embedMeas, Matrix.one_apply, hp, hf]

@[simp] theorem embedMeas_one {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ) (j : Fin n) :
    embedMeas (s := s) n j (1 : Matrix a a ℂ) = 1 := by
  rw [embedMeas_def, Matrix.subsystemLift_one, Matrix.one_kronecker_one]

@[simp] theorem embedMeas_mul {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] (n : ℕ) (j : Fin n) (A B : Matrix a a ℂ) :
    embedMeas (s := s) n j (A * B) = embedMeas (s := s) n j A * embedMeas (s := s) n j B := by
  rw [embedMeas_def, embedMeas_def, embedMeas_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.subsystemLift_mul]

@[simp] theorem embedMeas_conjTranspose {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ)
    (j : Fin n) (My : Matrix a a ℂ) :
    (embedMeas (s := s) n j My)ᴴ = embedMeas (s := s) n j Myᴴ := by
  rw [embedMeas_def, embedMeas_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.subsystemLift_conjTranspose]

theorem embedMeas_eq_embedCoupling {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ)
    (k : Fin n) (My : Matrix a a ℂ) :
    embedMeas (s := s) n k My = embedCoupling n k ((1 : Matrix s s ℂ) ⊗ₖ My) := by
  ext p q; by_cases hp : p.1 = q.1 <;> by_cases hf : ∀ r : Fin n, r ≠ k → p.2 r = q.2 r <;>
    simp [embedMeas_apply, embedCoupling_apply, hp, hf]

theorem commute_embedMeas_embedMeas_of_ne {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (A B : Matrix a a ℂ) :
    Commute (embedMeas (s := s) n j A) (embedMeas (s := s) n k B) := by
  rw [Commute, SemiconjBy, embedMeas_def, embedMeas_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  exact congrArg _ (Matrix.commute_subsystemLift_of_ne (α := fun _ : Fin n ↦ a) hjk A B).eq

theorem commute_embedCoupling_embedMeas_of_ne {s a : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] {n : ℕ} {k j : Fin n} (hkj : k ≠ j)
    (V : Matrix (s × a) (s × a) ℂ) (My : Matrix a a ℂ) :
    Commute (embedCoupling n k V) (embedMeas (s := s) n j My) := by
  let e := ancillaSplitEquiv s a n k
  have he1 (x : s × (Fin n → a)) : (e x).1 = (x.1, x.2 k) := by
    simp [e, ancillaSplitEquiv, Matrix.piSplitRight_def]
  have he2 (x : s × (Fin n → a)) : (e x).2 = fun r ↦ x.2 r.1 := by
    simp [e, ancillaSplitEquiv, Matrix.piSplitRight_def]
  have hM : embedMeas (s := s) n j My =
      ((1 : Matrix (s × a) (s × a) ℂ) ⊗ₖ Matrix.subsystemLift ⟨j, hkj.symm⟩ My).submatrix e e := by
    ext p q
    simp only [embedMeas_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.subsystemLift_apply, he1, he2, Prod.mk.injEq]
    by_cases hp1 : p.1 = q.1
    · by_cases hpk : p.2 k = q.2 k
      · have hiff : (∀ r : Fin n, r ≠ j → p.2 r = q.2 r) ↔
            ∀ r : {r : Fin n // r ≠ k}, r ≠ ⟨j, hkj.symm⟩ → p.2 r.1 = q.2 r.1 :=
          ⟨fun hf r hr ↦ hf r.1 fun h ↦ hr (Subtype.ext h), fun hf r hr ↦
            if hrk : r = k then hrk ▸ hpk else hf ⟨r, hrk⟩ fun h ↦ hr (congrArg Subtype.val h)⟩
        simp [hp1, hpk, hiff]
      · have hnot : ¬ ∀ r : Fin n, r ≠ j → p.2 r = q.2 r := fun h ↦ hpk (h k hkj)
        simp [hp1, hpk, hnot]
    · simp [hp1]
  rw [Commute, SemiconjBy, hM, embedCoupling, submatrix_equiv_mul, submatrix_equiv_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, e]

theorem commute_embedCoupling_embedMeas_of_gt {s a : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] {n : ℕ} {k j : Fin n} (hjk : j < k)
    (V : Matrix (s × a) (s × a) ℂ) (My : Matrix a a ℂ) :
    Commute (embedCoupling n k V) (embedMeas (s := s) n j My) :=
  commute_embedCoupling_embedMeas_of_ne hjk.ne' V My

private def prodRange {α : Type*} [Fintype α] [DecidableEq α] (F : (k : ℕ) → Matrix α α ℂ) :
    ℕ → Matrix α α ℂ
  | 0 => 1
  | k + 1 => F k * prodRange F k

/-- Total multi-ancilla coupling unitary $U_n = V_n \cdots V_1$. -/
def totalCouplingUnitary {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (n : ℕ) : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ :=
  prodRange (fun k ↦ if hk : k < n then embedCoupling n ⟨k, hk⟩ V else 1) n

@[simp] theorem totalCouplingUnitary_zero {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] (V : Matrix (s × a) (s × a) ℂ) : totalCouplingUnitary V 0 = 1 := by rfl

theorem totalCouplingUnitary_mem_unitaryGroup {s a : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] {V : Matrix (s × a) (s × a) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (s × a) ℂ) (n : ℕ) :
    totalCouplingUnitary V n ∈ Matrix.unitaryGroup (s × (Fin n → a)) ℂ := by
  have hstep (k : ℕ) :
      prodRange (fun j ↦ if hj : j < n then embedCoupling n ⟨j, hj⟩ V else 1) k ∈
        Matrix.unitaryGroup (s × (Fin n → a)) ℂ := by
    induction k with
    | zero => exact Submonoid.one_mem _
    | succ k ih =>
      refine Submonoid.mul_mem _ ?_ ih; dsimp only; split_ifs with hk
      · exact embedCoupling_mem_unitaryGroup n ⟨k, hk⟩ hV
      · exact Submonoid.one_mem _
  exact hstep n

/-- Multi-ancilla measurement product $M_{y_m} \cdots M_{y_1}$ on the first $m$ ancillas. -/
def measProdOp {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (M : Y → Matrix a a ℂ) (n m : ℕ) (w : Fin m → Y) :
    Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ :=
  prodRange (fun k ↦ if hk : k < n ∧ k < m then embedMeas n ⟨k, hk.1⟩ (M (w ⟨k, hk.2⟩)) else 1) m

@[simp] theorem measProdOp_zero {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] (M : Y → Matrix a a ℂ) (n : ℕ) (w : Fin 0 → Y) :
    measProdOp (s := s) M n 0 w = 1 := by rfl

/-- Interleaved multi-ancilla operator $V_n \cdots V_{m+1} M_{y_m} V_m \cdots M_{y_1} V_1$. -/
def interleavedDilationOp {s a Y : Type*} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (M : Y → Matrix a a ℂ) (n m : ℕ) (w : Fin m → Y) :
    Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ :=
  prodRange (fun k ↦ if hk : k < n then
      if hkm : k < m then embedMeas n ⟨k, hk⟩ (M (w ⟨k, hkm⟩)) * embedCoupling n ⟨k, hk⟩ V
      else embedCoupling n ⟨k, hk⟩ V
    else 1) n

@[simp] theorem interleavedDilationOp_zero {s a Y : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] (V : Matrix (s × a) (s × a) ℂ) (M : Y → Matrix a a ℂ) (m : ℕ)
    (w : Fin m → Y) : interleavedDilationOp V M 0 m w = 1 := by rfl

theorem interleavedDilationOp_eq_measProdOp_mul_totalCouplingUnitary {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (M : Y → Matrix a a ℂ) {n m : ℕ} (hm : m ≤ n)
    (w : Fin m → Y) :
    interleavedDilationOp V M n m w = measProdOp M n m w * totalCouplingUnitary V n := by
  let FM : ℕ → Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ := fun k ↦
    if hk : k < n ∧ k < m then embedMeas n ⟨k, hk.1⟩ (M (w ⟨k, hk.2⟩)) else 1
  let FU : ℕ → Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ := fun k ↦
    if hk : k < n then embedCoupling n ⟨k, hk⟩ V else 1
  let FI : ℕ → Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ := fun k ↦
    if hk : k < n then
      if hkm : k < m then embedMeas n ⟨k, hk⟩ (M (w ⟨k, hkm⟩)) * embedCoupling n ⟨k, hk⟩ V
      else embedCoupling n ⟨k, hk⟩ V
    else 1
  have hcomm (k j : ℕ) (hk : k < n) (hjk : j ≤ k) :
      Commute (embedCoupling n ⟨k, hk⟩ V) (prodRange FM j) := by
    induction j with
    | zero => exact Commute.one_right _
    | succ j ih =>
      refine Commute.mul_right ?_ (ih (Nat.le_of_succ_le hjk)); simp only [FM]; split_ifs with hj
      · exact commute_embedCoupling_embedMeas_of_gt
          (show (⟨j, hj.1⟩ : Fin n) < ⟨k, hk⟩ from hjk) V _
      · exact Commute.one_right _
  have hfact (k : ℕ) : prodRange FI k = prodRange FM k * prodRange FU k := by
    induction k with
    | zero => simp [prodRange]
    | succ k ih =>
      simp only [prodRange, ih, FI, FM, FU]; by_cases hk : k < n
      · have hc := (hcomm k k hk le_rfl).eq
        by_cases hkm : k < m
        · simp only [hk, hkm, and_self, ↓reduceDIte]
          calc
            embedMeas n ⟨k, hk⟩ (M (w ⟨k, hkm⟩)) * embedCoupling n ⟨k, hk⟩ V *
                (prodRange FM k * prodRange FU k)
              = embedMeas n ⟨k, hk⟩ (M (w ⟨k, hkm⟩)) *
                  (embedCoupling n ⟨k, hk⟩ V * prodRange FM k) * prodRange FU k := by
                simp only [Matrix.mul_assoc]
            _ = embedMeas n ⟨k, hk⟩ (M (w ⟨k, hkm⟩)) * prodRange FM k *
                  (embedCoupling n ⟨k, hk⟩ V * prodRange FU k) := by
                rw [hc]; simp only [Matrix.mul_assoc]
        · simp only [hk, hkm, and_false, ↓reduceDIte, Matrix.one_mul]
          rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
      · simp [hk]
  have htail (d : ℕ) : prodRange FM (m + d) = prodRange FM m := by
    induction d with
    | zero => rfl
    | succ d ih => have hnot : ¬ m + d < m := by omega
                   simp [prodRange, FM, hnot, ih]
  change prodRange FI n = prodRange FM m * prodRange FU n
  rw [hfact n,
    show prodRange FM n = prodRange FM m by simpa [Nat.add_sub_of_le hm] using htail (n - m)]

private def lastSplitEquiv (s a : Type*) (n : ℕ) :
    s × (Fin (n + 1) → a) ≃ (s × (Fin n → a)) × a where
  toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last n))
  invFun q := (q.1.1, Fin.snoc q.1.2 q.2)
  left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
  right_inv q := by rcases q with ⟨⟨i, u⟩, b⟩; simp [Fin.init_snoc, Fin.snoc_last]

private def lastAncillaSwapEquiv (s a : Type*) (n : ℕ) :
    s × (Fin (n + 1) → a) ≃ (s × a) × (Fin n → a) where
  toFun p := ((p.1, p.2 (Fin.last n)), Fin.init p.2)
  invFun r := (r.1.1, Fin.snoc r.2 r.1.2)
  left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
  right_inv r := by rcases r with ⟨⟨i, b⟩, u⟩; simp [Fin.init_snoc, Fin.snoc_last]

private def embedPrefix {s a : Type*} [DecidableEq a] (n : ℕ)
    (A : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ) :
    Matrix (s × (Fin (n + 1) → a)) (s × (Fin (n + 1) → a)) ℂ :=
  (A ⊗ₖ (1 : Matrix a a ℂ)).submatrix (lastSplitEquiv s a n) (lastSplitEquiv s a n)

private lemma embedPrefix_one {s a : Type*} [DecidableEq s] [DecidableEq a] (n : ℕ) :
    embedPrefix n (1 : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ) = 1 := by
  ext p q; simp [embedPrefix, Matrix.one_apply]

private lemma embedPrefix_mul {s a : Type*} [Fintype s] [Fintype a] [DecidableEq a] (n : ℕ)
    (A B : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ) :
    embedPrefix n (A * B) = embedPrefix n A * embedPrefix n B := by
  simp only [embedPrefix, submatrix_equiv_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma embedPrefix_conjTranspose {s a : Type*} [DecidableEq a] (n : ℕ)
    (A : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ) :
    (embedPrefix n A)ᴴ = embedPrefix n Aᴴ := by
  ext p q
  simp only [embedPrefix, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : (lastSplitEquiv s a n p).2 = (lastSplitEquiv s a n q).2
  · simp [h]
  · simp [h, Ne.symm h]

private lemma embedCoupling_castSucc_eq_embedPrefix {s a : Type*} [DecidableEq a] (n : ℕ)
    (j : Fin n) (V : Matrix (s × a) (s × a) ℂ) :
    embedCoupling (n + 1) j.castSucc V = embedPrefix n (embedCoupling n j V) := by
  ext p q
  have he1 (x : s × (Fin (n + 1) → a)) : (lastSplitEquiv s a n x).1 = (x.1, Fin.init x.2) := rfl
  have he2 (x : s × (Fin (n + 1) → a)) : (lastSplitEquiv s a n x).2 = x.2 (Fin.last n) := rfl
  simp only [embedPrefix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    he1, he2, embedCoupling_apply]
  have hiff : (∀ r : Fin (n + 1), r ≠ j.castSucc → p.2 r = q.2 r) ↔
      (p.2 (Fin.last n) = q.2 (Fin.last n) ∧
        ∀ r : Fin n, r ≠ j → Fin.init p.2 r = Fin.init q.2 r) := by
    refine ⟨fun h ↦ ⟨h (Fin.last n) (Fin.castSucc_ne_last j).symm,
      fun r hr ↦ h r.castSucc (Fin.castSucc_inj.not.mpr hr)⟩, fun ⟨hl, hi⟩ r hr ↦ ?_⟩
    induction r using Fin.lastCases with
    | last => exact hl
    | cast r' => exact hi r' fun heq ↦ hr (congrArg Fin.castSucc heq)
  have hj : Fin.init p.2 j = p.2 j.castSucc := rfl
  have hqj : Fin.init q.2 j = q.2 j.castSucc := rfl
  by_cases hl : p.2 (Fin.last n) = q.2 (Fin.last n) <;> simp [hiff, hl, hj, hqj]

private lemma embedMeas_castSucc_eq_embedPrefix {s a : Type*} [DecidableEq s] [DecidableEq a]
    (n : ℕ) (j : Fin n) (My : Matrix a a ℂ) :
    embedMeas (s := s) (n + 1) j.castSucc My = embedPrefix n (embedMeas (s := s) n j My) := by
  rw [embedMeas_eq_embedCoupling, embedMeas_eq_embedCoupling, embedCoupling_castSucc_eq_embedPrefix]

private lemma prodRange_embedPrefix {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a]
    [DecidableEq a] (n : ℕ)
    (G : ℕ → Matrix (s × (Fin (n + 1) → a)) (s × (Fin (n + 1) → a)) ℂ)
    (F : ℕ → Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ)
    (hGF : ∀ k < n, G k = embedPrefix n (F k)) :
    ∀ k ≤ n, prodRange G k = embedPrefix n (prodRange F k)
  | 0, _ => (embedPrefix_one n).symm
  | k + 1, hk => by
    rw [prodRange, prodRange, embedPrefix_mul, hGF k hk,
      prodRange_embedPrefix n G F hGF k (Nat.le_of_succ_le hk)]

private lemma kronecker_ancillaTensorState_succ {s a : Type*} (n : ℕ) (ρ₀ : Matrix s s ℂ)
    (σ : Matrix a a ℂ) :
    ρ₀ ⊗ₖ ancillaTensorState (n + 1) σ =
      ((ρ₀ ⊗ₖ ancillaTensorState n σ) ⊗ₖ σ).submatrix
        (lastSplitEquiv s a n) (lastSplitEquiv s a n) := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, ancillaTensorState_apply, Matrix.submatrix_apply,
    lastSplitEquiv, Fin.prod_univ_castSucc, mul_assoc]
  rfl

private lemma partialTraceRight_submatrix_lastAncillaSwapEquiv {s a : Type*}
    [Fintype a] (n : ℕ) (B : Matrix ((s × a) × (Fin n → a)) ((s × a) × (Fin n → a)) ℂ) :
    (B.submatrix (lastAncillaSwapEquiv s a n) (lastAncillaSwapEquiv s a n)).partialTraceRight =
      B.partialTraceRight.partialTraceRight := by
  ext i₁ i₂; simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1) ↦ a), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp [lastAncillaSwapEquiv, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]

private lemma partialTraceRight_embedCoupling_last_mul_embedPrefix {s a : Type*}
    [Fintype s] [Fintype a] [DecidableEq a] (n : ℕ) (W : Matrix (s × a) (s × a) ℂ)
    (A : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ) (ρ₀ : Matrix s s ℂ) (σ : Matrix a a ℂ) :
    ((embedCoupling (n + 1) (Fin.last n) W * embedPrefix n A) *
        (ρ₀ ⊗ₖ ancillaTensorState (n + 1) σ) *
        (embedCoupling (n + 1) (Fin.last n) W * embedPrefix n A)ᴴ).partialTraceRight =
      (W * ((A * (ρ₀ ⊗ₖ ancillaTensorState n σ) * Aᴴ).partialTraceRight ⊗ₖ σ) *
        Wᴴ).partialTraceRight := by
  let Z : Matrix (s × (Fin n → a)) (s × (Fin n → a)) ℂ := A * (ρ₀ ⊗ₖ ancillaTensorState n σ) * Aᴴ
  have hmid :
      embedPrefix n A * (ρ₀ ⊗ₖ ancillaTensorState (n + 1) σ) * (embedPrefix n A)ᴴ =
        (Z ⊗ₖ σ).submatrix (lastSplitEquiv s a n) (lastSplitEquiv s a n) := by
    rw [kronecker_ancillaTensorState_succ, embedPrefix_conjTranspose, embedPrefix, embedPrefix,
      submatrix_equiv_mul, submatrix_equiv_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hassoc :
      (embedCoupling (n + 1) (Fin.last n) W * embedPrefix n A) *
          (ρ₀ ⊗ₖ ancillaTensorState (n + 1) σ) *
          (embedCoupling (n + 1) (Fin.last n) W * embedPrefix n A)ᴴ =
        embedCoupling (n + 1) (Fin.last n) W *
          (embedPrefix n A * (ρ₀ ⊗ₖ ancillaTensorState (n + 1) σ) * (embedPrefix n A)ᴴ) *
          (embedCoupling (n + 1) (Fin.last n) W)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, hmid]
  let eS := lastAncillaSwapEquiv s a n
  have heS1 (x : s × (Fin (n + 1) → a)) : (eS x).1 = (x.1, x.2 (Fin.last n)) := rfl
  have heS2 (x : s × (Fin (n + 1) → a)) : (eS x).2 = Fin.init x.2 := rfl
  have hW : embedCoupling (n + 1) (Fin.last n) W =
      (W ⊗ₖ (1 : Matrix (Fin n → a) (Fin n → a) ℂ)).submatrix eS eS := by
    ext p q
    simp only [embedCoupling_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, heS1, heS2]
    have hiff : (∀ r : Fin (n + 1), r ≠ Fin.last n → p.2 r = q.2 r) ↔
        Fin.init p.2 = Fin.init q.2 := by
      refine ⟨fun h ↦ funext fun r ↦ h r.castSucc (Fin.castSucc_ne_last r), fun h r hr ↦ ?_⟩
      induction r using Fin.lastCases with
      | last => exact absurd rfl hr
      | cast r' => exact congrFun h r'
    by_cases h : Fin.init p.2 = Fin.init q.2 <;> simp [hiff, h]
  have hW_conj : ((W ⊗ₖ (1 : Matrix (Fin n → a) (Fin n → a) ℂ)).submatrix eS eS)ᴴ =
      (Wᴴ ⊗ₖ (1 : Matrix (Fin n → a) (Fin n → a) ℂ)).submatrix eS eS := by
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases h : (eS p).2 = (eS q).2
    · simp [h]
    · simp [h, Ne.symm h]
  let M_mid : Matrix ((s × a) × (Fin n → a)) ((s × a) × (Fin n → a)) ℂ :=
    Matrix.of fun r₁ r₂ ↦ Z (r₁.1.1, r₁.2) (r₂.1.1, r₂.2) * σ r₁.1.2 r₂.1.2
  have hZ : (Z ⊗ₖ σ).submatrix (lastSplitEquiv s a n) (lastSplitEquiv s a n) =
      M_mid.submatrix eS eS := by ext p q; rfl
  have hM_pt : M_mid.partialTraceRight = Z.partialTraceRight ⊗ₖ σ := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; simp [M_mid, Matrix.partialTraceRight_apply, Finset.sum_mul]
  rw [hW, hZ, hW_conj, submatrix_equiv_mul, submatrix_equiv_mul,
    partialTraceRight_submatrix_lastAncillaSwapEquiv, Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.partialTraceRight_kronecker_one_mul, hM_pt]

theorem iterate_uncondStep_trajMap_eq_partialTraceRight_interleaved {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) =
      (interleavedDilationOp V M n m w * (ρ₀ ⊗ₖ ancillaTensorState n σ) *
        (interleavedDilationOp V M n m w)ᴴ).partialTraceRight := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [interleavedDilationOp_zero, ancillaTensorState_zero, Matrix.partialTraceRight_kronecker,
      Matrix.trace_one, Fintype.card_unique]
  | succ n ih =>
    rcases Nat.of_le_succ hm with hmn | rfl
    · have hrec : interleavedDilationOp V M (n + 1) m w =
          embedCoupling (n + 1) (Fin.last n) V *
            embedPrefix n (interleavedDilationOp V M n m w) := by
        simp only [interleavedDilationOp, prodRange]
        have hn1 : n < n + 1 := Nat.lt_succ_self n
        have hnm : ¬ n < m := Nat.not_lt.mpr hmn
        simp only [hn1, hnm, ↓reduceDIte]; congr 1
        refine prodRange_embedPrefix n _ _ (fun k hk ↦ ?_) n le_rfl
        have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
        by_cases hkm : k < m
        · simp only [hk, hk1, hkm, ↓reduceDIte, embedPrefix_mul]
          rw [← embedMeas_castSucc_eq_embedPrefix, ← embedCoupling_castSucc_eq_embedPrefix]; rfl
        · simp only [hk, hk1, hkm, ↓reduceDIte]
          exact embedCoupling_castSucc_eq_embedPrefix n ⟨k, hk⟩ V
      rw [Nat.succ_sub hmn, Function.iterate_succ_apply', uncondStep_apply, ih hmn w, hrec,
        partialTraceRight_embedCoupling_last_mul_embedPrefix]
    · have hrec : interleavedDilationOp V M (n + 1) (n + 1) w =
          embedCoupling (n + 1) (Fin.last n) (((1 : Matrix s s ℂ) ⊗ₖ M (w (Fin.last n))) * V) *
            embedPrefix n (interleavedDilationOp V M n n (Fin.init w)) := by
        rw [embedCoupling_mul, ← embedMeas_eq_embedCoupling]
        simp only [interleavedDilationOp, prodRange, Nat.lt_succ_self n, ↓reduceDIte]; congr 1
        refine prodRange_embedPrefix n _ _ (fun k hk ↦ ?_) n le_rfl
        simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceDIte, embedPrefix_mul]
        rw [← embedMeas_castSucc_eq_embedPrefix, ← embedCoupling_castSucc_eq_embedPrefix]; rfl
      rw [Nat.sub_self, Function.iterate_zero_apply, trajMap_succ_apply, hrec,
        partialTraceRight_embedCoupling_last_mul_embedPrefix]
      have hih := ih le_rfl (Fin.init w)
      rw [Nat.sub_self, Function.iterate_zero_apply] at hih
      rw [← hih, condStepMap_apply]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem predState_eq_inv_smul_partialTraceRight_interleaved {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    predState V σ M n m w ρ₀ =
      (trajProb V σ M w ρ₀)⁻¹ •
        (interleavedDilationOp V M n m w * (ρ₀ ⊗ₖ ancillaTensorState n σ) *
          (interleavedDilationOp V M n m w)ᴴ).partialTraceRight := by
  rw [predState_def, iterate_uncondStep_trajMap_eq_partialTraceRight_interleaved V σ M hm w ρ₀]

theorem iterate_uncondStep_trajMap_eq_partialTraceRight_factored {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    (uncondStep V σ)^[n - m] (trajMap V σ M m w ρ₀) =
      (measProdOp M n m w * totalCouplingUnitary V n * (ρ₀ ⊗ₖ ancillaTensorState n σ) *
        (totalCouplingUnitary V n)ᴴ * (measProdOp M n m w)ᴴ).partialTraceRight := by
  rw [iterate_uncondStep_trajMap_eq_partialTraceRight_interleaved V σ M hm w ρ₀,
    interleavedDilationOp_eq_measProdOp_mul_totalCouplingUnitary V M hm w]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem predState_eq_inv_smul_partialTraceRight_factored {s a Y : Type*}
    [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    (V : Matrix (s × a) (s × a) ℂ) (σ : Matrix a a ℂ) (M : Y → Matrix a a ℂ)
    {n m : ℕ} (hm : m ≤ n) (w : Fin m → Y) (ρ₀ : Matrix s s ℂ) :
    predState V σ M n m w ρ₀ =
      (trajProb V σ M w ρ₀)⁻¹ •
        (measProdOp M n m w * totalCouplingUnitary V n * (ρ₀ ⊗ₖ ancillaTensorState n σ) *
          (totalCouplingUnitary V n)ᴴ * (measProdOp M n m w)ᴴ).partialTraceRight := by
  rw [predState_def, iterate_uncondStep_trajMap_eq_partialTraceRight_factored V σ M hm w ρ₀]

end MultiAncillaDilation

end Papers.arxiv_2407_06378
