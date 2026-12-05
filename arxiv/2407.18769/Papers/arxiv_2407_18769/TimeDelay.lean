module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18769.NoDelay

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Differential Equations for Time-Delay Discounted LQ Discretization

Formalization of the matrix differential equation system (Proposition 2 and Remark 2 in
Section 2.2) of Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen, *Numerical
Discretization Methods for the Discounted Linear Quadratic Control Problem* (`arXiv:2407.18769v1`),
proved under standard Lean axioms:
1. Block linear-combination matrices `tdE1` and `tdE2` extracting `M₀ + M₁ - M₂` from a
   three-block diagonal matrix.
2. Three-block generators `tdH1c`, `tdH2c`, `tdH3c`, `tdHc`, shifted generators `tdHcq`, `tdHcm`,
   and analytic matrix solutions `tdA`, `tdAv`, `tdB1`, `tdB2`, `tdBo`, `tdH`, `tdGamma`, `tdHq`,
   `tdHm`, `tdGammaq`, `tdGammam`, `tdQ`, `tdM`.
3. Block-exponential decomposition `Γ(t) = E₁ H(t) E₂`, ODE satisfaction and uniqueness
   (`prop2_ode_uniqueness`), and single-interval quadratic-linear-constant cost identity
   (`prop2_model_stage_cost_eq`).
4. Zero-delay collapse (`remark2_zero_delay_reduction`) recovering the non-delay matrices.

## Main declarations

- `tdE1`, `tdE2`, `tdE1_mul_blockDiagonal_mul_tdE2`: block extraction matrices and identity.
- `tdA`, `tdAv`, `tdB1`, `tdB2`, `tdBo`, `tdH`, `tdGamma`, `tdHq`, `tdHm`, `tdGammaq`, `tdGammam`,
  `tdQ`, `tdM`: analytic solutions of the time-delay discretization ODE system.
- `tdGamma_eq_E1_H_E2`, `tdGammaq_eq_smul_gamma`, `tdGammam_eq_smul_gamma`: block-exponential
  decomposition and scalar discount Identities.
- `prop2_ode_uniqueness`: uniqueness for the eight-equation matrix ODE system on `[0, Ts]`.
- `prop2_model_stage_cost_eq`: integrated discounted quadratic cost identity over `[t_k, t_k + Ts]`.
- `remark2_zero_delay_reduction`: collapse to the non-delay system when `V = 0`.

## Source correspondence

- `tex/IntroductionZhaz.tex`:
  - Proposition `\label{prop:DiscretizationoftheLQOCPWithTimeDelays}`:
    `tdE1`, `tdE2`, `tdBarB2c`, `tdH1c`, `tdH2c`, `tdH3c`, `tdHc`, `tdHcq`, `tdHcm`, `tdBarMc`,
    `tdBarQc`, `tdA`, `tdAv`, `tdB1`, `tdB2`, `tdBo`, `tdH`, `tdGamma`, `tdHq`, `tdHm`,
    `tdGammaq`, `tdGammam`, `tdQ`, `tdM`, `tdGamma_eq_E1_H_E2`, `prop2_ode_uniqueness`,
    `prop2_model_stage_cost_eq`.
  - Remark 2 (`IntroductionZhaz.tex:423-441`): `remark2_zero_delay_reduction`.

## Formalization Notes

- `IntroductionZhaz.tex:361` omits the transpose on `[C_c D_o]` in `\bar M_c = -[C_c D_o]' Q_c`.
- `IntroductionZhaz.tex:401` writes `B_{2c}` instead of `\bar B_{2c} = V(B_{2c} - B_{1c})` in the
  upper-right block of `H_{2c}`; `tdH2c` uses `\bar B_{2c}` so `E₁ exp(H_c t) E₂ = Γ(t)` holds.
- `IntroductionZhaz.tex:371-377` applies `z(t) = [C_c D_o] Γ(t) [x_k; ũ_k]` across the interior of
  `[0, Ts]`, which is exact for integer delays (`V = 0`, proved in `MimoTimeDelay.lean`) whereas
  fractional delays (`0 < v_{ij} < 1`) diverge inside `(0, Ts)`.
- Compiling counterexamples are formalized in `Counterexamples.lean`.
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Block extraction operators `E₁`, `E₂` and time-delay ODE generators -/

section Prop2Definitions

variable {ιx ιu ιz : Type*}

private lemma continuous_mat_mul {a b c : Type*} [Fintype b] {F : ℝ → Matrix a b ℝ}
    {G : ℝ → Matrix b c ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun t ↦ F t * G t :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦
    (hF.matrix_elem i k).mul (hG.matrix_elem k j)

private lemma continuous_exp_smul_mat {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) : Continuous fun t : ℝ ↦ exp (t • K) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const K t).continuousAt

private lemma integral_matrix_hasDerivAt {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt
      (fun s ↦
        let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u)
      (f t) t := by
  have hev : ∀ i j,
      (fun s ↦
        (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u) i j) =
      fun s ↦ ∫ u in (0 : ℝ)..s, f u i j := fun i j ↦ funext fun s ↦ by
    let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    let ev : Matrix a b ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_id.matrix_elem i j }
    exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  let _ : ∀ _ : a, PseudoMetricSpace (b → ℝ) := fun _ ↦ inferInstance
  let _ : PseudoMetricSpace (a → b → ℝ) := inferInstance
  change HasDerivAt (fun s i j ↦
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in (0 : ℝ)..s, f u) i j) (fun i j ↦ f t i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  rw [hev i j]
  have hfij : Continuous fun u ↦ f u i j := hf.matrix_elem i j
  exact intervalIntegral.integral_hasDerivAt_right (hfij.intervalIntegrable 0 t)
    (hfij.stronglyMeasurableAtFilter volume (nhds t)) hfij.continuousAt

/-- Horizontal three-block linear-combination matrix `E₁ = [I, I, -I]`. -/
def tdE1 (m : Type*) [DecidableEq m] : Matrix m (m × Fin 3) ℝ :=
  Matrix.of fun i p ↦ if i = p.1 then (if p.2 = 2 then (-1 : ℝ) else 1) else 0

/-- Definitional unfolding of `tdE1`. -/
lemma tdE1_def (m : Type*) [DecidableEq m] :
    tdE1 m = Matrix.of fun i p ↦ if i = p.1 then (if p.2 = 2 then (-1 : ℝ) else 1) else 0 := by
  rfl

/-- Entrywise evaluation of `tdE1`. -/
@[simp, grind =]
lemma tdE1_apply (m : Type*) [DecidableEq m] (i j : m) (k : Fin 3) :
    tdE1 m i (j, k) = if i = j then (if k = 2 then (-1 : ℝ) else 1) else 0 := by
  rfl

/-- Vertical three-block replication matrix `E₂ = [I; I; I]`. -/
def tdE2 (m : Type*) [DecidableEq m] : Matrix (m × Fin 3) m ℝ :=
  Matrix.of fun p j ↦ if p.1 = j then (1 : ℝ) else 0

/-- Definitional unfolding of `tdE2`. -/
lemma tdE2_def (m : Type*) [DecidableEq m] :
    tdE2 m = Matrix.of fun p j ↦ if p.1 = j then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `tdE2`. -/
@[simp, grind =]
lemma tdE2_apply (m : Type*) [DecidableEq m] (i j : m) (k : Fin 3) :
    tdE2 m (i, k) j = if i = j then (1 : ℝ) else 0 := by
  rfl

/-- Product identity `E₁ * E₂ = I` for the three-block extraction and replication matrices. -/
@[simp]
lemma tdE1_mul_tdE2 (m : Type*) [Fintype m] [DecidableEq m] :
    tdE1 m * tdE2 m = (1 : Matrix m m ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i
    (fun a _ ha ↦ Finset.sum_eq_zero fun k _ ↦ by simp [tdE1_apply, ha.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [tdE1_apply, tdE2_apply, ↓reduceIte, Matrix.one_apply, Fin.sum_univ_three, h02, h12]
  split_ifs <;> norm_num

/-- Conjugating `blockDiagonal M` by `E₁` and `E₂` yields the alternating sum `M 0 + M 1 - M 2`. -/
@[simp]
theorem tdE1_mul_blockDiagonal_mul_tdE2 (m : Type*) [Fintype m] [DecidableEq m]
    (M : Fin 3 → Matrix m m ℝ) :
    tdE1 m * Matrix.blockDiagonal M * tdE2 m = M 0 + M 1 - M 2 := by
  have hL : tdE1 m * Matrix.blockDiagonal M =
      Matrix.of fun i (q : m × Fin 3) ↦
        if q.2 = 2 then -(M 2 i q.1) else M q.2 i q.1 := by
    ext i ⟨b, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
    rw [Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun k _ ↦ by simp [tdE1_apply, ha.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single l
      (fun k _ hkl ↦ by simp [Matrix.blockDiagonal_apply, hkl])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [tdE1_apply, ↓reduceIte, Matrix.blockDiagonal_apply]
    split_ifs with hl
    · subst hl; ring
    · ring
  rw [hL]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j
    (fun b _ hbj ↦ Finset.sum_eq_zero fun l _ ↦ by simp [tdE2_apply, hbj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp only [Matrix.of_apply, tdE2_apply, ↓reduceIte, mul_one, Fin.sum_univ_three,
    Matrix.sub_apply, Matrix.add_apply]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [h02, h12, ↓reduceIte]
  ring

/-- Fractional-delay input difference matrix `B̄_{2c} = V * (B_{2c} - B_{1c})`. -/
def tdBarB2c [Fintype ιx] (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) : Matrix ιx ιu ℝ :=
  V * (B2c - B1c)

/-- Definitional unfolding of `tdBarB2c`. -/
lemma tdBarB2c_def [Fintype ιx] (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdBarB2c V B1c B2c = V * (B2c - B1c) := by rfl

/-- First state-input generator block `H_{1c} = [[A_c, B_{1c}], [0, 0]]`. -/
def tdH1c (Ac : Matrix ιx ιx ℝ) (B1c : Matrix ιx ιu ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks Ac B1c 0 0

/-- Definitional unfolding of `tdH1c`. -/
lemma tdH1c_def (Ac : Matrix ιx ιx ℝ) (B1c : Matrix ιx ιu ℝ) :
    tdH1c Ac B1c = Matrix.fromBlocks Ac B1c 0 0 := by rfl

/-- Second state-input generator block `H_{2c} = [[V A_c, B̄_{2c}], [0, 0]]`. -/
def tdH2c [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks (V * Ac) (tdBarB2c V B1c B2c) 0 0

/-- Definitional unfolding of `tdH2c`. -/
lemma tdH2c_def [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdH2c Ac V B1c B2c = Matrix.fromBlocks (V * Ac) (tdBarB2c V B1c B2c) 0 0 := by rfl

/-- Third homogeneous generator block `H_{3c} = [[V A_c, 0], [0, 0]]`. -/
def tdH3c [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks (V * Ac) (0 : Matrix ιx ιu ℝ) 0 0

/-- Definitional unfolding of `tdH3c`. -/
lemma tdH3c_def [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) :
    tdH3c Ac V = Matrix.fromBlocks (V * Ac) (0 : Matrix ιx ιu ℝ) 0 0 := by rfl

/-- Indexed family `(H_{1c}, H_{2c}, H_{3c})` of the three block generators. -/
def tdHcBlocks [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    Fin 3 → Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ
  | 0 => tdH1c Ac B1c
  | 1 => tdH2c Ac V B1c B2c
  | 2 => tdH3c Ac V

/-- First block (`k = 0`) of `tdHcBlocks`. -/
@[simp, grind =]
lemma tdHcBlocks_zero [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdHcBlocks Ac V B1c B2c 0 = tdH1c Ac B1c := by rfl

/-- Second block (`k = 1`) of `tdHcBlocks`. -/
@[simp, grind =]
lemma tdHcBlocks_one [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdHcBlocks Ac V B1c B2c 1 = tdH2c Ac V B1c B2c := by rfl

/-- Third block (`k = 2`) of `tdHcBlocks`. -/
@[simp, grind =]
lemma tdHcBlocks_two [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdHcBlocks Ac V B1c B2c 2 = tdH3c Ac V := by rfl

/-- Block-diagonal generator `H_c = diag(H_{1c}, H_{2c}, H_{3c})`. -/
def tdHc [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  Matrix.blockDiagonal (tdHcBlocks Ac V B1c B2c)

/-- Definitional unfolding of `tdHc`. -/
lemma tdHc_def [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdHc Ac V B1c B2c = Matrix.blockDiagonal (tdHcBlocks Ac V B1c B2c) := by rfl

/-- Half-rate discounted generator `H_{cq} = H_c - (μ / 2) I_h`. -/
noncomputable def tdHcq [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  tdHc Ac V B1c B2c - (μ / 2 : ℝ) • 1

/-- Definitional unfolding of `tdHcq`. -/
lemma tdHcq_def [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    tdHcq Ac V B1c B2c μ = tdHc Ac V B1c B2c - (μ / 2 : ℝ) • 1 := by rfl

/-- Full-rate discounted generator `H_{cm} = H_c - μ I_h`. -/
noncomputable def tdHcm [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  tdHc Ac V B1c B2c - μ • 1

/-- Definitional unfolding of `tdHcm`. -/
lemma tdHcm_def [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    tdHcm Ac V B1c B2c μ = tdHc Ac V B1c B2c - μ • 1 := by rfl

/-- Output-reference cross weight matrix `M̄_c = -[C_c D_o]' * Q_c`. -/
def tdBarMc [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  -(Matrix.fromCols Cc Do)ᵀ * Qc

/-- Definitional unfolding of `tdBarMc`. -/
lemma tdBarMc_def [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    tdBarMc Cc Do Qc = -(Matrix.fromCols Cc Do)ᵀ * Qc := by rfl

/-- Output quadratic weight matrix `Q̄_c = -M̄_c * [C_c D_o] = [C_c D_o]' * Q_c * [C_c D_o]`. -/
def tdBarQc [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  -tdBarMc Cc Do Qc * Matrix.fromCols Cc Do

/-- Definitional unfolding of `tdBarQc`. -/
lemma tdBarQc_def [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    tdBarQc Cc Do Qc = -tdBarMc Cc Do Qc * Matrix.fromCols Cc Do := by rfl

/-- Explicit factored form `Q̄_c = [C_c D_o]' * Q_c * [C_c D_o]`. -/
lemma tdBarQc_eq [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    tdBarQc Cc Do Qc = (Matrix.fromCols Cc Do)ᵀ * Qc * Matrix.fromCols Cc Do := by
  simp [tdBarQc_def, tdBarMc_def]

/-- Analytic state-transition matrix `A(t) = exp (t • A_c)`. -/
noncomputable def tdA [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    Matrix ιx ιx ℝ :=
  Dynamics.zohStateMat Ac t

/-- Definitional unfolding of `tdA`. -/
lemma tdA_def [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    tdA Ac t = Dynamics.zohStateMat Ac t := by rfl

/-- Analytic fractional-delay state-transition matrix `A_v(t) = exp (t • (V A_c))`. -/
noncomputable def tdAv [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) (t : ℝ) :
    Matrix ιx ιx ℝ :=
  Dynamics.zohStateMat (V * Ac) t

/-- Definitional unfolding of `tdAv`. -/
lemma tdAv_def [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) (t : ℝ) :
    tdAv Ac V t = Dynamics.zohStateMat (V * Ac) t := by rfl

/-- Analytic primary input matrix `B₁(t) = ∫₀ᵗ A(s) B_{1c} ds`. -/
noncomputable def tdB1 [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ)
    (B1c : Matrix ιx ιu ℝ) (t : ℝ) : Matrix ιx ιu ℝ :=
  Dynamics.zohInputMat Ac B1c t

/-- Definitional unfolding of `tdB1`. -/
lemma tdB1_def [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ)
    (B1c : Matrix ιx ιu ℝ) (t : ℝ) : tdB1 Ac B1c t = Dynamics.zohInputMat Ac B1c t := by rfl

/-- Analytic fractional-delay input matrix `B₂(t) = ∫₀ᵗ A_v(s) B̄_{2c} ds`. -/
noncomputable def tdB2 [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) : Matrix ιx ιu ℝ :=
  Dynamics.zohInputMat (V * Ac) (tdBarB2c V B1c B2c) t

/-- Definitional unfolding of `tdB2`. -/
lemma tdB2_def [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdB2 Ac V B1c B2c t = Dynamics.zohInputMat (V * Ac) (tdBarB2c V B1c B2c) t := by rfl

/-- Combined historical-and-current input matrix `B_o(t) = B₁(t) + B₂(t)`. -/
noncomputable def tdBo [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) : Matrix ιx ιu ℝ :=
  tdB1 Ac B1c t + tdB2 Ac V B1c B2c t

/-- Definitional unfolding of `tdBo`. -/
lemma tdBo_def [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdBo Ac V B1c B2c t = tdB1 Ac B1c t + tdB2 Ac V B1c B2c t := by rfl

/-- Undiscounted three-block matrix exponential `H(t) = exp (t • H_c)`. -/
noncomputable def tdH [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  exp (t • tdHc Ac V B1c B2c)

/-- Definitional unfolding of `tdH`. -/
lemma tdH_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdH Ac V B1c B2c t = exp (t • tdHc Ac V B1c B2c) := by rfl

/-- State-input transition matrix `Γ(t) = [[A(t), B_o(t)], [0, I]]`. -/
noncomputable def tdGamma [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks (tdA Ac t) (tdBo Ac V B1c B2c t) 0 1

/-- Definitional unfolding of `tdGamma`. -/
lemma tdGamma_def [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdGamma Ac V B1c B2c t = Matrix.fromBlocks (tdA Ac t) (tdBo Ac V B1c B2c t) 0 1 := by rfl

/-- Half-rate discounted three-block matrix exponential `H_q(t) = exp (t • H_{cq})`. -/
noncomputable def tdHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  exp (t • tdHcq Ac V B1c B2c μ)

/-- Definitional unfolding of `tdHq`. -/
lemma tdHq_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdHq Ac V B1c B2c μ t = exp (t • tdHcq Ac V B1c B2c μ) := by rfl

/-- Full-rate discounted three-block matrix exponential `H_m(t) = exp (t • H_{cm})`. -/
noncomputable def tdHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  exp (t • tdHcm Ac V B1c B2c μ)

/-- Definitional unfolding of `tdHm`. -/
lemma tdHm_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdHm Ac V B1c B2c μ t = exp (t • tdHcm Ac V B1c B2c μ) := by rfl

/-- Reduced half-rate transition matrix `Γ_q(t) = E₁ H_q(t) E₂`. -/
noncomputable def tdGammaq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  tdE1 (ιx ⊕ ιu) * tdHq Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu)

/-- Definitional unfolding of `tdGammaq`. -/
lemma tdGammaq_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdGammaq Ac V B1c B2c μ t =
      tdE1 (ιx ⊕ ιu) * tdHq Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu) := by rfl

/-- Reduced full-rate transition matrix `Γ_m(t) = E₁ H_m(t) E₂`. -/
noncomputable def tdGammam [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  tdE1 (ιx ⊕ ιu) * tdHm Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu)

/-- Definitional unfolding of `tdGammam`. -/
lemma tdGammam_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdGammam Ac V B1c B2c μ t =
      tdE1 (ιx ⊕ ιu) * tdHm Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu) := by rfl

/-- Analytic quadratic weight matrix `Q(t) = ∫₀ᵗ Γ_q(s)' Q̄_c Γ_q(s) ds`. -/
noncomputable def tdQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t,
    (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s

/-- Definitional unfolding of `tdQ`. -/
lemma tdQ_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    tdQ Ac V B1c B2c Cc Do Qc μ t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t,
        (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s) := by
  rfl

/-- Analytic cross weight matrix `M(t) = ∫₀ᵗ Γ_m(s)' M̄_c ds`. -/
noncomputable def tdM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t, (tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc

/-- Definitional unfolding of `tdM`. -/
lemma tdM_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    tdM Ac V B1c B2c Cc Do Qc μ t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t, (tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc) := by
  rfl

end Prop2Definitions

/-! ### 2. Block-exponential decomposition, ODE verification, uniqueness, and Remark 2 -/

section Prop2Theorems

variable {ιx ιu ιz : Type*}

private lemma exp_neg_smul_one_mat {m : Type*} [Fintype m] [DecidableEq m] (c t : ℝ) :
    exp ((-(t * c)) • (1 : Matrix m m ℝ)) = Real.exp (-c * t) • (1 : Matrix m m ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hdiag : (-(t * c)) • (1 : Matrix m m ℝ) = Matrix.diagonal (fun _ ↦ -(c * t)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Pi.coe_exp, Real.exp_eq_exp_ℝ]
  split_ifs
  · rw [neg_mul, mul_one]
  · simp only [mul_zero]

/-- Explicit block structure of `H₁(t) = exp (t • H_{1c}) = [[A(t), B₁(t)], [0, I]]`. -/
theorem tdExpH1_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (B1c : Matrix ιx ιu ℝ) (t : ℝ) :
    exp (t • tdH1c Ac B1c) = Matrix.fromBlocks (tdA Ac t) (tdB1 Ac B1c t) 0 1 := by
  simpa [tdH1c_def, noDelayHc_def, noDelayGamma_def, tdA_def, tdB1_def, noDelayA_def,
    noDelayB_def] using noDelayGamma_eq_fromBlocks Ac B1c t

/-- Explicit block structure of `H₂(t) = exp (t • H_{2c}) = [[A_v(t), B₂(t)], [0, I]]`. -/
theorem tdExpH2_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    exp (t • tdH2c Ac V B1c B2c) = Matrix.fromBlocks (tdAv Ac V t) (tdB2 Ac V B1c B2c t) 0 1 := by
  simpa [tdH2c_def, noDelayHc_def, noDelayGamma_def, tdAv_def, tdB2_def, noDelayA_def,
    noDelayB_def] using noDelayGamma_eq_fromBlocks (V * Ac) (tdBarB2c V B1c B2c) t

/-- Explicit block structure of `H₃(t) = exp (t • H_{3c}) = [[A_v(t), 0], [0, I]]`. -/
theorem tdExpH3_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (t : ℝ) :
    exp (t • tdH3c Ac V) = Matrix.fromBlocks (tdAv Ac V t) (0 : Matrix ιx ιu ℝ) 0 1 := by
  have hz : noDelayB (V * Ac) (0 : Matrix ιx ιu ℝ) t = 0 := by
    rw [noDelayB_def, Dynamics.zohInputMat_eq_integral_exp_mul, Matrix.mul_zero]
  simpa [tdH3c_def, noDelayHc_def, noDelayGamma_def, tdAv_def, noDelayA_def, hz] using
    noDelayGamma_eq_fromBlocks (V * Ac) (0 : Matrix ιx ιu ℝ) t

/-- Block-diagonal decomposition `H(t) = diag(H₁(t), H₂(t), H₃(t))`. -/
theorem tdH_eq_blockDiagonal [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdH Ac V B1c B2c t =
      Matrix.blockDiagonal (fun k ↦ exp (t • tdHcBlocks Ac V B1c B2c k)) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := .restrictScalars ℚ ℝ _
  rw [tdH_def, tdHc_def, ← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal, Pi.exp_def]
  rfl

/-- Exact linear-combination identity `Γ(t) = E₁ H(t) E₂ = H₁(t) + H₂(t) - H₃(t)`. -/
theorem tdGamma_eq_E1_H_E2 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    tdGamma Ac V B1c B2c t = tdE1 (ιx ⊕ ιu) * tdH Ac V B1c B2c t * tdE2 (ιx ⊕ ιu) := by
  rw [tdH_eq_blockDiagonal, tdE1_mul_blockDiagonal_mul_tdE2, tdHcBlocks_zero, tdHcBlocks_one,
    tdHcBlocks_two, tdExpH1_eq_fromBlocks, tdExpH2_eq_fromBlocks, tdExpH3_eq_fromBlocks,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_add,
    tdGamma_def, tdBo_def]
  congr 1 <;> abel

/-- Scalar-discount factorization `H_q(t) = exp (-(μ / 2) * t) • H(t)`. -/
theorem tdHq_eq_smul_H [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdHq Ac V B1c B2c μ t = Real.exp (-(μ / 2) * t) • tdH Ac V B1c B2c t := by
  open scoped Matrix.Norms.L2Operator in
  rw [tdHq_def, tdHcq_def, smul_sub, sub_eq_add_neg, tdH_def]
  have hcomm : Commute (t • tdHc Ac V B1c B2c)
      (-(t • ((μ / 2 : ℝ) • (1 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)))) := by
    rw [smul_smul]
    exact Commute.neg_right (Commute.smul_right (Commute.one_right _) _)
  rw [Matrix.exp_add_of_commute _ _ hcomm, smul_smul, ← neg_smul,
    exp_neg_smul_one_mat (μ / 2) t, Matrix.mul_smul, Matrix.mul_one]

/-- Scalar-discount factorization `H_m(t) = exp (-μ * t) • H(t)`. -/
theorem tdHm_eq_smul_H [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdHm Ac V B1c B2c μ t = Real.exp (-μ * t) • tdH Ac V B1c B2c t := by
  open scoped Matrix.Norms.L2Operator in
  rw [tdHm_def, tdHcm_def, smul_sub, sub_eq_add_neg, tdH_def]
  have hcomm : Commute (t • tdHc Ac V B1c B2c)
      (-(t • (μ • (1 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)))) := by
    rw [smul_smul]
    exact Commute.neg_right (Commute.smul_right (Commute.one_right _) _)
  rw [Matrix.exp_add_of_commute _ _ hcomm, smul_smul, ← neg_smul,
    exp_neg_smul_one_mat μ t, Matrix.mul_smul, Matrix.mul_one]

/-- Reduced half-rate factorization `Γ_q(t) = exp (-(μ / 2) * t) • Γ(t)`. -/
theorem tdGammaq_eq_smul_gamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdGammaq Ac V B1c B2c μ t = Real.exp (-(μ / 2) * t) • tdGamma Ac V B1c B2c t := by
  rw [tdGammaq_def, tdHq_eq_smul_H, Matrix.mul_smul, Matrix.smul_mul, ← tdGamma_eq_E1_H_E2]

/-- Reduced full-rate factorization `Γ_m(t) = exp (-μ * t) • Γ(t)`. -/
theorem tdGammam_eq_smul_gamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdGammam Ac V B1c B2c μ t = Real.exp (-μ * t) • tdGamma Ac V B1c B2c t := by
  rw [tdGammam_def, tdHm_eq_smul_H, Matrix.mul_smul, Matrix.smul_mul, ← tdGamma_eq_E1_H_E2]

/-- Initial condition `A(0) = I`. -/
@[simp]
lemma tdA_zero [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) :
    tdA Ac 0 = 1 :=
  Dynamics.zohStateMat_zero Ac

/-- Differential equation `A'(t) = A_c * A(t)` for the time-delay state transition matrix. -/
lemma hasDerivAt_tdA [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    HasDerivAt (tdA Ac) (Ac * tdA Ac t) t :=
  Dynamics.hasDerivAt_zohStateMat Ac t

/-- Initial condition `A_v(0) = I`. -/
@[simp]
lemma tdAv_zero [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) :
    tdAv Ac V 0 = 1 :=
  Dynamics.zohStateMat_zero (V * Ac)

/-- Differential equation `A_v'(t) = (V * A_c) * A_v(t)` for the fractional-delay propagator. -/
lemma hasDerivAt_tdAv [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) (t : ℝ) :
    HasDerivAt (tdAv Ac V) ((V * Ac) * tdAv Ac V t) t :=
  Dynamics.hasDerivAt_zohStateMat (V * Ac) t

/-- Initial condition `B₁(0) = 0`. -/
@[simp]
lemma tdB1_zero [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (B1c : Matrix ιx ιu ℝ) :
    tdB1 Ac B1c 0 = 0 :=
  Dynamics.zohInputMat_zero Ac B1c

/-- Differential equation `B₁'(t) = A(t) * B_{1c}` for the primary input matrix. -/
lemma hasDerivAt_tdB1 [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (B1c : Matrix ιx ιu ℝ)
    (t : ℝ) : HasDerivAt (tdB1 Ac B1c) (tdA Ac t * B1c) t :=
  Dynamics.hasDerivAt_zohInputMat Ac B1c t

/-- Initial condition `B₂(0) = 0`. -/
@[simp]
lemma tdB2_zero [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdB2 Ac V B1c B2c 0 = 0 :=
  Dynamics.zohInputMat_zero (V * Ac) (tdBarB2c V B1c B2c)

/-- Differential equation `B₂'(t) = A_v(t) * B̄_{2c}` for the fractional-delay input matrix. -/
lemma hasDerivAt_tdB2 [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    HasDerivAt (tdB2 Ac V B1c B2c) (tdAv Ac V t * tdBarB2c V B1c B2c) t :=
  Dynamics.hasDerivAt_zohInputMat (V * Ac) (tdBarB2c V B1c B2c) t

/-- Initial condition `B_o(0) = 0`. -/
@[simp]
lemma tdBo_zero [Fintype ιx] [DecidableEq ιx] (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdBo Ac V B1c B2c 0 = 0 := by
  simp [tdBo_def]

/-- Initial condition `H_q(0) = I_h`. -/
@[simp]
lemma tdHq_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    tdHq Ac V B1c B2c μ 0 = 1 := by
  simp [tdHq_def]

/-- Differential equation `H_q'(t) = H_{cq} * H_q(t)` for the half-rate three-block propagator. -/
lemma hasDerivAt_tdHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    HasDerivAt (tdHq Ac V B1c B2c μ) (tdHcq Ac V B1c B2c μ * tdHq Ac V B1c B2c μ t) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
    .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' (tdHcq Ac V B1c B2c μ) t

/-- Initial condition `H_m(0) = I_h`. -/
@[simp]
lemma tdHm_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    tdHm Ac V B1c B2c μ 0 = 1 := by
  simp [tdHm_def]

/-- Differential equation `H_m'(t) = H_{cm} * H_m(t)` for the full-rate three-block propagator. -/
lemma hasDerivAt_tdHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    HasDerivAt (tdHm Ac V B1c B2c μ) (tdHcm Ac V B1c B2c μ * tdHm Ac V B1c B2c μ t) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
    .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' (tdHcm Ac V B1c B2c μ) t

/-- Initial condition `Q(0) = 0`. -/
@[simp]
lemma tdQ_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    tdQ Ac V B1c B2c Cc Do Qc μ 0 = 0 := by
  simp [tdQ_def]

/-- Differential equation `Q'(t) = Γ_q(t)' * Q̄_c * Γ_q(t)` for the time-delay quadratic weight. -/
lemma hasDerivAt_tdQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    HasDerivAt (tdQ Ac V B1c B2c Cc Do Qc μ)
      ((tdGammaq Ac V B1c B2c μ t)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ t) t := by
  have hHq : Continuous (tdHq Ac V B1c B2c μ) := continuous_exp_smul_mat _
  have hGq : Continuous (tdGammaq Ac V B1c B2c μ) :=
    continuous_mat_mul (continuous_mat_mul continuous_const hHq) continuous_const
  have hGqT : Continuous fun s ↦ (tdGammaq Ac V B1c B2c μ s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hGq.matrix_elem j i
  exact integral_matrix_hasDerivAt
    (continuous_mat_mul (continuous_mat_mul hGqT continuous_const) hGq) t

/-- Initial condition `M(0) = 0`. -/
@[simp]
lemma tdM_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    tdM Ac V B1c B2c Cc Do Qc μ 0 = 0 := by
  simp [tdM_def]

/-- Differential equation `M'(t) = Γ_m(t)' * M̄_c` for the time-delay cross weight. -/
lemma hasDerivAt_tdM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    HasDerivAt (tdM Ac V B1c B2c Cc Do Qc μ)
      ((tdGammam Ac V B1c B2c μ t)ᵀ * tdBarMc Cc Do Qc) t := by
  have hHm : Continuous (tdHm Ac V B1c B2c μ) := continuous_exp_smul_mat _
  have hGm : Continuous (tdGammam Ac V B1c B2c μ) :=
    continuous_mat_mul (continuous_mat_mul continuous_const hHm) continuous_const
  have hGmT : Continuous fun s ↦ (tdGammam Ac V B1c B2c μ s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hGm.matrix_elem j i
  exact integral_matrix_hasDerivAt (continuous_mat_mul hGmT continuous_const) t

private lemma eq_exp_smul_of_hasDerivAt' {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} {Y : ℝ → Matrix m m ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn Y (Set.Icc 0 T)) (h0 : Y 0 = 1)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (K * Y t) t) :
    ∀ t ∈ Set.Icc 0 T, Y t = exp (t • K) := by
  open scoped Matrix.Norms.L2Operator in
  intro t ht
  ext i j
  let col : ℝ → m → ℝ := fun s r ↦ Y s r j
  have hcol_cont : ContinuousOn col (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun r ↦
      continuousOn_pi.mp (continuousOn_pi.mp hcont r) j
  have hcol_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt col (K *ᵥ col s) s := by
    intro s hs
    rw [hasDerivAt_pi]
    intro r
    have hij := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hderiv s hs)) r)) j
    simpa [col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  have heq := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero (A := K) hT hcol_cont hcol_deriv t ht
  have hcol0 : col 0 = (1 : Matrix m m ℝ)ᵀ j := by
    ext r; simp [col, h0, Matrix.one_apply, eq_comm]
  have hr : col t i = (exp ((t - 0) • K) *ᵥ col 0) i := congr_fun heq i
  rw [sub_zero, hcol0] at hr
  simpa [col, Matrix.mulVec, dotProduct, Matrix.one_apply] using hr

private lemma eq_of_hasDerivAt_eq_on_Ioo' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} {f' : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hfc : ContinuousOn f (Set.Icc 0 T)) (hgc : ContinuousOn g (Set.Icc 0 T))
    (h0 : f 0 = g 0) (hint : IntervalIntegrable f' volume 0 T)
    (hfd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t)
    (hgd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (f' t) t) :
    f T = g T := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hfc hfd hint
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hgc hgd hint
  have hsub : f T - f 0 = g T - g 0 := hf.symm.trans hg
  rw [h0] at hsub
  exact sub_left_inj.mp hsub

/-- Uniqueness of solutions `(A, A_v, B₁, B₂, H_q, H_m, Q, M)` to the eight-equation time-delay
discretization ODE system on `[0, Ts]`, yielding `A(Ts)`, `B_o(Ts) = B₁(Ts) + B₂(Ts)`, `Q(Ts)`,
and `M(Ts)`. -/
theorem prop2_ode_uniqueness [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ)
    {μ Ts : ℝ} (hTs : 0 ≤ Ts)
    {A Av : ℝ → Matrix ιx ιx ℝ} {B1 B2 : ℝ → Matrix ιx ιu ℝ}
    {Hq Hm : ℝ → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ}
    {Q : ℝ → Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ} {M : ℝ → Matrix (ιx ⊕ ιu) ιz ℝ}
    (hAc : ContinuousOn A (Set.Icc 0 Ts)) (hA0 : A 0 = 1)
    (hAd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt A (Ac * A t) t)
    (hAvc : ContinuousOn Av (Set.Icc 0 Ts)) (hAv0 : Av 0 = 1)
    (hAvd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Av ((V * Ac) * Av t) t)
    (hB1c : ContinuousOn B1 (Set.Icc 0 Ts)) (hB10 : B1 0 = 0)
    (hB1d : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt B1 (A t * B1c) t)
    (hB2c : ContinuousOn B2 (Set.Icc 0 Ts)) (hB20 : B2 0 = 0)
    (hB2d : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt B2 (Av t * tdBarB2c V B1c B2c) t)
    (hHqc : ContinuousOn Hq (Set.Icc 0 Ts)) (hHq0 : Hq 0 = 1)
    (hHqd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Hq (tdHcq Ac V B1c B2c μ * Hq t) t)
    (hHmc : ContinuousOn Hm (Set.Icc 0 Ts)) (hHm0 : Hm 0 = 1)
    (hHmd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Hm (tdHcm Ac V B1c B2c μ * Hm t) t)
    (hQc : ContinuousOn Q (Set.Icc 0 Ts)) (hQ0 : Q 0 = 0)
    (hQd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Q
      ((tdE1 (ιx ⊕ ιu) * Hq t * tdE2 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc *
        (tdE1 (ιx ⊕ ιu) * Hq t * tdE2 (ιx ⊕ ιu))) t)
    (hMc : ContinuousOn M (Set.Icc 0 Ts)) (hM0 : M 0 = 0)
    (hMd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt M
      ((tdE1 (ιx ⊕ ιu) * Hm t * tdE2 (ιx ⊕ ιu))ᵀ * tdBarMc Cc Do Qc) t) :
    A Ts = tdA Ac Ts ∧ Av Ts = tdAv Ac V Ts ∧
      B1 Ts = tdB1 Ac B1c Ts ∧ B2 Ts = tdB2 Ac V B1c B2c Ts ∧
      B1 Ts + B2 Ts = tdBo Ac V B1c B2c Ts ∧
      Hq Ts = tdHq Ac V B1c B2c μ Ts ∧ Hm Ts = tdHm Ac V B1c B2c μ Ts ∧
      Q Ts = tdQ Ac V B1c B2c Cc Do Qc μ Ts ∧ M Ts = tdM Ac V B1c B2c Cc Do Qc μ Ts := by
  have hTs_mem : Ts ∈ Set.Icc 0 Ts := Set.right_mem_Icc.mpr hTs
  have hA_eq : ∀ t ∈ Set.Icc 0 Ts, A t = tdA Ac t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt' hTs hAc hA0 hAd t ht
  have hAv_eq : ∀ t ∈ Set.Icc 0 Ts, Av t = tdAv Ac V t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt' hTs hAvc hAv0 hAvd t ht
  have hHq_eq : ∀ t ∈ Set.Icc 0 Ts, Hq t = tdHq Ac V B1c B2c μ t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt' hTs hHqc hHq0 hHqd t ht
  have hHm_eq : ∀ t ∈ Set.Icc 0 Ts, Hm t = tdHm Ac V B1c B2c μ t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt' hTs hHmc hHm0 hHmd t ht
  have hB1_eq : B1 Ts = tdB1 Ac B1c Ts := by
    let _ : NormedAddCommGroup (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedSpace
    have hcontB1' : Continuous fun t ↦ tdA Ac t * B1c :=
      continuous_mat_mul (continuous_exp_smul_mat Ac) continuous_const
    refine eq_of_hasDerivAt_eq_on_Ioo' hTs hB1c
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_tdB1 Ac B1c t).continuousAt).continuousOn
      (by rw [hB10, tdB1_zero]) (hcontB1'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by rw [← hA_eq t (Set.Ioo_subset_Icc_self ht)]; exact hB1d t ht)
      (fun t _ ↦ hasDerivAt_tdB1 Ac B1c t)
  have hB2_eq : B2 Ts = tdB2 Ac V B1c B2c Ts := by
    let _ : NormedAddCommGroup (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedSpace
    have hcontB2' : Continuous fun t ↦ tdAv Ac V t * tdBarB2c V B1c B2c :=
      continuous_mat_mul (continuous_exp_smul_mat (V * Ac)) continuous_const
    refine eq_of_hasDerivAt_eq_on_Ioo' hTs hB2c
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_tdB2 Ac V B1c B2c t).continuousAt).continuousOn
      (by rw [hB20, tdB2_zero]) (hcontB2'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by rw [← hAv_eq t (Set.Ioo_subset_Icc_self ht)]; exact hB2d t ht)
      (fun t _ ↦ hasDerivAt_tdB2 Ac V B1c B2c t)
  have hQ_eq : Q Ts = tdQ Ac V B1c B2c Cc Do Qc μ Ts := by
    let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
    have hHq_cont : Continuous (tdHq Ac V B1c B2c μ) := continuous_exp_smul_mat _
    have hGq_cont : Continuous (tdGammaq Ac V B1c B2c μ) :=
      continuous_mat_mul (continuous_mat_mul continuous_const hHq_cont) continuous_const
    have hGqT_cont : Continuous fun s ↦ (tdGammaq Ac V B1c B2c μ s)ᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ hGq_cont.matrix_elem j i
    have hcontQ' : Continuous fun s ↦
        (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s :=
      continuous_mat_mul (continuous_mat_mul hGqT_cont continuous_const) hGq_cont
    refine eq_of_hasDerivAt_eq_on_Ioo' hTs hQc
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_tdQ Ac V B1c B2c Cc Do Qc μ t).continuousAt).continuousOn
      (by rw [hQ0, tdQ_zero]) (hcontQ'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by
        rw [tdGammaq_def, ← hHq_eq t (Set.Ioo_subset_Icc_self ht)]
        exact hQd t ht)
      (fun t _ ↦ hasDerivAt_tdQ Ac V B1c B2c Cc Do Qc μ t)
  have hM_eq : M Ts = tdM Ac V B1c B2c Cc Do Qc μ Ts := by
    let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
    have hHm_cont : Continuous (tdHm Ac V B1c B2c μ) := continuous_exp_smul_mat _
    have hGm_cont : Continuous (tdGammam Ac V B1c B2c μ) :=
      continuous_mat_mul (continuous_mat_mul continuous_const hHm_cont) continuous_const
    have hGmT_cont : Continuous fun s ↦ (tdGammam Ac V B1c B2c μ s)ᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ hGm_cont.matrix_elem j i
    have hcontM' : Continuous fun s ↦ (tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc :=
      continuous_mat_mul hGmT_cont continuous_const
    refine eq_of_hasDerivAt_eq_on_Ioo' hTs hMc
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_tdM Ac V B1c B2c Cc Do Qc μ t).continuousAt).continuousOn
      (by rw [hM0, tdM_zero]) (hcontM'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by
        rw [tdGammam_def, ← hHm_eq t (Set.Ioo_subset_Icc_self ht)]
        exact hMd t ht)
      (fun t _ ↦ hasDerivAt_tdM Ac V B1c B2c Cc Do Qc μ t)
  exact ⟨hA_eq Ts hTs_mem, hAv_eq Ts hTs_mem, hB1_eq, hB2_eq,
    by rw [hB1_eq, hB2_eq, tdBo_def], hHq_eq Ts hTs_mem, hHm_eq Ts hTs_mem, hQ_eq, hM_eq⟩

private lemma intervalIntegral_dotProduct_mat' {m : Type*} [Fintype m]
    (a b : ℝ) (K : ℝ → Matrix m m ℝ) (hK : Continuous K) (v : m → ℝ) :
    dotProduct v ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := m) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := m) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ v) = ∫ s in a..b, dotProduct v (K s *ᵥ v) := by
  let _ : NormedAddCommGroup (Matrix m m ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m m ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct v (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const) }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

private lemma intervalIntegral_dotProduct_vec' {m n : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) (K : ℝ → Matrix m n ℝ) (hK : Continuous K) (w : n → ℝ) (v : m → ℝ) :
    dotProduct ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ w) v = ∫ s in a..b, dotProduct (K s *ᵥ w) v := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct (M *ᵥ w) v
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, add_dotProduct]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const).mul continuous_const }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

private lemma noDelayDiscreteRho_eq_integral_shift [Fintype ιz] {μ : ℝ} (hμ : 0 < μ)
    (Ts t_k : ℝ) (Qc : Matrix ιz ιz ℝ) (zBar_k : ιz → ℝ) :
    noDelayDiscreteRho μ Ts t_k Qc zBar_k =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..Ts,
        Real.exp (-μ * (t_k + s)) * dotProduct zBar_k (Qc *ᵥ zBar_k) := by
  have hprim : ∀ s : ℝ,
      HasDerivAt (fun r ↦ (-Real.exp (-μ * (t_k + r))) / μ) (Real.exp (-μ * (t_k + s))) s := by
    intro s
    have hd : HasDerivAt (fun r ↦ -μ * (t_k + r)) (-μ) s := by
      simpa using ((hasDerivAt_id s).const_add t_k).const_mul (-μ)
    have h1 := ((Real.hasDerivAt_exp (-μ * (t_k + s))).comp s hd).neg.div_const μ
    have heq : (fun r : ℝ ↦ -Real.exp (-μ * (t_k + r)) / μ) =
        fun r ↦ (-Real.exp ∘ fun u ↦ -μ * (t_k + u)) r / μ := by
      funext r; rfl
    rw [heq]
    convert h1 using 1
    field_simp [hμ.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-μ * (t_k + s))) volume 0 Ts :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))).intervalIntegrable 0 Ts
  have hftc : (∫ s in (0 : ℝ)..Ts, Real.exp (-μ * (t_k + s))) =
      Real.exp (-μ * t_k) * (1 - Real.exp (-μ * Ts)) / μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s) hint]
    have hexp_split : Real.exp (-μ * (t_k + Ts)) = Real.exp (-μ * t_k) * Real.exp (-μ * Ts) := by
      rw [mul_add, Real.exp_add]
    rw [add_zero, hexp_split]
    ring
  rw [intervalIntegral.integral_mul_const, hftc, noDelayDiscreteRho_def]
  ring

/-- Single-step discounted cost identity: integrating `noDelayStageCost` along the state-space
trajectory `s ↦ [C_c D_o] *ᵥ (Γ(s) *ᵥ [x_k; ũ_k]) - z̄_k` on `[0, Ts]` yields the discrete-time
stage cost built from `tdQ` and `tdM`. -/
theorem prop2_model_stage_cost_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc)
    {μ : ℝ} (hμ : 0 < μ) (Ts t_k : ℝ)
    (x_k : ιx → ℝ) (uTilde_k : ιu → ℝ) (zBar_k : ιz → ℝ) :
    let xuk := Sum.elim x_k uTilde_k
    let zModel : ℝ → ιz → ℝ := fun s ↦ Matrix.fromCols Cc Do *ᵥ (tdGamma Ac V B1c B2c s *ᵥ xuk)
    (∫ s in (0 : ℝ)..Ts, noDelayStageCost μ Qc (t_k + s) (zModel s - zBar_k)) =
      noDelayDiscreteStageCost μ Ts t_k
        (tdQ Ac V B1c B2c Cc Do Qc μ Ts) (tdM Ac V B1c B2c Cc Do Qc μ Ts)
        Qc x_k uTilde_k zBar_k := by
  intro xuk zModel
  let termQ : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * Real.exp (-μ * t_k) *
      dotProduct xuk (((tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc *
        tdGammaq Ac V B1c B2c μ s) *ᵥ xuk)
  let termM : ℝ → ℝ := fun s ↦
    Real.exp (-μ * t_k) *
      dotProduct (((tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc) *ᵥ zBar_k) xuk
  let termC : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * Real.exp (-μ * (t_k + s)) * dotProduct zBar_k (Qc *ᵥ zBar_k)
  have hsplit : ∀ s : ℝ,
      noDelayStageCost μ Qc (t_k + s) (zModel s - zBar_k) = termQ s + termM s + termC s := by
    intro s
    have hsym : dotProduct zBar_k (Qc *ᵥ zModel s) = dotProduct (zModel s) (Qc *ᵥ zBar_k) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQc, dotProduct_comm]
    have hquad : dotProduct (zModel s - zBar_k) (Qc *ᵥ (zModel s - zBar_k)) =
        dotProduct (zModel s) (Qc *ᵥ zModel s) - 2 * dotProduct (zModel s) (Qc *ᵥ zBar_k) +
          dotProduct zBar_k (Qc *ᵥ zBar_k) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
    have hq_id : dotProduct xuk (((tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc *
          tdGammaq Ac V B1c B2c μ s) *ᵥ xuk) =
        Real.exp (-μ * s) * dotProduct (zModel s) (Qc *ᵥ zModel s) := by
      simp only [tdGammaq_eq_smul_gamma, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct xuk (((tdGamma Ac V B1c B2c s)ᵀ * tdBarQc Cc Do Qc *
            tdGamma Ac V B1c B2c s) *ᵥ xuk) = dotProduct (zModel s) (Qc *ᵥ zModel s) := by
        rw [tdBarQc_eq]
        simp only [zModel, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hdot, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hm_id : dotProduct (((tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc) *ᵥ zBar_k) xuk =
        -Real.exp (-μ * s) * dotProduct (zModel s) (Qc *ᵥ zBar_k) := by
      rw [tdGammam_eq_smul_gamma, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mulVec,
        smul_dotProduct, smul_eq_mul, tdBarMc_def, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.neg_mulVec, neg_dotProduct, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec, dotProduct_comm _ xuk, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      change Real.exp (-μ * s) * -(zModel s ⬝ᵥ (Qc *ᵥ zBar_k)) = _
      ring
    have hexp_add : Real.exp (-μ * (t_k + s)) = Real.exp (-μ * t_k) * Real.exp (-μ * s) := by
      rw [mul_add, Real.exp_add]
    dsimp only [termQ, termM, termC]
    rw [noDelayStageCost_def, hquad, hq_id, hm_id, hexp_add]
    ring
  have hGq : Continuous (tdGammaq Ac V B1c B2c μ) :=
    continuous_mat_mul (continuous_mat_mul continuous_const (continuous_exp_smul_mat _))
      continuous_const
  have hGq_mat : Continuous fun s ↦
      (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s :=
    continuous_mat_mul (continuous_mat_mul
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hGq.matrix_elem j i) continuous_const) hGq
  have hGm : Continuous (tdGammam Ac V B1c B2c μ) :=
    continuous_mat_mul (continuous_mat_mul continuous_const (continuous_exp_smul_mat _))
      continuous_const
  have hGm_mat : Continuous fun s ↦
      (tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc :=
    continuous_mat_mul
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hGm.matrix_elem j i) continuous_const
  have hintQ : IntervalIntegrable termQ volume 0 Ts :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦
        (hGq_mat.matrix_elem i j).mul continuous_const))).intervalIntegrable 0 Ts
  have hintM : IntervalIntegrable termM volume 0 Ts :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦
        (hGm_mat.matrix_elem i j).mul continuous_const).mul
        continuous_const)).intervalIntegrable 0 Ts
  have hintC : IntervalIntegrable termC volume 0 Ts :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id)))).mul
      continuous_const).intervalIntegrable 0 Ts
  rw [intervalIntegral.integral_congr (fun s _ ↦ hsplit s),
    intervalIntegral.integral_add (hintQ.add hintM) hintC,
    intervalIntegral.integral_add hintQ hintM, noDelayDiscreteStageCost_def]
  congr 1
  · congr 1
    · simp only [termQ, intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_dotProduct_mat' 0 Ts _ hGq_mat xuk, ← tdQ_def,
        noDelayDiscreteQ_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    · simp only [termM, intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_dotProduct_vec' 0 Ts _ hGm_mat zBar_k xuk, ← tdM_def,
        noDelayDiscreteM_def, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
  · have htc : (∫ s in (0 : ℝ)..Ts, termC s) =
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..Ts,
          Real.exp (-μ * (t_k + s)) * dotProduct zBar_k (Qc *ᵥ zBar_k) := by
      simp only [termC, mul_assoc, intervalIntegral.integral_const_mul]
    rw [htc, ← noDelayDiscreteRho_eq_integral_shift hμ Ts t_k Qc zBar_k]

/-- Zero-delay reduction: when `V = 0` (`B̄_{2c} = 0`), `A_v(t) = I`, `B₂(t) = 0`, and
`(tdBo, tdGamma, tdGammaq, tdGammam, tdQ, tdM)` collapse identically to the non-delay matrices
`(noDelayB, noDelayGamma, noDelayHq, noDelayHm, noDelayQ, noDelayM)`. -/
theorem remark2_zero_delay_reduction [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    tdAv Ac 0 t = 1 ∧
      tdB2 Ac 0 Bc B2c t = 0 ∧
      tdBo Ac 0 Bc B2c t = noDelayB Ac Bc t ∧
      tdGamma Ac 0 Bc B2c t = noDelayGamma Ac Bc t ∧
      tdGammaq Ac 0 Bc B2c μ t = noDelayHq Ac Bc μ t ∧
      tdGammam Ac 0 Bc B2c μ t = noDelayHm Ac Bc μ t ∧
      tdQ Ac 0 Bc B2c Cc Dc Qc μ t = noDelayQ Ac Bc Cc Dc Qc μ t ∧
      tdM Ac 0 Bc B2c Cc Dc Qc μ t = noDelayM Ac Bc Cc Dc Qc μ t := by
  open scoped Matrix.Norms.L2Operator in
  have hAv : tdAv Ac 0 t = 1 := by
    rw [tdAv_def, Dynamics.zohStateMat_def, Matrix.zero_mul, smul_zero, exp_zero]
  have hB2_all : ∀ s : ℝ, tdB2 Ac 0 Bc B2c s = 0 := fun s ↦ by
    simp [tdB2_def, tdBarB2c_def, Dynamics.zohInputMat_eq_integral_exp_mul]
  have hB2 : tdB2 Ac 0 Bc B2c t = 0 := hB2_all t
  have hBo : tdBo Ac 0 Bc B2c t = noDelayB Ac Bc t := by
    rw [tdBo_def, hB2, add_zero, tdB1_def, noDelayB_def]
  have hGamma : ∀ s : ℝ, tdGamma Ac 0 Bc B2c s = noDelayGamma Ac Bc s := fun s ↦ by
    rw [tdGamma_def, noDelayGamma_eq_fromBlocks, tdA_def, noDelayA_def, tdBo_def, hB2_all s,
      add_zero, tdB1_def, noDelayB_def]
  have hGammaq : ∀ s : ℝ, tdGammaq Ac 0 Bc B2c μ s = noDelayHq Ac Bc μ s := fun s ↦ by
    rw [tdGammaq_eq_smul_gamma, hGamma s, noDelayHq_eq_smul_gamma]
  have hGammam : ∀ s : ℝ, tdGammam Ac 0 Bc B2c μ s = noDelayHm Ac Bc μ s := fun s ↦ by
    rw [tdGammam_eq_smul_gamma, hGamma s, noDelayHm_eq_smul_gamma]
  have hQ : tdQ Ac 0 Bc B2c Cc Dc Qc μ t = noDelayQ Ac Bc Cc Dc Qc μ t := by
    rw [tdQ_def, noDelayQ_def]
    simp_rw [hGammaq, tdBarQc_def, tdBarMc_def, noDelayBarQc_def, noDelayBarMc_def]
  have hM : tdM Ac 0 Bc B2c Cc Dc Qc μ t = noDelayM Ac Bc Cc Dc Qc μ t := by
    rw [tdM_def, noDelayM_def]
    simp_rw [hGammam, tdBarMc_def, noDelayBarMc_def]
  exact ⟨hAv, hB2, hBo, hGamma t, hGammaq t, hGammam t, hQ, hM⟩

end Prop2Theorems

end Papers.arxiv_2407_18769
