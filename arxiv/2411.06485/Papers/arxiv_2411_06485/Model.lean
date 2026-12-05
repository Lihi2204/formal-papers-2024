module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.SchattenMatrix
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Markov-chain Lindblad model, exact and simulated channels, and contraction

Formalization of Sections 2, 3, and the structural setup of Section 4 of
Dubus–Cunningham–Roland (`arXiv:2411.06485`, "New random compiler for Hamiltonians via
Markov Chains", `main.tex`):

* **Section 2.1** (`main.tex:205-230`): Classical CTMC rate matrices `IsRateMatrix`, probability
  conservation for `∂_t p = Aᵀ p` (Eq. (3)), quantum jump operators `L_{i → j} = |j⟩⟨i|`,
  and equivalence of Eq. (3), Eq. (4), and the Lindblad equation Eq. (5) on diagonal states.
* **Sections 2.2–2.3** (`main.tex:231-264`): Controlled Hamiltonian `ℋ = ∑ H_i ⊗ |i⟩⟨i|`,
  coupled Lindbladian Eq. (6), block-diagonality preservation, quantum and Markov partial-trace
  identities, and componentwise marginal ODE Eq. (8).
* **Section 2.4** (`main.tex:265-289`): Balanced scheme `A_{ij} = a_j` (`i ≠ j`), explicit
  classical solution Eq. (11), and simplified total Lindbladian Eq. (12).
* **Section 3 & Section 4 setup** (`main.tex:290-348`): Exact time-ordered unitary propagator
  and channel `E_t`, coupled Markov–quantum simulation channel `S_t`, weight-tracking balanced
  rates `a_j = w'_j + λ w_j`, product-state residual `R = P - ρ ⊗ W`, projector `Π_w`,
  differential equations Eq. (14), Eq. (15), Eq. (18), universal unitary-interaction Duhamel
  estimate (implying Eq. (17)), variable-rate integral Grönwall inequality, and the
  unitarily-invariant-norm contraction theorem `N(S_t σ) ≤ N(σ)`.
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instModelL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Continuous real-linear helpers and variable-rate Grönwall -/

section AnalyticHelpers

/-- Real-linear continuous map for matrix conjugate transposition. -/
noncomputable def conjTransposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := fun r A ↦ by
       simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
         Matrix.conjTranspose_smul, Complex.star_def, RCLike.ofReal_eq_complex_ofReal,
         Complex.conj_ofReal] } :
      Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap

/-- Derivative of `t ↦ (f t)ᴴ` on finite square complex matrices. -/
theorem hasDerivAt_conjTranspose {n : Type*} [Finite n]
    {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᴴ) f'ᴴ t := by
  classical
  let _ := Fintype.ofFinite n
  exact (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt t hf

/-- Continuity of `t ↦ (f t)ᴴ` on finite square complex matrices. -/
theorem continuous_conjTranspose {n : Type*} [Finite n]
    {f : ℝ → Matrix n n ℂ} (hf : Continuous f) :
    Continuous (fun s ↦ (f s)ᴴ) := by
  let _ := Fintype.ofFinite n
  exact (conjTransposeCLM n).continuous.comp hf

/-- Real-linear continuous map for right partial trace `tr_M`. -/
noncomputable def partialTraceRightCLM (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix ι ι ℂ :=
  ({ toFun := partialTraceRight
     map_add' := partialTraceRight_add
     map_smul' := fun r P ↦ by
       simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
         partialTraceRight_smul] } :
      Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap

/-- Real-linear continuous map for left partial trace `tr_Q`. -/
noncomputable def partialTraceLeftCLM (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix κ κ ℂ :=
  ({ toFun := partialTraceLeft
     map_add' := partialTraceLeft_add
     map_smul' := fun r P ↦ by
       simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
         partialTraceLeft_smul] } :
      Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix κ κ ℂ).toContinuousLinearMap

/-- Real-linear continuous map extracting the `k`-th diagonal block `⟨k|P|k⟩`. -/
noncomputable def diagBlockCLM (ι κ : Type*) [Fintype ι] [Fintype κ] (k : κ) :
    Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix ι ι ℂ :=
  ({ toFun := fun P ↦ diagBlock P k
     map_add' := fun _ _ ↦ by ext i j; simp
     map_smul' := fun r P ↦ by
       ext i j
       simp only [RingHom.id_apply, diagBlock_apply, Matrix.smul_apply, smul_eq_mul,
         RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap

/-- Real-linear continuous map embedding block families `κ → Matrix ι ι ℂ` via `blockDiag`. -/
noncomputable def blockDiagCLM (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] :
    (κ → Matrix ι ι ℂ) →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
  ({ toFun := blockDiag
     map_add' := fun M N ↦ blockDiag_add M N
     map_smul' := fun r M ↦ by
       change blockDiag (fun k ↦ r • M k) = r • blockDiag M
       simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
       exact blockDiag_smul (r : ℂ) M } :
      (κ → Matrix ι ι ℂ) →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap

/-- Continuous real-bilinear Kronecker product `A ⊗ₖ B` on square complex matrices. -/
noncomputable def kroneckerBilinearCLM (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι ι ℂ →L[ℝ] Matrix κ κ ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        ({ toFun := fun B ↦ A ⊗ₖ B
           map_add' := fun B₁ B₂ ↦ Matrix.kronecker_add A B₁ B₂
           map_smul' := fun r B ↦ by
             simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
               Matrix.kronecker_smul] } :
          Matrix κ κ ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap
      map_add' := fun A₁ A₂ ↦ by
        ext B i j
        exact congrFun (congrFun (Matrix.add_kronecker A₁ A₂ B) i) j
      map_smul' := fun r A ↦ by
        ext B i j
        change ((r • A) ⊗ₖ B) i j = (r • (A ⊗ₖ B)) i j
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_kronecker] }

/-- Product rule for Kronecker products `t ↦ f t ⊗ₖ g t`. -/
theorem hasDerivAt_kronecker {ι κ : Type*} [Finite ι] [Finite κ]
    {f : ℝ → Matrix ι ι ℂ} {g : ℝ → Matrix κ κ ℂ} {f' : Matrix ι ι ℂ} {g' : Matrix κ κ ℂ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⊗ₖ g s) (f' ⊗ₖ g t + f t ⊗ₖ g') t := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have h := (kroneckerBilinearCLM ι κ).hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)
  simpa [kroneckerBilinearCLM, add_comm] using h

/-- Continuous real-linear map forming the diagonal complex matrix of a real vector. -/
noncomputable def diagonalRealCLM (κ : Type*) [Fintype κ] [DecidableEq κ] :
    (κ → ℝ) →L[ℝ] Matrix κ κ ℂ :=
  ({ toFun := fun v ↦ Matrix.diagonal (fun k ↦ (v k : ℂ))
     map_add' := fun u v ↦ by ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
     map_smul' := fun r v ↦ by
       ext i j
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.diagonal_apply,
         Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
       split_ifs <;> simp } : (κ → ℝ) →ₗ[ℝ] Matrix κ κ ℂ).toContinuousLinearMap

/-- Continuity of a finite sum of continuous functions into an additive topological group. -/
theorem continuous_finset_sum_of_continuous {α β G : Type*} [TopologicalSpace α]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] (s : Finset β) (f : β → α → G)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun x ↦ ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `s ↦ partialTraceRight (f s)`. -/
theorem continuous_partialTraceRight {ι κ : Type*} [Finite ι] [Fintype κ]
    {f : ℝ → Matrix (ι × κ) (ι × κ) ℂ} (hf : Continuous f) :
    Continuous fun s ↦ partialTraceRight (f s) := by
  let _ := Fintype.ofFinite ι
  exact (partialTraceRightCLM ι κ).continuous.comp hf

/-- Derivative of `s ↦ partialTraceRight (f s)`. -/
theorem hasDerivAt_partialTraceRight {ι κ : Type*} [Finite ι] [Fintype κ]
    {f : ℝ → Matrix (ι × κ) (ι × κ) ℂ}
    {f' : Matrix (ι × κ) (ι × κ) ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ partialTraceRight (f s)) (partialTraceRight f') t := by
  classical
  let _ := Fintype.ofFinite ι
  exact (partialTraceRightCLM ι κ).hasFDerivAt.comp_hasDerivAt t hf

/-- Derivative of `s ↦ partialTraceLeft (f s)`. -/
theorem hasDerivAt_partialTraceLeft {ι κ : Type*} [Fintype ι] [Finite κ]
    {f : ℝ → Matrix (ι × κ) (ι × κ) ℂ}
    {f' : Matrix (ι × κ) (ι × κ) ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ partialTraceLeft (f s)) (partialTraceLeft f') t := by
  classical
  let _ := Fintype.ofFinite κ
  exact (partialTraceLeftCLM ι κ).hasFDerivAt.comp_hasDerivAt t hf

/-- Derivative of `s ↦ diagBlock (f s) k`. -/
theorem hasDerivAt_diagBlock {ι κ : Type*} [Finite ι] [Finite κ]
    (k : κ) {f : ℝ → Matrix (ι × κ) (ι × κ) ℂ}
    {f' : Matrix (ι × κ) (ι × κ) ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ diagBlock (f s) k) (diagBlock f' k) t := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact (diagBlockCLM ι κ k).hasFDerivAt.comp_hasDerivAt t hf

/-- Continuity of `s ↦ blockDiag (f s)`. -/
theorem continuous_blockDiag {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq κ]
    {f : ℝ → κ → Matrix ι ι ℂ} (hf : Continuous f) :
    Continuous fun s ↦ blockDiag (f s) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact (blockDiagCLM ι κ).continuous.comp hf

/-- Continuity of `s ↦ f s ⊗ₖ g s`. -/
theorem continuous_kronecker {ι κ : Type*} [Finite ι] [Finite κ]
    {f : ℝ → Matrix ι ι ℂ} {g : ℝ → Matrix κ κ ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s ↦ f s ⊗ₖ g s := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact ((kroneckerBilinearCLM ι κ).continuous.comp hf).clm_apply hg

/-- Continuity of `s ↦ Matrix.diagonal (fun k ↦ (f s k : ℂ))`. -/
theorem continuous_diagonalReal {κ : Type*} [Finite κ] [DecidableEq κ]
    {f : ℝ → κ → ℝ} (hf : Continuous f) :
    Continuous fun s ↦ Matrix.diagonal (fun k ↦ (f s k : ℂ)) := by
  let _ := Fintype.ofFinite κ
  exact (diagonalRealCLM κ).continuous.comp hf

/-- Derivative of `s ↦ Matrix.diagonal (fun k ↦ (f s k : ℂ))`. -/
theorem hasDerivAt_diagonalReal {κ : Type*} [Finite κ] [DecidableEq κ]
    {f : ℝ → κ → ℝ} {f' : κ → ℝ} {t : ℝ} (hf : ∀ k, HasDerivAt (fun s ↦ f s k) (f' k) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal (fun k ↦ (f s k : ℂ)))
      (Matrix.diagonal (fun k ↦ (f' k : ℂ))) t := by
  let _ := Fintype.ofFinite κ
  exact (diagonalRealCLM κ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

end AnalyticHelpers

/-! ### Section 2.1: Quantum Description of Classical Markov Chains -/

section ClassicalMarkov

variable {κ : Type*} [DecidableEq κ]

/-- Classical Markov jump operator `L_{i → j} := |j⟩⟨i|` (`main.tex:224`). -/
def jumpOp (i j : κ) : Matrix κ κ ℂ :=
  Matrix.single j i (1 : ℂ)

/-- Entry evaluation of `jumpOp i j`. -/
@[simp]
theorem jumpOp_apply (i j a b : κ) :
    jumpOp i j a b = if j = a ∧ i = b then 1 else 0 := by
  simp [jumpOp, Matrix.single]

variable [Fintype κ]

/-- A classical continuous-time Markov chain generator (transition-rate matrix) `A`:
off-diagonal rates are nonnegative and each row sums to `0` (`main.tex:207`). -/
structure IsRateMatrix (A : Matrix κ κ ℝ) : Prop where
  /-- Nonnegativity of off-diagonal transition rates `A_{ij} ≥ 0` (`i ≠ j`). -/
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ A i j
  /-- Row-sum-zero condition `A_{ii} = -∑_{j ≠ i} A_{ij}`. -/
  diag_eq_neg_sum : ∀ i, A i i = -∑ j ∈ Finset.univ.erase i, A i j

/-- Each row of a rate matrix sums to zero. -/
theorem IsRateMatrix.sum_row_eq_zero {A : Matrix κ κ ℝ} (hA : IsRateMatrix A) (i : κ) :
    ∑ j : κ, A i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hA.diag_eq_neg_sum i, neg_add_cancel]

/-- Flux rewrite of `(Aᵀ *ᵥ p) i` (Eq. (7), `main.tex:256`):
`(Aᵀ *ᵥ p) i = ∑_{j ≠ i} A_{ji} p_j - ∑_{j ≠ i} A_{ij} p_i`. -/
theorem IsRateMatrix.transpose_mulVec_eq_flux {A : Matrix κ κ ℝ} (hA : IsRateMatrix A)
    (p : κ → ℝ) (i : κ) :
    (Aᵀ *ᵥ p) i =
      (∑ j ∈ Finset.univ.erase i, A j i * p j) - (∑ j ∈ Finset.univ.erase i, A i j) * p i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.transpose_apply, hA.diag_eq_neg_sum i, neg_mul]
  ring

/-- Conservation of total probability under Eq. (3) (`Eq:Des_Evol_MC_Class`, `main.tex:209`):
if `∂_t p = A(t)ᵀ p` with `IsRateMatrix (A t)`, then `∑ i, p t i = ∑ i, p 0 i`. -/
theorem sum_eq_of_hasDerivAt_ctmc {A : ℝ → Matrix κ κ ℝ} {p : ℝ → κ → ℝ}
    (hA : ∀ t, IsRateMatrix (A t))
    (hp : ∀ t i, HasDerivAt (fun s ↦ p s i) (((A t)ᵀ *ᵥ p t) i) t) (t : ℝ) :
    ∑ i : κ, p t i = ∑ i : κ, p 0 i := by
  have hd : ∀ s, HasDerivAt (fun u ↦ ∑ i : κ, p u i) 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hp s i)
    refine hsum.congr_deriv ?_
    calc ∑ i : κ, ((A s)ᵀ *ᵥ p s) i
        = ∑ i : κ, ∑ j : κ, A s j i * p s j := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      _ = ∑ j : κ, ∑ i : κ, A s j i * p s j := Finset.sum_comm
      _ = ∑ j : κ, (∑ i : κ, A s j i) * p s j := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [(hA s).sum_row_eq_zero j, zero_mul]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Action of `L_{i → j} P L_{i → j}† = P_{ii} |j⟩⟨j|`. -/
theorem jumpOp_mul_mul_conjTranspose (i j : κ) (P : Matrix κ κ ℂ) :
    jumpOp i j * P * (jumpOp i j)ᴴ = P i i • Matrix.single j j (1 : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, jumpOp_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single, Matrix.of_apply]
  by_cases ha : j = a <;> by_cases hb : j = b
  · subst ha; subst hb
    simp only [true_and, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · simp
    · intro k _ hki; simp [hki.symm]
    · simp
  · subst ha
    simp only [hb, and_false, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  · subst hb
    simp only [ha, false_and, ↓reduceIte, mul_zero]
    simp
  · simp only [ha, false_and, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hb]

/-- Product `L_{i → j}† L_{i → j} = |i⟩⟨i|`. -/
theorem jumpOp_conjTranspose_mul_self (i j : κ) :
    (jumpOp i j)ᴴ * jumpOp i j = Matrix.single i i (1 : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, jumpOp_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  · intro k _ hkj; simp [hkj.symm]
  · simp

/-- Trace-preserving quantum representation of the CTMC generator (Eq. (4), `main.tex:220`):
`∑_{i, j} A_{ij} |j⟩⟨i| P |i⟩⟨j|`. -/
def ctmcQuantOp (A : Matrix κ κ ℝ) (P : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ i : κ, ∑ j : κ, (A i j : ℂ) • (jumpOp i j * P * (jumpOp i j)ᴴ)

/-- Lindbladian dissipator of the classical Markov chain (Eq. (5), `main.tex:226`):
`∑_{i ≠ j} A_{ij} (L_{i→j} P L_{i→j}† - (1/2) {L_{i→j}† L_{i→j}, P})`. -/
noncomputable def ctmcDissipator (A : Matrix κ κ ℝ) (P : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
    (jumpOp i j * P * (jumpOp i j)ᴴ -
      (1 / 2 : ℂ) • ((jumpOp i j)ᴴ * jumpOp i j * P + P * ((jumpOp i j)ᴴ * jumpOp i j)))

/-- Additivity of `ctmcDissipator A` in the state argument. -/
theorem ctmcDissipator_add (A : Matrix κ κ ℝ) (P Q : Matrix κ κ ℂ) :
    ctmcDissipator A (P + Q) = ctmcDissipator A P + ctmcDissipator A Q := by
  unfold ctmcDissipator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

/-- Complex scalar homogeneity of `ctmcDissipator A` in the state argument. -/
theorem ctmcDissipator_smul (A : Matrix κ κ ℝ) (c : ℂ) (P : Matrix κ κ ℂ) :
    ctmcDissipator A (c • P) = c • ctmcDissipator A P := by
  unfold ctmcDissipator
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- Additivity of `ctmcDissipator` in the rate-matrix argument. -/
theorem ctmcDissipator_add_left (A B : Matrix κ κ ℝ) (P : Matrix κ κ ℂ) :
    ctmcDissipator (A + B) P = ctmcDissipator A P + ctmcDissipator B P := by
  simp only [ctmcDissipator, Matrix.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]

/-- Real scalar homogeneity of `ctmcDissipator` in the rate-matrix argument. -/
theorem ctmcDissipator_smul_left (r : ℝ) (A : Matrix κ κ ℝ) (P : Matrix κ κ ℂ) :
    ctmcDissipator (r • A) P = r • ctmcDissipator A P := by
  unfold ctmcDissipator
  conv_rhs => rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
  rfl

/-- Second line of Eq. (4) (`main.tex:221`): for a rate matrix `A`,
`ctmcQuantOp A P = ∑_{i ≠ j} A_{ij} P_{ii} (|j⟩⟨j| - |i⟩⟨i|)`. -/
theorem ctmcQuantOp_eq_sum_erase {A : Matrix κ κ ℝ} (hA : IsRateMatrix A) (P : Matrix κ κ ℂ) :
    ctmcQuantOp A P =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
        (P i i • (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ))) := by
  unfold ctmcQuantOp
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [jumpOp_mul_mul_conjTranspose]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hA.diag_eq_neg_sum i]
  push_cast
  simp only [neg_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Helper: `|i⟩⟨i| * diag(d) = d i • |i⟩⟨i|` and `diag(d) * |i⟩⟨i| = d i • |i⟩⟨i|`. -/
private theorem single_mul_diagonal_eq (i : κ) (d : κ → ℂ) :
    Matrix.single i i (1 : ℂ) * Matrix.diagonal d = d i • Matrix.single i i (1 : ℂ) ∧
      Matrix.diagonal d * Matrix.single i i (1 : ℂ) = d i • Matrix.single i i (1 : ℂ) := by
  constructor
  · ext a b
    simp only [Matrix.mul_diagonal, Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : i = a <;> by_cases hb : i = b
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  · ext a b
    simp only [Matrix.diagonal_mul, Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : i = a <;> by_cases hb : i = b
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Helper evaluating the sum `∑ i, ∑ j ∈ univ.erase i, A_{ij} d_i (|j⟩⟨j| - |i⟩⟨i|)`. -/
private theorem sum_erase_single_sub_eq (A : Matrix κ κ ℝ) (d : κ → ℂ) :
    (∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
        (d i • (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ)))) =
      Matrix.diagonal (fun k ↦
        ∑ j ∈ Finset.univ.erase k, ((A j k : ℂ) * d j - (A k j : ℂ) * d k)) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, and_self]
    have hinner : ∀ i : κ,
        ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * (d i *
          ((if j = a then (1 : ℂ) else 0) - (if i = a then (1 : ℂ) else 0))) =
        if i = a then -(∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * d i)
        else (A i a : ℂ) * d i := fun i ↦ by
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      · simp only [hia, ↓reduceIte, sub_zero]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ a⟩)).elim
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase a,
        (if i = a then -(∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * d i)
         else (A i a : ℂ) * d i) =
        ∑ i ∈ Finset.univ.erase a, (A i a : ℂ) * d i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, Finset.sum_sub_distrib]
    ring
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : ¬(j = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
    have h2 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
    simp only [h1, h2, ↓reduceIte, sub_self, mul_zero]

/-- Equivalence of Eqs. (3), (4), and (5) on diagonal (classical) states (`main.tex:229`):
for `P = diag(p)` and rate matrix `A`, both `ctmcQuantOp A P` and `ctmcDissipator A P` equal
`diag(Aᵀ p)`. -/
theorem ctmcDissipator_diagonal_eq {A : Matrix κ κ ℝ} (hA : IsRateMatrix A) (p : κ → ℝ) :
    ctmcDissipator A (Matrix.diagonal (fun k ↦ (p k : ℂ))) =
        Matrix.diagonal (fun k ↦ (((Aᵀ *ᵥ p) k : ℝ) : ℂ)) ∧
      ctmcQuantOp A (Matrix.diagonal (fun k ↦ (p k : ℂ))) =
        Matrix.diagonal (fun k ↦ (((Aᵀ *ᵥ p) k : ℝ) : ℂ)) := by
  have hsame : ctmcDissipator A (Matrix.diagonal (fun k ↦ (p k : ℂ))) =
      ctmcQuantOp A (Matrix.diagonal (fun k ↦ (p k : ℂ))) := by
    rw [ctmcQuantOp_eq_sum_erase hA]
    unfold ctmcDissipator
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jumpOp_mul_mul_conjTranspose, jumpOp_conjTranspose_mul_self,
      (single_mul_diagonal_eq i _).1, (single_mul_diagonal_eq i _).2]
    simp only [Matrix.diagonal_apply_eq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hquant : ctmcQuantOp A (Matrix.diagonal (fun k ↦ (p k : ℂ))) =
      Matrix.diagonal (fun k ↦ (((Aᵀ *ᵥ p) k : ℝ) : ℂ)) := by
    rw [ctmcQuantOp_eq_sum_erase hA]
    have heq : (∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
        ((Matrix.diagonal fun k ↦ (p k : ℂ)) i i •
          (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ)))) =
      Matrix.diagonal (fun k ↦
        ∑ j ∈ Finset.univ.erase k, ((A j k : ℂ) * (p j : ℂ) - (A k j : ℂ) * (p k : ℂ))) := by
      simpa only [Matrix.diagonal_apply_eq] using sum_erase_single_sub_eq A (fun k ↦ (p k : ℂ))
    rw [heq]
    congr 1
    funext k
    rw [hA.transpose_mulVec_eq_flux p k]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  exact ⟨hsame.trans hquant, hquant⟩

end ClassicalMarkov

/-! ### Sections 2.2–2.3: Controlled Quantum System and Coupled Lindbladian -/

section ControlledSystem

variable {ι κ : Type*}

/-- Controlled Hamiltonian `ℋ := ∑_i H_i ⊗ |i⟩⟨i|` (`main.tex:234`). -/
def controlledHam [DecidableEq κ] (H : κ → Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  blockDiag H

/-- `controlledHam H` equals `blockDiag H`. -/
theorem controlledHam_eq_blockDiag [DecidableEq κ] (H : κ → Matrix ι ι ℂ) :
    controlledHam H = blockDiag H := by
  simp [controlledHam]

/-- Continuity of `s ↦ controlledHam (H s)`. -/
theorem continuous_controlledHam [Finite ι] [Finite κ] [DecidableEq κ]
    {H : ℝ → κ → Matrix ι ι ℂ} (hH : Continuous H) :
    Continuous fun s ↦ controlledHam (H s) :=
  continuous_blockDiag hH

/-- Coupled jump operator `𝓛_{i → j} := 1 ⊗ |j⟩⟨i|` (`main.tex:243`). -/
def coupledJumpOp [DecidableEq ι] [DecidableEq κ] (i j : κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ jumpOp i j

/-- Coupled Markov dissipator acting on `End(H_Quant ⊗ H_Mark)` (Eq. (6), `main.tex:239`). -/
noncomputable def coupledDissipator [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (P : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
    (coupledJumpOp i j * P * (coupledJumpOp i j)ᴴ -
      (1 / 2 : ℂ) •
        ((coupledJumpOp i j)ᴴ * coupledJumpOp i j * P +
          P * ((coupledJumpOp i j)ᴴ * coupledJumpOp i j)))

/-- Additivity of `coupledDissipator A` in the state argument. -/
theorem coupledDissipator_add [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (P Q : Matrix (ι × κ) (ι × κ) ℂ) :
    coupledDissipator A (P + Q) = coupledDissipator A P + coupledDissipator A Q := by
  unfold coupledDissipator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

/-- Complex scalar homogeneity of `coupledDissipator A` in the state argument. -/
theorem coupledDissipator_smul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (c : ℂ) (P : Matrix (ι × κ) (ι × κ) ℂ) :
    coupledDissipator A (c • P) = c • coupledDissipator A P := by
  unfold coupledDissipator
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- Total Lindbladian governing the coupled quantum–Markov system (Eq. (6), `main.tex:239`):
`ℒ(P) = -i [ℋ, P] + coupledDissipator A P`. -/
noncomputable def totalLindbladian [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) (P : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  (-Complex.I) • (controlledHam H * P - P * controlledHam H) + coupledDissipator A P

/-- Unfolding formula for `totalLindbladian`. -/
theorem totalLindbladian_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) (P : Matrix (ι × κ) (ι × κ) ℂ) :
    totalLindbladian H A P =
      (-Complex.I) • (controlledHam H * P - P * controlledHam H) + coupledDissipator A P := by
  simp [totalLindbladian]

/-- Action of `𝓛_{i → j} P 𝓛_{i → j}† = ⟨i|P|i⟩ ⊗ |j⟩⟨j|`. -/
theorem coupledJumpOp_mul_mul_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (i j : κ) (P : Matrix (ι × κ) (ι × κ) ℂ) :
    coupledJumpOp i j * P * (coupledJumpOp i j)ᴴ =
      diagBlock P i ⊗ₖ Matrix.single j j (1 : ℂ) := by
  ext ⟨a, k⟩ ⟨b, l⟩
  simp only [coupledJumpOp, Matrix.mul_apply, conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, jumpOp_apply, diagBlock_apply, Matrix.single, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hk : j = k <;> by_cases hl : j = l
  · subst hk; subst hl
    simp only [true_and, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro y _ hyi; simp [hyi.symm]
          · simp
        · intro x _ hxa; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hxa]
        · simp
      · intro y _ hyi; simp [hyi.symm]
      · simp
    · intro x _ hxb; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hxb]
    · simp
  · subst hk
    simp only [hl, and_false, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp
  · subst hl
    simp only [hk, false_and, ↓reduceIte, mul_zero]
    simp
  · simp only [hk, false_and, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hl]

/-- Product `𝓛_{i → j}† 𝓛_{i → j} = 1 ⊗ |i⟩⟨i|`. -/
theorem coupledJumpOp_conjTranspose_mul_self [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (i j : κ) :
    (coupledJumpOp i j)ᴴ * coupledJumpOp i j =
      (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ) := by
  unfold coupledJumpOp
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, jumpOp_conjTranspose_mul_self]

/-- Left/right multiplication of `blockDiag ρ` by `1 ⊗ |i⟩⟨i|` selects the `i`-th block. -/
theorem one_kronecker_single_mul_blockDiag [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (i : κ) (ρ : κ → Matrix ι ι ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ)) * blockDiag ρ =
        ρ i ⊗ₖ Matrix.single i i (1 : ℂ) ∧
      blockDiag ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ)) =
        ρ i ⊗ₖ Matrix.single i i (1 : ℂ) := by
  have h1 : (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ) =
      blockDiag (fun k ↦ if i = k then (1 : Matrix ι ι ℂ) else 0) := by
    ext ⟨a, k⟩ ⟨b, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, blockDiag_apply]
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k <;> simp [hik]
    · have hne : ¬(i = k ∧ i = l) := fun ⟨h1, h2⟩ ↦ hkl (h1.symm.trans h2)
      simp only [hkl, hne, ↓reduceIte, mul_zero]
  have h2 : ρ i ⊗ₖ Matrix.single i i (1 : ℂ) =
      blockDiag (fun k ↦ if i = k then ρ i else 0) := by
    ext ⟨a, k⟩ ⟨b, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, blockDiag_apply]
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k <;> simp [hik]
    · have hne : ¬(i = k ∧ i = l) := fun ⟨h1, h2⟩ ↦ hkl (h1.symm.trans h2)
      simp only [hkl, hne, ↓reduceIte, mul_zero]
  constructor
  · rw [h1, h2, blockDiag_mul]
    congr 1; funext k; by_cases hik : i = k <;> simp [hik]
  · rw [h1, h2, blockDiag_mul]
    congr 1; funext k; by_cases hik : i = k <;> simp [hik]

/-- On block-diagonal states `P = blockDiag ρ`, the coupled dissipator preserves block-diagonality
and acts blockwise by incoming minus outgoing fluxes (second line of Eq. (6) & Eq. (8),
`main.tex:240, 262`). -/
theorem coupledDissipator_blockDiag [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (ρ : κ → Matrix ι ι ℂ) :
    coupledDissipator A (blockDiag ρ) =
      blockDiag (fun i ↦ ∑ j ∈ Finset.univ.erase i,
        ((A j i : ℂ) • ρ j - (A i j : ℂ) • ρ i)) := by
  have hterm : ∀ i j : κ,
      coupledJumpOp i j * blockDiag ρ * (coupledJumpOp i j)ᴴ -
        (1 / 2 : ℂ) • ((coupledJumpOp i j)ᴴ * coupledJumpOp i j * blockDiag ρ +
          blockDiag ρ * ((coupledJumpOp i j)ᴴ * coupledJumpOp i j)) =
        ρ i ⊗ₖ (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ)) := fun i j ↦ by
    rw [coupledJumpOp_mul_mul_conjTranspose, diagBlock_blockDiag,
      coupledJumpOp_conjTranspose_mul_self,
      (one_kronecker_single_mul_blockDiag i ρ).1, (one_kronecker_single_mul_blockDiag i ρ).2]
    ext ⟨a, k⟩ ⟨b, l⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
    ring
  have hrew : coupledDissipator A (blockDiag ρ) =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
        (ρ i ⊗ₖ (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ))) := by
    unfold coupledDissipator
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm i j]
  rw [hrew]
  ext ⟨a, k⟩ ⟨b, l⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, blockDiag_apply]
  have hscalar := congrFun (congrFun (sum_erase_single_sub_eq A (fun i ↦ ρ i a b)) k) l
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul] at hscalar
  exact hscalar

/-- Componentwise total Lindbladian on block-diagonal states (Eq. (8), `main.tex:262`). -/
theorem totalLindbladian_blockDiag [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) (ρ : κ → Matrix ι ι ℂ) :
    totalLindbladian H A (blockDiag ρ) =
      blockDiag (fun i ↦
        (-Complex.I) • (H i * ρ i - ρ i * H i) +
          ∑ j ∈ Finset.univ.erase i, ((A j i : ℂ) • ρ j - (A i j : ℂ) • ρ i)) := by
  rw [totalLindbladian, controlledHam, blockDiag_commutator, ← blockDiag_smul,
    coupledDissipator_blockDiag, ← blockDiag_add]

/-- Tracing out the Markov chain eliminates the coupled dissipator on every state `P`. -/
theorem partialTraceRight_coupledDissipator [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (P : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (coupledDissipator A P) = 0 := by
  unfold coupledDissipator
  rw [partialTraceRight_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [partialTraceRight_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [partialTraceRight_smul, coupledJumpOp_mul_mul_conjTranspose,
    coupledJumpOp_conjTranspose_mul_self]
  have h1 : partialTraceRight (diagBlock P i ⊗ₖ Matrix.single j j (1 : ℂ)) = diagBlock P i := by
    rw [partialTraceRight_kronecker]
    have htr : (Matrix.single j j (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single]
    rw [htr, one_smul]
  have h2 : partialTraceRight (((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ)) * P) =
      diagBlock P i := by
    ext a b
    simp only [partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply, diagBlock_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [hyi.symm]
        · simp
      · intro x _ hxa; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hxa]
      · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hki.symm]
    · simp
  have h3 : partialTraceRight (P * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ))) =
      diagBlock P i := by
    ext a b
    simp only [partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply, diagBlock_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [hyi.symm]
        · simp
      · intro x _ hxb; exact Finset.sum_eq_zero fun y _ ↦ by simp [hxb]
      · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hki.symm]
    · simp
  have hsub : partialTraceRight (diagBlock P i ⊗ₖ Matrix.single j j (1 : ℂ) -
      (1 / 2 : ℂ) • (((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ)) * P +
        P * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single i i (1 : ℂ)))) = 0 := by
    rw [sub_eq_add_neg, partialTraceRight_add, ← neg_one_smul ℂ, partialTraceRight_smul,
      partialTraceRight_smul, partialTraceRight_add, h1, h2, h3]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring
  rw [hsub, smul_zero]

/-- Tracing out the quantum system from the total Lindbladian on a block-diagonal state recovers
the classical Markov chain Lindbladian Eq. (5) (`main.tex:246`). -/
theorem partialTraceLeft_totalLindbladian_blockDiag [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (H : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) (ρ : κ → Matrix ι ι ℂ) :
    partialTraceLeft (totalLindbladian H A (blockDiag ρ)) =
      ctmcDissipator A (partialTraceLeft (blockDiag ρ)) := by
  rw [totalLindbladian_blockDiag, partialTraceLeft_blockDiag, partialTraceLeft_blockDiag]
  have hdiag : (fun k ↦ ((-Complex.I) • (H k * ρ k - ρ k * H k) +
      ∑ j ∈ Finset.univ.erase k, ((A j k : ℂ) • ρ j - (A k j : ℂ) • ρ k)).trace) =
      fun k ↦ ∑ j ∈ Finset.univ.erase k,
        ((A j k : ℂ) * (ρ j).trace - (A k j : ℂ) * (ρ k).trace) := by
    funext k
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (H k),
      sub_self, smul_zero, zero_add, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]; rfl
  rw [hdiag]
  symm
  unfold ctmcDissipator
  have hterm : ∀ i j : κ,
      jumpOp i j * Matrix.diagonal (fun m ↦ (ρ m).trace) * (jumpOp i j)ᴴ -
        (1 / 2 : ℂ) • ((jumpOp i j)ᴴ * jumpOp i j * Matrix.diagonal (fun m ↦ (ρ m).trace) +
          Matrix.diagonal (fun m ↦ (ρ m).trace) * ((jumpOp i j)ᴴ * jumpOp i j)) =
      (ρ i).trace • (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ)) := fun i j ↦ by
    rw [jumpOp_mul_mul_conjTranspose, jumpOp_conjTranspose_mul_self,
      (single_mul_diagonal_eq i _).1, (single_mul_diagonal_eq i _).2]
    simp only [Matrix.diagonal_apply_eq]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hrew : (∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
      (jumpOp i j * Matrix.diagonal (fun m ↦ (ρ m).trace) * (jumpOp i j)ᴴ -
        (1 / 2 : ℂ) • ((jumpOp i j)ᴴ * jumpOp i j * Matrix.diagonal (fun m ↦ (ρ m).trace) +
          Matrix.diagonal (fun m ↦ (ρ m).trace) * ((jumpOp i j)ᴴ * jumpOp i j)))) =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) •
        ((ρ i).trace • (Matrix.single j j (1 : ℂ) - Matrix.single i i (1 : ℂ))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hterm i j]
  rw [hrew]
  exact sum_erase_single_sub_eq A (fun k ↦ (ρ k).trace)

end ControlledSystem

/-! ### Section 2.4: Balanced Scheme -/

section BalancedScheme

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Balanced (initial-node independent) transition-rate matrix `A_{ij} = a_j` (`i ≠ j`) with
diagonal `A_{ii} = a_i - ∑_k a_k` (`main.tex:266`). -/
def balancedRateMatrix (a : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ if i = j then a i - ∑ k, a k else a j

/-- Entry evaluation of `balancedRateMatrix`. -/
@[simp]
theorem balancedRateMatrix_apply (a : κ → ℝ) (i j : κ) :
    balancedRateMatrix a i j = if i = j then a i - ∑ k, a k else a j := by
  simp [balancedRateMatrix]

/-- A balanced rate matrix with nonnegative rates `a_j ≥ 0` is a valid CTMC rate matrix. -/
theorem isRateMatrix_balancedRateMatrix {a : κ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    IsRateMatrix (balancedRateMatrix a) where
  offDiag_nonneg i j hij := by simp [hij, ha j]
  diag_eq_neg_sum i := by
    simp only [balancedRateMatrix_apply, ↓reduceIte]
    have hsum : ∑ j ∈ Finset.univ.erase i, (if i = j then a i - ∑ k, a k else a j) =
        ∑ j ∈ Finset.univ.erase i, a j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring

/-- Classical balanced CTMC generator action (Eqs. (9)–(10), `main.tex:271-275`):
for any probability vector `p` (`∑ i, p i = 1`),
`((balancedRateMatrix a)ᵀ *ᵥ p) i = a i - (∑ k, a k) * p i`. -/
theorem balancedRateMatrix_transpose_mulVec (a p : κ → ℝ) (hp : ∑ j, p j = 1) (i : κ) :
    ((balancedRateMatrix a)ᵀ *ᵥ p) i = a i - (∑ k, a k) * p i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.transpose_apply, balancedRateMatrix_apply, ↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (if j = i then a j - ∑ k, a k else a i) * p j =
      a i * ∑ j ∈ Finset.univ.erase i, p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]
  have hp' : p i + ∑ j ∈ Finset.univ.erase i, p j = 1 :=
    (Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)).trans hp
  have hsub : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by linarith
  rw [hsub]
  ring

/-- Explicit integral solution of the balanced classical CTMC ODE (Eq. (11), `main.tex:281`):
if `∂_t p_i = λ(t) q_i(t) - λ(t) p_i(t)` with differentiable `q_i`, then
`p_i(t) = q_i(t) + (p_i(0) - q_i(0)) exp(-∫_0^t λ) - ∫_0^t q'_i(τ) exp(-∫_τ^t λ) dτ`. -/
theorem balanced_ctmc_explicit_solution {lam p q q' : ℝ → ℝ}
    (hlam : Continuous lam) (hq' : Continuous q')
    (hq : ∀ t, HasDerivAt q (q' t) t)
    (hp : ∀ t, HasDerivAt p (lam t * q t - lam t * p t) t) (t : ℝ) :
    p t = q t + (p 0 - q 0) * Real.exp (-∫ τ in 0..t, lam τ) -
      ∫ τ in 0..t, q' τ * Real.exp (-∫ τ' in τ..t, lam τ') := by
  let L : ℝ → ℝ := fun s ↦ ∫ τ in 0..s, lam τ
  have hL : ∀ s, HasDerivAt L (lam s) s := fun s ↦
    (hlam.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun s ↦ (hL s).continuousAt
  let g : ℝ → ℝ := fun s ↦ Real.exp (L s) * (p s - q s)
  have hg : ∀ s, HasDerivAt g (-(q' s * Real.exp (L s))) s := fun s ↦ by
    have h1 := ((hL s).exp).mul ((hp s).sub (hq s))
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hg s) ((hq'.mul (Real.continuous_exp.comp hL_cont)).neg.intervalIntegrable 0 t)
  have hg0 : g 0 = p 0 - q 0 := by simp [g, L]
  rw [hg0] at hint
  have hpt : p t - q t = Real.exp (-L t) * (p 0 - q 0) -
      Real.exp (-L t) * ∫ τ in 0..t, q' τ * Real.exp (L τ) := by
    have h1 : Real.exp (L t) * (p t - q t) =
        (p 0 - q 0) - ∫ τ in 0..t, q' τ * Real.exp (L τ) := by
      rw [intervalIntegral.integral_neg] at hint
      dsimp only [g] at hint
      linarith
    have h2 := congrArg (Real.exp (-L t) * ·) h1
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_sub] at h2
    exact h2
  have hrew : Real.exp (-L t) * ∫ τ in 0..t, q' τ * Real.exp (L τ) =
      ∫ τ in 0..t, q' τ * Real.exp (-∫ τ' in τ..t, lam τ') := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hsplit : (∫ τ' in 0..τ, lam τ') + ∫ τ' in τ..t, lam τ' = ∫ τ' in 0..t, lam τ' :=
      intervalIntegral.integral_add_adjacent_intervals
        (hlam.intervalIntegrable 0 τ) (hlam.intervalIntegrable τ t)
    have hexp : Real.exp (-L t) * (q' τ * Real.exp (L τ)) =
        q' τ * Real.exp (L τ - L t) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hexp]
    congr 2
    dsimp only [L]
    linarith
  rw [hrew] at hpt
  linarith

/-- Simplified total Lindbladian for balanced schemes on block-diagonal states (Eq. (12),
`main.tex:286`):
`ℒ(P) = -i [ℋ, P] - (∑ a_k) P + tr_M(P) ⊗ diag(a)`. -/
theorem totalLindbladian_balanced_blockDiag [Fintype ι] [DecidableEq ι]
    (H : κ → Matrix ι ι ℂ) (a : κ → ℝ) (ρ : κ → Matrix ι ι ℂ) :
    totalLindbladian H (balancedRateMatrix a) (blockDiag ρ) =
      (-Complex.I) • (controlledHam H * blockDiag ρ - blockDiag ρ * controlledHam H) -
        ((∑ k, a k : ℝ) : ℂ) • blockDiag ρ +
        partialTraceRight (blockDiag ρ) ⊗ₖ Matrix.diagonal (fun k ↦ (a k : ℂ)) := by
  rw [totalLindbladian_blockDiag, controlledHam, blockDiag_commutator, ← blockDiag_smul,
    ← blockDiag_smul, ← blockDiag_sub, partialTraceRight_blockDiag, kronecker_diagonal_eq_blockDiag,
    ← blockDiag_add]
  congr 1
  funext i
  have hflux : ∑ j ∈ Finset.univ.erase i,
      ((balancedRateMatrix a j i : ℂ) • ρ j - (balancedRateMatrix a i j : ℂ) • ρ i) =
      -((∑ k, a k : ℝ) : ℂ) • ρ i + (a i : ℂ) • ∑ k : κ, ρ k := by
    have h1 : ∀ j ∈ Finset.univ.erase i,
        (balancedRateMatrix a j i : ℂ) • ρ j - (balancedRateMatrix a i j : ℂ) • ρ i =
          (a i : ℂ) • ρ j - (a j : ℂ) • ρ i := fun j hj ↦ by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [balancedRateMatrix_apply, hji, hji.symm]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
    rw [← Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]
    push_cast
    module
  rw [hflux]
  module

end BalancedScheme

/-! ### Section 3: Exact Evolution Channel, Simulation Channel, Residual, and Contraction -/

section TargetHam

variable {ι κ : Type*} [Fintype κ]

/-- Target weighted Hamiltonian `H = ∑_i w_i H_i` (`Def:Ham1`, `main.tex:148`). -/
def targetHam (w : κ → ℝ) (H : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k : κ, (w k : ℂ) • H k

/-- Unfolding formula for `targetHam`. -/
theorem targetHam_eq_sum (w : κ → ℝ) (H : κ → Matrix ι ι ℂ) :
    targetHam w H = ∑ k : κ, (w k : ℂ) • H k := by
  simp [targetHam]

/-- Continuity of `s ↦ targetHam (w s) (H s)`. -/
theorem continuous_targetHam {w : ℝ → κ → ℝ} {H : ℝ → κ → Matrix ι ι ℂ}
    (hw : Continuous w) (hH : Continuous H) :
    Continuous fun s ↦ targetHam (w s) (H s) :=
  continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ (w s k : ℂ) • H s k) fun k _ ↦
    (Complex.continuous_ofReal.comp ((continuous_apply k).comp hw)).smul
      ((continuous_apply k).comp hH)

/-- Hermiticity of `targetHam w H` when each `H k` is Hermitian. -/
theorem isHermitian_targetHam (w : κ → ℝ) {H : κ → Matrix ι ι ℂ}
    (hHerm : ∀ k, (H k).IsHermitian) :
    (targetHam w H).IsHermitian := by
  rw [targetHam_eq_sum, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hHerm k).eq]

end TargetHam

section ChannelsAndContraction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Time-ordered unitary propagator `U(t) = T(exp(-i ∫_0^t H(τ) dτ))` solving
`∂_t U(t) = -i H(t) U(t)` with `U(0) = 1`, built on `TauCeti.dysonSeriesLeft`. -/
noncomputable def unitaryPropagator (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t

/-- At `t = 0`, `unitaryPropagator H 0 = 1`. -/
@[simp]
theorem unitaryPropagator_zero (H : ℝ → Matrix ι ι ℂ) :
    unitaryPropagator H 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The unitary propagator solves `U'(t) = -i H(t) U(t)`. -/
theorem hasDerivAt_unitaryPropagator {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (t : ℝ) :
    HasDerivAt (unitaryPropagator H) ((-Complex.I) • H t * unitaryPropagator H t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (hH.const_smul (-Complex.I)) t

/-- Continuity of `unitaryPropagator H`. -/
theorem continuous_unitaryPropagator {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) :
    Continuous (unitaryPropagator H) :=
  TauCeti.continuous_dysonSeriesLeft (hH.const_smul (-Complex.I))

/-- For a continuous Hermitian Hamiltonian path `H`, the time-ordered propagator `U(t)` is
unitary at every time `t`. -/
theorem unitaryPropagator_mem_unitaryGroup {H : ℝ → Matrix ι ι ℂ}
    (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian) (t : ℝ) :
    unitaryPropagator H t ∈ unitaryGroup ι ℂ := by
  let p : ℝ → Matrix ι ι ℂ := fun s ↦ (-Complex.I) • H s
  have hp : Continuous p := hH.const_smul (-Complex.I)
  have hp_skew : ∀ s, (p s)ᴴ = -p s := fun s ↦ by
    simp only [p, neg_smul, conjTranspose_neg, conjTranspose_smul, (hHerm s).eq,
      Complex.star_def, Complex.conj_I, neg_neg]
  have hstar_deriv : ∀ s,
      HasDerivAt (fun u ↦ (unitaryPropagator H u)ᴴ) ((unitaryPropagator H s)ᴴ * (-p s)) s := by
    intro s
    refine (hasDerivAt_conjTranspose (hasDerivAt_unitaryPropagator hH s)).congr_deriv ?_
    rw [conjTranspose_mul, hp_skew s]
  have hstar_eq : (unitaryPropagator H t)ᴴ = TauCeti.dysonSeries (-p) t := by
    have h := TauCeti.eq_mul_dysonSeries hp.neg hstar_deriv t
    simpa [unitaryPropagator_zero] using h
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hstar_eq]
  exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t

/-- Exact Hamiltonian evolution channel `E_t(σ) = U(t) σ U(t)†` (Eq. (13), `main.tex:293`). -/
noncomputable def exactChannel (H : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun σ := unitaryPropagator H t * σ * (unitaryPropagator H t)ᴴ
  map_add' σ₁ σ₂ := by noncomm_ring
  map_smul' c σ := by simp

/-- Evaluation of `exactChannel`. -/
@[simp]
theorem exactChannel_apply (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (σ : Matrix ι ι ℂ) :
    exactChannel H t σ = unitaryPropagator H t * σ * (unitaryPropagator H t)ᴴ := by
  simp [exactChannel]

/-- At `t = 0`, `exactChannel H 0 σ = σ`. -/
theorem exactChannel_zero (H : ℝ → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    exactChannel H 0 σ = σ := by
  simp

/-- The exact evolution channel solves the von Neumann equation `∂_t E_t(σ) = -i [H(t), E_t(σ)]`. -/
theorem hasDerivAt_exactChannel {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ s, (H s).IsHermitian) (σ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ exactChannel H s σ)
      ((-Complex.I) • (H t * exactChannel H t σ - exactChannel H t σ * H t)) t := by
  have hU := hasDerivAt_unitaryPropagator hH t
  have hUstar : HasDerivAt (fun s ↦ (unitaryPropagator H s)ᴴ)
      ((unitaryPropagator H t)ᴴ * (Complex.I • H t)) t := by
    refine (hasDerivAt_conjTranspose hU).congr_deriv ?_
    rw [conjTranspose_mul, conjTranspose_smul, (hHerm t).eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
  refine ((hU.mul_const σ).mul hUstar).congr_deriv ?_
  simp only [exactChannel_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  module

/-- The exact evolution channel preserves density matrices. -/
theorem isDensityMatrix_exactChannel {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ s, (H s).IsHermitian) (t : ℝ) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (exactChannel H t σ) :=
  hσ.conj_unitary (unitaryPropagator_mem_unitaryGroup hH hHerm t)

/-- The exact evolution channel maps a pure state `|ψ⟩⟨ψ|` to the pure state `|U(t)ψ⟩⟨U(t)ψ|`
(`main.tex:408`). -/
theorem exactChannel_pureState (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (ψ : EuclideanSpace ℂ ι) :
    exactChannel H t (pureState ψ) =
      pureState (WithLp.toLp 2 (unitaryPropagator H t *ᵥ ψ.ofLp)) := by
  ext i j
  simp only [exactChannel_apply, Matrix.mul_apply, pureState_apply, conjTranspose_apply,
    Matrix.mulVec, dotProduct]
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The evolved state vector `U(t) ψ` has unit norm whenever `‖ψ‖ = 1`. -/
theorem norm_unitaryPropagator_mulVec {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ s, (H s).IsHermitian) (t : ℝ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖WithLp.toLp 2 (unitaryPropagator H t *ᵥ ψ.ofLp)‖ = 1 := by
  have hU := unitaryPropagator_mem_unitaryGroup hH hHerm t
  have h := (unitaryToLinearIsometryEquiv (unitaryPropagator H t) hU).norm_map ψ
  have happ : (unitaryToLinearIsometryEquiv (unitaryPropagator H t) hU) ψ =
      WithLp.toLp 2 (unitaryPropagator H t *ᵥ ψ.ofLp) := by
    have hcoe :=
      LinearMap.congr_fun (coe_unitaryToLinearIsometryEquiv (unitaryPropagator H t) hU) ψ
    exact hcoe.trans (by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])
  rw [happ, hψ] at h
  exact h

/-- Continuous real-linear operator of `totalLindbladian H A`. -/
noncomputable def totalLindbladianCLM (H : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) :
    Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
  ({ toFun := totalLindbladian H A
     map_add' := fun P Q ↦ by
       simp only [totalLindbladian, coupledDissipator_add, Matrix.mul_add, Matrix.add_mul]
       module
     map_smul' := fun r P ↦ by
       simp only [RingHom.id_apply, totalLindbladian, RCLike.real_smul_eq_coe_smul (K := ℂ),
         coupledDissipator_smul, Matrix.mul_smul, Matrix.smul_mul]
       module } :
      Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap

/-- Continuity of `t ↦ totalLindbladianCLM (H t) (A t)` for continuous `H` and `A`. -/
theorem continuous_totalLindbladianCLM {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) :
    Continuous fun t ↦ totalLindbladianCLM (H t) (A t) := by
  let L₁ : Matrix (ι × κ) (ι × κ) ℂ →L[ℝ]
      (Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦
          ({ toFun := fun P ↦ (-Complex.I) • (M * P - P * M)
             map_add' := fun P Q ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; module
             map_smul' := fun r P ↦ by
               simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
                 Matrix.mul_smul, Matrix.smul_mul]
               module } :
            Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by
          ext P a b
          suffices h : (-Complex.I) • ((M₁ + M₂) * P - P * (M₁ + M₂)) =
              (-Complex.I) • (M₁ * P - P * M₁) + (-Complex.I) • (M₂ * P - P * M₂) by
            exact congrFun (congrFun h a) b
          simp only [Matrix.add_mul, Matrix.mul_add]
          module
        map_smul' := fun r M ↦ by
          ext P a b
          suffices h : (-Complex.I) • ((r • M) * P - P * (r • M)) =
              r • ((-Complex.I) • (M * P - P * M)) by
            exact congrFun (congrFun h a) b
          simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mul, Matrix.mul_smul]
          module }
  let L₂ : Matrix κ κ ℝ →L[ℝ]
      (Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦
          ({ toFun := fun P ↦ coupledDissipator M P
             map_add' := fun P Q ↦ coupledDissipator_add M P Q
             map_smul' := fun r P ↦ by
               simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
                 coupledDissipator_smul] } :
            Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by
          ext P a b
          suffices h : coupledDissipator (M₁ + M₂) P =
              coupledDissipator M₁ P + coupledDissipator M₂ P by
            exact congrFun (congrFun h a) b
          simp only [coupledDissipator, Matrix.add_apply, Complex.ofReal_add, add_smul,
            Finset.sum_add_distrib]
        map_smul' := fun r M ↦ by
          ext P a b
          suffices h : coupledDissipator (r • M) P = r • coupledDissipator M P by
            exact congrFun (congrFun h a) b
          unfold coupledDissipator
          conv_rhs => rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
          rfl }
  have hctrl : Continuous fun t ↦ controlledHam (H t) :=
    (blockDiagCLM ι κ).continuous.comp hH
  have heq : (fun t ↦ totalLindbladianCLM (H t) (A t)) =
      fun t ↦ L₁ (controlledHam (H t)) + L₂ (A t) := by
    funext t; ext P a b; rfl
  rw [heq]
  exact (L₁.continuous.comp hctrl).add (L₂.continuous.comp hA)

/-- Coupled quantum–Markov state `𝓟(t)` solving Eq. (6) from initial product state
`σ ⊗ diag(w₀)` (`main.tex:298`). -/
noncomputable def coupledState (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w0 : κ → ℝ) (t : ℝ) (σ : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  TauCeti.dysonSeriesLeft (fun s ↦ totalLindbladianCLM (H s) (A s)) t
    (σ ⊗ₖ Matrix.diagonal (fun k ↦ (w0 k : ℂ)))

/-- At `t = 0`, `coupledState H A w0 0 σ = σ ⊗ diag(w0)`. -/
@[simp]
theorem coupledState_zero (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w0 : κ → ℝ) (σ : Matrix ι ι ℂ) :
    coupledState H A w0 0 σ = σ ⊗ₖ Matrix.diagonal (fun k ↦ (w0 k : ℂ)) := by
  simp [coupledState]

/-- `coupledState` solves the complete Lindblad ODE Eq. (6) (`Eq:Des_evol_tot_sys`). -/
theorem hasDerivAt_coupledState {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) (w0 : κ → ℝ) (σ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ coupledState H A w0 s σ)
      (totalLindbladian (H t) (A t) (coupledState H A w0 t σ)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_totalLindbladianCLM hH hA) _ t

/-- Continuity of `t ↦ coupledState H A w0 t σ`. -/
theorem continuous_coupledState {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) (w0 : κ → ℝ) (σ : Matrix ι ι ℂ) :
    Continuous (fun s ↦ coupledState H A w0 s σ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_coupledState hH hA w0 σ t).continuousAt

/-- `coupledState` is additive in the initial state `σ`. -/
theorem coupledState_add {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (w0 : κ → ℝ) (t : ℝ) (σ₁ σ₂ : Matrix ι ι ℂ) :
    coupledState H A w0 t (σ₁ + σ₂) = coupledState H A w0 t σ₁ + coupledState H A w0 t σ₂ := by
  simp only [coupledState, Matrix.add_kronecker, map_add]

/-- `coupledState` is `ℂ`-homogeneous in the initial state `σ` (proved by ODE uniqueness). -/
theorem coupledState_smul {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) (w0 : κ → ℝ) (t : ℝ) (c : ℂ) (σ : Matrix ι ι ℂ) :
    coupledState H A w0 t (c • σ) = c • coupledState H A w0 t σ := by
  have hclm := continuous_totalLindbladianCLM hH hA
  have hderiv : ∀ s, HasDerivAt (fun u ↦ c • coupledState H A w0 u σ)
      (totalLindbladianCLM (H s) (A s) (c • coupledState H A w0 s σ)) s := fun s ↦ by
    let smulCLM : Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
      ({ toFun := fun P ↦ c • P
         map_add' := fun _ _ ↦ smul_add _ _ _
         map_smul' := fun r P ↦ by
           simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm c] } :
        Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap
    refine (smulCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coupledState hH hA w0 σ s)).congr_deriv ?_
    change c • totalLindbladian (H s) (A s) (coupledState H A w0 s σ) =
      totalLindbladian (H s) (A s) (c • coupledState H A w0 s σ)
    simp only [totalLindbladian, coupledDissipator, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_add, smul_comm c, Finset.smul_sum]
  have heq := TauCeti.eq_dysonSeriesLeft_apply hclm hderiv t
  simpa [coupledState, Matrix.smul_kronecker] using heq.symm

/-- **Block-diagonality preservation** (`main.tex:244, 343`): starting from the product state
`σ ⊗ diag(w₀)`, the coupled state `𝓟(t)` remains block-diagonal for all `t`. -/
theorem coupledState_eq_blockDiag {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) (w0 : κ → ℝ) (σ : Matrix ι ι ℂ) (t : ℝ) :
    coupledState H A w0 t σ = blockDiag (fun k ↦ diagBlock (coupledState H A w0 t σ) k) := by
  let diagBlockAll : Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] (κ → Matrix ι ι ℂ) :=
    ContinuousLinearMap.pi fun k ↦ diagBlockCLM ι κ k
  let blockGen : ℝ → (κ → Matrix ι ι ℂ) →L[ℝ] (κ → Matrix ι ι ℂ) := fun s ↦
    diagBlockAll.comp ((totalLindbladianCLM (H s) (A s)).comp (blockDiagCLM ι κ))
  have hgen_cont : Continuous blockGen := by
    have hL : Continuous fun s ↦ totalLindbladianCLM (H s) (A s) :=
      continuous_totalLindbladianCLM hH hA
    have h1 : Continuous fun s ↦ (totalLindbladianCLM (H s) (A s)).comp (blockDiagCLM ι κ) :=
      ((ContinuousLinearMap.compL ℝ (κ → Matrix ι ι ℂ) (Matrix (ι × κ) (ι × κ) ℂ)
        (Matrix (ι × κ) (ι × κ) ℂ)).flip (blockDiagCLM ι κ)).continuous.comp hL
    exact (ContinuousLinearMap.compL ℝ (κ → Matrix ι ι ℂ) (Matrix (ι × κ) (ι × κ) ℂ)
      (κ → Matrix ι ι ℂ) diagBlockAll).continuous.comp h1
  let ρ0 : κ → Matrix ι ι ℂ := fun k ↦ (w0 k : ℂ) • σ
  let ρ : ℝ → κ → Matrix ι ι ℂ := fun s ↦ TauCeti.dysonSeriesLeft blockGen s ρ0
  have hρ_deriv : ∀ s, HasDerivAt ρ (blockGen s (ρ s)) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft_apply hgen_cont ρ0
  have hB_deriv : ∀ s, HasDerivAt (fun u ↦ blockDiag (ρ u))
      (totalLindbladianCLM (H s) (A s) (blockDiag (ρ s))) s := fun s ↦ by
    refine ((blockDiagCLM ι κ).hasFDerivAt.comp_hasDerivAt s (hρ_deriv s)).congr_deriv ?_
    change blockDiag (fun k ↦ diagBlock (totalLindbladian (H s) (A s) (blockDiag (ρ s))) k) =
      totalLindbladian (H s) (A s) (blockDiag (ρ s))
    rw [totalLindbladian_blockDiag]
    congr 1
    funext k
    exact diagBlock_blockDiag _ k
  have hB_eq : blockDiag (ρ t) = coupledState H A w0 t σ := by
    have h := TauCeti.eq_dysonSeriesLeft_apply (continuous_totalLindbladianCLM hH hA) hB_deriv t
    have h0 : blockDiag (ρ 0) = σ ⊗ₖ Matrix.diagonal (fun k ↦ (w0 k : ℂ)) := by
      simp [ρ, ρ0, kronecker_diagonal_eq_blockDiag]
    simpa [coupledState, h0] using h
  rw [← hB_eq]
  congr 1
  funext k
  exact (diagBlock_blockDiag (ρ t) k).symm

/-- Simulation channel `S_t(σ) = tr_M(𝓟(t))` (`main.tex:295-300`), as a `ℂ`-linear superoperator
when `H` and `A` are continuous. -/
noncomputable def simChannel (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w0 : κ → ℝ) (hH : Continuous H) (hA : Continuous A) (t : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun σ := partialTraceRight (coupledState H A w0 t σ)
  map_add' σ₁ σ₂ := by rw [coupledState_add, partialTraceRight_add]
  map_smul' c σ := by rw [coupledState_smul hH hA w0 t c σ, partialTraceRight_smul]; rfl

/-- Evaluation of `simChannel`. -/
@[simp]
theorem simChannel_apply (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w0 : κ → ℝ) (hH : Continuous H) (hA : Continuous A) (t : ℝ) (σ : Matrix ι ι ℂ) :
    simChannel H A w0 hH hA t σ = partialTraceRight (coupledState H A w0 t σ) := by
  simp [simChannel]

/-- At `t = 0`, if `∑ k, w0 k = 1`, then `S_0(σ) = σ`. -/
theorem simChannel_zero {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w0 : κ → ℝ} (hw0 : ∑ k, w0 k = 1) (hH : Continuous H) (hA : Continuous A)
    (σ : Matrix ι ι ℂ) :
    simChannel H A w0 hH hA 0 σ = σ := by
  simp only [simChannel_apply, coupledState_zero, partialTraceRight_kronecker,
    Matrix.trace_diagonal]
  have hsum : ∑ k : κ, (w0 k : ℂ) = 1 := by exact_mod_cast hw0
  rw [hsum, one_smul]

end ChannelsAndContraction

end Papers.arxiv_2411_06485
