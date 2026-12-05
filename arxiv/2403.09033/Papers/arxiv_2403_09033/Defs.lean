module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Core Definitions for Pauli Channel Learning and Adaptivity

This module defines the fundamental mathematical objects of Xuan Du Trinh and Nengkun Yu,
*"Adaptivity is not helpful for Pauli channel learning"* (`arXiv:2403.09033`):

## Main definitions

- `pauliMatrix`, `nPauliOp`: Single-qubit Pauli operators `σ₀, σ₁, σ₂, σ₃` and `n`-qubit tensor
  products `τ_i` for `i : Fin n → Fin 4`.
- `pauliChannel`, `pauliChannelLin`: The `n`-qubit Pauli channel `ρ ↦ ∑ i, P(i) τ_i ρ τ_i†`
  (Definition 1, `main.tex:90-106`).
- `extendChannel`, `QuantumChannel`, `AdaptiveQuantumAlgorithm`: Finite-dimensional CPTP maps,
  channel extensions `I_B ⊗ Φ`, and general `M`-query adaptive quantum strategies with ancilla
  registers (Figure 1, `main.tex:181-189`).
- `lpDist`: The `ℓ_p` distance between probability distributions for `p ∈ [1, ∞]`
  (Definition 3, `main.tex:142-148`).
- `shannonEntropy`, `supportSize`: Base-2 Shannon entropy (via `Cslib.Probability.PMF.entropy`)
  and support size of a discrete distribution (`main.tex:562-572`).
- `diamondDist`: Diamond distance `‖Φ₁ - Φ₂‖_⋄` via `Matrix.traceNorm` (`main.tex:633-639`).
- `IsClassicalLearner`, `IsPauliLearner`, `IsLpUniformityTester`, `IsPauliWhiteNoiseTester`:
  Formal learning and hypothesis-testing specifications (`main.tex:121-123, 226-233`).
-/

public section

namespace Papers.arxiv_2403_09033

open scoped BigOperators ComplexOrder Matrix Kronecker ENNReal
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Internal helpers -/

private lemma posSemidef_sum {α ι : Type*} (s : Finset α)
    {f : α → Matrix ι ι ℂ} (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => P.apply_ne_top a)]
  have htsum : ∑ a : α, P a = 1 := by
    simpa [tsum_fintype] using P.tsum_coe
  simp [htsum]

private lemma kronecker_conjTranspose {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-! ### Single-qubit and n-qubit Pauli operators -/

/-- The single-qubit Pauli matrix `σ_a` for `a ∈ {0, 1, 2, 3}`:
`σ₀ = I`, `σ₁ = X`, `σ₂ = Y`, `σ₃ = Z` (`main.tex:98-103`). -/
noncomputable def pauliMatrix (a : Fin 4) : Matrix Bool Bool ℂ :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliX
  | ⟨2, _⟩ => Matrix.of fun b c => if b = !c then (if b then Complex.I else -Complex.I) else 0
  | ⟨3, _⟩ => pauliZ

@[simp]
theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by
  unfold pauliMatrix; rfl

@[simp]
theorem pauliMatrix_one : pauliMatrix 1 = pauliX := by
  unfold pauliMatrix; rfl

@[simp]
theorem pauliMatrix_three : pauliMatrix 3 = pauliZ := by
  unfold pauliMatrix; rfl

theorem pauliMatrix_two_apply (b c : Bool) :
    pauliMatrix 2 b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  unfold pauliMatrix; rfl

theorem pauliMatrix_isHermitian (a : Fin 4) : (pauliMatrix a).IsHermitian := by
  fin_cases a
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · ext b c
    cases b <;> cases c <;> simp [pauliMatrix_two_apply, Matrix.conjTranspose_apply]
  · exact pauliZ_isHermitian

@[simp]
theorem pauliMatrix_conjTranspose (a : Fin 4) : (pauliMatrix a)ᴴ = pauliMatrix a :=
  pauliMatrix_isHermitian a

theorem pauliMatrix_mul_self (a : Fin 4) : pauliMatrix a * pauliMatrix a = 1 := by
  fin_cases a
  · simp [pauliMatrix_zero]
  · exact pauliX_mul_self
  · ext b c
    cases b <;> cases c <;>
      simp [Matrix.mul_apply, pauliMatrix_two_apply]
  · exact pauliZ_mul_self

theorem pauliMatrix_mem_unitaryGroup (a : Fin 4) :
    pauliMatrix a ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    pauliMatrix_conjTranspose, pauliMatrix_mul_self]

theorem trace_pauliMatrix_mul (a b : Fin 4) :
    ((pauliMatrix a)ᴴ * pauliMatrix b).trace = if a = b then 2 else 0 := by
  rw [pauliMatrix_conjTranspose]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
      pauliMatrix_two_apply, pauliX_apply, pauliZ_apply] <;> ring

/-- The `n`-qubit Pauli operator `τ_i = σ_{i_1} ⊗ ⋯ ⊗ σ_{i_n}` on `(Fin n → Bool)`
(`main.tex:95`). -/
noncomputable def nPauliOp (n : ℕ) (i : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ k : Fin n, pauliMatrix (i k) (x k) (y k)

theorem nPauliOp_apply (n : ℕ) (i : Fin n → Fin 4) (x y : Fin n → Bool) :
    nPauliOp n i x y = ∏ k : Fin n, pauliMatrix (i k) (x k) (y k) := by
  unfold nPauliOp; rfl

theorem nPauliOp_isHermitian (n : ℕ) (i : Fin n → Fin 4) : (nPauliOp n i).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, nPauliOp_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (pauliMatrix_conjTranspose (i k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

@[simp]
theorem nPauliOp_conjTranspose (n : ℕ) (i : Fin n → Fin 4) :
    (nPauliOp n i)ᴴ = nPauliOp n i :=
  nPauliOp_isHermitian n i

theorem nPauliOp_mul_apply (n : ℕ) (i j : Fin n → Fin 4) (x z : Fin n → Bool) :
    (nPauliOp n i * nPauliOp n j) x z =
      ∏ k : Fin n, (pauliMatrix (i k) * pauliMatrix (j k)) (x k) (z k) := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ y : Fin n → Bool, nPauliOp n i x y * nPauliOp n j y z) =
        ∑ y : Fin n → Bool, ∏ k : Fin n,
          pauliMatrix (i k) (x k) (y k) * pauliMatrix (j k) (y k) (z k) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [nPauliOp_apply, ← Finset.prod_mul_distrib]
  rw [hsum]
  have hps := (Fintype.prod_sum fun (k : Fin n) (b : Bool) =>
    pauliMatrix (i k) (x k) b * pauliMatrix (j k) b (z k)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]

theorem nPauliOp_mul_self (n : ℕ) (i : Fin n → Fin 4) :
    nPauliOp n i * nPauliOp n i = 1 := by
  ext x z
  rw [nPauliOp_mul_apply]
  simp_rw [pauliMatrix_mul_self, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [ite_eq_right_iff.mpr (fun h => (hxz h).elim)]
    have ⟨k, hk⟩ : ∃ k, x k ≠ z k := Function.ne_iff.mp hxz
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h => (hk h).elim)

theorem nPauliOp_mem_unitaryGroup (n : ℕ) (i : Fin n → Fin 4) :
    nPauliOp n i ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    nPauliOp_conjTranspose, nPauliOp_mul_self]

theorem trace_nPauliOp_mul (n : ℕ) (i j : Fin n → Fin 4) :
    ((nPauliOp n i)ᴴ * nPauliOp n j).trace = if i = j then (2 ^ n : ℂ) else 0 := by
  rw [nPauliOp_conjTranspose, Matrix.trace]
  have hdiag :
      (∑ x : Fin n → Bool, (nPauliOp n i * nPauliOp n j).diag x) =
        ∑ x : Fin n → Bool, ∏ k : Fin n,
          (pauliMatrix (i k) * pauliMatrix (j k)) (x k) (x k) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact nPauliOp_mul_apply n i j x x
  rw [hdiag]
  have hps := (Fintype.prod_sum fun (k : Fin n) (b : Bool) =>
    (pauliMatrix (i k) * pauliMatrix (j k)) b b).symm
  rw [hps]
  have hprod :
      (∏ k : Fin n, ∑ b : Bool, (pauliMatrix (i k) * pauliMatrix (j k)) b b) =
        ∏ k : Fin n, if i k = j k then (2 : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have htr := trace_pauliMatrix_mul (i k) (j k)
    rw [pauliMatrix_conjTranspose, Matrix.trace] at htr
    exact htr
  rw [hprod]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim)]
    have ⟨k, hk⟩ : ∃ k, i k ≠ j k := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h => (hk h).elim)

/-! ### Pauli channel and channel extensions -/

/-- The `n`-qubit Pauli channel `𝒫(ρ) = ∑_{i ∈ {0,1,2,3}^n} P(i) τ_i ρ τ_i†` associated to an
error probability distribution `P : PMF (Fin n → Fin 4)` (Definition 1, `main.tex:90-106`). -/
noncomputable def pauliChannel {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n → Fin 4, ((P i).toReal : ℂ) • (nPauliOp n i * ρ * (nPauliOp n i)ᴴ)

theorem pauliChannel_eq_sum {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliChannel P ρ =
      ∑ i : Fin n → Fin 4, ((P i).toReal : ℂ) • (nPauliOp n i * ρ * (nPauliOp n i)ᴴ) := by
  unfold pauliChannel; rfl

theorem one_kronecker_nPauliOp_mem_unitaryGroup {n : ℕ} (κ : Type*) [Fintype κ] [DecidableEq κ]
    (i : Fin n → Fin 4) :
    ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i) ∈ Matrix.unitaryGroup (κ × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
    Matrix.conjTranspose_one, nPauliOp_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    nPauliOp_mul_self, Matrix.one_kronecker_one]

/-- The `n`-qubit Pauli channel viewed as a `ℂ`-linear superoperator. -/
noncomputable def pauliChannelLin {n : ℕ} (P : PMF (Fin n → Fin 4)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun := pauliChannel P
  map_add' ρ σ := by
    simp only [pauliChannel, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [pauliChannel, Matrix.mul_smul, Matrix.smul_mul, smul_comm c,
      Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem pauliChannelLin_apply {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliChannelLin P ρ = pauliChannel P ρ := by
  unfold pauliChannelLin; rfl

theorem pauliChannel_posSemidef {n : ℕ} (P : PMF (Fin n → Fin 4))
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (pauliChannel P ρ).PosSemidef := by
  unfold pauliChannel
  refine posSemidef_sum Finset.univ fun i _ => ?_
  have h1 : (nPauliOp n i * ρ * (nPauliOp n i)ᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same _
  simpa [Complex.real_smul] using h1.smul ENNReal.toReal_nonneg

theorem pauliChannel_trace {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (pauliChannel P ρ).trace = ρ.trace := by
  unfold pauliChannel
  rw [Matrix.trace_sum]
  have hterm : ∀ i : Fin n → Fin 4,
      (((P i).toReal : ℂ) • (nPauliOp n i * ρ * (nPauliOp n i)ᴴ)).trace =
        ((P i).toReal : ℂ) * ρ.trace := fun i => by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, nPauliOp_conjTranspose,
      nPauliOp_mul_self, Matrix.one_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ i : Fin n → Fin 4, ((P i).toReal : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, pmf_sum_toReal_eq_one P, Complex.ofReal_one]
  rw [hsum, one_mul]

theorem pauliChannel_isDensityMatrix {n : ℕ} (P : PMF (Fin n → Fin 4))
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (pauliChannel P ρ) :=
  ⟨pauliChannel_posSemidef P hρ.posSemidef, by rw [pauliChannel_trace, hρ.trace_eq_one]⟩

/-- Extension `I_κ ⊗ Φ` of a linear superoperator `Φ` acting on the second tensor factor of
`κ × ι`. -/
noncomputable def extendChannel (κ : Type*) {ι ι' : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι' ι' ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ →ₗ[ℂ] Matrix (κ × ι') (κ × ι') ℂ where
  toFun χ := Matrix.of fun p q => Φ (Matrix.of fun x y => χ (p.1, x) (q.1, y)) p.2 q.2
  map_add' χ₁ χ₂ := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    change Φ (Matrix.of fun x y => (χ₁ + χ₂) (b₁, x) (b₂, y)) a₁ a₂ =
      Φ (Matrix.of fun x y => χ₁ (b₁, x) (b₂, y)) a₁ a₂ +
      Φ (Matrix.of fun x y => χ₂ (b₁, x) (b₂, y)) a₁ a₂
    have hsub : (Matrix.of fun x y => (χ₁ + χ₂) (b₁, x) (b₂, y)) =
        (Matrix.of fun x y => χ₁ (b₁, x) (b₂, y)) + (Matrix.of fun x y => χ₂ (b₁, x) (b₂, y)) :=
      rfl
    rw [hsub, map_add, Matrix.add_apply]
  map_smul' c χ := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    change Φ (Matrix.of fun x y => (c • χ) (b₁, x) (b₂, y)) a₁ a₂ =
      c * Φ (Matrix.of fun x y => χ (b₁, x) (b₂, y)) a₁ a₂
    have hsub : (Matrix.of fun x y => (c • χ) (b₁, x) (b₂, y)) =
        c • (Matrix.of fun x y => χ (b₁, x) (b₂, y)) := rfl
    rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul]

theorem extendChannel_apply (κ : Type*) {ι ι' : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι' ι' ℂ)
    (χ : Matrix (κ × ι) (κ × ι) ℂ) (b₁ b₂ : κ) (a₁ a₂ : ι') :
    extendChannel κ Φ χ (b₁, a₁) (b₂, a₂) =
      Φ (Matrix.of fun x y => χ (b₁, x) (b₂, y)) a₁ a₂ := by
  unfold extendChannel; rfl

theorem extendChannel_sub (κ : Type*) {ι ι' : Type*}
    (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι' ι' ℂ) (χ : Matrix (κ × ι) (κ × ι) ℂ) :
    extendChannel κ (Φ₁ - Φ₂) χ = extendChannel κ Φ₁ χ - extendChannel κ Φ₂ χ := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [extendChannel_apply]

theorem extendChannel_pauliChannel {n : ℕ} (κ : Type*) [Fintype κ] [DecidableEq κ]
    (P : PMF (Fin n → Fin 4))
    (χ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ) :
    extendChannel κ (pauliChannelLin P) χ =
      ∑ i : Fin n → Fin 4, ((P i).toReal : ℂ) •
        (((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i) * χ * ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i)ᴴ) := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  rw [extendChannel_apply, pauliChannelLin_apply, pauliChannel, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  trans ∑ x : Fin n → Bool,
      (∑ y : Fin n → Bool, nPauliOp n i a₁ y * χ (b₁, y) (b₂, x)) * star (nPauliOp n i a₂ x)
  · rfl
  · symm
    refine (Finset.sum_eq_single b₂ ?_ (by simp)).trans ?_
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hk.symm]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      refine (Finset.sum_eq_single b₁ ?_ (by simp)).trans ?_
      · intro k _ hk
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hk.symm]
      · refine Finset.sum_congr rfl fun y _ => ?_
        simp only [↓reduceIte, one_mul]

theorem extendChannel_pauliChannel_isDensityMatrix {n : ℕ} (κ : Type*) [Fintype κ]
    (P : PMF (Fin n → Fin 4))
    {χ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ} (hχ : IsDensityMatrix χ) :
    IsDensityMatrix (extendChannel κ (pauliChannelLin P) χ) := by
  classical
  rw [extendChannel_pauliChannel]
  refine ⟨?_, ?_⟩
  · refine posSemidef_sum Finset.univ fun i _ => ?_
    have h1 := hχ.posSemidef.mul_mul_conjTranspose_same ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i)
    simpa [Complex.real_smul] using h1.smul ENNReal.toReal_nonneg
  · rw [Matrix.trace_sum]
    have hterm : ∀ i : Fin n → Fin 4,
        (((P i).toReal : ℂ) •
          (((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i) * χ *
            ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i)ᴴ)).trace = ((P i).toReal : ℂ) := fun i => by
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle]
      have hU :
          ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n i) = 1 := by
        rw [kronecker_conjTranspose, Matrix.conjTranspose_one, nPauliOp_conjTranspose,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, nPauliOp_mul_self, Matrix.one_kronecker_one]
      rw [hU, Matrix.one_mul, hχ.trace_eq_one, mul_one]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, pmf_sum_toReal_eq_one P, Complex.ofReal_one]

/-! ### General CPTP quantum channels and adaptive quantum algorithms -/

/-- A completely positive trace-preserving (CPTP) quantum channel between finite-dimensional
systems `ι` and `ι'`, given by a finite Kraus decomposition `∑_j K_j† K_j = 1`. -/
structure QuantumChannel (ι ι' : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] where
  /-- Number of Kraus operators. -/
  krausCount : ℕ
  /-- The Kraus operators `K_j : Matrix ι' ι ℂ`. -/
  kraus : Fin krausCount → Matrix ι' ι ℂ
  /-- Trace-preservation condition `∑_j K_j† K_j = 1`. -/
  tracePreserving : ∑ j : Fin krausCount, (kraus j)ᴴ * kraus j = 1

namespace QuantumChannel

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Action of a quantum channel `ℰ(ρ) = ∑_j K_j ρ K_j†`. -/
noncomputable def apply (ℰ : QuantumChannel ι ι') (ρ : Matrix ι ι ℂ) : Matrix ι' ι' ℂ :=
  ∑ j : Fin ℰ.krausCount, ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ

theorem apply_eq_sum (ℰ : QuantumChannel ι ι') (ρ : Matrix ι ι ℂ) :
    ℰ.apply ρ = ∑ j : Fin ℰ.krausCount, ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ := by
  unfold apply; rfl

theorem apply_add (ℰ : QuantumChannel ι ι') (ρ σ : Matrix ι ι ℂ) :
    ℰ.apply (ρ + σ) = ℰ.apply ρ + ℰ.apply σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem apply_smul (ℰ : QuantumChannel ι ι') (c : ℂ) (ρ : Matrix ι ι ℂ) :
    ℰ.apply (c • ρ) = c • ℰ.apply ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem apply_sum {α : Type*} (ℰ : QuantumChannel ι ι') (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    ℰ.apply (∑ a ∈ s, f a) = ∑ a ∈ s, ℰ.apply (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, apply_add, ih]

theorem posSemidef_apply (ℰ : QuantumChannel ι ι') {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (ℰ.apply ρ).PosSemidef :=
  posSemidef_sum Finset.univ fun j _ => hρ.mul_mul_conjTranspose_same (ℰ.kraus j)

theorem trace_apply (ℰ : QuantumChannel ι ι') (ρ : Matrix ι ι ℂ) :
    (ℰ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [Matrix.trace_sum]
  have hcyc : ∀ j : Fin ℰ.krausCount,
      (ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ).trace = ((ℰ.kraus j)ᴴ * ℰ.kraus j * ρ).trace := fun j => by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ℰ.tracePreserving, Matrix.one_mul]

theorem isDensityMatrix_apply (ℰ : QuantumChannel ι ι') {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (ℰ.apply ρ) :=
  ⟨ℰ.posSemidef_apply hρ.posSemidef, by rw [ℰ.trace_apply, hρ.trace_eq_one]⟩

/-- The identity quantum channel on `α`. -/
noncomputable def id (α : Type*) [Fintype α] [DecidableEq α] : QuantumChannel α α where
  krausCount := 1
  kraus _ := 1
  tracePreserving := by simp

@[simp]
theorem id_apply (ρ : Matrix ι ι ℂ) : (QuantumChannel.id ι).apply ρ = ρ := by
  unfold apply QuantumChannel.id
  simp

/-- The quantum channel induced by conjugating with a unitary matrix `U`. -/
noncomputable def ofUnitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    QuantumChannel ι ι where
  krausCount := 1
  kraus _ := U
  tracePreserving := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact Matrix.mem_unitaryGroup_iff'.mp hU

@[simp]
theorem ofUnitary_apply {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (ρ : Matrix ι ι ℂ) : (ofUnitary hU).apply ρ = U * ρ * Uᴴ := by
  unfold apply ofUnitary
  simp

/-- The `n`-qubit Pauli channel packaged as a `QuantumChannel`. -/
noncomputable def ofPauli {n : ℕ} (P : PMF (Fin n → Fin 4)) :
    QuantumChannel (Fin n → Bool) (Fin n → Bool) where
  krausCount := Fintype.card (Fin n → Fin 4)
  kraus j :=
    ((Real.sqrt (P ((Fintype.equivFin (Fin n → Fin 4)).symm j)).toReal : ℝ) : ℂ) •
      nPauliOp n ((Fintype.equivFin (Fin n → Fin 4)).symm j)
  tracePreserving := by
    set e := Fintype.equivFin (Fin n → Fin 4)
    have hterm : ∀ j : Fin (Fintype.card (Fin n → Fin 4)),
        (((Real.sqrt (P (e.symm j)).toReal : ℝ) : ℂ) • nPauliOp n (e.symm j))ᴴ *
          (((Real.sqrt (P (e.symm j)).toReal : ℝ) : ℂ) • nPauliOp n (e.symm j)) =
          ((P (e.symm j)).toReal : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := fun j => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg, nPauliOp_conjTranspose, nPauliOp_mul_self]
    simp_rw [hterm, ← Finset.sum_smul]
    have hsum : (∑ j : Fin (Fintype.card (Fin n → Fin 4)), ((P (e.symm j)).toReal : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum]
      have heq : (∑ j : Fin (Fintype.card (Fin n → Fin 4)), (P (e.symm j)).toReal) =
          ∑ i : Fin n → Fin 4, (P i).toReal :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [heq, pmf_sum_toReal_eq_one P, Complex.ofReal_one]
    rw [hsum, one_smul]

theorem ofPauli_apply {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (ofPauli P).apply ρ = pauliChannel P ρ := by
  unfold ofPauli apply pauliChannel
  set e := Fintype.equivFin (Fin n → Fin 4)
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ENNReal.toReal_nonneg]

end QuantumChannel

/-- A general `M`-query adaptive quantum algorithm with oracle access to an `n`-qubit Pauli
channel `𝒫` and classical output in `Ω` (Figure 1, `main.tex:181-189`).

Arbitrary intermediate measurements and classically controlled adaptive operations are represented
as general CPTP maps `step t` on the joint system `Fin ancillaDim × (Fin n → Bool)`. -/
structure AdaptiveQuantumAlgorithm (n M : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- Hilbert-space dimension of the ancillary register (positive). -/
  ancillaDim : ℕ
  /-- Ancilla dimension is positive so the joint state space is nonempty. -/
  ancillaDim_pos : 0 < ancillaDim
  /-- Initial joint density matrix on ancilla and `n`-qubit system. -/
  initState : Matrix (Fin ancillaDim × (Fin n → Bool)) (Fin ancillaDim × (Fin n → Bool)) ℂ
  /-- The initial state is a valid density matrix. -/
  initState_isDensity : IsDensityMatrix initState
  /-- `M + 1` interleaved CPTP operations before, between, and after the `M` channel queries. -/
  step : Fin (M + 1) →
    QuantumChannel (Fin ancillaDim × (Fin n → Bool)) (Fin ancillaDim × (Fin n → Bool))
  /-- Final POVM measurement producing the output in `Ω`. -/
  meas : POVM Ω (Fin ancillaDim × (Fin n → Bool))

namespace AdaptiveQuantumAlgorithm

/-- Intermediate quantum state after `t ≤ M` oracle queries to the Pauli channel `pauliChannel P`
and `t + 1` interleaved adaptive CPTP steps `step 0, ..., step t`. -/
noncomputable def stateAfter {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    (t : ℕ) → t ≤ M →
      Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ
  | 0, _ => (alg.step 0).apply alg.initState
  | t + 1, ht =>
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (extendChannel (Fin alg.ancillaDim) (pauliChannelLin P)
          (alg.stateAfter P t (Nat.le_of_succ_le ht)))

theorem isDensityMatrix_stateAfter {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    ∀ (t : ℕ) (ht : t ≤ M), IsDensityMatrix (alg.stateAfter P t ht)
  | 0, _ => (alg.step 0).isDensityMatrix_apply alg.initState_isDensity
  | t + 1, ht =>
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).isDensityMatrix_apply
        (extendChannel_pauliChannel_isDensityMatrix (Fin alg.ancillaDim) P
          (alg.isDensityMatrix_stateAfter P t (Nat.le_of_succ_le ht)))

theorem stateAfter_zero {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) (h0 : 0 ≤ M) :
    alg.stateAfter P 0 h0 = (alg.step 0).apply alg.initState := by
  rw [stateAfter]

theorem stateAfter_succ {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) (t : ℕ) (ht : t + 1 ≤ M) :
    alg.stateAfter P (t + 1) ht =
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (extendChannel (Fin alg.ancillaDim) (pauliChannelLin P)
          (alg.stateAfter P t (Nat.le_of_succ_le ht))) := by
  rw [stateAfter]

/-- Final quantum state after all `M` queries to `pauliChannel P`. -/
noncomputable def finalState {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ :=
  alg.stateAfter P M le_rfl

theorem finalState_eq {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    alg.finalState P = alg.stateAfter P M le_rfl := by
  unfold finalState; rfl

theorem isDensityMatrix_finalState {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    IsDensityMatrix (alg.finalState P) :=
  alg.isDensityMatrix_stateAfter P M le_rfl

/-- Classical output distribution produced by running `alg` on the Pauli channel `P`. -/
noncomputable def outputDist {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) : PMF Ω :=
  alg.meas.measureDensity (alg.finalState P) (alg.isDensityMatrix_finalState P)

theorem outputDist_apply {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) (ω : Ω) :
    alg.outputDist P ω = ENNReal.ofReal (alg.meas.densityProb (alg.finalState P) ω) :=
  alg.meas.measureDensity_apply (alg.finalState P) (alg.isDensityMatrix_finalState P) ω

end AdaptiveQuantumAlgorithm

/-! ### Channel distance metrics (`ℓ_p` distance), Shannon entropy, support size,
  diamond distance -/

/-- The `ℓ_p` distance between two discrete probability distributions `P` and `Q` on a finite
type `α`, for `p ∈ [1, ∞]` (Definition 3, `main.tex:142-150`).

For finite `p`, `lpDist p P Q = (∑ i, |P(i) - Q(i)|^p)^(1/p)`; for `p = ⊤`,
`lpDist ⊤ P Q = ⨆ i, |P(i) - Q(i)|`. -/
noncomputable def lpDist {α : Type*} [Fintype α] (p : ℝ≥0∞) (P Q : PMF α) : ℝ :=
  if p = ⊤ then
    ⨆ i : α, |(P i).toReal - (Q i).toReal|
  else
    (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal) ^ (1 / p.toReal)

theorem lpDist_top_eq {α : Type*} [Fintype α] (P Q : PMF α) :
    lpDist ⊤ P Q = ⨆ i : α, |(P i).toReal - (Q i).toReal| := by
  simp [lpDist]

theorem lpDist_ofReal_eq {α : Type*} [Fintype α] {p : ℝ} (hp : 0 ≤ p) (P Q : PMF α) :
    lpDist (ENNReal.ofReal p) P Q =
      (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p) ^ (1 / p) := by
  simp [lpDist, ENNReal.toReal_ofReal hp]

theorem lpDist_one_eq {α : Type*} [Fintype α] (P Q : PMF α) :
    lpDist 1 P Q = ∑ i : α, |(P i).toReal - (Q i).toReal| := by
  simp [lpDist]

theorem lpDist_one_eq_two_mul_dist {α : Type*} [Fintype α] (P Q : PMF α) :
    lpDist 1 P Q = 2 * dist P Q := by
  rw [lpDist_one_eq, dist_eq]
  ring

theorem lpDist_two_sq {α : Type*} [Fintype α] (P Q : PMF α) :
    lpDist 2 P Q ^ 2 = ∑ i : α, ((P i).toReal - (Q i).toReal) ^ 2 := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [lpDist, ite_eq_right_iff.mpr (fun h => (h2 h).elim), ENNReal.toReal_ofNat]
  have hnn : 0 ≤ ∑ i : α, |(P i).toReal - (Q i).toReal| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem lpDist_nonneg {α : Type*} [Fintype α] (p : ℝ≥0∞) (P Q : PMF α) :
    0 ≤ lpDist p P Q := by
  unfold lpDist
  split_ifs
  · by_cases hne : Nonempty α
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary α) (abs_nonneg _)
    · rw [not_nonempty_iff] at hne
      simp
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem lpDist_self {α : Type*} [Fintype α] {p : ℝ≥0∞} (hp : 1 ≤ p) (P : PMF α) :
    lpDist p P P = 0 := by
  unfold lpDist
  split_ifs with htop
  · simp
  · have hpos : 0 < p.toReal := by
      have h1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono htop hp
      linarith
    simp only [sub_self, abs_zero, Real.zero_rpow hpos.ne', Finset.sum_const_zero]
    exact Real.zero_rpow (one_div_pos.mpr hpos).ne'

theorem lpDist_comm {α : Type*} [Fintype α] (p : ℝ≥0∞) (P Q : PMF α) :
    lpDist p P Q = lpDist p Q P := by
  unfold lpDist
  split_ifs <;> simp only [abs_sub_comm]

theorem abs_sub_le_lpDist {α : Type*} [Fintype α] {p : ℝ≥0∞} (hp : 1 ≤ p) (P Q : PMF α) (a : α) :
    |(P a).toReal - (Q a).toReal| ≤ lpDist p P Q := by
  unfold lpDist
  split_ifs with htop
  · exact le_ciSup (f := fun i : α => |(P i).toReal - (Q i).toReal|)
      (Set.finite_range _).bddAbove a
  · have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hpos : 0 < p.toReal := by linarith
    calc |(P a).toReal - (Q a).toReal|
        = (|(P a).toReal - (Q a).toReal| ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hpos.ne', Real.rpow_one]
      _ ≤ (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) ?_
            (one_div_nonneg.mpr hpos.le)
          exact Finset.single_le_sum
            (f := fun i : α => |(P i).toReal - (Q i).toReal| ^ p.toReal)
            (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ a)

theorem lpDist_top_le_lpDist {α : Type*} [Fintype α] {p : ℝ≥0∞} (hp : 1 ≤ p) (P Q : PMF α) :
    lpDist ⊤ P Q ≤ lpDist p P Q := by
  rw [lpDist_top_eq]
  by_cases hne : Nonempty α
  · exact ciSup_le fun a => abs_sub_le_lpDist hp P Q a
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty]
    exact lpDist_nonneg p P Q

theorem lpDist_anti {α : Type*} [Fintype α] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (P Q : PMF α) : lpDist q P Q ≤ lpDist p P Q := by
  by_cases hqtop : q = ⊤
  · subst hqtop; exact lpDist_top_le_lpDist hp P Q
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top hqtop hpq
  have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hp_pos : 0 < p.toReal := by linarith
  have hpq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
  have hq_pos : 0 < q.toReal := lt_of_lt_of_le hp_pos hpq_r
  rw [lpDist, ite_eq_right_iff.mpr (fun h => (hqtop h).elim),
    lpDist, ite_eq_right_iff.mpr (fun h => (hptop h).elim)]
  set M := lpDist p P Q
  have hM : M = (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal) ^ (1 / p.toReal) := by
    simp [M, lpDist, hptop]
  by_cases hM0 : M = 0
  · have hall : ∀ i : α, |(P i).toReal - (Q i).toReal| = 0 := fun i =>
      le_antisymm (hM0 ▸ abs_sub_le_lpDist hp P Q i) (abs_nonneg _)
    simp only [hall, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_pos.mpr hq_pos).ne', Real.zero_rpow (one_div_pos.mpr hp_pos).ne',
      le_refl]
  have hMpos : 0 < M := lt_of_le_of_ne (lpDist_nonneg p P Q) (Ne.symm hM0)
  have hsum_le : ∑ i : α, |(P i).toReal - (Q i).toReal| ^ q.toReal ≤ M ^ q.toReal := by
    have hMp : ∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal = M ^ p.toReal := by
      rw [hM, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hterm : ∀ i : α,
        |(P i).toReal - (Q i).toReal| ^ q.toReal ≤
          M ^ (q.toReal - p.toReal) * |(P i).toReal - (Q i).toReal| ^ p.toReal := fun i => by
      have hle : |(P i).toReal - (Q i).toReal| ≤ M := abs_sub_le_lpDist hp P Q i
      by_cases hi : |(P i).toReal - (Q i).toReal| = 0
      · simp [hi, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
      have hipos : 0 < |(P i).toReal - (Q i).toReal| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)
      calc |(P i).toReal - (Q i).toReal| ^ q.toReal
          = |(P i).toReal - (Q i).toReal| ^ (q.toReal - p.toReal) *
              |(P i).toReal - (Q i).toReal| ^ p.toReal := by
            rw [← Real.rpow_add hipos, sub_add_cancel]
        _ ≤ M ^ (q.toReal - p.toReal) * |(P i).toReal - (Q i).toReal| ^ p.toReal :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hipos.le hle (sub_nonneg.mpr hpq_r))
              (Real.rpow_nonneg hipos.le _)
    calc ∑ i : α, |(P i).toReal - (Q i).toReal| ^ q.toReal
        ≤ ∑ i : α, M ^ (q.toReal - p.toReal) * |(P i).toReal - (Q i).toReal| ^ p.toReal :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = M ^ (q.toReal - p.toReal) * M ^ p.toReal := by rw [← Finset.mul_sum, hMp]
      _ = M ^ q.toReal := by rw [← Real.rpow_add hMpos, sub_add_cancel]
  calc (∑ i : α, |(P i).toReal - (Q i).toReal| ^ q.toReal) ^ (1 / q.toReal)
      ≤ (M ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hq_pos.le)
    _ = M := by rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ = (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal) ^ (1 / p.toReal) := hM

theorem lpDist_one_le_two {α : Type*} [Fintype α] (P Q : PMF α) : lpDist 1 P Q ≤ 2 := by
  rw [lpDist_one_eq_two_mul_dist]
  linarith [dist_le_one P Q]

theorem lpDist_triangle {α : Type*} [Fintype α] {p : ℝ≥0∞} (hp : 1 ≤ p) (P Q R : PMF α) :
    lpDist p P R ≤ lpDist p P Q + lpDist p Q R := by
  unfold lpDist
  split_ifs with htop
  · by_cases hne : Nonempty α
    · refine ciSup_le fun i => ?_
      calc |(P i).toReal - (R i).toReal|
          ≤ |(P i).toReal - (Q i).toReal| + |(Q i).toReal - (R i).toReal| := abs_sub_le _ _ _
        _ ≤ (⨆ j, |(P j).toReal - (Q j).toReal|) + (⨆ j, |(Q j).toReal - (R j).toReal|) :=
            add_le_add
              (le_ciSup (f := fun j : α => |(P j).toReal - (Q j).toReal|)
                (Set.finite_range _).bddAbove i)
              (le_ciSup (f := fun j : α => |(Q j).toReal - (R j).toReal|)
                (Set.finite_range _).bddAbove i)
    · rw [not_nonempty_iff] at hne
      simp
  · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hp_pos : 0 < p.toReal := by linarith
    have htri : ∀ i : α,
        |(P i).toReal - (R i).toReal| ^ p.toReal ≤
          (|(P i).toReal - (Q i).toReal| + |(Q i).toReal - (R i).toReal|) ^ p.toReal := fun i =>
      Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) hp_pos.le
    have hmink := Real.Lp_add_le Finset.univ (fun i : α => |(P i).toReal - (Q i).toReal|)
      (fun i : α => |(Q i).toReal - (R i).toReal|) hp1
    have habs : ∀ i : α,
        |(|(P i).toReal - (Q i).toReal| + |(Q i).toReal - (R i).toReal|)| =
          |(P i).toReal - (Q i).toReal| + |(Q i).toReal - (R i).toReal| := fun i =>
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simp_rw [habs, abs_abs] at hmink
    calc (∑ i : α, |(P i).toReal - (R i).toReal| ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ i : α, (|(P i).toReal - (Q i).toReal| + |(Q i).toReal - (R i).toReal|) ^
            p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.sum_le_sum fun i _ => htri i) (one_div_nonneg.mpr hp_pos.le)
      _ ≤ (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p.toReal) ^ (1 / p.toReal) +
            (∑ i : α, |(Q i).toReal - (R i).toReal| ^ p.toReal) ^ (1 / p.toReal) := hmink

theorem abs_lpDist_sub_le {α : Type*} [Fintype α] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (P₁ P₂ Q₁ Q₂ : PMF α) :
    |lpDist p P₁ P₂ - lpDist p Q₁ Q₂| ≤ lpDist p P₁ Q₁ + lpDist p P₂ Q₂ := by
  rw [abs_le]
  constructor
  · have h1 := lpDist_triangle hp Q₁ P₁ Q₂
    have h2 := lpDist_triangle hp P₁ P₂ Q₂
    rw [lpDist_comm p Q₁ P₁] at h1
    linarith
  · have h1 := lpDist_triangle hp P₁ Q₁ P₂
    have h2 := lpDist_triangle hp Q₁ Q₂ P₂
    rw [lpDist_comm p Q₂ P₂] at h2
    linarith

/-- Hölder inequality linking `ℓ_p` and `ℓ_2` for `1 ≤ p ≤ 2`:
`‖P - Q‖_p ≤ |α|^{(2-p)/(2p)} ‖P - Q‖_2`. -/
theorem lpDist_le_card_rpow_mul_lpDist_two {α : Type*} [Fintype α] {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (P Q : PMF α) :
    lpDist (ENNReal.ofReal p) P Q ≤
      (Fintype.card α : ℝ) ^ ((2 - p) / (2 * p)) * lpDist 2 P Q := by
  have hp_pos : 0 < p := by linarith
  rw [lpDist_ofReal_eq hp_pos.le]
  by_cases h2 : p = 2
  · subst h2
    have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [← lpDist_ofReal_eq (by norm_num : (0 : ℝ) ≤ 2), h2eq]
    simp
  have hp2_lt : p < 2 := lt_of_le_of_ne hp2 h2
  set r : ℝ := 2 / p
  set s : ℝ := 2 / (2 - p)
  have hr : 1 < r := by rw [one_lt_div hp_pos]; exact hp2_lt
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    simp only [r, s]
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset α)
    (fun i => |(P i).toReal - (Q i).toReal| ^ p) (fun _ => (1 : ℝ)) hrs
  have h1 : ∀ i : α, (|(P i).toReal - (Q i).toReal| ^ p) ^ r =
      ((P i).toReal - (Q i).toReal) ^ 2 := fun i => by
    rw [← Real.rpow_mul (abs_nonneg _), show p * r = (2 : ℕ) by
      simp only [r, Nat.cast_ofNat]; field_simp, Real.rpow_natCast, sq_abs]
  simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hholder
  have hsum_le : ∑ i : α, |(P i).toReal - (Q i).toReal| ^ p ≤
      (∑ i : α, ((P i).toReal - (Q i).toReal) ^ 2) ^ (p / 2) *
        (Fintype.card α : ℝ) ^ ((2 - p) / 2) := by
    have habs : ∀ i : α, |(|(P i).toReal - (Q i).toReal| ^ p)| =
        |(P i).toReal - (Q i).toReal| ^ p :=
          fun i => abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    simp_rw [habs, h1] at hholder
    simpa [r, s] using hholder
  have hnn_lhs : 0 ≤ ∑ i : α, |(P i).toReal - (Q i).toReal| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hnn_sq : 0 ≤ ∑ i : α, ((P i).toReal - (Q i).toReal) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p) ^ (1 / p)
      ≤ ((∑ i : α, ((P i).toReal - (Q i).toReal) ^ 2) ^ (p / 2) *
          (Fintype.card α : ℝ) ^ ((2 - p) / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow hnn_lhs hsum_le (one_div_nonneg.mpr hp_pos.le)
    _ = ((∑ i : α, ((P i).toReal - (Q i).toReal) ^ 2) ^ (p / 2)) ^ (1 / p) *
          ((Fintype.card α : ℝ) ^ ((2 - p) / 2)) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hnn_sq _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = lpDist 2 P Q * (Fintype.card α : ℝ) ^ ((2 - p) / (2 * p)) := by
        rw [← Real.rpow_mul hnn_sq, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have he1 : p / 2 * (1 / p) = 1 / 2 := by field_simp
        have he2 : (2 - p) / 2 * (1 / p) = (2 - p) / (2 * p) := by ring
        rw [he1, he2, ← lpDist_two_sq, ← Real.rpow_natCast, ← Real.rpow_mul (lpDist_nonneg 2 P Q)]
        norm_num
    _ = (Fintype.card α : ℝ) ^ ((2 - p) / (2 * p)) * lpDist 2 P Q := mul_comm _ _

/-- `ℓ_1`–`ℓ_2` interpolation for `1 < p ≤ 2`:
`‖P - Q‖_p^{p/(p-1)} ≤ (1/4) 2^{p/(p-1)} ‖P - Q‖_2^2`. -/
theorem lpDist_rpow_le_two_rpow_mul_lpDist_two_sq {α : Type*} [Fintype α] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (P Q : PMF α) :
    lpDist (ENNReal.ofReal p) P Q ^ (p / (p - 1)) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) * lpDist 2 P Q ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hcoeff : (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) = (2 : ℝ) ^ ((2 - p) / (p - 1)) := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; field_simp; ring
  rw [hcoeff]
  by_cases h2 : p = 2
  · subst h2
    have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2eq]
    norm_num
  have hp2_lt : p < 2 := lt_of_le_of_ne hp2 h2
  have h2mp : 0 < 2 - p := by linarith
  set r : ℝ := 1 / (2 - p)
  set s : ℝ := 1 / (p - 1)
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div h2mp]; linarith
    · simp only [r, s, one_div, inv_inv]; ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset α)
    (fun i => |(P i).toReal - (Q i).toReal| ^ (2 - p))
    (fun i => |(P i).toReal - (Q i).toReal| ^ (2 * (p - 1))) hrs
  have hprod : ∀ i : α,
      |(P i).toReal - (Q i).toReal| ^ (2 - p) * |(P i).toReal - (Q i).toReal| ^ (2 * (p - 1)) =
        |(P i).toReal - (Q i).toReal| ^ p := fun i => by
    by_cases hi : |(P i).toReal - (Q i).toReal| = 0
    · simp [hi, Real.zero_rpow h2mp.ne', Real.zero_rpow hp_pos.ne']
    have hipos : 0 < |(P i).toReal - (Q i).toReal| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)
    rw [← Real.rpow_add hipos]; congr 1; ring
  have hpow1 : ∀ i : α,
      (|(|(P i).toReal - (Q i).toReal| ^ (2 - p))|) ^ r = |(P i).toReal - (Q i).toReal| :=
        fun i => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      show (2 - p) * r = 1 by simp only [r]; field_simp, Real.rpow_one]
  have hpow2 : ∀ i : α,
      (|(|(P i).toReal - (Q i).toReal| ^ (2 * (p - 1)))|) ^ s =
        ((P i).toReal - (Q i).toReal) ^ 2 := fun i => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      show 2 * (p - 1) * s = (2 : ℕ) by simp only [s, Nat.cast_ofNat]; field_simp,
      Real.rpow_natCast, sq_abs]
  simp_rw [hprod, hpow1, hpow2] at hholder
  simp only [r, s, one_div_div, div_one] at hholder
  rw [← lpDist_one_eq, ← lpDist_two_sq] at hholder
  have hsum_le : ∑ i : α, |(P i).toReal - (Q i).toReal| ^ p ≤
      (2 : ℝ) ^ (2 - p) * (lpDist 2 P Q ^ 2) ^ (p - 1) :=
    hholder.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (lpDist_nonneg 1 P Q) (lpDist_one_le_two P Q) h2mp.le)
      (Real.rpow_nonneg (sq_nonneg _) _))
  have hnn_sum : 0 ≤ ∑ i : α, |(P i).toReal - (Q i).toReal| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [lpDist_ofReal_eq hp_pos.le, ← Real.rpow_mul hnn_sum,
    show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp]
  calc (∑ i : α, |(P i).toReal - (Q i).toReal| ^ p) ^ (1 / (p - 1))
      ≤ ((2 : ℝ) ^ (2 - p) * (lpDist 2 P Q ^ 2) ^ (p - 1)) ^ (1 / (p - 1)) :=
        Real.rpow_le_rpow hnn_sum hsum_le (one_div_nonneg.mpr hpm1.le)
    _ = ((2 : ℝ) ^ (2 - p)) ^ (1 / (p - 1)) * ((lpDist 2 P Q ^ 2) ^ (p - 1)) ^ (1 / (p - 1)) :=
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (sq_nonneg _) _)
    _ = (2 : ℝ) ^ ((2 - p) / (p - 1)) * lpDist 2 P Q ^ 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (sq_nonneg _),
          mul_one_div, mul_one_div_cancel hpm1.ne', Real.rpow_one]

/-- Base-2 Shannon entropy `H(P) = -∑_i P(i) log_2 P(i)` (Definition, `main.tex:562-568`),
reusing `Cslib.Probability.PMF.entropy`. -/
noncomputable abbrev shannonEntropy {α : Type*} [Finite α] (P : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy P

/-- Support size `S(P) = |{i : P(i) ≠ 0}|` (Definition, `main.tex:570-572`). -/
noncomputable def supportSize {α : Type*} [Fintype α] (P : PMF α) : ℕ :=
  (@Finset.filter α (fun i : α => P i ≠ 0) (Classical.decPred _) Finset.univ).card

theorem supportSize_eq_card_filter {α : Type*} [Fintype α] (P : PMF α)
    [DecidablePred fun i : α => P i ≠ 0] :
    supportSize P = (Finset.univ.filter fun i : α => P i ≠ 0).card := by
  unfold supportSize
  congr 1
  ext i
  simp

theorem supportSize_le_card {α : Type*} [Fintype α] (P : PMF α) :
    supportSize P ≤ Fintype.card α := by
  classical
  rw [supportSize_eq_card_filter]
  exact Finset.card_filter_le _ _

theorem supportSize_pos {α : Type*} [Fintype α] (P : PMF α) :
    0 < supportSize P := by
  classical
  rw [supportSize_eq_card_filter, Finset.card_pos]
  obtain ⟨a, ha⟩ := P.support_nonempty
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

theorem shannonEntropy_pauli_bounds {n : ℕ} (P : PMF (Fin n → Fin 4)) :
    0 ≤ shannonEntropy P ∧ shannonEntropy P ≤ 2 * n := by
  refine ⟨entropy_nonneg P, ?_⟩
  calc shannonEntropy P
      ≤ Real.logb 2 (Fintype.card (Fin n → Fin 4)) := entropy_le_log_card P
    _ = Real.logb 2 ((2 : ℝ) ^ (2 * n)) := by
        congr 1
        simp only [Fintype.card_fun, Fintype.card_fin]
        push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    _ = 2 * n := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        push_cast; rfl

/-- The diamond distance `‖Φ₁ - Φ₂‖_⋄ = sup_{d, χ} ‖(I_d ⊗ (Φ₁ - Φ₂))(χ)‖₁` between two linear
superoperators on `Matrix ι ι ℂ`, taking the supremum over all finite ancillary dimensions `d`
and all density operators `χ` on `Fin d × ι` (Definition, `main.tex:633-639`). -/
noncomputable def diamondDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  ⨆ d : ℕ, ⨆ χ : {ρ : Matrix (Fin d × ι) (Fin d × ι) ℂ // IsDensityMatrix ρ},
    (extendChannel (Fin d) (Φ₁ - Φ₂) χ.1).traceNorm

theorem diamondDist_eq_iSup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondDist Φ₁ Φ₂ =
      ⨆ d : ℕ, ⨆ χ : {ρ : Matrix (Fin d × ι) (Fin d × ι) ℂ // IsDensityMatrix ρ},
        (extendChannel (Fin d) (Φ₁ - Φ₂) χ.1).traceNorm := by
  unfold diamondDist; rfl

theorem diamondDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hbdd : BddAbove (Set.range fun d : ℕ =>
      ⨆ χ : {ρ : Matrix (Fin d × ι) (Fin d × ι) ℂ // IsDensityMatrix ρ},
        (extendChannel (Fin d) (Φ₁ - Φ₂) χ.1).traceNorm)) :
    0 ≤ diamondDist Φ₁ Φ₂ := by
  unfold diamondDist
  have h0 : (⨆ χ : {ρ : Matrix (Fin 0 × ι) (Fin 0 × ι) ℂ // IsDensityMatrix ρ},
      (extendChannel (Fin 0) (Φ₁ - Φ₂) χ.1).traceNorm) = 0 := by
    have : IsEmpty {ρ : Matrix (Fin 0 × ι) (Fin 0 × ι) ℂ // IsDensityMatrix ρ} :=
      ⟨fun ⟨ρ, hρ⟩ => by
        have ht : ρ.trace = 0 := by simp [Matrix.trace]
        have := hρ.trace_eq_one
        rw [ht] at this
        exact zero_ne_one this⟩
    exact Real.iSup_of_isEmpty _
  exact h0 ▸ le_ciSup hbdd 0

/-! ### Learning, testing, and estimation task specifications -/

/-- A classical randomized learner using `N` i.i.d. samples from an unknown distribution `P` on `α`
succeeds at `(p, ε, δ)`-learning if its output estimate `P̂` satisfies `lpDist p P̂ P ≤ ε` with
probability at least `1 - δ` (`main.tex:121-123`). -/
def IsClassicalLearner {α : Type*} [Fintype α] {N : ℕ}
    (L : (Fin N → α) → PMF (PMF α)) (p : ℝ≥0∞) (ε δ : ℝ) : Prop :=
  ∀ P : PMF α,
    (((iid P N).bind L).toOuterMeasure {Phat | ε < lpDist p Phat P}).toReal ≤ δ

theorem isClassicalLearner_iff {α : Type*} [Fintype α] {N : ℕ}
    (L : (Fin N → α) → PMF (PMF α)) (p : ℝ≥0∞) (ε δ : ℝ) :
    IsClassicalLearner L p ε δ ↔
      ∀ P : PMF α,
        (((iid P N).bind L).toOuterMeasure {Phat | ε < lpDist p Phat P}).toReal ≤ δ := by
  unfold IsClassicalLearner; rfl

/-- An adaptive quantum Pauli channel learner using `M` channel queries succeeds at
`(p, ε, δ)`-learning if its output distribution on `PMF (Fin n → Fin 4)` has error `> ε` with
probability at most `δ` (`main.tex:121-123`).

Here `decode` extracts a discrete distribution estimate from the algorithm's finite measurement
outcome `Ω`. -/
def IsPauliLearner {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → PMF (Fin n → Fin 4))
    (p : ℝ≥0∞) (ε δ : ℝ) : Prop :=
  ∀ P : PMF (Fin n → Fin 4),
    ((alg.outputDist P).toOuterMeasure {ω | ε < lpDist p (decode ω) P}).toReal ≤ δ

theorem isPauliLearner_iff {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → PMF (Fin n → Fin 4))
    (p : ℝ≥0∞) (ε δ : ℝ) :
    IsPauliLearner alg decode p ε δ ↔
      ∀ P : PMF (Fin n → Fin 4),
        ((alg.outputDist P).toOuterMeasure {ω | ε < lpDist p (decode ω) P}).toReal ≤ δ := by
  unfold IsPauliLearner; rfl

/-- A classical `ℓ_p` uniformity tester on a finite nonempty type `α` using `N` samples
distinguishes `H₀ : P = U_α` from `H₁ : lpDist p P U_α > ε` with error probability at most `1/3`
(`main.tex:518-528`). -/
def IsLpUniformityTester {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (T : (Fin N → α) → PMF Bool) (p : ℝ≥0∞) (ε : ℝ) : Prop :=
  2 / 3 ≤ ((iid (uniformOfFintype α) N).bind T true).toReal ∧
  ∀ P : PMF α, ε < lpDist p P (uniformOfFintype α) →
    ((iid P N).bind T true).toReal ≤ 1 / 3

theorem isLpUniformityTester_iff {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (T : (Fin N → α) → PMF Bool) (p : ℝ≥0∞) (ε : ℝ) :
    IsLpUniformityTester T p ε ↔
      (2 / 3 ≤ ((iid (uniformOfFintype α) N).bind T true).toReal ∧
        ∀ P : PMF α, ε < lpDist p P (uniformOfFintype α) →
          ((iid P N).bind T true).toReal ≤ 1 / 3) := by
  unfold IsLpUniformityTester; rfl

/-- An adaptive quantum white-noise tester for `n`-qubit Pauli channels using `M` queries
distinguishes `H₀ : P = U_{4^n}` from `H₁ : lpDist p P U_{4^n} > ε` with error probability at
most `1/3` (`main.tex:226-233`). -/
def IsPauliWhiteNoiseTester {n M : ℕ}
    (alg : AdaptiveQuantumAlgorithm n M Bool) (p : ℝ≥0∞) (ε : ℝ) : Prop :=
  2 / 3 ≤ (alg.outputDist (uniformOfFintype (Fin n → Fin 4)) true).toReal ∧
  ∀ P : PMF (Fin n → Fin 4), ε < lpDist p P (uniformOfFintype (Fin n → Fin 4)) →
    (alg.outputDist P true).toReal ≤ 1 / 3

theorem isPauliWhiteNoiseTester_iff {n M : ℕ}
    (alg : AdaptiveQuantumAlgorithm n M Bool) (p : ℝ≥0∞) (ε : ℝ) :
    IsPauliWhiteNoiseTester alg p ε ↔
      (2 / 3 ≤ (alg.outputDist (uniformOfFintype (Fin n → Fin 4)) true).toReal ∧
        ∀ P : PMF (Fin n → Fin 4), ε < lpDist p P (uniformOfFintype (Fin n → Fin 4)) →
          (alg.outputDist P true).toReal ≤ 1 / 3) := by
  unfold IsPauliWhiteNoiseTester; rfl

/-- A classical entropy estimator using `N` samples achieves additive error `< ε` with failure
probability at most `δ` (`main.tex:605-610`). -/
def IsEntropyEstimator {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P : PMF α,
    ((iid P N).toOuterMeasure {x | ε ≤ |E x - shannonEntropy P|}).toReal ≤ δ

theorem isEntropyEstimator_iff {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → ℝ) (ε δ : ℝ) :
    IsEntropyEstimator E ε δ ↔
      ∀ P : PMF α,
        ((iid P N).toOuterMeasure {x | ε ≤ |E x - shannonEntropy P|}).toReal ≤ δ := by
  unfold IsEntropyEstimator; rfl

/-- A classical support-size estimator using `N` samples achieves relative error `< ε` with failure
probability at most `δ` on all distributions `P` satisfying `P(i) ∉ (0, 1/|α|)`
(`main.tex:609`). -/
def IsSupportSizeEstimator {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P : PMF α,
    (∀ i : α, P i = 0 ∨ (Fintype.card α : ℝ)⁻¹ ≤ (P i).toReal) →
    ((iid P N).toOuterMeasure
      {x | ε ≤ |E x - (supportSize P : ℝ)| / (Fintype.card α : ℝ)}).toReal ≤ δ

theorem isSupportSizeEstimator_iff {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → ℝ) (ε δ : ℝ) :
    IsSupportSizeEstimator E ε δ ↔
      ∀ P : PMF α,
        (∀ i : α, P i = 0 ∨ (Fintype.card α : ℝ)⁻¹ ≤ (P i).toReal) →
        ((iid P N).toOuterMeasure
          {x | ε ≤ |E x - (supportSize P : ℝ)| / (Fintype.card α : ℝ)}).toReal ≤ δ := by
  unfold IsSupportSizeEstimator; rfl

/-- A classical `ℓ_1`-distance estimator using `N` independent samples from each of `P₁` and `P₂`
achieves additive error `< ε` with failure probability at most `δ` (`main.tex:655-659`). -/
def IsL1DistanceEstimator {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → (Fin N → α) → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P₁ P₂ : PMF α,
    (((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
      {xy | ε ≤ |E xy.1 xy.2 - lpDist 1 P₁ P₂|}).toReal ≤ δ

theorem isL1DistanceEstimator_iff {α : Type*} [Fintype α] {N : ℕ}
    (E : (Fin N → α) → (Fin N → α) → ℝ) (ε δ : ℝ) :
    IsL1DistanceEstimator E ε δ ↔
      ∀ P₁ P₂ : PMF α,
        (((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
          {xy | ε ≤ |E xy.1 xy.2 - lpDist 1 P₁ P₂|}).toReal ≤ δ := by
  unfold IsL1DistanceEstimator; rfl

end Papers.arxiv_2403_09033
