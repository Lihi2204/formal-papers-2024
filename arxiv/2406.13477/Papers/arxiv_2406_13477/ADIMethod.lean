module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v3), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2406_13477.SplittingSchemes
public import PaperLib.NumericalAnalysis.LinearAlgebra.CommutingSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Peaceman–Rachford ADI Method and Real-Valued Double-Step (`arXiv:2406.13477v3`, §3)

Formalization of Section 3 of Jonas Schulze and Jens Saak,
*"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences"* (`arXiv:2406.13477v3`):

1. **Peaceman–Rachford ADI split**: shorthands `\label{eq:adi:shorthand}`, consistency
   `\label{eq:ADIsplit}`, and two-half-step equivalence.
2. **Theorem 3.1**: ADI is a fully commuting splitting scheme
   `\label{eq:fully commuting}`, yielding residual recursion, increment recursion, and
   shift-parameter permutation invariance.
3. **Double-step identities**: scaled `M_{k+1} M_k`, `N_{k+1} N_k`,
   `M_{k+1} + N_k` polynomial expansions, and combined-increment identity.
4. **Theorem 3.2**: abstract maximal-totally-real form, specializations
   to `I → ℂ` and `Matrix m n ℂ`, conjugate-pair specialization (`α_{k+1} = star α_k`,
   `β_{k+1} = star β_k`), and a concrete `Matrix (Fin 2) (Fin 2) ℂ` Sylvester/Lyapunov witness.

## Main declarations

- `Papers.arxiv_2406_13477.adiSplit_consistent`,
  `Papers.arxiv_2406_13477.adi_two_half_step_iff`,
  `Papers.arxiv_2406_13477.thm_3_1_adi_isFullyCommuting`,
  `Papers.arxiv_2406_13477.thm_3_1_adi_consequences`
- `Papers.arxiv_2406_13477.adi_double_step_scaled_M_mul`,
  `Papers.arxiv_2406_13477.adi_double_step_scaled_N_mul`,
  `Papers.arxiv_2406_13477.adi_double_step_increment_eq`,
  `Papers.arxiv_2406_13477.adi_double_step_scaled_sum`
- `Papers.arxiv_2406_13477.thm_3_2_adi_real_double_step`,
  `Papers.arxiv_2406_13477.realVecSubmodule`,
  `Papers.arxiv_2406_13477.isMaximalTotallyReal_realVecSubmodule`,
  `Papers.arxiv_2406_13477.thm_3_2_adi_real_double_step_vec`,
  `Papers.arxiv_2406_13477.realMatrixSubmodule`,
  `Papers.arxiv_2406_13477.isMaximalTotallyReal_realMatrixSubmodule`,
  `Papers.arxiv_2406_13477.thm_3_2_adi_real_double_step_matrix`,
  `Papers.arxiv_2406_13477.thm_3_2_adi_real_double_step_matrix_conj_real`,
  `Papers.arxiv_2406_13477.thm_3_2_adi_real_double_step_matrix_conj_pair`,
  `Papers.arxiv_2406_13477.exists_adi_matrix_lyapunov_witness_fin_two`

## Source correspondence

- `content.tex`:
  - Section 3 (`\label{sec:adi}`, lines 313–476): `\label{eq:adi:shorthand}`,
    Theorem 3.1, Theorem 3.2,
    `\label{eq:double-step}` and lines 398–463.
-/

@[expose] public section

namespace Papers.arxiv_2406_13477

open Module.End PaperLib.Module.End

/-! ### Section 3: Peaceman–Rachford ADI Split, Theorem 3.1, and Double-Step Identities -/

section ADIMethod

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- ADI operator splitting consistency `\eqref{eq:ADIsplit}`:
`M_k - N_k = H + V` whenever `α_k + β_k ≠ 0` (even without `Commute H V`). -/
theorem adiSplit_consistent (HOp VOp : Module.End K V) {α β : K} (hαβ : α + β ≠ 0) :
    adiSplitM HOp VOp α β - adiSplitN HOp VOp α β = HOp + VOp :=
  adiSplitM_sub_adiSplitN HOp VOp hαβ

/-- Equivalence between the two-half-step Peaceman–Rachford ADI iteration (lines 333–338) and
the combined normal-form step `M_k x^{k+1} = N_k x^k + b` when `adiHPlus HOp α` is a unit. -/
theorem adi_two_half_step_iff {HOp VOp : Module.End K V}
    {α β : K} (hαβ : α + β ≠ 0) (hH : IsUnit (adiHPlus HOp α)) {b x xNext : V} :
    adiSplitM HOp VOp α β xNext = adiSplitN HOp VOp α β x + b ↔
      ∃ xHalf : V, adiHPlus HOp α xHalf = b - adiVMinus VOp α x ∧
        adiVPlus VOp β xNext = b - adiHMinus HOp β xHalf :=
  adiSplit_two_half_step_iff hαβ hH

/-- **Theorem 3.1**: assuming `Commute HOp VOp` and well-posed shift
parameters, the Peaceman–Rachford ADI split `\eqref{eq:ADIsplit}` is a fully commuting splitting
scheme `\eqref{eq:fully commuting}`. -/
theorem thm_3_1_adi_isFullyCommuting {ι : Type*} (HOp VOp : Module.End K V)
    (hcomm : Commute HOp VOp) (α β : ι → K) (hαβ : ∀ k, α k + β k ≠ 0)
    (hH : ∀ k, IsUnit (adiHPlus HOp (α k))) (hV : ∀ k, IsUnit (adiVPlus VOp (β k))) :
    (HOp + VOp).IsFullyCommutingSplitting
      (fun k ↦ adiSplitM HOp VOp (α k) (β k)) (fun k ↦ adiSplitN HOp VOp (α k) (β k)) :=
  isFullyCommutingSplitting_adiSplit HOp VOp hcomm α β hαβ hH hV

/-- Direct consequences of Theorem 3.1 for nonstationary ADI: residual recursion, increment
recursion, and shift-parameter permutation invariance. -/
theorem thm_3_1_adi_consequences (HOp VOp : Module.End K V) (hcomm : Commute HOp VOp)
    (α β : ℕ → K) (hαβ : ∀ k, α k + β k ≠ 0)
    (hH : ∀ k, IsUnit (adiHPlus HOp (α k))) (hV : ∀ k, IsUnit (adiVPlus VOp (β k)))
    (b x₀ : V) (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    let hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
    let M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
    let N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
    let x := nonstationaryIter M N hfc.isUnit b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hfc.isUnit j) (r j)
    r (k + 1) = splittingIterOp (M k) (N k) (hfc.isUnit k) (r k) ∧
      M (k + 1) (v (k + 1)) = N k (v k) ∧
      nonstationaryIter (fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m)
        (fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m)
        (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ (k + 1) = x (k + 1) := by
  let hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
  exact ⟨opResidual_nonstationaryIter_succ hfc.isCommutingSplitting b x₀ k,
    apply_splittingIncrement_succ hfc.isOperatorSplitting b x₀ k,
    hfc.nonstationaryIter_perm_fin b x₀ k σ⟩

/-- Scaled double-step `M_{k+1} M_k` polynomial identity (line 398 of `content.tex`). -/
theorem adi_double_step_scaled_M_mul (HOp VOp : Module.End K V) (hcomm : Commute HOp VOp)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitM HOp VOp α₁ β₁ * adiSplitM HOp VOp α₀ β₀) =
      (HOp ^ 2 + (α₀ + α₁) • HOp + (α₀ * α₁) • 1) *
        (VOp ^ 2 + (β₀ + β₁) • VOp + (β₀ * β₁) • 1) :=
  smul_adiSplitM_mul HOp VOp hcomm h0 h1

/-- Scaled double-step `N_{k+1} N_k` polynomial identity (line 414 of `content.tex`). -/
theorem adi_double_step_scaled_N_mul (HOp VOp : Module.End K V) (hcomm : Commute HOp VOp)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitN HOp VOp α₁ β₁ * adiSplitN HOp VOp α₀ β₀) =
      (HOp ^ 2 - (β₀ + β₁) • HOp + (β₀ * β₁) • 1) *
        (VOp ^ 2 - (α₀ + α₁) • VOp + (α₀ * α₁) • 1) :=
  smul_adiSplitN_mul HOp VOp hcomm h0 h1

/-- Combined-step increment equation `\eqref{eq:double-step}`:
`M_{k+1} M_k (v^k + v^{k+1}) = -(M_{k+1} + N_k) r^k`. -/
theorem adi_double_step_increment_eq (HOp VOp : Module.End K V) (hcomm : Commute HOp VOp)
    {α β : ℕ → K} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j)))
    (k : ℕ) (b x₀ : V) :
    let hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
    let M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
    let N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
    let x := nonstationaryIter M N hfc.isUnit b x₀
    let v := fun j ↦ splittingIncrement (M j) (hfc.isUnit j) (opResidual (HOp + VOp) b (x j))
    (M (k + 1) * M k) (v k + v (k + 1)) = -(M (k + 1) + N k) (opResidual (HOp + VOp) b (x k)) := by
  let hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
  exact mul_add_splittingIncrement_nonstationaryIter hfc.isOperatorSplitting k
    (hfc.commute_M_N k k) (hfc.commute_M_M k (k + 1)) b x₀

/-- Scaled double-step sum `σ_{k+1,k} (M_{k+1} + N_k)` expansion (lines 441–463 of `content.tex`).
-/
theorem adi_double_step_scaled_sum (HOp VOp : Module.End K V)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitM HOp VOp α₁ β₁ + adiSplitN HOp VOp α₀ β₀) =
      (α₀ + α₁ + β₀ + β₁) • (HOp * VOp) + (β₀ * β₁ - α₀ * α₁) • (HOp - VOp) +
        ((α₀ + α₁) * (β₀ * β₁) + (α₀ * α₁) * (β₀ + β₁)) • 1 :=
  smul_adiSplitM_add_adiSplitN HOp VOp h0 h1

end ADIMethod

/-! ### Theorem 3.2: Real-Valued Double-Step on Maximal Totally Real Subspaces -/

section RealDoubleStepTheorem

/-- **Theorem 3.2 (`\label{thm:adi:2step}`, abstract maximal-totally-real form)**: for commuting
real-invariant operators `HOp, VOp : Module.End ℂ V` preserving a maximal totally real subspace `L`,
if `x^k, r^k ∈ L` and `α_k α_{k+1}, α_k + α_{k+1}, β_k β_{k+1}, β_k + β_{k+1} ∈ ℝ`, then
`r^{k+2}, v^k + v^{k+1}, x^{k+2} ∈ L`. -/
theorem thm_3_2_adi_real_double_step {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] {L : Submodule ℝ V}
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {HOp VOp : Module.End ℂ V} (hHL : Set.MapsTo HOp L L) (hVL : Set.MapsTo VOp L L)
    (hcomm : Commute HOp VOp) {α β : ℕ → ℂ} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j))) (k : ℕ)
    (hα_mul : (α k * α (k + 1)).im = 0) (hα_add : (α k + α (k + 1)).im = 0)
    (hβ_mul : (β k * β (k + 1)).im = 0) (hβ_add : (β k + β (k + 1)).im = 0) (b x₀ : V) :
    let hM := fun j ↦ (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit
    let x := nonstationaryIter (fun j ↦ adiSplitM HOp VOp (α j) (β j))
      (fun j ↦ adiSplitN HOp VOp (α j) (β j)) hM b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (adiSplitM HOp VOp (α j) (β j)) (hM j) (r j)
    x k ∈ L → r k ∈ L → r (k + 2) ∈ L ∧ v k + v (k + 1) ∈ L ∧ x (k + 2) ∈ L :=
  adi_real_double_step_nonstationaryIter hL hHL hVL hcomm hαβ hH hV k
    hα_mul hα_add hβ_mul hβ_add b x₀

/-- Real subspace `{v : I → ℂ | ∀ i, (v i).im = 0}` of complex vectors `I → ℂ`. -/
def realVecSubmodule (I : Type*) : Submodule ℝ (I → ℂ) where
  carrier := {v : I → ℂ | ∀ i, (v i).im = 0}
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  zero_mem' i := by simp
  smul_mem' r v hv i := by simp [Complex.real_smul, hv i]

@[simp, grind =] theorem mem_realVecSubmodule_iff {I : Type*} (v : I → ℂ) :
    v ∈ realVecSubmodule I ↔ ∀ i, (v i).im = 0 := Iff.rfl

/-- `realVecSubmodule I` is maximal totally real in `I → ℂ` for every index type `I`. -/
theorem isMaximalTotallyReal_realVecSubmodule (I : Type*) :
    TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (I → ℂ) Complex.I).restrictScalars ℝ) (realVecSubmodule I) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro v hv ⟨w, hw, rfl⟩; ext i
    have him : (Complex.I * w i).im = 0 := hv i
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him
    exact Complex.ext (by simp [hw i]) (hv i)
  · intro v _
    exact Submodule.mem_sup.mpr ⟨fun i ↦ ((v i).re : ℂ), fun i ↦ by simp,
      Complex.I • (fun i ↦ ((v i).im : ℂ)), ⟨fun i ↦ ((v i).im : ℂ), fun i ↦ by simp, rfl⟩,
      by ext i; simp [mul_comm Complex.I, Complex.re_add_im]⟩

/-- **Theorem 3.2 (vector specialization on `I → ℂ`)**: real-preserving commuting ADI on `I → ℂ`
returns `r^{k+2}`, `v^k + v^{k+1}`, and `x^{k+2}` to `I → ℝ` (zero imaginary part). -/
theorem thm_3_2_adi_real_double_step_vec {I : Type*} {HOp VOp : Module.End ℂ (I → ℂ)}
    (hHL : ∀ v : I → ℂ, (∀ i, (v i).im = 0) → ∀ i, (HOp v i).im = 0)
    (hVL : ∀ v : I → ℂ, (∀ i, (v i).im = 0) → ∀ i, (VOp v i).im = 0)
    (hcomm : Commute HOp VOp) {α β : ℕ → ℂ} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j))) (k : ℕ)
    (hα_mul : (α k * α (k + 1)).im = 0) (hα_add : (α k + α (k + 1)).im = 0)
    (hβ_mul : (β k * β (k + 1)).im = 0) (hβ_add : (β k + β (k + 1)).im = 0) (b x₀ : I → ℂ) :
    let M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
    let N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
    let hM := fun j ↦ (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit
    let x := nonstationaryIter M N hM b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hM j) (r j)
    (∀ i, (x k i).im = 0) → (∀ i, (r k i).im = 0) →
      (∀ i, (r (k + 2) i).im = 0) ∧ (∀ i, ((v k + v (k + 1)) i).im = 0) ∧
        (∀ i, (x (k + 2) i).im = 0) :=
  thm_3_2_adi_real_double_step (isMaximalTotallyReal_realVecSubmodule I)
    (fun v hv ↦ hHL v hv) (fun v hv ↦ hVL v hv) hcomm hαβ hH hV k
    hα_mul hα_add hβ_mul hβ_add b x₀

/-- Real subspace `{X : Matrix m n ℂ | ∀ i j, (X i j).im = 0}` of complex `m × n` matrices. -/
def realMatrixSubmodule (m n : Type*) : Submodule ℝ (Matrix m n ℂ) where
  carrier := {X : Matrix m n ℂ | ∀ i j, (X i j).im = 0}
  add_mem' {U V} hU hV i j := by simp [hU i j, hV i j]
  zero_mem' i j := by simp
  smul_mem' r X hX i j := by simp [Complex.real_smul, hX i j]

@[simp, grind =] theorem mem_realMatrixSubmodule_iff {m n : Type*} (X : Matrix m n ℂ) :
    X ∈ realMatrixSubmodule m n ↔ ∀ i j, (X i j).im = 0 := Iff.rfl

/-- `realMatrixSubmodule m n` is maximal totally real in `Matrix m n ℂ` for arbitrary index
types `m` and `n`. -/
theorem isMaximalTotallyReal_realMatrixSubmodule (m n : Type*) :
    TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (Matrix m n ℂ) Complex.I).restrictScalars ℝ)
      (realMatrixSubmodule m n) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro X hX ⟨W, hW, rfl⟩; ext i j
    have him : (Complex.I * W i j).im = 0 := hX i j
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him
    exact Complex.ext (by simp [hW i j]) (hX i j)
  · intro X _
    refine Submodule.mem_sup.mpr ⟨Matrix.of (fun i j ↦ ((X i j).re : ℂ)), fun i j ↦ by simp,
      Complex.I • Matrix.of (fun i j ↦ ((X i j).im : ℂ)),
      ⟨Matrix.of (fun i j ↦ ((X i j).im : ℂ)), fun i j ↦ by simp, rfl⟩, ?_⟩
    ext i j; simp [mul_comm Complex.I, Complex.re_add_im]

/-- **Theorem 3.2 (matrix specialization on `Matrix m n ℂ`)**: real-preserving commuting ADI on
`Matrix m n ℂ` returns `r^{k+2}`, `v^k + v^{k+1}`, and `x^{k+2}` to real matrices. -/
theorem thm_3_2_adi_real_double_step_matrix {m n : Type*} {HOp VOp : Module.End ℂ (Matrix m n ℂ)}
    (hHL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (HOp X i j).im = 0)
    (hVL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (VOp X i j).im = 0)
    (hcomm : Commute HOp VOp) {α β : ℕ → ℂ} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j))) (k : ℕ)
    (hα_mul : (α k * α (k + 1)).im = 0) (hα_add : (α k + α (k + 1)).im = 0)
    (hβ_mul : (β k * β (k + 1)).im = 0) (hβ_add : (β k + β (k + 1)).im = 0)
    (b x₀ : Matrix m n ℂ) :
    let M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
    let N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
    let hM := fun j ↦ (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit
    let x := nonstationaryIter M N hM b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hM j) (r j)
    (∀ i j, (x k i j).im = 0) → (∀ i j, (r k i j).im = 0) →
      (∀ i j, (r (k + 2) i j).im = 0) ∧ (∀ i j, ((v k + v (k + 1)) i j).im = 0) ∧
        (∀ i j, (x (k + 2) i j).im = 0) :=
  thm_3_2_adi_real_double_step (isMaximalTotallyReal_realMatrixSubmodule m n)
    (fun X hX ↦ hHL X hX) (fun X hX ↦ hVL X hX) hcomm hαβ hH hV k
    hα_mul hα_add hβ_mul hβ_add b x₀

/-- **Theorem 3.2 (example on line 381: `α_{k+1} = star α_k` and `β_k, β_{k+1} ∈ ℝ`)** on
`Matrix m n ℂ`. -/
theorem thm_3_2_adi_real_double_step_matrix_conj_real {m n : Type*}
    {HOp VOp : Module.End ℂ (Matrix m n ℂ)}
    (hHL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (HOp X i j).im = 0)
    (hVL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (VOp X i j).im = 0)
    (hcomm : Commute HOp VOp) {α β : ℕ → ℂ} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j))) (k : ℕ)
    (hα_conj : α (k + 1) = star (α k)) (hβ₀ : (β k).im = 0) (hβ₁ : (β (k + 1)).im = 0)
    (b x₀ : Matrix m n ℂ) :
    let x := nonstationaryIter (fun j ↦ adiSplitM HOp VOp (α j) (β j))
      (fun j ↦ adiSplitN HOp VOp (α j) (β j))
      (fun j ↦ (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit) b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (adiSplitM HOp VOp (α j) (β j))
      (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit (r j)
    (∀ i j, (x k i j).im = 0) → (∀ i j, (r k i j).im = 0) →
      (∀ i j, (r (k + 2) i j).im = 0) ∧ (∀ i j, ((v k + v (k + 1)) i j).im = 0) ∧
        (∀ i j, (x (k + 2) i j).im = 0) :=
  thm_3_2_adi_real_double_step_matrix hHL hVL hcomm hαβ hH hV k
    (by rw [hα_conj]; simp [Complex.mul_im]; ring) (by rw [hα_conj]; simp [Complex.add_im])
    (by simp [Complex.mul_im, hβ₀, hβ₁]) (by simp [Complex.add_im, hβ₀, hβ₁]) b x₀

private lemma isUnit_add_star_smul_one_matrix {m n : Type*}
    {T : Module.End ℂ (Matrix m n ℂ)}
    (hTL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (T X i j).im = 0)
    {c : ℂ} (hT : IsUnit (T + c • 1)) : IsUnit (T + star c • 1) := by
  let conjM : Matrix m n ℂ → Matrix m n ℂ := fun X ↦ Matrix.of fun i j ↦ star (X i j)
  have hconj_real : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → conjM X = X := by
    intro X hX; ext i j
    simp only [conjM, Matrix.of_apply, Complex.star_def]
    exact Complex.ext rfl (by simp [hX i j])
  have hconjT : ∀ X : Matrix m n ℂ, conjM (T X) = T (conjM X) := by
    intro X
    let Xre : Matrix m n ℂ := Matrix.of fun i j ↦ ((X i j).re : ℂ)
    let Xim : Matrix m n ℂ := Matrix.of fun i j ↦ ((X i j).im : ℂ)
    have hX : X = Xre + Complex.I • Xim := by
      ext i j; simp [Xre, Xim, mul_comm Complex.I, Complex.re_add_im]
    have hconjX : conjM X = Xre - Complex.I • Xim := by
      ext i j; simp [conjM, Xre, Xim, Complex.ext_iff]
    have hTXre : conjM (T Xre) = T Xre := hconj_real (T Xre) (hTL Xre fun i j ↦ by simp [Xre])
    have hTXim : conjM (T Xim) = T Xim := hconj_real (T Xim) (hTL Xim fun i j ↦ by simp [Xim])
    have hTadd : T X = T Xre + Complex.I • T Xim := by rw [hX, map_add, map_smul]
    have hTsub : T (conjM X) = T Xre - Complex.I • T Xim := by rw [hconjX, map_sub, map_smul]
    rw [hTadd, hTsub]
    ext i j
    have hre1 : (T Xre i j).im = 0 := hTL Xre (fun _ _ ↦ by simp [Xre]) i j
    have him1 : (T Xim i j).im = 0 := hTL Xim (fun _ _ ↦ by simp [Xim]) i j
    simp [conjM, Complex.ext_iff, hre1, him1]
  have hconj_add : ∀ X Y, conjM (X + Y) = conjM X + conjM Y := fun X Y ↦ by
    ext i j; simp [conjM]
  have hconj_smul : ∀ (z : ℂ) (X : Matrix m n ℂ), conjM (z • X) = star z • conjM X := fun z X ↦ by
    ext i j; simp [conjM]
  have hconj_invol : ∀ X, conjM (conjM X) = X := fun X ↦ by ext i j; simp [conjM]
  let g : Module.End ℂ (Matrix m n ℂ) :=
    { toFun := fun X ↦ conjM ((↑hT.unit⁻¹ : Module.End ℂ (Matrix m n ℂ)) (conjM X))
      map_add' := fun X Y ↦ by rw [hconj_add, map_add, hconj_add]
      map_smul' := fun z X ↦ by
        dsimp only [RingHom.id_apply]
        rw [hconj_smul, map_smul, hconj_smul, star_star] }
  have hmul_r : (T + c • 1) * ↑hT.unit⁻¹ = 1 := by
    calc (T + c • 1) * ↑hT.unit⁻¹ = ↑hT.unit * ↑hT.unit⁻¹ := by rw [hT.unit_spec]
      _ = 1 := Units.mul_inv _
  have hmul_l : ↑hT.unit⁻¹ * (T + c • 1) = 1 := by
    calc ↑hT.unit⁻¹ * (T + c • 1) = ↑hT.unit⁻¹ * ↑hT.unit := by rw [hT.unit_spec]
      _ = 1 := Units.inv_mul _
  refine ⟨⟨T + star c • 1, g, LinearMap.ext fun X ↦ ?_, LinearMap.ext fun X ↦ ?_⟩, rfl⟩
  · change (T + star c • 1) (conjM ((↑hT.unit⁻¹ : Module.End ℂ (Matrix m n ℂ)) (conjM X))) = X
    have hK : ∀ W, (T + star c • 1) (conjM W) = conjM ((T + c • 1) W) := fun W ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
      rw [hconj_add, hconj_smul, hconjT]
    have hinv : (T + c • 1) ((↑hT.unit⁻¹ : Module.End ℂ (Matrix m n ℂ)) (conjM X)) = conjM X := by
      change ((T + c • 1) * ↑hT.unit⁻¹) (conjM X) = conjM X
      rw [hmul_r, one_apply_eq_self]
    rw [hK, hinv, hconj_invol]
  · change conjM ((↑hT.unit⁻¹ : Module.End ℂ (Matrix m n ℂ)) (conjM ((T + star c • 1) X))) = X
    have hK : ∀ W, conjM ((T + star c • 1) W) = (T + c • 1) (conjM W) := fun W ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
      rw [hconj_add, hconj_smul, star_star, hconjT]
    have hinv : (↑hT.unit⁻¹ : Module.End ℂ (Matrix m n ℂ)) ((T + c • 1) (conjM X)) = conjM X := by
      change (↑hT.unit⁻¹ * (T + c • 1)) (conjM X) = conjM X
      rw [hmul_l, one_apply_eq_self]
    rw [hK, hinv, hconj_invol]

/-- **Theorem 3.2 (conjugate-pair specialization, line 362: `α_{k+1} = star α_k`,
`β_{k+1} = star β_k`)** on `Matrix m n ℂ`, deriving step-`k+1` invertibility automatically from
step `k`. -/
theorem thm_3_2_adi_real_double_step_matrix_conj_pair {m n : Type*}
    {HOp VOp : Module.End ℂ (Matrix m n ℂ)}
    (hHL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (HOp X i j).im = 0)
    (hVL : ∀ X : Matrix m n ℂ, (∀ i j, (X i j).im = 0) → ∀ i j, (VOp X i j).im = 0)
    (hcomm : Commute HOp VOp) {α₀ β₀ : ℂ} (h0 : α₀ + β₀ ≠ 0)
    (hH0 : IsUnit (adiHPlus HOp α₀)) (hV0 : IsUnit (adiVPlus VOp β₀))
    (b x₀ : Matrix m n ℂ) (hx₀ : ∀ i j, (x₀ i j).im = 0)
    (hr₀ : ∀ i j, (opResidual (HOp + VOp) b x₀ i j).im = 0) :
    ∃ (h1 : star α₀ + star β₀ ≠ 0)
      (hH1 : IsUnit (adiHPlus HOp (star α₀))) (hV1 : IsUnit (adiVPlus VOp (star β₀))),
      let M₀ := adiSplitM HOp VOp α₀ β₀; let N₀ := adiSplitN HOp VOp α₀ β₀
      let M₁ := adiSplitM HOp VOp (star α₀) (star β₀)
      let N₁ := adiSplitN HOp VOp (star α₀) (star β₀)
      let hM₀ := (isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0).isUnit
      let hM₁ := (isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1).isUnit
      let x₁ := splittingStep M₀ N₀ hM₀ b x₀; let x₂ := splittingStep M₁ N₁ hM₁ b x₁
      let r₀ := opResidual (HOp + VOp) b x₀; let r₁ := opResidual (HOp + VOp) b x₁
      let r₂ := opResidual (HOp + VOp) b x₂
      let v₀ := splittingIncrement M₀ hM₀ r₀; let v₁ := splittingIncrement M₁ hM₁ r₁
      (∀ i j, (r₂ i j).im = 0) ∧ (∀ i j, ((v₀ + v₁) i j).im = 0) ∧
        (∀ i j, (x₂ i j).im = 0) := by
  have h1 : star α₀ + star β₀ ≠ 0 := by rw [← star_add]; exact star_ne_zero.mpr h0
  have hH1 : IsUnit (adiHPlus HOp (star α₀)) := by
    rw [adiHPlus_def]
    exact isUnit_add_star_smul_one_matrix hHL (by simpa only [adiHPlus_def] using hH0)
  have hV1 : IsUnit (adiVPlus VOp (star β₀)) := by
    rw [adiVPlus_def]
    exact isUnit_add_star_smul_one_matrix hVL (by simpa only [adiVPlus_def] using hV0)
  have hres := adi_real_double_step_conj (isMaximalTotallyReal_realMatrixSubmodule m n)
    (fun X hX ↦ hHL X hX) (fun X hX ↦ hVL X hX) hcomm h0 hH0 hV0 b x₀ hx₀ hr₀
  exact ⟨h1, hH1, hV1, hres.1, hres.2.1, hres.2.2⟩

end RealDoubleStepTheorem

/-! ### Concrete Intended-Domain Matrix-Equation Witness (`Matrix (Fin 2) (Fin 2) ℂ`) -/

section MatrixWitness

private def leftMulEnd {I : Type*} [Fintype I] (A : Matrix I I ℂ) :
    Module.End ℂ (Matrix I I ℂ) where
  toFun U := A * U
  map_add' U V := Matrix.mul_add A U V
  map_smul' c U := mul_smul_comm c A U

private def rightMulEnd {I : Type*} [Fintype I] (B : Matrix I I ℂ) :
    Module.End ℂ (Matrix I I ℂ) where
  toFun U := U * B
  map_add' U V := Matrix.add_mul U V B
  map_smul' c U := smul_mul_assoc c U B

@[simp] private lemma leftMulEnd_apply {I : Type*} [Fintype I] (A U : Matrix I I ℂ) :
    leftMulEnd A U = A * U := rfl

@[simp] private lemma rightMulEnd_apply {I : Type*} [Fintype I] (B U : Matrix I I ℂ) :
    rightMulEnd B U = U * B := rfl

private lemma upperTri_isUnit_fin_two (d : ℂ) (hd : d ≠ 0) :
    IsUnit (leftMulEnd (Matrix.of ![![d, (1 : ℂ)], ![0, d]])) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![d, 1], ![0, d]]
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![d⁻¹, -(d ^ 2)⁻¹], ![0, d⁻¹]]
  have hMM : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, pow_two, hd]
  have hMinvM : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, pow_two, hd]
  refine ⟨⟨leftMulEnd M, leftMulEnd Minv,
    LinearMap.ext fun U ↦ by simp [mul_apply_eq_comp, ← Matrix.mul_assoc, hMM],
    LinearMap.ext fun U ↦ by simp [mul_apply_eq_comp, ← Matrix.mul_assoc, hMinvM]⟩, rfl⟩

private lemma lowerTri_isUnit_fin_two (d : ℂ) (hd : d ≠ 0) :
    IsUnit (rightMulEnd (Matrix.of ![![d, 0], ![(1 : ℂ), d]])) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![d, 0], ![1, d]]
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![d⁻¹, 0], ![-(d ^ 2)⁻¹, d⁻¹]]
  have hMM : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, pow_two, hd]
  have hMinvM : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, pow_two, hd]
  refine ⟨⟨rightMulEnd M, rightMulEnd Minv,
    LinearMap.ext fun U ↦ by simp [mul_apply_eq_comp, Matrix.mul_assoc, hMinvM],
    LinearMap.ext fun U ↦ by simp [mul_apply_eq_comp, Matrix.mul_assoc, hMM]⟩, rfl⟩

/-- **Concrete intended-domain Sylvester/Lyapunov witness on `Matrix (Fin 2) (Fin 2) ℂ`**:
using non-diagonal real left/right multiplication operators `HOp U = A * U`, `VOp U = U * B`
and complex conjugate ADI shifts `α₀ = -2 + I`, `α₁ = -2 - I`, all hypotheses of Theorem 3.1,
Propositions 2.1–2.4, Algorithm 1, and Theorem 3.2 hold jointly, with `x₁ ∉ L` strictly non-real
and `x₂, r₂, v₀ + v₁ ∈ L` returning to the real matrix subspace. -/
theorem exists_adi_matrix_lyapunov_witness_fin_two :
    ∃ (HOp VOp : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (α β : ℕ → ℂ)
      (b x₀ : Matrix (Fin 2) (Fin 2) ℂ),
      (¬ ∃ c : ℂ, HOp = c • 1) ∧ (¬ ∃ c : ℂ, VOp = c • 1) ∧
      (∀ X, (∀ i j, (X i j).im = 0) → ∀ i j, (HOp X i j).im = 0) ∧
      (∀ X, (∀ i j, (X i j).im = 0) → ∀ i j, (VOp X i j).im = 0) ∧
      α 0 = -2 + Complex.I ∧ α 1 = -2 - Complex.I ∧
      (∀ i j, (x₀ i j).im = 0) ∧ (∀ i j, (opResidual (HOp + VOp) b x₀ i j).im = 0) ∧
      ∃ (hcomm : Commute HOp VOp) (hαβ : ∀ k, α k + β k ≠ 0)
        (hH : ∀ k, IsUnit (adiHPlus HOp (α k)))
        (hV : ∀ k, IsUnit (adiVPlus VOp (β k))),
        let hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
        let M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
        let N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
        let x := nonstationaryIter M N hfc.isUnit b x₀
        let r := fun j ↦ opResidual (HOp + VOp) b (x j)
        let v := fun j ↦ splittingIncrement (M j) (hfc.isUnit j) (r j)
        x 1 ∉ realMatrixSubmodule (Fin 2) (Fin 2) ∧
        x 2 ∈ realMatrixSubmodule (Fin 2) (Fin 2) ∧
        r 2 ∈ realMatrixSubmodule (Fin 2) (Fin 2) ∧
        (v 0 + v 1) ∈ realMatrixSubmodule (Fin 2) (Fin 2) ∧
        cssAlgRes (HOp + VOp) M N hfc.isUnit b x₀ 2 =
          cssAlgInc (HOp + VOp) M N hfc.isUnit b x₀ 2 ∧
        nonstationaryIter
          (fun m ↦ if hm : m < 2 then M (Equiv.swap (0 : Fin 2) 1 ⟨m, hm⟩ : Fin 2) else M m)
          (fun m ↦ if hm : m < 2 then N (Equiv.swap (0 : Fin 2) 1 ⟨m, hm⟩ : Fin 2) else N m)
          (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ 2 = x 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![0, -1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 0], ![1, -1]]
  let HOp := leftMulEnd A
  let VOp := rightMulEnd B
  let α : ℕ → ℂ := fun k ↦ if Even k then (-2 + Complex.I) else (-2 - Complex.I)
  let β : ℕ → ℂ := α
  let b : Matrix (Fin 2) (Fin 2) ℂ := 1
  let x₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hH_non : ¬ ∃ c : ℂ, HOp = c • 1 := by
    rintro ⟨c, hc⟩
    have hv := congrArg (fun f : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) ↦ (f 1) 0 1) hc
    simp [HOp, A] at hv
  have hV_non : ¬ ∃ c : ℂ, VOp = c • 1 := by
    rintro ⟨c, hc⟩
    have hv := congrArg (fun f : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) ↦ (f 1) 1 0) hc
    simp [VOp, B] at hv
  have hcomm : Commute HOp VOp := LinearMap.ext fun U ↦ by
    simp [HOp, VOp, Matrix.mul_assoc]
  have hHL : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, (X i j).im = 0) → ∀ i j, (HOp X i j).im = 0 := by
    intro X hX i j
    fin_cases i <;> fin_cases j <;>
      simp [HOp, A, Matrix.mul_apply, Fin.sum_univ_two, hX 0 0, hX 0 1, hX 1 0, hX 1 1]
  have hVL : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, (X i j).im = 0) → ∀ i j, (VOp X i j).im = 0 := by
    intro X hX i j
    fin_cases i <;> fin_cases j <;>
      simp [VOp, B, Matrix.mul_apply, Fin.sum_univ_two, hX 0 0, hX 0 1, hX 1 0, hX 1 1]
  have hα0 : α 0 = -2 + Complex.I := by simp [α]
  have hα1 : α 1 = -2 - Complex.I := by simp [α]
  have hβ0 : β 0 = -2 + Complex.I := by simp [β, α]
  have hx0 : ∀ i j, (x₀ i j).im = 0 := fun i j ↦ by simp [x₀]
  have hr0 : ∀ i j, (opResidual (HOp + VOp) b x₀ i j).im = 0 := by
    intro i j
    have hx0z : x₀ = 0 := rfl
    rw [opResidual_def, hx0z, map_zero, zero_sub]
    by_cases h : i = j <;> simp [b, h]
  have hαβ : ∀ k, α k + β k ≠ 0 := fun k ↦ by
    by_cases hk : Even k <;> simp [α, β, hk, Complex.ext_iff]
  have hH : ∀ k, IsUnit (adiHPlus HOp (α k)) := by
    intro k
    have heq : adiHPlus HOp (α k) = leftMulEnd (Matrix.of ![![-1 + α k, 1], ![0, -1 + α k]]) := by
      have hmat : A + α k • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.of ![![-1 + α k, 1], ![0, -1 + α k]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, add_comm]
      refine LinearMap.ext fun U ↦ ?_
      rw [adiHPlus_apply, leftMulEnd_apply, leftMulEnd_apply, ← hmat, Matrix.add_mul,
        smul_mul_assoc, Matrix.one_mul]
    rw [heq]
    refine upperTri_isUnit_fin_two (-1 + α k) ?_
    by_cases hk : Even k <;> simp [α, hk, Complex.ext_iff]
  have hV : ∀ k, IsUnit (adiVPlus VOp (β k)) := by
    intro k
    have heq : adiVPlus VOp (β k) = rightMulEnd (Matrix.of ![![-1 + β k, 0], ![1, -1 + β k]]) := by
      have hmat : B + β k • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.of ![![-1 + β k, 0], ![1, -1 + β k]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, add_comm]
      refine LinearMap.ext fun U ↦ ?_
      rw [adiVPlus_apply, rightMulEnd_apply, rightMulEnd_apply, ← hmat, Matrix.mul_add,
        mul_smul_comm, Matrix.mul_one]
    rw [heq]
    refine lowerTri_isUnit_fin_two (-1 + β k) ?_
    by_cases hk : Even k <;> simp [β, α, hk, Complex.ext_iff]
  refine ⟨HOp, VOp, α, β, b, x₀, hH_non, hV_non, hHL, hVL, hα0, hα1, hx0, hr0,
    hcomm, hαβ, hH, hV, ?_⟩
  dsimp only
  set hfc := thm_3_1_adi_isFullyCommuting HOp VOp hcomm α β hαβ hH hV
  set M := fun j ↦ adiSplitM HOp VOp (α j) (β j)
  set N := fun j ↦ adiSplitN HOp VOp (α j) (β j)
  set x := nonstationaryIter M N hfc.isUnit b x₀
  have hx1_not : x 1 ∉ realMatrixSubmodule (Fin 2) (Fin 2) := by
    intro hx1
    have hx1_im : (x 1 1 1).im = 0 := (mem_realMatrixSubmodule_iff (x 1)).mp hx1 1 1
    have hM0x1 : M 0 (x 1) = b := by
      have hnf := nonstationaryIter_first_normalForm M N hfc.isUnit b x₀ 0
      simpa [x, x₀] using hnf
    have hscaled := congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ ↦ ((α 0 + β 0) • Y) 1 1) hM0x1
    have hlhs : ((α 0 + β 0) • M 0 (x 1)) 1 1 =
        (adiHPlus HOp (α 0) * adiVPlus VOp (β 0)) (x 1) 1 1 := by
      simp only [M, adiSplitM_def, LinearMap.smul_apply, Matrix.smul_apply, smul_smul,
        mul_inv_cancel₀ (hαβ 0), one_smul]
    rw [hlhs] at hscaled
    simp only [mul_apply_eq_comp, adiHPlus_apply, adiVPlus_apply, HOp, VOp, A, B,
      leftMulEnd_apply, rightMulEnd_apply, b, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hα0, hβ0] at hscaled
    have hre := congrArg Complex.re hscaled
    have him := congrArg Complex.im hscaled
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, hx1_im] at hre him
    norm_num at hre him; linarith
  have hdouble := thm_3_2_adi_real_double_step_matrix hHL hVL hcomm hαβ hH hV 0
    (by simp [α, Complex.mul_im]) (by simp [α, Complex.add_im])
    (by simp [β, α, Complex.mul_im]) (by simp [β, α, Complex.add_im]) b x₀ hx0 hr0
  have halg : cssAlgRes (HOp + VOp) M N hfc.isUnit b x₀ 2 =
      cssAlgInc (HOp + VOp) M N hfc.isUnit b x₀ 2 :=
    cssAlgRes_eq_cssAlgInc hfc.isCommutingSplitting b x₀ 2
  have hperm := (thm_3_1_adi_consequences HOp VOp hcomm α β hαβ hH hV b x₀ 1
    (Equiv.swap (0 : Fin 2) 1)).2.2
  exact ⟨hx1_not, hdouble.2.2, hdouble.1, hdouble.2.1, halg, hperm⟩

end MatrixWitness

end Papers.arxiv_2406_13477
