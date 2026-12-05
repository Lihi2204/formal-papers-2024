module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import Papers.arxiv_2410_15478.HamiltonianDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Explicit Solutions of the Hamiltonian System on `SL(2, ℝ)`

Formalization of Subsection 4.3 of Bobadilla Osses and Godoy Molina,
*Left-invariant distributions and metric Hamiltonians on $\mathrm{SL}(n, \mathbb{R})$ induced by
its Killing form* (`arXiv:2410.15478v1`), under standard Lean axioms:

1. **Coordinate Hamiltonian and 8-equation ODE system (`\eqref{eq:system_n=2}`)**: `sl2AuxM`,
   `sl2AuxN`, `coordHamiltonian_two_empty_eq`, `coordHamiltonian_two_empty_eq_mul_aux`,
   `sl2HamiltonianSystem`, and `coordHamiltonianSystem_two_empty_iff`.
2. **Five conserved quantities (`\eqref{eq:conserved1}`–`\eqref{eq:conserved5}`)**:
   `sl2Conserved1`–`sl2Conserved5`, derivative cancellations and ODEs for `M`, `N`, and
   constancy `sl2Conserved{1..5}_eq_init` on `ℝ`.
3. **Momentum inversion (`\eqref{eq:momenta}`) and decoupled ODE (`\eqref{eq:systSL}`)**:
   `sl2ConservedMatrix`, `sl2ReconstructMomenta`, `sl2Conserved_iff_eq_sl2ReconstructMomenta`,
   determinant conservation, `sl2DecoupledSystem_of_sl2HamiltonianSystem`, and
   `sl2HamiltonianSystem_of_sl2DecoupledSystem`.
4. **Hyperbolic and trigonometric horizontal families**: `sl2HyperbolicCurve`, `sl2TrigCurve`,
   initial values, non-constancy for `C ≠ 0`, decoupled and Hamiltonian ODE verification, and
   horizontality for `slDistribution 2 (by decide) ∅`.
5. **Constant-solution uniqueness (`C₂ = C₃ = 0`) and line-667 erratum witness**:
   `eq_one_of_sl2DecoupledSystem_zero`, `eq_one_of_sl2HamiltonianSystem_conserved23_zero`, and
   `exists_sl2_c23_zero_literal_line667_false`.

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Subsection `\label{ssec:n=2}`
  (lines 559–690).

## Formalization Notes

* Line 667 of `main.tex` prints `a_{21} \dot a_{12} + a_{12} \dot a_{12} = 0` in place of
  `a_{21} \dot a_{12} + a_{12} \dot a_{21} = 0`; see `exists_sl2_c23_zero_literal_line667_false`
  and `eq_one_of_sl2DecoupledSystem_zero`.
-/

public section

namespace Papers.arxiv_2410_15478

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma mat2_00 (a b c d : ℝ) : (Matrix.of ![![a, b], ![c, d]]) 0 0 = a := rfl
private lemma mat2_01 (a b c d : ℝ) : (Matrix.of ![![a, b], ![c, d]]) 0 1 = b := rfl
private lemma mat2_10 (a b c d : ℝ) : (Matrix.of ![![a, b], ![c, d]]) 1 0 = c := rfl
private lemma mat2_11 (a b c d : ℝ) : (Matrix.of ![![a, b], ![c, d]]) 1 1 = d := rfl

private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t)
    (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

/-! ## 1. The `n = 2` coordinate Hamiltonian and 8-equation ODE system -/

/-- Auxiliary combination `M = a_{00} Λ_{01} + a_{10} Λ_{11}` for `n = 2`. -/
def sl2AuxM (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 0 0 * Λ 0 1 + a 1 0 * Λ 1 1
theorem sl2AuxM_def : sl2AuxM = fun a Λ ↦ a 0 0 * Λ 0 1 + a 1 0 * Λ 1 1 := by rfl
@[simp, grind =] theorem sl2AuxM_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2AuxM a Λ = a 0 0 * Λ 0 1 + a 1 0 * Λ 1 1 := by rfl

/-- Auxiliary combination `N = a_{01} Λ_{00} + a_{11} Λ_{10}` for `n = 2`. -/
def sl2AuxN (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 0 1 * Λ 0 0 + a 1 1 * Λ 1 0
theorem sl2AuxN_def : sl2AuxN = fun a Λ ↦ a 0 1 * Λ 0 0 + a 1 1 * Λ 1 0 := by rfl
@[simp, grind =] theorem sl2AuxN_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2AuxN a Λ = a 0 1 * Λ 0 0 + a 1 1 * Λ 1 0 := by rfl

/-- Explicit expansion of `coordHamiltonian 2 ∅` into four quartic monomials. -/
theorem coordHamiltonian_two_empty_eq (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    coordHamiltonian 2 ∅ a Λ =
      a 0 0 * a 0 1 * Λ 0 0 * Λ 0 1 + a 0 0 * a 1 1 * Λ 0 1 * Λ 1 0 +
      a 0 1 * a 1 0 * Λ 0 0 * Λ 1 1 + a 1 0 * a 1 1 * Λ 1 0 * Λ 1 1 := by
  rw [coordHamiltonian_apply]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [Finset.sum_empty, mul_zero, add_zero, Fin.sum_univ_two, he0, he1,
    Finset.sum_singleton]; ring

/-- Factorization of the `n = 2` coordinate Hamiltonian as `M * N`. -/
theorem coordHamiltonian_two_empty_eq_mul_aux (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    coordHamiltonian 2 ∅ a Λ = sl2AuxM a Λ * sl2AuxN a Λ := by
  rw [coordHamiltonian_two_empty_eq, sl2AuxM_apply, sl2AuxN_apply]; ring

/-- Explicit 8-equation coordinate Hamiltonian ODE system `\eqref{eq:system_n=2}` for `n = 2`. -/
def sl2HamiltonianSystem (a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ t : ℝ,
      HasDerivAt (fun s ↦ a s 0 0) (a t 0 1 * sl2AuxM (a t) (Λ t)) t ∧
      HasDerivAt (fun s ↦ a s 0 1) (a t 0 0 * sl2AuxN (a t) (Λ t)) t ∧
      HasDerivAt (fun s ↦ a s 1 0) (a t 1 1 * sl2AuxM (a t) (Λ t)) t ∧
      HasDerivAt (fun s ↦ a s 1 1) (a t 1 0 * sl2AuxN (a t) (Λ t)) t ∧
      HasDerivAt (fun s ↦ Λ s 0 0) (-(Λ t 0 1 * sl2AuxN (a t) (Λ t))) t ∧
      HasDerivAt (fun s ↦ Λ s 0 1) (-(Λ t 0 0 * sl2AuxM (a t) (Λ t))) t ∧
      HasDerivAt (fun s ↦ Λ s 1 0) (-(Λ t 1 1 * sl2AuxN (a t) (Λ t))) t ∧
      HasDerivAt (fun s ↦ Λ s 1 1) (-(Λ t 1 0 * sl2AuxM (a t) (Λ t))) t) ∧
    a 0 = a₀ ∧ Λ 0 = Λ₀

theorem sl2HamiltonianSystem_iff (a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2HamiltonianSystem a Λ a₀ Λ₀ ↔
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ a s 0 0) (a t 0 1 * sl2AuxM (a t) (Λ t)) t ∧
        HasDerivAt (fun s ↦ a s 0 1) (a t 0 0 * sl2AuxN (a t) (Λ t)) t ∧
        HasDerivAt (fun s ↦ a s 1 0) (a t 1 1 * sl2AuxM (a t) (Λ t)) t ∧
        HasDerivAt (fun s ↦ a s 1 1) (a t 1 0 * sl2AuxN (a t) (Λ t)) t ∧
        HasDerivAt (fun s ↦ Λ s 0 0) (-(Λ t 0 1 * sl2AuxN (a t) (Λ t))) t ∧
        HasDerivAt (fun s ↦ Λ s 0 1) (-(Λ t 0 0 * sl2AuxM (a t) (Λ t))) t ∧
        HasDerivAt (fun s ↦ Λ s 1 0) (-(Λ t 1 1 * sl2AuxN (a t) (Λ t))) t ∧
        HasDerivAt (fun s ↦ Λ s 1 1) (-(Λ t 1 0 * sl2AuxM (a t) (Λ t))) t) ∧
      a 0 = a₀ ∧ Λ 0 = Λ₀ := by rfl

private noncomputable def matEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma matEntryCLM_apply (i j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matEntryCLM i j A = A i j := rfl

private lemma clm_eval_single (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) (s t : Fin 2) :
    (c₀₀ • matEntryCLM 0 0 + c₀₁ • matEntryCLM 0 1 +
      (c₁₀ • matEntryCLM 1 0 + c₁₁ • matEntryCLM 1 1)) (Matrix.single s t 1) =
      match s, t with | 0, 0 => c₀₀ | 0, 1 => c₀₁ | 1, 0 => c₁₀ | 1, 1 => c₁₁ := by
  fin_cases s <;> fin_cases t <;> simp [matEntryCLM_apply]

private lemma hasFDerivAt_matLinear2 (c₁ c₂ : ℝ) (i₁ j₁ i₂ j₂ : Fin 2)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ Y i₁ j₁ * c₁ + Y i₂ j₂ * c₂)
      (c₁ • matEntryCLM i₁ j₁ + c₂ • matEntryCLM i₂ j₂) X := by
  convert (((matEntryCLM i₁ j₁).hasFDerivAt (x := X)).const_mul c₁).add
    (((matEntryCLM i₂ j₂).hasFDerivAt (x := X)).const_mul c₂) using 1
  funext Y; simp only [Pi.add_apply, matEntryCLM_apply]; ring

private lemma partialMatA_coordHamiltonian_two (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    partialMatA (coordHamiltonian 2 ∅) a Λ 0 0 = Λ 0 1 * sl2AuxN a Λ ∧
    partialMatA (coordHamiltonian 2 ∅) a Λ 0 1 = Λ 0 0 * sl2AuxM a Λ ∧
    partialMatA (coordHamiltonian 2 ∅) a Λ 1 0 = Λ 1 1 * sl2AuxN a Λ ∧
    partialMatA (coordHamiltonian 2 ∅) a Λ 1 1 = Λ 1 0 * sl2AuxM a Λ := by
  have hH : HasFDerivAt (fun a' ↦ coordHamiltonian 2 ∅ a' Λ)
      ((Λ 0 1 * sl2AuxN a Λ) • matEntryCLM 0 0 + (Λ 0 0 * sl2AuxM a Λ) • matEntryCLM 0 1 +
        ((Λ 1 1 * sl2AuxN a Λ) • matEntryCLM 1 0 +
          (Λ 1 0 * sl2AuxM a Λ) • matEntryCLM 1 1)) a := by
    convert (hasFDerivAt_matLinear2 (Λ 0 1) (Λ 1 1) 0 0 1 0 a).mul
      (hasFDerivAt_matLinear2 (Λ 0 0) (Λ 1 0) 0 1 1 1 a) using 1
    · funext a'; exact coordHamiltonian_two_empty_eq_mul_aux a' Λ
    · ext B; simp only [add_apply, smul_apply, matEntryCLM_apply, smul_eq_mul, sl2AuxM_apply,
        sl2AuxN_apply]; ring
  have hf := hH.fderiv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [partialMatA_def, hf, clm_eval_single])

private lemma partialMatLambda_coordHamiltonian_two (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    partialMatLambda (coordHamiltonian 2 ∅) a Λ 0 0 = a 0 1 * sl2AuxM a Λ ∧
    partialMatLambda (coordHamiltonian 2 ∅) a Λ 0 1 = a 0 0 * sl2AuxN a Λ ∧
    partialMatLambda (coordHamiltonian 2 ∅) a Λ 1 0 = a 1 1 * sl2AuxM a Λ ∧
    partialMatLambda (coordHamiltonian 2 ∅) a Λ 1 1 = a 1 0 * sl2AuxN a Λ := by
  have hH : HasFDerivAt (fun Λ' ↦ coordHamiltonian 2 ∅ a Λ')
      ((a 0 1 * sl2AuxM a Λ) • matEntryCLM 0 0 + (a 0 0 * sl2AuxN a Λ) • matEntryCLM 0 1 +
        ((a 1 1 * sl2AuxM a Λ) • matEntryCLM 1 0 +
          (a 1 0 * sl2AuxN a Λ) • matEntryCLM 1 1)) Λ := by
    convert (hasFDerivAt_matLinear2 (a 0 0) (a 1 0) 0 1 1 1 Λ).mul
      (hasFDerivAt_matLinear2 (a 0 1) (a 1 1) 0 0 1 0 Λ) using 1
    · funext Λ'
      simp only [coordHamiltonian_two_empty_eq_mul_aux, sl2AuxM_apply, sl2AuxN_apply,
        Pi.mul_apply]; ring
    · ext B; simp only [add_apply, smul_apply, matEntryCLM_apply, smul_eq_mul, sl2AuxM_apply,
        sl2AuxN_apply]; ring
  have hf := hH.fderiv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [partialMatLambda_def, hf, clm_eval_single])

/-- Equivalence of `coordHamiltonianSystem 2 ∅` and `sl2HamiltonianSystem`. -/
theorem coordHamiltonianSystem_two_empty_iff (a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    coordHamiltonianSystem 2 ∅ a Λ a₀ Λ₀ ↔ sl2HamiltonianSystem a Λ a₀ Λ₀ := by
  rw [coordHamiltonianSystem_iff, sl2HamiltonianSystem_iff]
  constructor
  · rintro ⟨ha, hΛ, ha0, hΛ0⟩; refine ⟨fun t ↦ ?_, ha0, hΛ0⟩
    rcases partialMatLambda_coordHamiltonian_two (a t) (Λ t) with ⟨hL00, hL01, hL10, hL11⟩
    rcases partialMatA_coordHamiltonian_two (a t) (Λ t) with ⟨hA00, hA01, hA10, hA11⟩
    exact ⟨hL00 ▸ ha t 0 0, hL01 ▸ ha t 0 1, hL10 ▸ ha t 1 0, hL11 ▸ ha t 1 1,
      hA00 ▸ hΛ t 0 0, hA01 ▸ hΛ t 0 1, hA10 ▸ hΛ t 1 0, hA11 ▸ hΛ t 1 1⟩
  · rintro ⟨h, ha0, hΛ0⟩; refine ⟨fun t i j ↦ ?_, fun t i j ↦ ?_, ha0, hΛ0⟩
    · rcases h t with ⟨ha00, ha01, ha10, ha11, _, _, _, _⟩
      rcases partialMatLambda_coordHamiltonian_two (a t) (Λ t) with ⟨hL00, hL01, hL10, hL11⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hL00.symm ▸ ha00
      · exact hL01.symm ▸ ha01
      · exact hL10.symm ▸ ha10
      · exact hL11.symm ▸ ha11
    · rcases h t with ⟨_, _, _, _, hΛ00, hΛ01, hΛ10, hΛ11⟩
      rcases partialMatA_coordHamiltonian_two (a t) (Λ t) with ⟨hA00, hA01, hA10, hA11⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hA00.symm ▸ hΛ00
      · exact hA01.symm ▸ hΛ01
      · exact hA10.symm ▸ hΛ10
      · exact hA11.symm ▸ hΛ11

/-! ## 2. Five conserved quantities (`\eqref{eq:conserved1}`–`\eqref{eq:conserved5}`) -/

/-- First conserved quantity `C₁ = a_{00} Λ_{00} + a_{01} Λ_{01}`. -/
def sl2Conserved1 (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 0 0 * Λ 0 0 + a 0 1 * Λ 0 1
theorem sl2Conserved1_def : sl2Conserved1 = fun a Λ ↦ a 0 0 * Λ 0 0 + a 0 1 * Λ 0 1 := by rfl
@[simp, grind =] theorem sl2Conserved1_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Conserved1 a Λ = a 0 0 * Λ 0 0 + a 0 1 * Λ 0 1 := by rfl

/-- Second conserved quantity `C₂ = a_{10} Λ_{00} + a_{11} Λ_{01}`. -/
def sl2Conserved2 (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 1 0 * Λ 0 0 + a 1 1 * Λ 0 1
theorem sl2Conserved2_def : sl2Conserved2 = fun a Λ ↦ a 1 0 * Λ 0 0 + a 1 1 * Λ 0 1 := by rfl
@[simp, grind =] theorem sl2Conserved2_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Conserved2 a Λ = a 1 0 * Λ 0 0 + a 1 1 * Λ 0 1 := by rfl

/-- Third conserved quantity `C₃ = a_{00} Λ_{10} + a_{01} Λ_{11}`. -/
def sl2Conserved3 (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 0 0 * Λ 1 0 + a 0 1 * Λ 1 1
theorem sl2Conserved3_def : sl2Conserved3 = fun a Λ ↦ a 0 0 * Λ 1 0 + a 0 1 * Λ 1 1 := by rfl
@[simp, grind =] theorem sl2Conserved3_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Conserved3 a Λ = a 0 0 * Λ 1 0 + a 0 1 * Λ 1 1 := by rfl

/-- Fourth conserved quantity `C₄ = a_{10} Λ_{10} + a_{11} Λ_{11}`. -/
def sl2Conserved4 (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := a 1 0 * Λ 1 0 + a 1 1 * Λ 1 1
theorem sl2Conserved4_def : sl2Conserved4 = fun a Λ ↦ a 1 0 * Λ 1 0 + a 1 1 * Λ 1 1 := by rfl
@[simp, grind =] theorem sl2Conserved4_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Conserved4 a Λ = a 1 0 * Λ 1 0 + a 1 1 * Λ 1 1 := by rfl

/-- Fifth conserved quantity `C₅ = M * N` (the coordinate Hamiltonian). -/
def sl2Conserved5 (a Λ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := sl2AuxM a Λ * sl2AuxN a Λ
theorem sl2Conserved5_def : sl2Conserved5 = fun a Λ ↦ sl2AuxM a Λ * sl2AuxN a Λ := by rfl
@[simp, grind =] theorem sl2Conserved5_apply (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Conserved5 a Λ = sl2AuxM a Λ * sl2AuxN a Λ := by rfl

private lemma hasDerivAt_conserved_pair (x y u v : ℝ → ℝ) {M N t : ℝ}
    (hx : HasDerivAt x (y t * M) t) (hy : HasDerivAt y (x t * N) t)
    (hu : HasDerivAt u (-(v t * N)) t) (hv : HasDerivAt v (-(u t * M)) t) :
    (y t * M * u t + y t * (-(u t * M)) = 0) ∧ (x t * N * v t + x t * (-(v t * N)) = 0) ∧
      HasDerivAt (fun s ↦ x s * u s + y s * v s) 0 t := by
  refine ⟨by ring, by ring, ?_⟩
  convert (hx.mul hu).add (hy.mul hv) using 1; ring

/-- Pairwise cancellations and zero derivative for `C₁` along `sl2HamiltonianSystem`. -/
theorem hasDerivAt_sl2Conserved1_zero {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    (a t 0 1 * sl2AuxM (a t) (Λ t) * Λ t 0 0 + a t 0 1 * (-(Λ t 0 0 * sl2AuxM (a t) (Λ t))) = 0) ∧
    (a t 0 0 * sl2AuxN (a t) (Λ t) * Λ t 0 1 + a t 0 0 * (-(Λ t 0 1 * sl2AuxN (a t) (Λ t))) = 0) ∧
    HasDerivAt (fun s ↦ sl2Conserved1 (a s) (Λ s)) 0 t := by
  rcases ((sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h).1 t with ⟨ha00, ha01, _, _, hΛ00, hΛ01, _, _⟩
  exact hasDerivAt_conserved_pair (fun s ↦ a s 0 0) (fun s ↦ a s 0 1)
    (fun s ↦ Λ s 0 0) (fun s ↦ Λ s 0 1) ha00 ha01 hΛ00 hΛ01

/-- Pairwise cancellations and zero derivative for `C₂` along `sl2HamiltonianSystem`. -/
theorem hasDerivAt_sl2Conserved2_zero {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    (a t 1 1 * sl2AuxM (a t) (Λ t) * Λ t 0 0 + a t 1 1 * (-(Λ t 0 0 * sl2AuxM (a t) (Λ t))) = 0) ∧
    (a t 1 0 * sl2AuxN (a t) (Λ t) * Λ t 0 1 + a t 1 0 * (-(Λ t 0 1 * sl2AuxN (a t) (Λ t))) = 0) ∧
    HasDerivAt (fun s ↦ sl2Conserved2 (a s) (Λ s)) 0 t := by
  rcases ((sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h).1 t with ⟨_, _, ha10, ha11, hΛ00, hΛ01, _, _⟩
  exact hasDerivAt_conserved_pair (fun s ↦ a s 1 0) (fun s ↦ a s 1 1)
    (fun s ↦ Λ s 0 0) (fun s ↦ Λ s 0 1) ha10 ha11 hΛ00 hΛ01

/-- Pairwise cancellations and zero derivative for `C₃` along `sl2HamiltonianSystem`. -/
theorem hasDerivAt_sl2Conserved3_zero {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    (a t 0 1 * sl2AuxM (a t) (Λ t) * Λ t 1 0 + a t 0 1 * (-(Λ t 1 0 * sl2AuxM (a t) (Λ t))) = 0) ∧
    (a t 0 0 * sl2AuxN (a t) (Λ t) * Λ t 1 1 + a t 0 0 * (-(Λ t 1 1 * sl2AuxN (a t) (Λ t))) = 0) ∧
    HasDerivAt (fun s ↦ sl2Conserved3 (a s) (Λ s)) 0 t := by
  rcases ((sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h).1 t with ⟨ha00, ha01, _, _, _, _, hΛ10, hΛ11⟩
  exact hasDerivAt_conserved_pair (fun s ↦ a s 0 0) (fun s ↦ a s 0 1)
    (fun s ↦ Λ s 1 0) (fun s ↦ Λ s 1 1) ha00 ha01 hΛ10 hΛ11

/-- Pairwise cancellations and zero derivative for `C₄` along `sl2HamiltonianSystem`. -/
theorem hasDerivAt_sl2Conserved4_zero {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    (a t 1 1 * sl2AuxM (a t) (Λ t) * Λ t 1 0 + a t 1 1 * (-(Λ t 1 0 * sl2AuxM (a t) (Λ t))) = 0) ∧
    (a t 1 0 * sl2AuxN (a t) (Λ t) * Λ t 1 1 + a t 1 0 * (-(Λ t 1 1 * sl2AuxN (a t) (Λ t))) = 0) ∧
    HasDerivAt (fun s ↦ sl2Conserved4 (a s) (Λ s)) 0 t := by
  rcases ((sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h).1 t with ⟨_, _, ha10, ha11, _, _, hΛ10, hΛ11⟩
  exact hasDerivAt_conserved_pair (fun s ↦ a s 1 0) (fun s ↦ a s 1 1)
    (fun s ↦ Λ s 1 0) (fun s ↦ Λ s 1 1) ha10 ha11 hΛ10 hΛ11

/-- Exact ODEs for `M`, `N`, and zero derivative for `C₅ = M * N` along `sl2HamiltonianSystem`. -/
theorem hasDerivAt_sl2AuxM_sl2AuxN_and_conserved5 {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    HasDerivAt (fun s ↦ sl2AuxM (a s) (Λ s))
        ((a t 0 1 * Λ t 0 1 - a t 0 0 * Λ t 0 0 + a t 1 1 * Λ t 1 1 - a t 1 0 * Λ t 1 0) *
          sl2AuxM (a t) (Λ t)) t ∧
      HasDerivAt (fun s ↦ sl2AuxN (a s) (Λ s))
        (-((a t 0 1 * Λ t 0 1 - a t 0 0 * Λ t 0 0 + a t 1 1 * Λ t 1 1 - a t 1 0 * Λ t 1 0) *
          sl2AuxN (a t) (Λ t))) t ∧
      HasDerivAt (fun s ↦ sl2Conserved5 (a s) (Λ s)) 0 t := by
  rcases ((sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h).1 t with
    ⟨ha00, ha01, ha10, ha11, hΛ00, hΛ01, hΛ10, hΛ11⟩
  have hM : HasDerivAt (fun s ↦ sl2AuxM (a s) (Λ s))
      ((a t 0 1 * Λ t 0 1 - a t 0 0 * Λ t 0 0 + a t 1 1 * Λ t 1 1 - a t 1 0 * Λ t 1 0) *
        sl2AuxM (a t) (Λ t)) t := by
    convert (ha00.mul hΛ01).add (ha10.mul hΛ11) using 1; · funext s; rfl
    · simp only [sl2AuxM_apply]; ring
  have hN : HasDerivAt (fun s ↦ sl2AuxN (a s) (Λ s))
      (-((a t 0 1 * Λ t 0 1 - a t 0 0 * Λ t 0 0 + a t 1 1 * Λ t 1 1 - a t 1 0 * Λ t 1 0) *
        sl2AuxN (a t) (Λ t))) t := by
    convert (ha01.mul hΛ00).add (ha11.mul hΛ10) using 1; · funext s; rfl
    · simp only [sl2AuxN_apply]; ring
  refine ⟨hM, hN, ?_⟩
  convert hM.mul hN using 1
  · funext s; rfl
  · ring

/-- Conservation of `C₁` on all of `ℝ`. -/
theorem sl2Conserved1_eq_init {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    sl2Conserved1 (a t) (Λ t) = sl2Conserved1 a₀ Λ₀ := by
  rcases (sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h with ⟨_, ha0, hΛ0⟩
  simpa [ha0, hΛ0] using
    eq_at_zero_of_hasDerivAt_zero (fun s ↦ (hasDerivAt_sl2Conserved1_zero h s).2.2) t

/-- Conservation of `C₂` on all of `ℝ`. -/
theorem sl2Conserved2_eq_init {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    sl2Conserved2 (a t) (Λ t) = sl2Conserved2 a₀ Λ₀ := by
  rcases (sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h with ⟨_, ha0, hΛ0⟩
  simpa [ha0, hΛ0] using
    eq_at_zero_of_hasDerivAt_zero (fun s ↦ (hasDerivAt_sl2Conserved2_zero h s).2.2) t

/-- Conservation of `C₃` on all of `ℝ`. -/
theorem sl2Conserved3_eq_init {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    sl2Conserved3 (a t) (Λ t) = sl2Conserved3 a₀ Λ₀ := by
  rcases (sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h with ⟨_, ha0, hΛ0⟩
  simpa [ha0, hΛ0] using
    eq_at_zero_of_hasDerivAt_zero (fun s ↦ (hasDerivAt_sl2Conserved3_zero h s).2.2) t

/-- Conservation of `C₄` on all of `ℝ`. -/
theorem sl2Conserved4_eq_init {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    sl2Conserved4 (a t) (Λ t) = sl2Conserved4 a₀ Λ₀ := by
  rcases (sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h with ⟨_, ha0, hΛ0⟩
  simpa [ha0, hΛ0] using
    eq_at_zero_of_hasDerivAt_zero (fun s ↦ (hasDerivAt_sl2Conserved4_zero h s).2.2) t

/-- Conservation of `C₅ = M * N` on all of `ℝ`. -/
theorem sl2Conserved5_eq_init {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : sl2HamiltonianSystem a Λ a₀ Λ₀) (t : ℝ) :
    sl2Conserved5 (a t) (Λ t) = sl2Conserved5 a₀ Λ₀ := by
  rcases (sl2HamiltonianSystem_iff a Λ a₀ Λ₀).mp h with ⟨_, ha0, hΛ0⟩
  simpa [ha0, hΛ0] using eq_at_zero_of_hasDerivAt_zero
    (fun s ↦ (hasDerivAt_sl2AuxM_sl2AuxN_and_conserved5 h s).2.2) t

/-! ## 3. Momentum inversion `\eqref{eq:momenta}` and decoupled ODE `\eqref{eq:systSL}` -/

/-- The `4 × 4` block-diagonal linear-system matrix mapping `(Λ_{00}, Λ_{01}, Λ_{10}, Λ_{11})`
to `(C₁, C₂, C₃, C₄)`. -/
def sl2ConservedMatrix (a : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![a 0 0, a 0 1, 0, 0], ![a 1 0, a 1 1, 0, 0],
    ![0, 0, a 0 0, a 0 1], ![0, 0, a 1 0, a 1 1]]

theorem sl2ConservedMatrix_def (a : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2ConservedMatrix a = Matrix.of ![![a 0 0, a 0 1, 0, 0], ![a 1 0, a 1 1, 0, 0],
      ![0, 0, a 0 0, a 0 1], ![0, 0, a 1 0, a 1 1]] := by rfl

/-- Action of `sl2ConservedMatrix a` on `![Λ 0 0, Λ 0 1, Λ 1 0, Λ 1 1]` gives
`(C₁, C₂, C₃, C₄)`. -/
theorem sl2ConservedMatrix_mulVec (a Λ : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2ConservedMatrix a *ᵥ ![Λ 0 0, Λ 0 1, Λ 1 0, Λ 1 1] =
      ![sl2Conserved1 a Λ, sl2Conserved2 a Λ, sl2Conserved3 a Λ, sl2Conserved4 a Λ] := by
  ext i; rw [sl2ConservedMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp

/-- Explicit momentum reconstruction `\eqref{eq:momenta}` from constants `C₁..C₄` and `a`. -/
def sl2ReconstructMomenta (C₁ C₂ C₃ C₄ : ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![C₁ * a 1 1 - C₂ * a 0 1, -C₁ * a 1 0 + C₂ * a 0 0],
    ![C₃ * a 1 1 - C₄ * a 0 1, -C₃ * a 1 0 + C₄ * a 0 0]]

theorem sl2ReconstructMomenta_def (C₁ C₂ C₃ C₄ : ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2ReconstructMomenta C₁ C₂ C₃ C₄ a =
      Matrix.of ![![C₁ * a 1 1 - C₂ * a 0 1, -C₁ * a 1 0 + C₂ * a 0 0],
        ![C₃ * a 1 1 - C₄ * a 0 1, -C₃ * a 1 0 + C₄ * a 0 0]] := by rfl

/-- Evaluating `sl2Conserved{1..4}` on `sl2ReconstructMomenta` recovers `(C₁..C₄)` when
`a.det = 1`. -/
theorem sl2Conserved_sl2ReconstructMomenta_of_det_eq_one {C₁ C₂ C₃ C₄ : ℝ}
    {a : Matrix (Fin 2) (Fin 2) ℝ} (hdet : a.det = 1) :
    sl2Conserved1 a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) = C₁ ∧
      sl2Conserved2 a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) = C₂ ∧
      sl2Conserved3 a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) = C₃ ∧
      sl2Conserved4 a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) = C₄ := by
  rw [Matrix.det_fin_two] at hdet; rw [sl2ReconstructMomenta_def]
  exact ⟨by rw [sl2Conserved1_apply, mat2_00, mat2_01]; linear_combination C₁ * hdet,
    by rw [sl2Conserved2_apply, mat2_00, mat2_01]; linear_combination C₂ * hdet,
    by rw [sl2Conserved3_apply, mat2_10, mat2_11]; linear_combination C₃ * hdet,
    by rw [sl2Conserved4_apply, mat2_10, mat2_11]; linear_combination C₄ * hdet⟩

/-- Momentum inversion `\eqref{eq:momenta}` on `det a = 1`. -/
theorem eq_sl2ReconstructMomenta_of_det_eq_one {C₁ C₂ C₃ C₄ : ℝ}
    {a Λ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : a.det = 1)
    (h1 : sl2Conserved1 a Λ = C₁) (h2 : sl2Conserved2 a Λ = C₂)
    (h3 : sl2Conserved3 a Λ = C₃) (h4 : sl2Conserved4 a Λ = C₄) :
    Λ = sl2ReconstructMomenta C₁ C₂ C₃ C₄ a := by
  rw [Matrix.det_fin_two] at hdet
  simp only [sl2Conserved1_apply, sl2Conserved2_apply, sl2Conserved3_apply,
    sl2Conserved4_apply] at h1 h2 h3 h4
  ext i j; rw [sl2ReconstructMomenta_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [mat2_00]; linear_combination -(Λ 0 0) * hdet + a 1 1 * h1 - a 0 1 * h2
  · rw [mat2_01]; linear_combination -(Λ 0 1) * hdet - a 1 0 * h1 + a 0 0 * h2
  · rw [mat2_10]; linear_combination -(Λ 1 0) * hdet + a 1 1 * h3 - a 0 1 * h4
  · rw [mat2_11]; linear_combination -(Λ 1 1) * hdet - a 1 0 * h3 + a 0 0 * h4

/-- Equivalence form of momentum inversion on `det a = 1`. -/
theorem sl2Conserved_iff_eq_sl2ReconstructMomenta {C₁ C₂ C₃ C₄ : ℝ}
    {a Λ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : a.det = 1) :
    (sl2Conserved1 a Λ = C₁ ∧ sl2Conserved2 a Λ = C₂ ∧
      sl2Conserved3 a Λ = C₃ ∧ sl2Conserved4 a Λ = C₄) ↔
      Λ = sl2ReconstructMomenta C₁ C₂ C₃ C₄ a :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ eq_sl2ReconstructMomenta_of_det_eq_one hdet h1 h2 h3 h4,
    fun hΛ ↦ hΛ ▸ sl2Conserved_sl2ReconstructMomenta_of_det_eq_one hdet⟩

/-- Explicit expressions for `M` and `N` after substituting `\eqref{eq:momenta}`. -/
theorem sl2AuxM_and_sl2AuxN_sl2ReconstructMomenta (C₁ C₂ C₃ C₄ : ℝ)
    (a : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2AuxM a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) =
        (C₄ - C₁) * a 0 0 * a 1 0 + C₂ * a 0 0 ^ 2 - C₃ * a 1 0 ^ 2 ∧
      sl2AuxN a (sl2ReconstructMomenta C₁ C₂ C₃ C₄ a) =
        (C₁ - C₄) * a 0 1 * a 1 1 - C₂ * a 0 1 ^ 2 + C₃ * a 1 1 ^ 2 := by
  rw [sl2ReconstructMomenta_def]
  exact ⟨by rw [sl2AuxM_apply, mat2_01, mat2_11]; ring,
    by rw [sl2AuxN_apply, mat2_00, mat2_10]; ring⟩

/-- The decoupled 4-equation ODE system `\eqref{eq:systSL}` on `SL(2, ℝ)` trajectories. -/
def sl2DecoupledSystem (C₁ C₂ C₃ C₄ : ℝ) (a : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ a s 0 0)
      (a t 0 1 * ((C₄ - C₁) * a t 0 0 * a t 1 0 + C₂ * a t 0 0 ^ 2 - C₃ * a t 1 0 ^ 2)) t ∧
    HasDerivAt (fun s ↦ a s 0 1)
      (a t 0 0 * ((C₁ - C₄) * a t 0 1 * a t 1 1 - C₂ * a t 0 1 ^ 2 + C₃ * a t 1 1 ^ 2)) t ∧
    HasDerivAt (fun s ↦ a s 1 0)
      (a t 1 1 * ((C₄ - C₁) * a t 0 0 * a t 1 0 + C₂ * a t 0 0 ^ 2 - C₃ * a t 1 0 ^ 2)) t ∧
    HasDerivAt (fun s ↦ a s 1 1)
      (a t 1 0 * ((C₁ - C₄) * a t 0 1 * a t 1 1 - C₂ * a t 0 1 ^ 2 + C₃ * a t 1 1 ^ 2)) t

theorem sl2DecoupledSystem_iff (C₁ C₂ C₃ C₄ : ℝ) (a : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    sl2DecoupledSystem C₁ C₂ C₃ C₄ a ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ a s 0 0)
          (a t 0 1 * ((C₄ - C₁) * a t 0 0 * a t 1 0 + C₂ * a t 0 0 ^ 2 - C₃ * a t 1 0 ^ 2)) t ∧
        HasDerivAt (fun s ↦ a s 0 1)
          (a t 0 0 * ((C₁ - C₄) * a t 0 1 * a t 1 1 - C₂ * a t 0 1 ^ 2 + C₃ * a t 1 1 ^ 2)) t ∧
        HasDerivAt (fun s ↦ a s 1 0)
          (a t 1 1 * ((C₄ - C₁) * a t 0 0 * a t 1 0 + C₂ * a t 0 0 ^ 2 - C₃ * a t 1 0 ^ 2)) t ∧
        HasDerivAt (fun s ↦ a s 1 1)
          (a t 1 0 *
            ((C₁ - C₄) * a t 0 1 * a t 1 1 - C₂ * a t 0 1 ^ 2 + C₃ * a t 1 1 ^ 2)) t := by
  rfl

/-- Determinant conservation along `sl2HamiltonianSystem` starting at `A₀ ∈ SL(2, ℝ)`. -/
theorem det_eq_one_of_sl2HamiltonianSystem {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : SpecialLinearGroup (Fin 2) ℝ} {Λ₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : sl2HamiltonianSystem a Λ A₀.1 Λ₀) (t : ℝ) : (a t).det = 1 := by
  rcases (sl2HamiltonianSystem_iff a Λ A₀.1 Λ₀).mp h with ⟨hode, ha0, _⟩
  have hdet0 : ∀ s : ℝ, HasDerivAt (fun r ↦ (a r).det) 0 s := fun s ↦ by
    rcases hode s with ⟨ha00, ha01, ha10, ha11, _, _, _, _⟩
    convert (ha00.mul ha11).sub (ha01.mul ha10) using 1
    · funext r; exact Matrix.det_fin_two (a r)
    · ring
  exact (eq_at_zero_of_hasDerivAt_zero hdet0 t).trans (ha0 ▸ A₀.2)

/-- Determinant conservation along `sl2DecoupledSystem` whenever `(a 0).det = 1`. -/
theorem det_eq_one_of_sl2DecoupledSystem {C₁ C₂ C₃ C₄ : ℝ}
    {a : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h : sl2DecoupledSystem C₁ C₂ C₃ C₄ a)
    (hdet0 : (a 0).det = 1) (t : ℝ) : (a t).det = 1 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ (a r).det) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ C₂ C₃ C₄ a).mp h s with ⟨ha00, ha01, ha10, ha11⟩
    convert (ha00.mul ha11).sub (ha01.mul ha10) using 1
    · funext r; exact Matrix.det_fin_two (a r)
    · ring
  exact (eq_at_zero_of_hasDerivAt_zero hd t).trans hdet0

/-- **Decoupling theorem**: every solution of `sl2HamiltonianSystem` starting in `SL(2, ℝ)` solves
`sl2DecoupledSystem` with the initial conserved constants. -/
theorem sl2DecoupledSystem_of_sl2HamiltonianSystem {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : SpecialLinearGroup (Fin 2) ℝ} {Λ₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : sl2HamiltonianSystem a Λ A₀.1 Λ₀) :
    sl2DecoupledSystem (sl2Conserved1 A₀.1 Λ₀) (sl2Conserved2 A₀.1 Λ₀)
      (sl2Conserved3 A₀.1 Λ₀) (sl2Conserved4 A₀.1 Λ₀) a := by
  rw [sl2DecoupledSystem_iff]; intro t
  have hΛt := eq_sl2ReconstructMomenta_of_det_eq_one (det_eq_one_of_sl2HamiltonianSystem h t)
    (sl2Conserved1_eq_init h t) (sl2Conserved2_eq_init h t)
    (sl2Conserved3_eq_init h t) (sl2Conserved4_eq_init h t)
  rcases sl2AuxM_and_sl2AuxN_sl2ReconstructMomenta (sl2Conserved1 A₀.1 Λ₀)
    (sl2Conserved2 A₀.1 Λ₀) (sl2Conserved3 A₀.1 Λ₀) (sl2Conserved4 A₀.1 Λ₀) (a t) with ⟨hM, hN⟩
  rcases ((sl2HamiltonianSystem_iff a Λ A₀.1 Λ₀).mp h).1 t with
    ⟨ha00, ha01, ha10, ha11, _, _, _, _⟩
  rw [hΛt, hM] at ha00 ha10; rw [hΛt, hN] at ha01 ha11
  exact ⟨ha00, ha01, ha10, ha11⟩

/-- **Converse lifting theorem**: given a solution `a` of `sl2DecoupledSystem C₁ C₂ C₃ C₄ a`,
setting `Λ t := sl2ReconstructMomenta C₁ C₂ C₃ C₄ (a t)` produces a solution of
`sl2HamiltonianSystem` (and hence of `coordHamiltonianSystem 2 ∅`). -/
theorem sl2HamiltonianSystem_of_sl2DecoupledSystem {C₁ C₂ C₃ C₄ : ℝ}
    {a : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h : sl2DecoupledSystem C₁ C₂ C₃ C₄ a) :
    let Λ := fun t ↦ sl2ReconstructMomenta C₁ C₂ C₃ C₄ (a t)
    sl2HamiltonianSystem a Λ (a 0) (Λ 0) := by
  intro Λ; rw [sl2HamiltonianSystem_iff]; refine ⟨fun t ↦ ?_, rfl, rfl⟩
  rcases (sl2DecoupledSystem_iff C₁ C₂ C₃ C₄ a).mp h t with ⟨ha00, ha01, ha10, ha11⟩
  rcases sl2AuxM_and_sl2AuxN_sl2ReconstructMomenta C₁ C₂ C₃ C₄ (a t) with ⟨hM, hN⟩
  refine ⟨hM.symm ▸ ha00, hN.symm ▸ ha01, hM.symm ▸ ha10, hN.symm ▸ ha11, ?_, ?_, ?_, ?_⟩
  · convert (ha11.const_mul C₁).sub (ha01.const_mul C₂) using 1
    · funext s; exact mat2_00 _ _ _ _
    · dsimp only [Λ]; rw [hN, sl2ReconstructMomenta_def, mat2_01]; ring
  · convert (ha10.const_mul (-C₁)).add (ha00.const_mul C₂) using 1
    · funext s; exact mat2_01 _ _ _ _
    · dsimp only [Λ]; rw [hM, sl2ReconstructMomenta_def, mat2_00]; ring
  · convert (ha11.const_mul C₃).sub (ha01.const_mul C₄) using 1
    · funext s; exact mat2_10 _ _ _ _
    · dsimp only [Λ]; rw [hN, sl2ReconstructMomenta_def, mat2_11]; ring
  · convert (ha10.const_mul (-C₃)).add (ha00.const_mul C₄) using 1
    · funext s; exact mat2_11 _ _ _ _
    · dsimp only [Λ]; rw [hM, sl2ReconstructMomenta_def, mat2_10]; ring

/-! ## 4. Hyperbolic and trigonometric explicit families and horizontality -/

/-- Hyperbolic one-parameter family `t ↦ ((cosh (C t), sinh (C t)), (sinh (C t), cosh (C t)))`
in `SL(2, ℝ)` corresponding to `C₁ = C₄`, `C₂ = C₃ = C`. -/
noncomputable def sl2HyperbolicCurve (C : ℝ) (t : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cosh (C * t), Real.sinh (C * t)], ![Real.sinh (C * t), Real.cosh (C * t)]],
    by rw [Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
       linear_combination Real.cosh_sq_sub_sinh_sq (C * t)⟩

theorem sl2HyperbolicCurve_coe (C t : ℝ) :
    (sl2HyperbolicCurve C t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cosh (C * t), Real.sinh (C * t)],
        ![Real.sinh (C * t), Real.cosh (C * t)]] := by rfl

/-- Trigonometric one-parameter family `t ↦ ((cos (C t), -sin (C t)), (sin (C t), cos (C t)))`
in `SL(2, ℝ)` corresponding to `C₁ = C₄`, `C₂ = -C₃ = C`. -/
noncomputable def sl2TrigCurve (C : ℝ) (t : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cos (C * t), -Real.sin (C * t)], ![Real.sin (C * t), Real.cos (C * t)]],
    by rw [Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
       linear_combination Real.sin_sq_add_cos_sq (C * t)⟩

theorem sl2TrigCurve_coe (C t : ℝ) :
    (sl2TrigCurve C t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos (C * t), -Real.sin (C * t)],
        ![Real.sin (C * t), Real.cos (C * t)]] := by rfl

/-- Initial value of `sl2HyperbolicCurve C` at `t = 0` is `1 ∈ SL(2, ℝ)`. -/
@[simp] theorem sl2HyperbolicCurve_zero (C : ℝ) : sl2HyperbolicCurve C 0 = 1 := by
  apply Subtype.ext; ext i j
  rw [sl2HyperbolicCurve_coe, SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp

/-- Initial value of `sl2TrigCurve C` at `t = 0` is `1 ∈ SL(2, ℝ)`. -/
@[simp] theorem sl2TrigCurve_zero (C : ℝ) : sl2TrigCurve C 0 = 1 := by
  apply Subtype.ext; ext i j
  rw [sl2TrigCurve_coe, SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp

/-- For `C ≠ 0`, `sl2HyperbolicCurve C` is non-constant. -/
theorem sl2HyperbolicCurve_nontrivial {C : ℝ} (hC : C ≠ 0) :
    ∃ t : ℝ, sl2HyperbolicCurve C t ≠ 1 := by
  refine ⟨C⁻¹, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [sl2HyperbolicCurve_coe, SpecialLinearGroup.coe_one, mat2_01,
    Matrix.one_apply_ne Fin.zero_ne_one, mul_inv_cancel₀ hC] at h01
  exact (Real.sinh_pos_iff.mpr zero_lt_one).ne' h01

/-- For `C ≠ 0`, `sl2TrigCurve C` is non-constant. -/
theorem sl2TrigCurve_nontrivial {C : ℝ} (hC : C ≠ 0) :
    ∃ t : ℝ, sl2TrigCurve C t ≠ 1 := by
  refine ⟨(Real.pi / 2) / C, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun (congrArg Subtype.val h) 1) 0
  rw [sl2TrigCurve_coe, SpecialLinearGroup.coe_one, mat2_10,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_div_cancel₀ _ hC,
    Real.sin_pi_div_two] at h10
  norm_num at h10

private lemma hasDerivAt_comp_const_mul {f : ℝ → ℝ} {f' : ℝ} (C t : ℝ)
    (hf : HasDerivAt f f' (C * t)) : HasDerivAt (fun s ↦ f (C * s)) (C * f') t := by
  convert hf.comp t ((hasDerivAt_id t).const_mul C) using 1
  · funext s; rfl
  · ring

private lemma hasDerivAt_cosh_mul (C t : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (C * s)) (C * Real.sinh (C * t)) t :=
  hasDerivAt_comp_const_mul C t (Real.hasDerivAt_cosh (C * t))

private lemma hasDerivAt_sinh_mul (C t : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (C * s)) (C * Real.cosh (C * t)) t :=
  hasDerivAt_comp_const_mul C t (Real.hasDerivAt_sinh (C * t))

private lemma hasDerivAt_cos_mul (C t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (C * s)) (-(C * Real.sin (C * t))) t := by
  convert hasDerivAt_comp_const_mul C t (Real.hasDerivAt_cos (C * t)) using 1; ring

private lemma hasDerivAt_sin_mul (C t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (C * s)) (C * Real.cos (C * t)) t :=
  hasDerivAt_comp_const_mul C t (Real.hasDerivAt_sin (C * t))

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  hasDerivAt_comp_const_mul c t (Real.hasDerivAt_exp (c * t))

/-- `sl2HyperbolicCurve C` satisfies both the specialized `C₂ = C₃ = C` ODE system and
`sl2DecoupledSystem C₁ C C C₁` for every `C₁ C : ℝ`. -/
theorem sl2HyperbolicCurve_decoupled (C₁ C : ℝ) :
    let a := fun t ↦ (sl2HyperbolicCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ t : ℝ,
      HasDerivAt (fun s ↦ a s 0 0) (C * a t 0 1 * (a t 0 0 ^ 2 - a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 0 1) (-C * a t 0 0 * (a t 0 1 ^ 2 - a t 1 1 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 0) (C * a t 1 1 * (a t 0 0 ^ 2 - a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 1) (-C * a t 1 0 * (a t 0 1 ^ 2 - a t 1 1 ^ 2)) t) ∧
    sl2DecoupledSystem C₁ C C C₁ a := by
  intro a
  have hspec : ∀ t : ℝ,
      HasDerivAt (fun s ↦ a s 0 0) (C * a t 0 1 * (a t 0 0 ^ 2 - a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 0 1) (-C * a t 0 0 * (a t 0 1 ^ 2 - a t 1 1 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 0) (C * a t 1 1 * (a t 0 0 ^ 2 - a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 1) (-C * a t 1 0 * (a t 0 1 ^ 2 - a t 1 1 ^ 2)) t := fun t ↦ by
    have hcs := Real.cosh_sq_sub_sinh_sq (C * t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_cosh_mul C t using 1; · funext s; exact mat2_00 _ _ _ _
      · dsimp only [a]; rw [sl2HyperbolicCurve_coe, mat2_00, mat2_01, mat2_10]
        linear_combination C * Real.sinh (C * t) * hcs
    · convert hasDerivAt_sinh_mul C t using 1; · funext s; exact mat2_01 _ _ _ _
      · dsimp only [a]; rw [sl2HyperbolicCurve_coe, mat2_00, mat2_01, mat2_11]
        linear_combination C * Real.cosh (C * t) * hcs
    · convert hasDerivAt_sinh_mul C t using 1; · funext s; exact mat2_10 _ _ _ _
      · dsimp only [a]; rw [sl2HyperbolicCurve_coe, mat2_00, mat2_10, mat2_11]
        linear_combination C * Real.cosh (C * t) * hcs
    · convert hasDerivAt_cosh_mul C t using 1; · funext s; exact mat2_11 _ _ _ _
      · dsimp only [a]; rw [sl2HyperbolicCurve_coe, mat2_01, mat2_10, mat2_11]
        linear_combination C * Real.sinh (C * t) * hcs
  refine ⟨hspec, (sl2DecoupledSystem_iff C₁ C C C₁ a).mpr fun t ↦ ?_⟩
  exact ⟨by convert (hspec t).1 using 1; ring, by convert (hspec t).2.1 using 1; ring,
    by convert (hspec t).2.2.1 using 1; ring, by convert (hspec t).2.2.2 using 1; ring⟩

/-- `sl2HyperbolicCurve C` with reconstructed momentum solves `sl2HamiltonianSystem` and
`coordHamiltonianSystem 2 ∅`. -/
theorem sl2HyperbolicCurve_hamiltonian (C₁ C : ℝ) :
    let a := fun t ↦ (sl2HyperbolicCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    let Λ := fun t ↦ sl2ReconstructMomenta C₁ C C C₁ (a t)
    sl2HamiltonianSystem a Λ (a 0) (Λ 0) ∧ coordHamiltonianSystem 2 ∅ a Λ (a 0) (Λ 0) := by
  intro a Λ
  have hsys := sl2HamiltonianSystem_of_sl2DecoupledSystem (sl2HyperbolicCurve_decoupled C₁ C).2
  exact ⟨hsys, (coordHamiltonianSystem_two_empty_iff a Λ (a 0) (Λ 0)).mpr hsys⟩

/-- `sl2TrigCurve C` satisfies both the specialized `C₂ = -C₃ = C` ODE system and
`sl2DecoupledSystem C₁ C (-C) C₁` for every `C₁ C : ℝ`. -/
theorem sl2TrigCurve_decoupled (C₁ C : ℝ) :
    let a := fun t ↦ (sl2TrigCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ t : ℝ,
      HasDerivAt (fun s ↦ a s 0 0) (C * a t 0 1 * (a t 0 0 ^ 2 + a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 0 1) (-C * a t 0 0 * (a t 0 1 ^ 2 + a t 1 1 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 0) (C * a t 1 1 * (a t 0 0 ^ 2 + a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 1) (-C * a t 1 0 * (a t 0 1 ^ 2 + a t 1 1 ^ 2)) t) ∧
    sl2DecoupledSystem C₁ C (-C) C₁ a := by
  intro a
  have hspec : ∀ t : ℝ,
      HasDerivAt (fun s ↦ a s 0 0) (C * a t 0 1 * (a t 0 0 ^ 2 + a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 0 1) (-C * a t 0 0 * (a t 0 1 ^ 2 + a t 1 1 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 0) (C * a t 1 1 * (a t 0 0 ^ 2 + a t 1 0 ^ 2)) t ∧
      HasDerivAt (fun s ↦ a s 1 1) (-C * a t 1 0 * (a t 0 1 ^ 2 + a t 1 1 ^ 2)) t := fun t ↦ by
    have hsc := Real.sin_sq_add_cos_sq (C * t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_cos_mul C t using 1; · funext s; exact mat2_00 _ _ _ _
      · dsimp only [a]; rw [sl2TrigCurve_coe, mat2_00, mat2_01, mat2_10]
        linear_combination -C * Real.sin (C * t) * hsc
    · convert (hasDerivAt_sin_mul C t).neg using 1; · funext s; exact mat2_01 _ _ _ _
      · dsimp only [a]; rw [sl2TrigCurve_coe, mat2_00, mat2_01, mat2_11]
        linear_combination -C * Real.cos (C * t) * hsc
    · convert hasDerivAt_sin_mul C t using 1; · funext s; exact mat2_10 _ _ _ _
      · dsimp only [a]; rw [sl2TrigCurve_coe, mat2_00, mat2_10, mat2_11]
        linear_combination C * Real.cos (C * t) * hsc
    · convert hasDerivAt_cos_mul C t using 1; · funext s; exact mat2_11 _ _ _ _
      · dsimp only [a]; rw [sl2TrigCurve_coe, mat2_01, mat2_10, mat2_11]
        linear_combination -C * Real.sin (C * t) * hsc
  refine ⟨hspec, (sl2DecoupledSystem_iff C₁ C (-C) C₁ a).mpr fun t ↦ ?_⟩
  exact ⟨by convert (hspec t).1 using 1; ring, by convert (hspec t).2.1 using 1; ring,
    by convert (hspec t).2.2.1 using 1; ring, by convert (hspec t).2.2.2 using 1; ring⟩

/-- `sl2TrigCurve C` with reconstructed momentum solves `sl2HamiltonianSystem` and
`coordHamiltonianSystem 2 ∅`. -/
theorem sl2TrigCurve_hamiltonian (C₁ C : ℝ) :
    let a := fun t ↦ (sl2TrigCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    let Λ := fun t ↦ sl2ReconstructMomenta C₁ C (-C) C₁ (a t)
    sl2HamiltonianSystem a Λ (a 0) (Λ 0) ∧ coordHamiltonianSystem 2 ∅ a Λ (a 0) (Λ 0) := by
  intro a Λ
  have hsys := sl2HamiltonianSystem_of_sl2DecoupledSystem (sl2TrigCurve_decoupled C₁ C).2
  exact ⟨hsys, (coordHamiltonianSystem_two_empty_iff a Λ (a 0) (Λ 0)).mpr hsys⟩

private lemma mat2_eq_sum_single (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = M 0 0 • Matrix.single 0 0 1 + M 0 1 • Matrix.single 0 1 1 +
      (M 1 0 • Matrix.single 1 0 1 + M 1 1 • Matrix.single 1 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sl2_isHorizontal_of_deriv {γ : ℝ → SpecialLinearGroup (Fin 2) ℝ} {X : sl (Fin 2) ℝ}
    (hX : X ∈ subspaceCI 2 (by decide) ∅)
    (hc : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ) i j))
    (hd : ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ) i j)
        (((γ t : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ)) i j) t) :
    Manifold.IsHorizontalCurve 𝓘(ℝ, Model (Fin 2) ℝ) (slDistribution 2 (by decide) ∅) γ := by
  have hfun : (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ)) = fun s ↦
      (γ s : Matrix (Fin 2) (Fin 2) ℝ) 0 0 • Matrix.single 0 0 1 +
      (γ s : Matrix (Fin 2) (Fin 2) ℝ) 0 1 • Matrix.single 0 1 1 +
      ((γ s : Matrix (Fin 2) (Fin 2) ℝ) 1 0 • Matrix.single 1 0 1 +
      (γ s : Matrix (Fin 2) (Fin 2) ℝ) 1 1 • Matrix.single 1 1 1) :=
    funext fun s ↦ mat2_eq_sum_single _
  have hcont : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hfun]
    exact ((((hc 0 0).smul contDiff_const).add ((hc 0 1).smul contDiff_const)).add
      (((hc 1 0).smul contDiff_const).add ((hc 1 1).smul contDiff_const))).contMDiff
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin 2) ℝ) ∞ γ :=
    ((isSmoothEmbedding_subtypeVal (n := Fin 2) (𝕜 := ℝ)).of_le
      (show (∞ : ℕ∞ω) ≤ ω by simp)).contMDiff_iff_comp.mpr hcont
  rw [Manifold.isHorizontalCurve_iff]; intro t
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin 2) ℝ) γ t 1 =
      mulInvariantVectorField ((groupLieAlgebraEquivSl 2).symm X) (γ t) := by
    apply (isSmoothEmbedding_subtypeVal (n := Fin 2) (𝕜 := ℝ)).1.mfderiv_injective (by simp) (γ t)
    apply (NormedSpace.fromTangentSpace ((γ t : Matrix (Fin 2) (Fin 2) ℝ))).injective
    have hval_diff : MDifferentiableAt 𝓘(ℝ, Model (Fin 2) ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (fun A : SpecialLinearGroup (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) (γ t) :=
      ((contMDiff_subtypeVal (n := Fin 2) (𝕜 := ℝ) (k := ∞)).mdifferentiable
        (by simp)).mdifferentiableAt
    have hcomp : mfderiv 𝓘(ℝ, Model (Fin 2) ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (fun A : SpecialLinearGroup (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin 2) ℝ) γ t 1) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          ((fun A : SpecialLinearGroup (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) ∘ γ) t 1 := by
      rw [mfderiv_comp t hval_diff (hγ_smooth.mdifferentiable (by simp)).mdifferentiableAt,
        ContinuousLinearMap.comp_apply]
    rw [hcomp, coe_mfderiv_subtypeVal_mulInvariantVectorField, LieEquiv.apply_symm_apply]
    change NormedSpace.fromTangentSpace ((γ t : Matrix (Fin 2) (Fin 2) ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ)) t 1) = _
    rw [mfderiv_eq_fderiv]
    have hderiv : HasDerivAt (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ))
        ((γ t : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ)) t := by
      rw [hfun, mat2_eq_sum_single ((γ t : Matrix (Fin 2) (Fin 2) ℝ) * _)]
      exact (((hd t 0 0).smul_const _).add ((hd t 0 1).smul_const _)).add
        (((hd t 1 0).smul_const _).add ((hd t 1 1).smul_const _))
    change fderiv ℝ (fun s ↦ (γ s : Matrix (Fin 2) (Fin 2) ℝ)) t 1 = _
    rw [hderiv.hasFDerivAt.fderiv]; simp
  rw [hvel, slDistribution_def, TauCeti.mem_mulInvariantDistribution]
  exact ⟨(groupLieAlgebraEquivSl 2).symm X,
    (mem_slDistributionSubspace_iff (by decide) ∅ _).mpr (by simpa using hX), rfl⟩

/-- Every hyperbolic solution `sl2HyperbolicCurve C` is horizontal for
`slDistribution 2 (by decide) ∅`, with velocity `C • slVecFieldX 2 0`. -/
theorem sl2HyperbolicCurve_isHorizontalCurve (C : ℝ) :
    Manifold.IsHorizontalCurve 𝓘(ℝ, Model (Fin 2) ℝ)
      (slDistribution 2 (by decide) ∅) (sl2HyperbolicCurve C) := by
  let X : sl (Fin 2) ℝ := C • vecX (n := 2) ⟨0, by decide⟩
  have hXval : (X : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, C], ![C, 0]] := by
    ext i j
    simp only [X, SetLike.val_smul, sl2_eigenvectors_eq.2.1, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hmul : ContDiff ℝ ∞ (fun s : ℝ ↦ C * s) := contDiff_const.mul contDiff_id
  refine sl2_isHorizontal_of_deriv (X := X) (Submodule.smul_mem _ C (by
    rw [subspaceCI_def]
    exact Submodule.subset_span ⟨.inl ⟨0, by decide⟩, familyCI_inl (by decide) ∅ ⟨0, by decide⟩⟩))
    (fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact hmul.cosh
      · exact hmul.sinh
      · exact hmul.sinh
      · exact hmul.cosh)
    (fun s i j ↦ by
      rw [hXval]; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, sl2HyperbolicCurve_coe, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
          zero_add, add_zero]
      · convert hasDerivAt_cosh_mul C s using 1; ring
      · convert hasDerivAt_sinh_mul C s using 1; ring
      · convert hasDerivAt_sinh_mul C s using 1; ring
      · convert hasDerivAt_cosh_mul C s using 1; ring)

/-- Every trigonometric solution `sl2TrigCurve C` is horizontal for
`slDistribution 2 (by decide) ∅`, with velocity `(-C) • slVecFieldY 2 0`. -/
theorem sl2TrigCurve_isHorizontalCurve (C : ℝ) :
    Manifold.IsHorizontalCurve 𝓘(ℝ, Model (Fin 2) ℝ)
      (slDistribution 2 (by decide) ∅) (sl2TrigCurve C) := by
  let Y : sl (Fin 2) ℝ := (-C) • vecY (n := 2) ⟨0, by decide⟩
  have hYval : (Y : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, -C], ![C, 0]] := by
    ext i j
    simp only [Y, SetLike.val_smul, sl2_eigenvectors_eq.2.2, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hmul : ContDiff ℝ ∞ (fun s : ℝ ↦ C * s) := contDiff_const.mul contDiff_id
  refine sl2_isHorizontal_of_deriv (X := Y) (Submodule.smul_mem _ (-C) (by
    rw [subspaceCI_def]
    exact Submodule.subset_span
      ⟨.inr (.inl ⟨0, by decide⟩), familyCI_inr_inl (by decide) ∅ ⟨0, by decide⟩⟩))
    (fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact hmul.cos
      · exact hmul.sin.neg
      · exact hmul.sin
      · exact hmul.cos)
    (fun s i j ↦ by
      rw [hYval]; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, sl2TrigCurve_coe, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
          zero_add, add_zero]
      · convert hasDerivAt_cos_mul C s using 1; ring
      · convert (hasDerivAt_sin_mul C s).neg using 1; ring
      · convert hasDerivAt_sin_mul C s using 1; ring
      · convert hasDerivAt_cos_mul C s using 1; ring)

/-! ## 5. Constant-solution uniqueness (`C₂ = C₃ = 0`) and line-667 erratum witness -/

/-- When `C₂ = C₃ = 0` and `a 0 = 1`, the only solution of `sl2DecoupledSystem C₁ 0 0 C₄ a` is
the constant identity matrix `a t = 1` for all `t : ℝ`. -/
theorem eq_one_of_sl2DecoupledSystem_zero {C₁ C₄ : ℝ} {a : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : sl2DecoupledSystem C₁ 0 0 C₄ a) (ha0 : a 0 = 1) (t : ℝ) : a t = 1 := by
  set C : ℝ := C₄ - C₁
  have hdiag : ∀ s : ℝ, HasDerivAt (fun r ↦ a r 0 0 * a r 1 1) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨ha00, _, _, ha11⟩
    convert ha00.mul ha11 using 1; ring
  have hoff : ∀ s : ℝ, HasDerivAt (fun r ↦ a r 0 1 * a r 1 0) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨_, ha01, ha10, _⟩
    convert ha01.mul ha10 using 1; ring
  have hprod_diag : ∀ s : ℝ, a s 0 0 * a s 1 1 = 1 := fun s ↦ by
    simpa [ha0] using eq_at_zero_of_hasDerivAt_zero hdiag s
  have hprod_off : ∀ s : ℝ, a s 0 1 * a s 1 0 = 0 := fun s ↦ by
    simpa [ha0] using eq_at_zero_of_hasDerivAt_zero hoff s
  have h00_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ a r 0 0) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨ha00, _, _, _⟩
    convert ha00 using 1; linear_combination -(C * a s 0 0) * hprod_off s
  have h11_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ a r 1 1) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨_, _, _, ha11⟩
    convert ha11 using 1; linear_combination (C * a s 1 1) * hprod_off s
  have h01_exp : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (C * r) * a r 0 1) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨_, ha01, _, _⟩
    convert (hasDerivAt_exp_mul C s).mul ha01 using 1
    linear_combination (C * Real.exp (C * s) * a s 0 1) * hprod_diag s
  have h10_exp : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp ((-C) * r) * a r 1 0) 0 s := fun s ↦ by
    rcases (sl2DecoupledSystem_iff C₁ 0 0 C₄ a).mp h s with ⟨_, _, ha10, _⟩
    convert (hasDerivAt_exp_mul (-C) s).mul ha10 using 1
    linear_combination -(C * Real.exp ((-C) * s) * a s 1 0) * hprod_diag s
  have h00_eq : a t 0 0 = 1 := by simpa [ha0] using eq_at_zero_of_hasDerivAt_zero h00_zero t
  have h11_eq : a t 1 1 = 1 := by simpa [ha0] using eq_at_zero_of_hasDerivAt_zero h11_zero t
  have h01_eq : a t 0 1 = 0 := by
    have hc := eq_at_zero_of_hasDerivAt_zero h01_exp t
    simp only [ha0, mul_zero, Real.exp_zero, Matrix.one_apply_ne Fin.zero_ne_one] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Real.exp_ne_zero _)
  have h10_eq : a t 1 0 = 0 := by
    have hc := eq_at_zero_of_hasDerivAt_zero h10_exp t
    simp only [ha0, mul_zero, Real.exp_zero,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Real.exp_ne_zero _)
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00_eq, h01_eq, h10_eq, h11_eq]

/-- Full-system uniqueness: when `a 0 = 1` and `C₂ = C₃ = 0`, any solution of
`sl2HamiltonianSystem` satisfies `a t = 1` for all `t : ℝ`. -/
theorem eq_one_of_sl2HamiltonianSystem_conserved23_zero
    {a Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Λ₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : sl2HamiltonianSystem a Λ (1 : SpecialLinearGroup (Fin 2) ℝ).1 Λ₀)
    (hC2 : sl2Conserved2 (1 : SpecialLinearGroup (Fin 2) ℝ).1 Λ₀ = 0)
    (hC3 : sl2Conserved3 (1 : SpecialLinearGroup (Fin 2) ℝ).1 Λ₀ = 0) (t : ℝ) :
    a t = 1 := by
  have hdec := sl2DecoupledSystem_of_sl2HamiltonianSystem h
  rw [hC2, hC3] at hdec
  have ha0 : a 0 = 1 := by
    simpa [SpecialLinearGroup.coe_one] using
      ((sl2HamiltonianSystem_iff a Λ (1 : SpecialLinearGroup (Fin 2) ℝ).1 Λ₀).mp h).2.1
  exact eq_one_of_sl2DecoupledSystem_zero hdec ha0 t

/-- **Erratum witness (line 667 typo)**: the literal equation
`a_{21} \dot a_{12} + a_{12} \dot a_{12} = 0` printed on line 667 of `main.tex` fails for
`a(t) = ((1, e^{-t}), (0, 1))` in `SL(2, ℝ)` solving `sl2DecoupledSystem 0 0 0 1`, whereas the
intended identity `a_{21} \dot a_{12} + a_{12} \dot a_{21} = 0` holds identically. -/
theorem exists_sl2_c23_zero_literal_line667_false :
    ∃ a : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t : ℝ, (a t).det = 1) ∧ sl2DecoupledSystem 0 0 0 1 a ∧
      (∀ t : ℝ, a t 1 0 * deriv (fun s ↦ a s 0 1) t + a t 0 1 * deriv (fun s ↦ a s 1 0) t = 0) ∧
      a 0 1 0 * deriv (fun s ↦ a s 0 1) 0 + a 0 0 1 * deriv (fun s ↦ a s 0 1) 0 ≠ 0 := by
  let a : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![1, Real.exp (-t)], ![0, 1]]
  have h01 : ∀ t : ℝ, HasDerivAt (fun s ↦ a s 0 1) (-Real.exp (-t)) t := fun t ↦ by
    convert hasDerivAt_exp_mul (-1) t using 1
    · funext s; dsimp only [a]; rw [mat2_01, neg_one_mul]
    · rw [neg_one_mul, neg_one_mul]
  have h10 : ∀ t : ℝ, HasDerivAt (fun s ↦ a s 1 0) 0 t := fun t ↦ by
    simpa [a] using hasDerivAt_const t (0 : ℝ)
  refine ⟨a, fun t ↦ by rw [Matrix.det_fin_two]; simp [a], ?_,
    fun t ↦ by rw [(h01 t).deriv, (h10 t).deriv]; simp [a],
    by rw [(h01 0).deriv]; simp [a]⟩
  rw [sl2DecoupledSystem_iff]; intro t
  refine ⟨by simpa [a] using hasDerivAt_const t (1 : ℝ), ?_,
    by simpa [a] using hasDerivAt_const t (0 : ℝ), by simpa [a] using hasDerivAt_const t (1 : ℝ)⟩
  convert h01 t using 1; simp [a]

end Papers.arxiv_2410_15478
