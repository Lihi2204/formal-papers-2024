module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.CoordinateDiscreteGradient
public import Papers.arxiv_2403_17322.LorentzSystem

/-!
# Coordinate Increment Discrete Gradient Methods for the Lorentz System

Forward (CIDG-I), adjoint (CIDG-II), and symmetric composition (CIDG-C) coordinate increment
discrete gradient step relations for the non-canonical Hamiltonian Lorentz system on $\mathbb{R}^6$:
block and six-entry difference quotients, single-step and trajectory energy conservation, time
symmetry, diagonal perturbation limits, and two-stage $(\mathbf{x}, \mathbf{v})$ characterizations
comparing CIDG-C with its reversed-argument variant.

## Main declarations

- `cidgIStep`, `cidgIIStep`, `cidgCStep`, `cidgIStep_iff_div`, `cidgIIStep_iff_div`,
  `cidgCStep_iff_div`, `coordIncDiscreteGrad_lorentzHamiltonian`,
  `coordIncDiscreteGrad_lorentzHamiltonian_sixVec_apply_of_ne`,
  `coordIncDiscreteGrad_lorentzHamiltonian_swap_sixVec_apply_of_ne`.
- `cidgIStep_conserves_energy`, `cidgIIStep_conserves_energy`, `cidgCStep_conserves_energy`,
  `cidgCStep_trajectory_conserves_energy`, `isAdjointStepRel_cidgI_cidgII`, `cidgCStep_symm`,
  `isTimeSymmetricStepRel_cidgC`, `tendsto_coordIncDiscreteGrad_lorentzHamiltonian_pert`,
  `lorentzHamiltonian_eq_of_mulVec_eq_on_ne`.
- `IsRemark32RepairedStep`, `IsRemark32LiteralStep`, `cidgCStep_phaseEquiv_iff_repaired`,
  `isRemark32LiteralStep_iff_cidgIStep_cidgIIStep`,
  `isRemark32LiteralStep_iff_cidgCStep_of_separable`,
  `exists_cidgCStep_not_isRemark32LiteralStep`, `uniformHarmonic_cidgCStep_nontrivial`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`, Section 3 (`\label{sec:4}`, L195–351):
`\eqref{eq:4s1}`–`\eqref{eq:4s6}`, Theorem 3.1 (`\label{theorem:4s1}`; order-2 convergence in the
companion convergence module), Remark 3.1, and Remark 3.2.

## Formalization Notes

In Remark 3.2 (`DG-20240228.tex`, L324–350), substituting `\eqref{eq:4s5}`–`\eqref{eq:4s6}` into
`\eqref{eq:3s2}`–`\eqref{eq:3s4}` gives $\bar{\nabla} U(\mathbf{x}^n, \mathbf{x})$ and
$\bar{\nabla} U(\mathbf{x}^{n+1}, \mathbf{x})$ (`IsRemark32RepairedStep`), whereas L330–347 write
$\bar{\nabla} U(\mathbf{x}, \mathbf{x}^n)$ and $\bar{\nabla} U(\mathbf{x}, \mathbf{x}^{n+1})$
(`IsRemark32LiteralStep`, realizing $\Phi^*_{h/2} \circ \Phi_{h/2}$). Both agree on separable
smooth potentials (`isRemark32LiteralStep_iff_cidgCStep_of_separable`) and conserve energy, but
differ on general smooth potentials (`exists_cidgCStep_not_isRemark32LiteralStep`).
-/

public section
namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics Filter NumericalAnalysis Set Topology
open scoped ContDiff Matrix Topology

/-! ### CIDG-I, CIDG-II, and CIDG-C step relations for the Lorentz system -/

/-- Forward coordinate increment discrete gradient step relation (CIDG-I) for the Lorentz system. -/
def cidgIStep (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ) (z z' : Fin 6 → ℝ) :
    Prop := IsCoordIncStepForward (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z'
theorem cidgIStep_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ)
    (z z' : Fin 6 → ℝ) : cidgIStep B U h z z' =
      IsCoordIncStepForward (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z' := by rfl
/-- Adjoint coordinate increment discrete gradient step relation (CIDG-II). -/
def cidgIIStep (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ) (z z' : Fin 6 → ℝ) :
    Prop := IsCoordIncStepAdjoint (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z'
theorem cidgIIStep_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ)
    (z z' : Fin 6 → ℝ) : cidgIIStep B U h z z' =
      IsCoordIncStepAdjoint (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z' := by rfl
/-- Symmetric composition coordinate increment discrete gradient step relation (CIDG-C). -/
def cidgCStep (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ) (z z' : Fin 6 → ℝ) :
    Prop := IsCoordIncStepSymm (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z'
theorem cidgCStep_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ)
    (z z' : Fin 6 → ℝ) : cidgCStep B U h z z' =
      IsCoordIncStepSymm (lorentzSkewMatrix B) (lorentzHamiltonian U) h z z' := by rfl

section StepEquations
variable {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
@[simp, grind =] theorem cidgIStep_iff {h : ℝ} {z z' : Fin 6 → ℝ} : cidgIStep B U h z z' ↔
    z' - z = h • (lorentzSkewMatrix B ((2⁻¹ : ℝ) • (z' + z))).mulVec
      (coordIncDiscreteGrad (lorentzHamiltonian U) z' z) := by
  rw [cidgIStep_def, isCoordIncStepForward_iff, one_div]
@[simp, grind =] theorem cidgIIStep_iff {h : ℝ} {z z' : Fin 6 → ℝ} : cidgIIStep B U h z z' ↔
    z' - z = h • (lorentzSkewMatrix B ((2⁻¹ : ℝ) • (z' + z))).mulVec
      (coordIncDiscreteGrad (lorentzHamiltonian U) z z') := by
  rw [cidgIIStep_def, isCoordIncStepAdjoint_iff, one_div]
/-- Two-stage existential decomposition of `cidgCStep` into `cidgIIStep` and `cidgIStep`. -/
theorem cidgCStep_iff_exists {h : ℝ} {z z' : Fin 6 → ℝ} : cidgCStep B U h z z' ↔
    ∃ w : Fin 6 → ℝ, cidgIIStep B U (h / 2) z w ∧ cidgIStep B U (h / 2) w z' := by
  rw [cidgCStep_def, isCoordIncStepSymm_iff]; simp_rw [← cidgIIStep_def, ← cidgIStep_def]
@[simp, grind =] theorem cidgCStep_iff {h : ℝ} {z z' : Fin 6 → ℝ} : cidgCStep B U h z z' ↔
    ∃ w : Fin 6 → ℝ,
      w - z = (h / 2) • (lorentzSkewMatrix B ((2⁻¹ : ℝ) • (w + z))).mulVec
        (coordIncDiscreteGrad (lorentzHamiltonian U) z w) ∧
      z' - w = (h / 2) • (lorentzSkewMatrix B ((2⁻¹ : ℝ) • (z' + w))).mulVec
        (coordIncDiscreteGrad (lorentzHamiltonian U) z' w) := by
  simp only [cidgCStep_iff_exists, cidgIIStep_iff, cidgIStep_iff]
private lemma eq_smul_iff_inv_smul_eq {α : Type*} [AddCommGroup α] [Module ℝ α]
    {τ : ℝ} (hτ : τ ≠ 0) (a b : α) : a = τ • b ↔ τ⁻¹ • a = b :=
  ⟨fun e ↦ by rw [e, inv_smul_smul₀ hτ], fun e ↦ by rw [← e, smul_inv_smul₀ hτ]⟩
/-- Divided difference-quotient form of `cidgIStep` for `h ≠ 0`. -/
theorem cidgIStep_iff_div {h : ℝ} (hh : h ≠ 0) (z z' : Fin 6 → ℝ) : cidgIStep B U h z z' ↔
    h⁻¹ • (z' - z) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))).mulVec
      (coordIncDiscreteGrad (lorentzHamiltonian U) z' z) := by
  rw [cidgIStep_def, isCoordIncStepForward_iff, eq_smul_iff_inv_smul_eq hh]
/-- Divided difference-quotient form of `cidgIIStep` for `h ≠ 0`. -/
theorem cidgIIStep_iff_div {h : ℝ} (hh : h ≠ 0) (z z' : Fin 6 → ℝ) : cidgIIStep B U h z z' ↔
    h⁻¹ • (z' - z) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))).mulVec
      (coordIncDiscreteGrad (lorentzHamiltonian U) z z') := by
  rw [cidgIIStep_def, isCoordIncStepAdjoint_iff, eq_smul_iff_inv_smul_eq hh]
/-- Divided two-stage difference-quotient form of `cidgCStep` for `h ≠ 0`. -/
theorem cidgCStep_iff_div {h : ℝ} (hh : h ≠ 0) (z z' : Fin 6 → ℝ) : cidgCStep B U h z z' ↔
    ∃ w : Fin 6 → ℝ,
      ((1 / 2 : ℝ) * h)⁻¹ • (w - z) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (w + z))).mulVec
        (coordIncDiscreteGrad (lorentzHamiltonian U) z w) ∧
      ((1 / 2 : ℝ) * h)⁻¹ • (z' - w) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + w))).mulVec
        (coordIncDiscreteGrad (lorentzHamiltonian U) z' w) := by
  have hhalf : h / 2 = (1 / 2 : ℝ) * h := by ring
  have hh2 : (1 / 2 : ℝ) * h ≠ 0 := mul_ne_zero (by norm_num) hh
  exact cidgCStep_iff_exists.trans <| exists_congr fun w ↦ by
    rw [hhalf, cidgIIStep_iff_div hh2, cidgIStep_iff_div hh2]
end StepEquations

/-! ### Explicit block splitting and coordinate formulas for `coordIncDiscreteGrad` -/

section BlockDiscreteGradient
private lemma phaseBlock_coordInc_pos (z' z : Fin 6 → ℝ) (k : Fin 3) :
    phasePos (coordIncPrefix z' z ⟨k.1, by omega⟩) = coordIncPrefix (phasePos z') (phasePos z) k ∧
    phaseVel (coordIncPrefix z' z ⟨k.1, by omega⟩) = phaseVel z ∧
    phasePos (coordIncPrefixSucc z' z ⟨k.1, by omega⟩) =
      coordIncPrefixSucc (phasePos z') (phasePos z) k ∧
    phaseVel (coordIncPrefixSucc z' z ⟨k.1, by omega⟩) = phaseVel z :=
  ⟨by ext m; simp only [phasePos_apply, coordIncPrefix_apply, Fin.lt_def],
   by ext m; simp [phaseVel_apply, coordIncPrefix_apply, Fin.lt_def,
     show ¬(m.1 + 3 < k.1) by omega],
   by ext m; simp only [phasePos_apply, coordIncPrefixSucc_apply, Fin.le_def],
   by ext m; simp [phaseVel_apply, coordIncPrefixSucc_apply, Fin.le_def,
     show ¬(m.1 + 3 ≤ k.1) by omega]⟩
private lemma phaseBlock_coordInc_vel (z' z : Fin 6 → ℝ) (k : Fin 3) :
    phasePos (coordIncPrefix z' z ⟨k.1 + 3, by omega⟩) = phasePos z' ∧
    phasePos (coordIncPrefixSucc z' z ⟨k.1 + 3, by omega⟩) = phasePos z' ∧
    phaseVel (coordIncPrefix z' z ⟨k.1 + 3, by omega⟩) =
      coordIncPrefix (phaseVel z') (phaseVel z) k ∧
    phaseVel (coordIncPrefixSucc z' z ⟨k.1 + 3, by omega⟩) =
      coordIncPrefixSucc (phaseVel z') (phaseVel z) k :=
  ⟨by ext m; simp [phasePos_apply, coordIncPrefix_apply, Fin.lt_def, show m.1 < k.1 + 3 by omega],
   by ext m; simp [phasePos_apply, coordIncPrefixSucc_apply, Fin.le_def,
     show m.1 ≤ k.1 + 3 by omega],
   by ext m; simp only [phaseVel_apply, coordIncPrefix_apply, Fin.lt_def]
      split_ifs <;> first | rfl | (exfalso; omega),
   by ext m; simp only [phaseVel_apply, coordIncPrefixSucc_apply, Fin.le_def]
      split_ifs <;> first | rfl | (exfalso; omega)⟩

/-- Position-coordinate partial derivatives of `lorentzHamiltonian U` agree with `U`. -/
theorem partialDeriv_pos_lorentzHamiltonian (U : (Fin 3 → ℝ) → ℝ) (w : Fin 6 → ℝ) (k : Fin 3) :
    Dynamics.partialDeriv ⟨k.1, by omega⟩ (lorentzHamiltonian U) w =
      Dynamics.partialDeriv k U (phasePos w) := by
  by_cases hU : DifferentiableAt ℝ U (phasePos w)
  · simpa only [Dynamics.grad_apply, phaseEquiv_apply, k.2, ↓reduceDIte] using
      congrFun (grad_lorentzHamiltonian hU) ⟨k.1, by omega⟩
  · have hH : ¬ DifferentiableAt ℝ (lorentzHamiltonian U) w := fun hHw ↦ hU <| by
      let ι : (Fin 3 → ℝ) → Fin 6 → ℝ := fun x ↦ phaseEquiv (x, phaseVel w)
      have hι := ((contDiff_phaseEquiv (n := 1)).differentiable one_ne_zero _).comp (phasePos w)
        (differentiableAt_id.prodMk (differentiableAt_const (phaseVel w)))
      have hHw' : DifferentiableAt ℝ (lorentzHamiltonian U) (ι (phasePos w)) := by
        simpa only [ι, phaseEquiv_phasePos_phaseVel] using hHw
      rw [show U = fun x ↦ (lorentzHamiltonian U ∘ ι) x -
        (1 / 2 : ℝ) * dotProduct (phaseVel w) (phaseVel w) from funext fun x ↦ by
        simp [Function.comp_apply, ι]]
      exact (hHw'.comp (phasePos w) hι).sub (differentiableAt_const _)
    rw [Dynamics.partialDeriv_apply, Dynamics.partialDeriv_apply,
      fderiv_zero_of_not_differentiableAt hH, fderiv_zero_of_not_differentiableAt hU,
      zero_apply, zero_apply]
/-- Unconditional position-block formula for `coordIncDiscreteGrad (lorentzHamiltonian U)`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_pos (U : (Fin 3 → ℝ) → ℝ)
    (z' z : Fin 6 → ℝ) (k : Fin 3) :
    coordIncDiscreteGrad (lorentzHamiltonian U) z' z ⟨k.1, by omega⟩ =
      coordIncDiscreteGrad U (phasePos z') (phasePos z) k := by
  obtain ⟨hp1, hv1, hp2, hv2⟩ := phaseBlock_coordInc_pos z' z k
  by_cases hzk : z' ⟨k.1, by omega⟩ = z ⟨k.1, by omega⟩
  · have hpk : phasePos z' k = phasePos z k := hzk
    rw [coordIncDiscreteGrad_apply_of_eq _ hzk, coordIncDiscreteGrad_apply_of_eq _ hpk,
      partialDeriv_pos_lorentzHamiltonian, hp1]
  · have hpk : phasePos z' k ≠ phasePos z k := hzk
    rw [coordIncDiscreteGrad_apply_of_ne _ hzk, coordIncDiscreteGrad_apply_of_ne _ hpk,
      lorentzHamiltonian_apply, lorentzHamiltonian_apply, hp2, hp1, hv2, hv1]
    simp only [phasePos_apply]; ring
/-- Unconditional velocity-coordinate formula when `z' ⟨k.1 + 3, _⟩ ≠ z ⟨k.1 + 3, _⟩`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_vel_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {z' z : Fin 6 → ℝ} {k : Fin 3} (hne : z' ⟨k.1 + 3, by omega⟩ ≠ z ⟨k.1 + 3, by omega⟩) :
    coordIncDiscreteGrad (lorentzHamiltonian U) z' z ⟨k.1 + 3, by omega⟩ =
      (1 / 2 : ℝ) * (phaseVel z' k + phaseVel z k) := by
  obtain ⟨hp1, hp2, hv1, hv2⟩ := phaseBlock_coordInc_vel z' z k
  rw [coordIncDiscreteGrad_apply_of_ne _ hne, lorentzHamiltonian_apply, lorentzHamiltonian_apply,
    hp2, hp1, hv2, hv1]
  have hsub : dotProduct (coordIncPrefixSucc (phaseVel z') (phaseVel z) k)
        (coordIncPrefixSucc (phaseVel z') (phaseVel z) k) -
      dotProduct (coordIncPrefix (phaseVel z') (phaseVel z) k)
        (coordIncPrefix (phaseVel z') (phaseVel z) k) =
      (phaseVel z' k + phaseVel z k) * (z' ⟨k.1 + 3, by omega⟩ - z ⟨k.1 + 3, by omega⟩) := by
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_three, coordIncPrefixSucc_apply,
      coordIncPrefix_apply, phaseVel_apply] <;> ring
  rw [add_sub_add_right_eq_sub, ← mul_sub, hsub, ← mul_assoc,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

section ImplicitBlock
variable {U : (Fin 3 → ℝ) → ℝ} {z' z : Fin 6 → ℝ}
/-- Phase-space block splitting of `coordIncDiscreteGrad (lorentzHamiltonian U) z' z`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian (hU : DifferentiableAt ℝ U (phasePos z')) :
    coordIncDiscreteGrad (lorentzHamiltonian U) z' z =
      phaseEquiv (coordIncDiscreteGrad U (phasePos z') (phasePos z),
        (1 / 2 : ℝ) • (phaseVel z' + phaseVel z)) := by
  ext i; by_cases hi : i.1 < 3
  · let k : Fin 3 := ⟨i.1, hi⟩
    rw [show i = ⟨k.1, by omega⟩ from rfl, coordIncDiscreteGrad_lorentzHamiltonian_pos U z' z k,
      phaseEquiv_apply]; simp only [k.2, ↓reduceDIte]
  · let k : Fin 3 := ⟨i.1 - 3, by omega⟩
    rw [show i = ⟨k.1 + 3, by omega⟩ from Fin.ext (by dsimp [k]; omega), phaseEquiv_apply]
    simp only [show ¬(k.1 + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    by_cases hne : z' ⟨k.1 + 3, by omega⟩ = z ⟨k.1 + 3, by omega⟩
    · have hU' : DifferentiableAt ℝ U (phasePos (coordIncPrefix z' z ⟨k.1 + 3, by omega⟩)) := by
        simpa only [(phaseBlock_coordInc_vel z' z k).1] using hU
      have hg := congrFun (grad_lorentzHamiltonian hU') ⟨k.1 + 3, by omega⟩
      rw [Dynamics.grad_apply] at hg; rw [coordIncDiscreteGrad_apply_of_eq _ hne, hg,
        phaseEquiv_apply]
      simp only [show ¬(k.1 + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel,
        coordIncPrefix_apply, lt_irrefl, ↓reduceIte, phaseVel_apply, hne]; ring
    · exact coordIncDiscreteGrad_lorentzHamiltonian_vel_of_ne U hne
/-- Phase-space block splitting of `coordIncDiscreteGrad (lorentzHamiltonian U) z z'`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_swap (hU : DifferentiableAt ℝ U (phasePos z)) :
    coordIncDiscreteGrad (lorentzHamiltonian U) z z' =
      phaseEquiv (coordIncDiscreteGrad U (phasePos z) (phasePos z'),
        (1 / 2 : ℝ) • (phaseVel z' + phaseVel z)) := by
  rw [coordIncDiscreteGrad_lorentzHamiltonian hU, add_comm (phaseVel z) (phaseVel z')]
end ImplicitBlock

/-- Adjoint difference-quotient formula for `coordIncDiscreteGrad (lorentzHamiltonian U) z z' i`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_swap_apply_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {z' z : Fin 6 → ℝ} {i : Fin 6} (hne : z' i ≠ z i) :
    coordIncDiscreteGrad (lorentzHamiltonian U) z z' i =
      (lorentzHamiltonian U (coordIncPrefix z z' i) -
        lorentzHamiltonian U (coordIncPrefixSucc z z' i)) / (z' i - z i) := by
  rw [coordIncDiscreteGrad_apply_of_ne _ hne.symm, show lorentzHamiltonian U
    (coordIncPrefix z z' i) - lorentzHamiltonian U (coordIncPrefixSucc z z' i) =
    -(lorentzHamiltonian U (coordIncPrefixSucc z z' i) - lorentzHamiltonian U
      (coordIncPrefix z z' i)) by ring, show z' i - z i = -(z i - z' i) by ring, neg_div_neg_eq]
/-- Entry `i` of `coordIncDiscreteGrad (lorentzHamiltonian U) z' z` in six-tuple form. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_sixVec_apply_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {z' z : Fin 6 → ℝ} {i : Fin 6} (hne : z' i ≠ z i) :
    let H := lorentzHamiltonian U
    coordIncDiscreteGrad H z' z i = (![
      (H ![z' 0, z 1, z 2, z 3, z 4, z 5] - H ![z 0, z 1, z 2, z 3, z 4, z 5]) / (z' 0 - z 0),
      (H ![z' 0, z' 1, z 2, z 3, z 4, z 5] - H ![z' 0, z 1, z 2, z 3, z 4, z 5]) / (z' 1 - z 1),
      (H ![z' 0, z' 1, z' 2, z 3, z 4, z 5] - H ![z' 0, z' 1, z 2, z 3, z 4, z 5]) / (z' 2 - z 2),
      (H ![z' 0, z' 1, z' 2, z' 3, z 4, z 5] - H ![z' 0, z' 1, z' 2, z 3, z 4, z 5]) / (z' 3 - z 3),
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z 5] - H ![z' 0, z' 1, z' 2, z' 3, z 4, z 5]) / (z' - z) 4,
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z' 5] -
        H ![z' 0, z' 1, z' 2, z' 3, z' 4, z 5]) / (z' 5 - z 5)] : Fin 6 → ℝ) i := by
  intro H; rw [coordIncDiscreteGrad_apply_of_ne _ hne]
  fin_cases i <;> (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Pi.sub_apply]; congr 1; congr 1 <;> congr 1 <;> (ext j; fin_cases j <;> rfl))
/-- Entry `i` of `coordIncDiscreteGrad (lorentzHamiltonian U) z z'` in six-tuple form. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_swap_sixVec_apply_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {z' z : Fin 6 → ℝ} {i : Fin 6} (hne : z' i ≠ z i) :
    let H := lorentzHamiltonian U
    coordIncDiscreteGrad H z z' i = (![
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z' 5] -
        H ![z 0, z' 1, z' 2, z' 3, z' 4, z' 5]) / (z' 0 - z 0),
      (H ![z 0, z' 1, z' 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z' 2, z' 3, z' 4, z' 5]) / (z' - z) 1,
      (H ![z 0, z 1, z' 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z' 3, z' 4, z' 5]) / (z' 2 - z 2),
      (H ![z 0, z 1, z 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z 3, z' 4, z' 5]) / (z' 3 - z 3),
      (H ![z 0, z 1, z 2, z 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z 3, z 4, z' 5]) / (z' 4 - z 4),
      (H ![z 0, z 1, z 2, z 3, z 4, z' 5] - H ![z 0, z 1, z 2, z 3, z 4, z 5]) / (z' 5 - z 5)] :
      Fin 6 → ℝ) i := by
  intro H; rw [coordIncDiscreteGrad_lorentzHamiltonian_swap_apply_of_ne U hne]
  fin_cases i <;> (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Pi.sub_apply]; congr 1; congr 1 <;> congr 1 <;> (ext j; fin_cases j <;> rfl))
/-- Six-entry difference-quotient form of `cidgIStep` when `h ≠ 0` and `∀ i, z' i ≠ z i`. -/
theorem cidgIStep_iff_sixVec_of_ne {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
    {h : ℝ} (hh : h ≠ 0) {z z' : Fin 6 → ℝ} (hne : ∀ i : Fin 6, z' i ≠ z i) :
    let H := lorentzHamiltonian U
    cidgIStep B U h z z' ↔ h⁻¹ • (z' - z) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))).mulVec ![
      (H ![z' 0, z 1, z 2, z 3, z 4, z 5] - H ![z 0, z 1, z 2, z 3, z 4, z 5]) / (z' 0 - z 0),
      (H ![z' 0, z' 1, z 2, z 3, z 4, z 5] - H ![z' 0, z 1, z 2, z 3, z 4, z 5]) / (z' 1 - z 1),
      (H ![z' 0, z' 1, z' 2, z 3, z 4, z 5] - H ![z' 0, z' 1, z 2, z 3, z 4, z 5]) / (z' 2 - z 2),
      (H ![z' 0, z' 1, z' 2, z' 3, z 4, z 5] - H ![z' 0, z' 1, z' 2, z 3, z 4, z 5]) / (z' 3 - z 3),
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z 5] - H ![z' 0, z' 1, z' 2, z' 3, z 4, z 5]) / (z' - z) 4,
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z' 5] -
        H ![z' 0, z' 1, z' 2, z' 3, z' 4, z 5]) / (z' 5 - z 5)] := by
  intro H; rw [cidgIStep_iff_div hh, show coordIncDiscreteGrad (lorentzHamiltonian U) z' z = _ from
    funext fun i ↦ coordIncDiscreteGrad_lorentzHamiltonian_sixVec_apply_of_ne U (hne i)]
/-- Six-entry difference-quotient form of `cidgIIStep` when `h ≠ 0` and `∀ i, z' i ≠ z i`. -/
theorem cidgIIStep_iff_sixVec_of_ne {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
    {h : ℝ} (hh : h ≠ 0) {z z' : Fin 6 → ℝ} (hne : ∀ i : Fin 6, z' i ≠ z i) :
    let H := lorentzHamiltonian U
    cidgIIStep B U h z z' ↔
      h⁻¹ • (z' - z) = (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))).mulVec ![
      (H ![z' 0, z' 1, z' 2, z' 3, z' 4, z' 5] -
        H ![z 0, z' 1, z' 2, z' 3, z' 4, z' 5]) / (z' 0 - z 0),
      (H ![z 0, z' 1, z' 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z' 2, z' 3, z' 4, z' 5]) / (z' - z) 1,
      (H ![z 0, z 1, z' 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z' 3, z' 4, z' 5]) / (z' 2 - z 2),
      (H ![z 0, z 1, z 2, z' 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z 3, z' 4, z' 5]) / (z' 3 - z 3),
      (H ![z 0, z 1, z 2, z 3, z' 4, z' 5] - H ![z 0, z 1, z 2, z 3, z 4, z' 5]) / (z' 4 - z 4),
      (H ![z 0, z 1, z 2, z 3, z 4, z' 5] - H ![z 0, z 1, z 2, z 3, z 4, z 5]) / (z' 5 - z 5)] := by
  intro H; rw [cidgIIStep_iff_div hh, show coordIncDiscreteGrad (lorentzHamiltonian U) z z' = _ from
    funext fun i ↦ coordIncDiscreteGrad_lorentzHamiltonian_swap_sixVec_apply_of_ne U (hne i)]
end BlockDiscreteGradient

/-! ### Exact energy conservation, relational adjointness, and time-symmetry -/

section EnergyAndSymmetry
/-- Telescoping dot-product identity for `coordIncDiscreteGrad (lorentzHamiltonian U) z' z`. -/
theorem dotProduct_coordIncDiscreteGrad_lorentzHamiltonian (U : (Fin 3 → ℝ) → ℝ)
    (z' z : Fin 6 → ℝ) : dotProduct (coordIncDiscreteGrad (lorentzHamiltonian U) z' z) (z' - z) =
      lorentzHamiltonian U z' - lorentzHamiltonian U z :=
  dotProduct_coordIncDiscreteGrad_sub (lorentzHamiltonian U) z' z
/-- Telescoping dot-product identity for `coordIncDiscreteGrad (lorentzHamiltonian U) z z'`. -/
theorem dotProduct_coordIncDiscreteGrad_lorentzHamiltonian_swap (U : (Fin 3 → ℝ) → ℝ)
    (z' z : Fin 6 → ℝ) : dotProduct (coordIncDiscreteGrad (lorentzHamiltonian U) z z') (z' - z) =
      lorentzHamiltonian U z' - lorentzHamiltonian U z :=
  dotProduct_coordIncDiscreteGrad_sub_swap (lorentzHamiltonian U) z' z

section ImplicitFields
variable {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
/-- Explicit skew-orthogonality and telescoping chain for `cidgIStep`. -/
theorem cidgIStep_energy_chain {h : ℝ} {z z' : Fin 6 → ℝ} (hstep : cidgIStep B U h z z') :
    let g := coordIncDiscreteGrad (lorentzHamiltonian U) z' z
    let K := lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))
    0 = h * dotProduct g (K.mulVec g) ∧ h * dotProduct g (K.mulVec g) = dotProduct g (z' - z) ∧
    dotProduct g (z' - z) = lorentzHamiltonian U z' - lorentzHamiltonian U z := by
  intro g K; rw [cidgIStep_def, isCoordIncStepForward_iff] at hstep
  exact ⟨by rw [Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
    (lorentzSkewMatrix_transpose B _), mul_zero], by rw [hstep, dotProduct_smul, smul_eq_mul],
    dotProduct_coordIncDiscreteGrad_lorentzHamiltonian U z' z⟩
/-- Explicit skew-orthogonality and telescoping chain for `cidgIIStep`. -/
theorem cidgIIStep_energy_chain {h : ℝ} {z z' : Fin 6 → ℝ} (hstep : cidgIIStep B U h z z') :
    let g := coordIncDiscreteGrad (lorentzHamiltonian U) z z'
    let K := lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))
    0 = h * dotProduct g (K.mulVec g) ∧ h * dotProduct g (K.mulVec g) = dotProduct g (z' - z) ∧
    dotProduct g (z' - z) = lorentzHamiltonian U z' - lorentzHamiltonian U z := by
  intro g K; rw [cidgIIStep_def, isCoordIncStepAdjoint_iff] at hstep
  exact ⟨by rw [Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
    (lorentzSkewMatrix_transpose B _), mul_zero], by rw [hstep, dotProduct_smul, smul_eq_mul],
    dotProduct_coordIncDiscreteGrad_lorentzHamiltonian_swap U z' z⟩
/-- Unconditional single-step Hamiltonian energy conservation for `cidgIStep`. -/
theorem cidgIStep_conserves_energy {h : ℝ} {z z' : Fin 6 → ℝ} (hs : cidgIStep B U h z z') :
    lorentzHamiltonian U z' = lorentzHamiltonian U z :=
  (cidgIStep_def B U h z z' ▸ hs).energy_eq (isSkewSymmetricOperatorField_lorentzSkewMatrix B)
/-- Unconditional single-step Hamiltonian energy conservation for `cidgIIStep`. -/
theorem cidgIIStep_conserves_energy {h : ℝ} {z z' : Fin 6 → ℝ} (hs : cidgIIStep B U h z z') :
    lorentzHamiltonian U z' = lorentzHamiltonian U z :=
  (cidgIIStep_def B U h z z' ▸ hs).energy_eq (isSkewSymmetricOperatorField_lorentzSkewMatrix B)
/-- Unconditional single-step Hamiltonian energy conservation for `cidgCStep`. -/
theorem cidgCStep_conserves_energy {h : ℝ} {z z' : Fin 6 → ℝ} (hs : cidgCStep B U h z z') :
    lorentzHamiltonian U z' = lorentzHamiltonian U z :=
  (cidgCStep_def B U h z z' ▸ hs).energy_eq (isSkewSymmetricOperatorField_lorentzSkewMatrix B)
private lemma energy_eq_initial_of_forall_lt {R : (Fin 6 → ℝ) → (Fin 6 → ℝ) → Prop}
    {E : (Fin 6 → ℝ) → ℝ} (hpres : ∀ x y, R x y → E y = E x) {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (htraj : ∀ n < N, R (z n) (z (n + 1))) : ∀ n ≤ N, E (z n) = E (z 0) := fun n hn ↦ by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (hpres _ _ (htraj k (Nat.lt_of_succ_le hn))).trans (ih (Nat.le_of_succ_le hn))
/-- Multi-step Hamiltonian energy conservation over `n ≤ N` along any `cidgIStep` trajectory. -/
theorem cidgIStep_trajectory_conserves_energy {h : ℝ} {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (ht : ∀ n < N, cidgIStep B U h (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian U (z n) = lorentzHamiltonian U (z 0) :=
  energy_eq_initial_of_forall_lt (E := lorentzHamiltonian U) (fun _ _ ↦ cidgIStep_conserves_energy)
    ht
/-- Multi-step Hamiltonian energy conservation over `n ≤ N` along any `cidgIIStep` trajectory. -/
theorem cidgIIStep_trajectory_conserves_energy {h : ℝ} {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (ht : ∀ n < N, cidgIIStep B U h (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian U (z n) = lorentzHamiltonian U (z 0) :=
  energy_eq_initial_of_forall_lt (E := lorentzHamiltonian U) (fun _ _ ↦ cidgIIStep_conserves_energy)
    ht
/-- Multi-step Hamiltonian energy conservation over `n ≤ N` along any `cidgCStep` trajectory. -/
theorem cidgCStep_trajectory_conserves_energy {h : ℝ} {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (ht : ∀ n < N, cidgCStep B U h (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian U (z n) = lorentzHamiltonian U (z 0) :=
  energy_eq_initial_of_forall_lt (E := lorentzHamiltonian U) (fun _ _ ↦ cidgCStep_conserves_energy)
    ht
end ImplicitFields

section ExplicitFields
variable (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)
/-- Pointwise time-reversal duality between `cidgIIStep` and `cidgIStep`. -/
theorem cidgIIStep_iff_cidgIStep_neg (h : ℝ) (z z' : Fin 6 → ℝ) :
    cidgIIStep B U h z z' ↔ cidgIStep B U (-h) z' z := by
  rw [cidgIIStep_def, cidgIStep_def]; exact isCoordIncStepAdjoint_iff_forward_neg _ _ h z z'
/-- `cidgIIStep B U` is the relational adjoint of `cidgIStep B U`. -/
theorem isAdjointStepRel_cidgI_cidgII : IsAdjointStepRel (cidgIStep B U) (cidgIIStep B U) :=
  cidgIIStep_iff_cidgIStep_neg B U
/-- Pointwise time-symmetry of `cidgCStep`. -/
theorem cidgCStep_symm (h : ℝ) (z z' : Fin 6 → ℝ) :
    cidgCStep B U h z z' ↔ cidgCStep B U (-h) z' z := by
  rw [cidgCStep_def, cidgCStep_def]; exact isCoordIncStepSymm_symm _ _ h z z'
/-- `cidgCStep B U` is a time-symmetric one-step relation. -/
theorem isTimeSymmetricStepRel_cidgC : IsTimeSymmetricStepRel (cidgCStep B U) := cidgCStep_symm B U
end ExplicitFields
end EnergyAndSymmetry

/-! ### Diagonal perturbation limits at vanishing coordinate increments -/

section DiagonalPerturbationLimit
/-- Continuity of `U` at `phasePos w` transfers to continuity of `lorentzHamiltonian U` at `w`. -/
theorem continuousAt_lorentzHamiltonian {U : (Fin 3 → ℝ) → ℝ} {w : Fin 6 → ℝ}
    (hU : ContinuousAt U (phasePos w)) : ContinuousAt (lorentzHamiltonian U) w := by
  have hkin : Continuous (fun y : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * dotProduct (phaseVel y) (phaseVel y)) :=
    by simp only [dotProduct, Fin.sum_univ_three]
       have := (contDiff_phaseVel (n := 0)).continuous; fun_prop
  exact hkin.continuousAt.add (hU.comp (contDiff_phasePos (n := 0)).continuous.continuousAt)

section ImplicitPert
variable {U : (Fin 3 → ℝ) → ℝ} {z' z : Fin 6 → ℝ}
/-- Perturbation limit in `𝓝 0` when `z' i ≠ z i` and `U` is continuous at the updated point. -/
theorem tendsto_coordIncDiscreteGrad_lorentzHamiltonian_pert_of_ne {i : Fin 6} (hne : z' i ≠ z i)
    (hU : ContinuousAt U (phasePos (coordIncPrefixSucc z' z i))) :
    Tendsto (fun ε : ℝ ↦ (lorentzHamiltonian U (Function.update (coordIncPrefix z' z i) i
      (z' i + ε)) - lorentzHamiltonian U (coordIncPrefix z' z i)) / (z' i + ε - z i))
      (𝓝 0) (𝓝 (coordIncDiscreteGrad (lorentzHamiltonian U) z' z i)) :=
  tendsto_coordIncDiscreteGrad_pert_of_ne hne (continuousAt_lorentzHamiltonian hU)
/-- Perturbation limit in `𝓝[≠] 0` when `z' i = z i` and `U` is differentiable at the prefix. -/
theorem tendsto_coordIncDiscreteGrad_lorentzHamiltonian_pert_of_eq {i : Fin 6} (heq : z' i = z i)
    (hU : DifferentiableAt ℝ U (phasePos (coordIncPrefix z' z i))) :
    Tendsto (fun ε : ℝ ↦ (lorentzHamiltonian U (Function.update (coordIncPrefix z' z i) i
      (z' i + ε)) - lorentzHamiltonian U (coordIncPrefix z' z i)) / (z' i + ε - z i))
      (𝓝[≠] 0) (𝓝 (coordIncDiscreteGrad (lorentzHamiltonian U) z' z i)) :=
  tendsto_coordIncDiscreteGrad_pert_of_eq heq (differentiableAt_lorentzHamiltonian hU)
/-- Unified diagonal perturbation limit in `𝓝[≠] 0` for any coordinate `i : Fin 6`. -/
theorem tendsto_coordIncDiscreteGrad_lorentzHamiltonian_pert {i : Fin 6}
    (hEq : z' i = z i → DifferentiableAt ℝ U (phasePos (coordIncPrefix z' z i)))
    (hNe : z' i ≠ z i → ContinuousAt U (phasePos (coordIncPrefixSucc z' z i))) :
    Tendsto (fun ε : ℝ ↦ (lorentzHamiltonian U (Function.update (coordIncPrefix z' z i) i
      (z' i + ε)) - lorentzHamiltonian U (coordIncPrefix z' z i)) / (z' i + ε - z i))
      (𝓝[≠] 0) (𝓝 (coordIncDiscreteGrad (lorentzHamiltonian U) z' z i)) :=
  tendsto_coordIncDiscreteGrad_pert (fun h ↦ differentiableAt_lorentzHamiltonian (hEq h))
    (fun h ↦ continuousAt_lorentzHamiltonian (hNe h))
private lemma coordInc_two_eqs (y' y : Fin 6 → ℝ) (ε : ℝ) :
    Function.update (coordIncPrefix y' y 2) 2 (y' 2 + ε) = ![y' 0, y' 1, y' 2 + ε, y 3, y 4, y 5] ∧
    coordIncPrefix y' y 2 = ![y' 0, y' 1, y 2, y 3, y 4, y 5] ∧
    coordIncPrefixSucc y' y 2 = ![y' 0, y' 1, y' 2, y 3, y 4, y 5] ∧
    phasePos (coordIncPrefix y' y 2) = ![y' 0, y' 1, y 2] ∧
    phasePos (coordIncPrefixSucc y' y 2) = ![y' 0, y' 1, y' 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> rfl)
/-- Explicit third-coordinate (`i = 2`) diagonal perturbation limit in `𝓝[≠] 0`. -/
theorem tendsto_coordIncDiscreteGrad_lorentzHamiltonian_two_pert
    (hEq : z' 2 = z 2 → DifferentiableAt ℝ U ![z' 0, z' 1, z 2])
    (hNe : z' 2 ≠ z 2 → ContinuousAt U ![z' 0, z' 1, z' 2]) :
    Tendsto (fun ε : ℝ ↦ (lorentzHamiltonian U ![z' 0, z' 1, z' 2 + ε, z 3, z 4, z 5] -
      lorentzHamiltonian U ![z' 0, z' 1, z 2, z 3, z 4, z 5]) / (z' 2 + ε - z 2))
      (𝓝[≠] 0) (𝓝 (coordIncDiscreteGrad (lorentzHamiltonian U) z' z 2)) :=
  (tendsto_coordIncDiscreteGrad_lorentzHamiltonian_pert (z' := z') (z := z) (i := 2)
    (fun heq ↦ by simpa only [(coordInc_two_eqs z' z 0).2.2.2.1] using hEq heq)
    (fun hne ↦ by simpa only [(coordInc_two_eqs z' z 0).2.2.2.2] using hNe hne)).congr fun ε ↦ by
    rw [(coordInc_two_eqs z' z ε).1, (coordInc_two_eqs z' z ε).2.1]
/-- Third-coordinate (`i = 2`) perturbation limit and partial-derivative evaluation when
`z' 2 = z 2` and `U` is differentiable at `![z' 0, z' 1, z 2]`. -/
theorem tendsto_coordIncDiscreteGrad_lorentzHamiltonian_two_of_eq (heq : z' 2 = z 2)
    (hU : DifferentiableAt ℝ U ![z' 0, z' 1, z 2]) :
    let H := lorentzHamiltonian U; let w := ![z' 0, z' 1, z 2, z 3, z 4, z 5]
    Tendsto (fun ε : ℝ ↦ (H ![z' 0, z' 1, z' 2 + ε, z 3, z 4, z 5] - H w) / (z' 2 + ε - z 2))
      (𝓝[≠] 0) (𝓝 (Dynamics.partialDeriv 2 H w)) ∧
    coordIncDiscreteGrad H z' z 2 = Dynamics.partialDeriv 2 H w ∧
    Dynamics.partialDeriv 2 H w = Dynamics.partialDeriv 2 U ![z' 0, z' 1, z 2] := by
  intro H w; obtain ⟨_, hpre, _, hp1, _⟩ := coordInc_two_eqs z' z 0
  have hval : coordIncDiscreteGrad H z' z 2 = Dynamics.partialDeriv 2 H w := by
    rw [coordIncDiscreteGrad_apply_of_eq _ heq, hpre]
  have hpd : Dynamics.partialDeriv 2 H w = Dynamics.partialDeriv 2 U ![z' 0, z' 1, z 2] := by
    have hp := partialDeriv_pos_lorentzHamiltonian U (coordIncPrefix z' z 2) 2
    rwa [show (⟨(2 : Fin 3).1, _⟩ : Fin 6) = 2 from rfl, hp1, hpre] at hp
  exact ⟨hval ▸ tendsto_coordIncDiscreteGrad_lorentzHamiltonian_two_pert (fun _ ↦ hU)
    (fun hne ↦ absurd heq hne), hval, hpd⟩
end ImplicitPert

/-- Explicit third-coordinate (`i = 2`) difference quotient evaluation when `z' 2 ≠ z 2`. -/
theorem coordIncDiscreteGrad_lorentzHamiltonian_two_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {z' z : Fin 6 → ℝ} (hne : z' 2 ≠ z 2) : coordIncDiscreteGrad (lorentzHamiltonian U) z' z 2 =
      (lorentzHamiltonian U ![z' 0, z' 1, z' 2, z 3, z 4, z 5] -
        lorentzHamiltonian U ![z' 0, z' 1, z 2, z 3, z 4, z 5]) / (z' 2 - z 2) := by
  rw [coordIncDiscreteGrad_apply_of_ne _ hne, (coordInc_two_eqs z' z 0).2.2.1,
    (coordInc_two_eqs z' z 0).2.1]
/-- Exact energy conservation holds for any vector `g` agreeing with
`coordIncDiscreteGrad (lorentzHamiltonian U) z' z` on coordinates where `z' i ≠ z i`. -/
theorem lorentzHamiltonian_eq_of_mulVec_eq_on_ne (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : (Fin 3 → ℝ) → ℝ) (h : ℝ) {z z' g : Fin 6 → ℝ}
    (hg : ∀ i : Fin 6, z' i ≠ z i → g i = coordIncDiscreteGrad (lorentzHamiltonian U) z' z i)
    (hstep : z' - z = h • (lorentzSkewMatrix B ((1 / 2 : ℝ) • (z' + z))).mulVec g) :
    lorentzHamiltonian U z' = lorentzHamiltonian U z := by
  have hdot : dotProduct g (z' - z) = lorentzHamiltonian U z' - lorentzHamiltonian U z := by
    rw [← dotProduct_coordIncDiscreteGrad_lorentzHamiltonian U z' z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hne : z' i = z i <;> [simp [hne]; rw [hg i hne]]
  rw [hstep, dotProduct_smul, smul_eq_mul,
    Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (lorentzSkewMatrix_transpose B _),
    mul_zero] at hdot; exact sub_eq_zero.mp hdot.symm
end DiagonalPerturbationLimit

/-! ### Two-stage `(x, v)` formulations: exact CIDG-C vs reversed-argument variant -/

section TwoStageFormulations
/-- Exact two-stage $(\mathbf{x}, \mathbf{v})$ step relation corresponding to `cidgCStep`. -/
def IsRemark32RepairedStep (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) : Prop := ∃ x v : Fin 3 → ℝ, let τ := h / 2
  x - x₀ = τ • ((1 / 2 : ℝ) • (v + v₀)) ∧ v - v₀ = τ • ((lorentzMagMatrix B
    ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) - coordIncDiscreteGrad U x₀ x) ∧
  x₁ - x = τ • ((1 / 2 : ℝ) • (v₁ + v)) ∧ v₁ - v = τ • ((lorentzMagMatrix B
    ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) - coordIncDiscreteGrad U x₁ x)
theorem isRemark32RepairedStep_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) : IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁ =
      ∃ x v : Fin 3 → ℝ, let τ := h / 2
        x - x₀ = τ • ((1 / 2 : ℝ) • (v + v₀)) ∧ v - v₀ = τ • ((lorentzMagMatrix B
          ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) -
          coordIncDiscreteGrad U x₀ x) ∧
        x₁ - x = τ • ((1 / 2 : ℝ) • (v₁ + v)) ∧ v₁ - v = τ • ((lorentzMagMatrix B
          ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) -
          coordIncDiscreteGrad U x₁ x) := by rfl
/-- Literal two-stage $(\mathbf{x}, \mathbf{v})$ step relation with swapped discrete-gradient
arguments `coordIncDiscreteGrad U x x₀` and `coordIncDiscreteGrad U x x₁`. -/
def IsRemark32LiteralStep (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) : Prop := ∃ x v : Fin 3 → ℝ, let τ := h / 2
  x - x₀ = τ • ((1 / 2 : ℝ) • (v + v₀)) ∧ v - v₀ = τ • ((lorentzMagMatrix B
    ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) - coordIncDiscreteGrad U x x₀) ∧
  x₁ - x = τ • ((1 / 2 : ℝ) • (v₁ + v)) ∧ v₁ - v = τ • ((lorentzMagMatrix B
    ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) - coordIncDiscreteGrad U x x₁)
theorem isRemark32LiteralStep_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) : IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ =
      ∃ x v : Fin 3 → ℝ, let τ := h / 2
        x - x₀ = τ • ((1 / 2 : ℝ) • (v + v₀)) ∧ v - v₀ = τ • ((lorentzMagMatrix B
          ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) -
          coordIncDiscreteGrad U x x₀) ∧
        x₁ - x = τ • ((1 / 2 : ℝ) • (v₁ + v)) ∧ v₁ - v = τ • ((lorentzMagMatrix B
          ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) -
          coordIncDiscreteGrad U x x₁) := by rfl

section ImplicitTwoStage
variable {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
/-- Position–velocity block characterization of `cidgIStep` when `U` is differentiable at `x₁`. -/
theorem cidgIStep_phaseEquiv_iff (τ : ℝ) {x₀ v₀ x₁ v₁ : Fin 3 → ℝ} (hU : DifferentiableAt ℝ U x₁) :
    cidgIStep B U τ (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ↔
      x₁ - x₀ = τ • ((1 / 2 : ℝ) • (v₁ + v₀)) ∧ v₁ - v₀ = τ • ((lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x₁ + x₀))).mulVec ((1 / 2 : ℝ) • (v₁ + v₀)) -
        coordIncDiscreteGrad U x₁ x₀) := by
  have hU' : DifferentiableAt ℝ U (phasePos (phaseEquiv (x₁, v₁))) := by
    simpa only [phasePos_phaseEquiv] using hU
  have hmid : phasePos ((1 / 2 : ℝ) • (phaseEquiv (x₁, v₁) + phaseEquiv (x₀, v₀))) =
      (1 / 2 : ℝ) • (x₁ + x₀) := by rw [← map_add, ← map_smul]; exact phasePos_phaseEquiv _
  rw [cidgIStep_def, isCoordIncStepForward_iff, coordIncDiscreteGrad_lorentzHamiltonian hU',
    phasePos_phaseEquiv, phasePos_phaseEquiv, phaseVel_phaseEquiv, phaseVel_phaseEquiv,
    lorentzSkewMatrix_mulVec, hmid, ← map_sub, ← map_smul, phaseEquiv.injective.eq_iff,
    Prod.mk.injEq, neg_add_eq_sub]; rfl
/-- Position–velocity block characterization of `cidgIIStep` when `U` is differentiable at `x₀`. -/
theorem cidgIIStep_phaseEquiv_iff (τ : ℝ) {x₀ v₀ x₁ v₁ : Fin 3 → ℝ} (hU : DifferentiableAt ℝ U x₀) :
    cidgIIStep B U τ (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ↔
      x₁ - x₀ = τ • ((1 / 2 : ℝ) • (v₁ + v₀)) ∧ v₁ - v₀ = τ • ((lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x₁ + x₀))).mulVec ((1 / 2 : ℝ) • (v₁ + v₀)) -
        coordIncDiscreteGrad U x₀ x₁) := by
  have hU' : DifferentiableAt ℝ U (phasePos (phaseEquiv (x₀, v₀))) := by
    simpa only [phasePos_phaseEquiv] using hU
  have hmid : phasePos ((1 / 2 : ℝ) • (phaseEquiv (x₁, v₁) + phaseEquiv (x₀, v₀))) =
      (1 / 2 : ℝ) • (x₁ + x₀) := by rw [← map_add, ← map_smul]; exact phasePos_phaseEquiv _
  rw [cidgIIStep_def, isCoordIncStepAdjoint_iff, coordIncDiscreteGrad_lorentzHamiltonian_swap hU',
    phasePos_phaseEquiv, phasePos_phaseEquiv, phaseVel_phaseEquiv, phaseVel_phaseEquiv,
    lorentzSkewMatrix_mulVec, hmid, ← map_sub, ← map_smul, phaseEquiv.injective.eq_iff,
    Prod.mk.injEq, neg_add_eq_sub]; rfl
@[simp, grind =] theorem isRemark32RepairedStep_iff {h : ℝ} {x₀ v₀ x₁ v₁ : Fin 3 → ℝ} :
    IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁ ↔ ∃ x v : Fin 3 → ℝ,
      x - x₀ = (h / 2) • ((2⁻¹ : ℝ) • (v + v₀)) ∧ v - v₀ = (h / 2) •
        (((2⁻¹ : ℝ) • (v + v₀)) ⨯₃ B ((2⁻¹ : ℝ) • (x + x₀)) - coordIncDiscreteGrad U x₀ x) ∧
      x₁ - x = (h / 2) • ((2⁻¹ : ℝ) • (v₁ + v)) ∧ v₁ - v = (h / 2) •
        (((2⁻¹ : ℝ) • (v₁ + v)) ⨯₃ B ((2⁻¹ : ℝ) • (x₁ + x)) - coordIncDiscreteGrad U x₁ x) := by
  rw [isRemark32RepairedStep_def]; simp only [one_div, lorentzMagMatrix_mulVec]
/-- Divided-by-`τ` (`τ = h / 2`) characterization of `IsRemark32RepairedStep` when `h ≠ 0`. -/
theorem isRemark32RepairedStep_iff_div {h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁ ↔ ∃ x v : Fin 3 → ℝ, let τ := h / 2
      τ⁻¹ • (x - x₀) = (1 / 2 : ℝ) • (v + v₀) ∧ τ⁻¹ • (v - v₀) = (lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) - coordIncDiscreteGrad U x₀ x ∧
      τ⁻¹ • (x₁ - x) = (1 / 2 : ℝ) • (v₁ + v) ∧ τ⁻¹ • (v₁ - v) = (lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) - coordIncDiscreteGrad U x₁ x :=
  by have hτ : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero; rw [isRemark32RepairedStep_def]
     exact exists_congr fun x ↦ exists_congr fun v ↦ by simp only [eq_smul_iff_inv_smul_eq hτ]
@[simp, grind =] theorem isRemark32LiteralStep_iff {h : ℝ} {x₀ v₀ x₁ v₁ : Fin 3 → ℝ} :
    IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ ↔ ∃ x v : Fin 3 → ℝ,
      x - x₀ = (h / 2) • ((2⁻¹ : ℝ) • (v + v₀)) ∧ v - v₀ = (h / 2) •
        (((2⁻¹ : ℝ) • (v + v₀)) ⨯₃ B ((2⁻¹ : ℝ) • (x + x₀)) - coordIncDiscreteGrad U x x₀) ∧
      x₁ - x = (h / 2) • ((2⁻¹ : ℝ) • (v₁ + v)) ∧ v₁ - v = (h / 2) •
        (((2⁻¹ : ℝ) • (v₁ + v)) ⨯₃ B ((2⁻¹ : ℝ) • (x₁ + x)) - coordIncDiscreteGrad U x x₁) := by
  rw [isRemark32LiteralStep_def]; simp only [one_div, lorentzMagMatrix_mulVec]
/-- Divided-by-`τ` (`τ = h / 2`) characterization of `IsRemark32LiteralStep` when `h ≠ 0`. -/
theorem isRemark32LiteralStep_iff_div {h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ ↔ ∃ x v : Fin 3 → ℝ, let τ := h / 2
      τ⁻¹ • (x - x₀) = (1 / 2 : ℝ) • (v + v₀) ∧ τ⁻¹ • (v - v₀) = (lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x + x₀))).mulVec ((1 / 2 : ℝ) • (v + v₀)) - coordIncDiscreteGrad U x x₀ ∧
      τ⁻¹ • (x₁ - x) = (1 / 2 : ℝ) • (v₁ + v) ∧ τ⁻¹ • (v₁ - v) = (lorentzMagMatrix B
        ((1 / 2 : ℝ) • (x₁ + x))).mulVec ((1 / 2 : ℝ) • (v₁ + v)) - coordIncDiscreteGrad U x x₁ :=
  by have hτ : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero; rw [isRemark32LiteralStep_def]
     exact exists_congr fun x ↦ exists_congr fun v ↦ by simp only [eq_smul_iff_inv_smul_eq hτ]
/-- Pointwise equivalence between `cidgCStep` and `IsRemark32RepairedStep`. -/
theorem cidgCStep_phaseEquiv_iff_repaired_of_differentiableAt (h : ℝ) {x₀ v₀ x₁ v₁ : Fin 3 → ℝ}
    (hU₀ : DifferentiableAt ℝ U x₀) (hU₁ : DifferentiableAt ℝ U x₁) :
    cidgCStep B U h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ↔
      IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁ := by
  rw [cidgCStep_iff_exists, phaseEquiv.surjective.exists, isRemark32RepairedStep_def]
  refine ⟨fun ⟨⟨x, v⟩, h1, h2⟩ ↦ ⟨x, v, ?_⟩, fun ⟨x, v, hx1, hv1, hx2, hv2⟩ ↦ ⟨(x, v), ?_⟩⟩
  · obtain ⟨hx1, hv1⟩ := (cidgIIStep_phaseEquiv_iff (h / 2) hU₀).mp h1
    obtain ⟨hx2, hv2⟩ := (cidgIStep_phaseEquiv_iff (h / 2) hU₁).mp h2; exact ⟨hx1, hv1, hx2, hv2⟩
  · exact ⟨(cidgIIStep_phaseEquiv_iff (h / 2) hU₀).mpr ⟨hx1, hv1⟩,
      (cidgIStep_phaseEquiv_iff (h / 2) hU₁).mpr ⟨hx2, hv2⟩⟩
/-- Global equivalence between `cidgCStep` and `IsRemark32RepairedStep` for differentiable `U`. -/
theorem cidgCStep_phaseEquiv_iff_repaired (hU : Differentiable ℝ U)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    cidgCStep B U h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ↔
      IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁ :=
  cidgCStep_phaseEquiv_iff_repaired_of_differentiableAt h (hU x₀) (hU x₁)
/-- For differentiable `U`, `IsRemark32LiteralStep` realizes `Φ*_{h/2} ∘ Φ_{h/2}`. -/
theorem isRemark32LiteralStep_iff_cidgIStep_cidgIIStep (hU : Differentiable ℝ U)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ ↔ ∃ w : Fin 6 → ℝ,
      cidgIStep B U (h / 2) (phaseEquiv (x₀, v₀)) w ∧
      cidgIIStep B U (h / 2) w (phaseEquiv (x₁, v₁)) := by
  rw [phaseEquiv.surjective.exists, isRemark32LiteralStep_def]
  refine ⟨fun ⟨x, v, hx1, hv1, hx2, hv2⟩ ↦ ⟨(x, v), ?_⟩, fun ⟨⟨x, v⟩, h1, h2⟩ ↦ ⟨x, v, ?_⟩⟩
  · exact ⟨(cidgIStep_phaseEquiv_iff (h / 2) (hU x)).mpr ⟨hx1, hv1⟩,
      (cidgIIStep_phaseEquiv_iff (h / 2) (hU x)).mpr ⟨hx2, hv2⟩⟩
  · obtain ⟨hx1, hv1⟩ := (cidgIStep_phaseEquiv_iff (h / 2) (hU x)).mp h1
    obtain ⟨hx2, hv2⟩ := (cidgIIStep_phaseEquiv_iff (h / 2) (hU x)).mp h2
    exact ⟨hx1, hv1, hx2, hv2⟩
/-- `IsRemark32LiteralStep` conserves `lorentzHamiltonian U` for any differentiable `U`. -/
theorem IsRemark32LiteralStep.conserves_energy (hU : Differentiable ℝ U)
    {h : ℝ} {x₀ v₀ x₁ v₁ : Fin 3 → ℝ} (hstep : IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁) :
    lorentzHamiltonian U (phaseEquiv (x₁, v₁)) = lorentzHamiltonian U (phaseEquiv (x₀, v₀)) := by
  obtain ⟨w, hw1, hw2⟩ :=
    (isRemark32LiteralStep_iff_cidgIStep_cidgIIStep hU h x₀ v₀ x₁ v₁).mp hstep
  exact (cidgIIStep_conserves_energy hw2).trans (cidgIStep_conserves_energy hw1)
/-- `IsRemark32LiteralStep` is time-symmetric for any differentiable `U`. -/
theorem isRemark32LiteralStep_symm (hU : Differentiable ℝ U) (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ ↔ IsRemark32LiteralStep B U (-h) x₁ v₁ x₀ v₀ := by
  rw [isRemark32LiteralStep_iff_cidgIStep_cidgIIStep hU,
    isRemark32LiteralStep_iff_cidgIStep_cidgIIStep hU]
  exact isTimeSymmetricStepRel_comp_adjoint (isAdjointStepRel_cidgI_cidgII B U).symm
    h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁))
end ImplicitTwoStage

/-- Explicit three-entry difference-quotient formulas for `coordIncDiscreteGrad U x x₀` and
`coordIncDiscreteGrad U x x₁` when all three spatial coordinates change. -/
theorem coordIncDiscreteGrad_threeVec_of_ne (U : (Fin 3 → ℝ) → ℝ)
    {x₀ x x₁ : Fin 3 → ℝ} (hne₁ : ∀ i : Fin 3, x i ≠ x₀ i) (hne₂ : ∀ i : Fin 3, x₁ i ≠ x i) :
    coordIncDiscreteGrad U x x₀ =
      ![(U ![x 0, x₀ 1, x₀ 2] - U ![x₀ 0, x₀ 1, x₀ 2]) / (x 0 - x₀ 0),
        (U ![x 0, x 1, x₀ 2] - U ![x 0, x₀ 1, x₀ 2]) / (x 1 - x₀ 1),
        (U ![x 0, x 1, x 2] - U ![x 0, x 1, x₀ 2]) / (x 2 - x₀ 2)] ∧
    coordIncDiscreteGrad U x x₁ =
      ![(U ![x₁ 0, x₁ 1, x₁ 2] - U ![x 0, x₁ 1, x₁ 2]) / (x₁ 0 - x 0),
        (U ![x 0, x₁ 1, x₁ 2] - U ![x 0, x 1, x₁ 2]) / (x₁ 1 - x 1),
        (U ![x 0, x 1, x₁ 2] - U ![x 0, x 1, x 2]) / (x₁ 2 - x 2)] := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [coordIncDiscreteGrad_apply_of_ne _ (hne₁ i)]; fin_cases i <;>
      (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val]; congr 1; congr 1 <;> congr 1 <;> (ext j; fin_cases j <;> rfl))
  · rw [coordIncDiscreteGrad_apply_of_ne _ (hne₂ i).symm,
      show U (coordIncPrefixSucc x x₁ i) - U (coordIncPrefix x x₁ i) =
        -(U (coordIncPrefix x x₁ i) - U (coordIncPrefixSucc x x₁ i)) by ring,
      show x i - x₁ i = -(x₁ i - x i) by ring, neg_div_neg_eq]; fin_cases i <;>
      (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val]; congr 1; congr 1 <;> congr 1 <;> (ext j; fin_cases j <;> rfl))
private lemma coordIncDiscreteGrad_of_sum {F : Fin 3 → ℝ → ℝ}
    (hF : ∀ k, Differentiable ℝ (F k)) {U : (Fin 3 → ℝ) → ℝ}
    (hU : ∀ y, U y = ∑ k : Fin 3, F k (y k)) (a b : Fin 3 → ℝ) (i : Fin 3) :
    coordIncDiscreteGrad U a b i =
      if a i = b i then deriv (F i) (b i) else (F i (a i) - F i (b i)) / (a i - b i) := by
  by_cases hab : a i = b i
  · rw [coordIncDiscreteGrad_apply_of_eq _ hab, ite_eq_left_iff.mpr fun h ↦ absurd hab h, funext hU]
    let w := coordIncPrefix a b i
    have hc (k : Fin 3) := Dynamics.partialDeriv_comp_real (g := F k) (f := fun y : Fin 3 → ℝ ↦ y k)
      i ((hF k) (w k)) (differentiableAt_apply (𝕜 := ℝ) k w)
    rw [Dynamics.partialDeriv_finset_sum Finset.univ (f := fun k y ↦ F k (y k)) i fun k _ ↦
        ((hF k) (w k)).comp w (differentiableAt_apply (𝕜 := ℝ) k w), Finset.sum_eq_single i]
    · dsimp only [Function.comp_def] at hc
      rw [hc i, Dynamics.partialDeriv_coord_self i w, mul_one]; simp [w, coordIncPrefix_apply]
    · intro k _ hki; dsimp only [Function.comp_def] at hc
      rw [hc k, Dynamics.partialDeriv_coord_of_ne hki.symm w, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [coordIncDiscreteGrad_apply_of_ne _ hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      hU, hU, ← Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_eq_single i]
    · simp [coordIncPrefixSucc_apply, coordIncPrefix_apply]
    · intro k _ hki; rw [coordIncPrefixSucc_eq_update, Function.update_of_ne hki, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
/-- For separable `U x = U₀ (x 0) + U₁ (x 1) + U₂ (x 2)` with differentiable `U₀, U₁, U₂`,
`coordIncDiscreteGrad U` is symmetric in its two vector arguments. -/
theorem coordIncDiscreteGrad_separable_symm {U : (Fin 3 → ℝ) → ℝ} {U₀ U₁ U₂ : ℝ → ℝ}
    (hsep : ∀ x : Fin 3 → ℝ, U x = U₀ (x 0) + U₁ (x 1) + U₂ (x 2))
    (hU₀ : Differentiable ℝ U₀) (hU₁ : Differentiable ℝ U₁) (hU₂ : Differentiable ℝ U₂)
    (x' x : Fin 3 → ℝ) : coordIncDiscreteGrad U x' x = coordIncDiscreteGrad U x x' := by
  let F : Fin 3 → ℝ → ℝ := ![U₀, U₁, U₂]
  have hF : ∀ k, Differentiable ℝ (F k) := fun k ↦ by fin_cases k <;> assumption
  have hU : ∀ y, U y = ∑ k : Fin 3, F k (y k) := fun y ↦ by rw [hsep y, Fin.sum_univ_three]; rfl
  ext i; rw [coordIncDiscreteGrad_of_sum hF hU x' x i, coordIncDiscreteGrad_of_sum hF hU x x' i]
  by_cases hxi : x' i = x i
  · simp [hxi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxi, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxi,
      show F i (x i) - F i (x' i) = -(F i (x' i) - F i (x i)) by ring,
      show x i - x' i = -(x' i - x i) by ring, neg_div_neg_eq]
/-- For separable `U x = U₀ (x 0) + U₁ (x 1) + U₂ (x 2)` with differentiable `U₀, U₁, U₂`,
`IsRemark32LiteralStep` and `cidgCStep` coincide identically. -/
theorem isRemark32LiteralStep_iff_cidgCStep_of_separable {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {U : (Fin 3 → ℝ) → ℝ} {U₀ U₁ U₂ : ℝ → ℝ}
    (hsep : ∀ x : Fin 3 → ℝ, U x = U₀ (x 0) + U₁ (x 1) + U₂ (x 2))
    (hU₀ : Differentiable ℝ U₀) (hU₁ : Differentiable ℝ U₁) (hU₂ : Differentiable ℝ U₂)
    (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) : IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ ↔
      cidgCStep B U h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) := by
  have hU : Differentiable ℝ U := fun w ↦ by
    rw [funext hsep]; exact (((hU₀ (w 0)).comp w (differentiableAt_apply (𝕜 := ℝ) 0 w)).fun_add
      ((hU₁ (w 1)).comp w (differentiableAt_apply (𝕜 := ℝ) 1 w))).fun_add
      ((hU₂ (w 2)).comp w (differentiableAt_apply (𝕜 := ℝ) 2 w))
  rw [cidgCStep_phaseEquiv_iff_repaired hU, isRemark32LiteralStep_def, isRemark32RepairedStep_def]
  refine exists_congr fun x ↦ exists_congr fun v ↦ ?_; dsimp only
  rw [coordIncDiscreteGrad_separable_symm hsep hU₀ hU₁ hU₂ x x₀,
    coordIncDiscreteGrad_separable_symm hsep hU₀ hU₁ hU₂ x x₁]

/-! ### Non-separable counterexample and uniform-harmonic non-triviality witness -/

private lemma lorentzMagMatrix_mulVec_eq (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x u : Fin 3 → ℝ) :
    (lorentzMagMatrix B x).mulVec u =
      ![u 1 * B x 2 - u 2 * B x 1, u 2 * B x 0 - u 0 * B x 2, u 0 * B x 1 - u 1 * B x 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
/-- Smooth non-separable counterexample (`B = 0`, `U x = x 0 * x 1`, `h = 2`) where `cidgCStep`
holds while `IsRemark32LiteralStep` fails. -/
theorem exists_cidgCStep_not_isRemark32LiteralStep :
    ∃ (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ),
      Differentiable ℝ U ∧ cidgCStep B U h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ∧
      ¬ IsRemark32LiteralStep B U h x₀ v₀ x₁ v₁ := by
  let B : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ 0; let U : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  have hU : Differentiable ℝ U :=
    (differentiable_apply (𝕜 := ℝ) 0).mul (differentiable_apply (𝕜 := ℝ) 1)
  refine ⟨B, U, 2, ![0, 0, 0], ![5, 2, 2], ![6, 1, 4], ![1, -4, 2], hU, ?_, ?_⟩
  · rw [cidgCStep_phaseEquiv_iff_repaired hU, isRemark32RepairedStep_def]
    refine ⟨![4, 2, 2], ![3, 2, 2], by ext i; fin_cases i <;> norm_num, ?_,
      by ext i; fin_cases i <;> norm_num, ?_⟩ <;>
      (rw [lorentzMagMatrix_mulVec_eq]; ext i; rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
        coordIncDiscreteGrad_apply_of_ne U (by fin_cases i <;> norm_num)];
        fin_cases i <;> norm_num [B, U, coordIncPrefixSucc_apply, coordIncPrefix_apply])
  · rw [isRemark32LiteralStep_def]; rintro ⟨x, v, hx1, hv1, hx2, _⟩
    have hx1_0 := congrFun hx1 0; have hx2_0 := congrFun hx2 0; have hv1_0 := congrFun hv1 0
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
      at hx1_0 hx2_0
    have hx0 : x 0 ≠ (![0, 0, 0] : Fin 3 → ℝ) 0 := by norm_num; linarith
    rw [lorentzMagMatrix_mulVec_eq] at hv1_0
    simp only [B, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      coordIncDiscreteGrad_apply_of_ne U hx0, U, coordIncPrefixSucc_apply, coordIncPrefix_apply]
      at hv1_0; norm_num at hv1_0; linarith
/-- Non-triviality witness on `uniformMagField` and `harmonicPotential` with `h = 2`. -/
theorem uniformHarmonic_cidgCStep_nontrivial :
    let x₀ : Fin 3 → ℝ := ![0, 0, 0]; let v₀ : Fin 3 → ℝ := ![5, 2, 0]
    let x₁ : Fin 3 → ℝ := ![120 / 29, -48 / 29, 0]; let v₁ : Fin 3 → ℝ := ![-79 / 29, -38 / 29, 0]
    x₁ ≠ x₀ ∧ v₁ ≠ v₀ ∧
    cidgCStep uniformMagField harmonicPotential 2 (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ∧
    IsRemark32RepairedStep uniformMagField harmonicPotential 2 x₀ v₀ x₁ v₁ ∧
    IsRemark32LiteralStep uniformMagField harmonicPotential 2 x₀ v₀ x₁ v₁ ∧
    lorentzHamiltonian harmonicPotential (phaseEquiv (x₁, v₁)) =
      lorentzHamiltonian harmonicPotential (phaseEquiv (x₀, v₀)) := by
  intro x₀ v₀ x₁ v₁; have hBdef : uniformMagField = fun _ ↦ ![0, 0, 1] := rfl
  have hsep (y : Fin 3 → ℝ) : harmonicPotential y =
      ((1 / 2 : ℝ) * y 0 ^ 2) + ((1 / 2 : ℝ) * y 1 ^ 2) + ((1 / 2 : ℝ) * y 2 ^ 2) := by
    change (1 / 2 : ℝ) * dotProduct y y = _; rw [dotProduct, Fin.sum_univ_three]; ring
  have hsq : Differentiable ℝ (fun s ↦ (1 / 2 : ℝ) * s ^ 2) := (differentiable_id.pow 2).const_mul _
  have hdg_quad (a b : Fin 3 → ℝ) :
      coordIncDiscreteGrad harmonicPotential a b = (1 / 2 : ℝ) • (a + b) := by
    ext i; by_cases hab : a i = b i
    · rw [coordIncDiscreteGrad_apply_of_eq _ hab, ← Dynamics.grad_apply, grad_harmonicPotential]
      simp [coordIncPrefix_apply, hab]; ring
    · rw [coordIncDiscreteGrad_of_sum (fun _ ↦ hsq) (fun y ↦ by rw [hsep y, Fin.sum_univ_three])
        a b i, ite_eq_right_iff.mpr fun h ↦ absurd h hab, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        show (1 / 2 : ℝ) * a i ^ 2 - (1 / 2 : ℝ) * b i ^ 2 =
          (1 / 2 : ℝ) * (a i + b i) * (a i - b i) by ring,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab)]
  have hlit : IsRemark32LiteralStep uniformMagField harmonicPotential 2 x₀ v₀ x₁ v₁ := by
    rw [isRemark32LiteralStep_def]
    refine ⟨![4, 0, 0], ![3, -2, 0], by ext i; fin_cases i <;> norm_num [x₀, v₀], ?_,
      by ext i; fin_cases i <;> norm_num [x₁, v₁], ?_⟩ <;>
      (rw [hdg_quad, lorentzMagMatrix_mulVec_eq, hBdef];
        ext i; fin_cases i <;> norm_num [x₀, v₀, x₁, v₁])
  have hsym := coordIncDiscreteGrad_separable_symm hsep hsq hsq hsq
  have hcidg :=
    (isRemark32LiteralStep_iff_cidgCStep_of_separable hsep hsq hsq hsq 2 x₀ v₀ x₁ v₁).mp hlit
  rcases id hlit with ⟨x, v, h1, h2, h3, h4⟩
  exact ⟨fun h ↦ by have h0 := congrFun h 0; norm_num [x₁, x₀] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [v₁, v₀] at h0, hcidg,
    ⟨x, v, h1, by rwa [hsym], h3, by rwa [hsym]⟩, hlit, cidgCStep_conserves_energy hcidg⟩
end TwoStageFormulations
end Papers.arxiv_2403_17322
