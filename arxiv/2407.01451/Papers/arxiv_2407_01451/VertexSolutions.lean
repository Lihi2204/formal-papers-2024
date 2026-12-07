module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.VertexClassification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Vertex Weight Instantiations in the Further Restricted RBM

This module instantiates the analytical vertex-weight classification of Section 5, Section 6,
Section 8, and Appendix B (`\label{sec:appendix for vertex terms}`, Equations (38)–(50) and
Figures 10–16) of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground
states of the toric code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`), under standard
Lean axioms.

## Main declarations

- `trivialFRRBMParams`, `trivialVertexWeights_satisfy_criteria`: verification of the trivial
  solution $(b_v, w_v) = (0, (0, 0, 0, 0))$ (Section 8).
- `anisotropicScenarioAParams`, `anisotropicScenarioAWeights_satisfy_criteria`,
  `dengIsotropicParams_eq_rescaled`, `dengScenarioA_isToricGroundState`: verification of the
  anisotropic Scenario A solution $w_v = (0, 0, \frac{\pi}{2}i, \frac{\pi}{2}i)$ ($A = -1$) and
  the Deng–Das Sarma–Li isotropic Scenario A solution $w_v = (\frac{\pi}{2}i, \frac{\pi}{2}i,
  \frac{\pi}{2}i, \frac{\pi}{2}i)$ ($A = 1$).
- `mixedScenarioBWeights`, `mixedScenarioBParams`, `mixedScenarioBWeights_satisfy_criteria`,
  `mixedScenarioB_isToricGroundState`, `mixedScenarioB_ne_zero`: concrete non-Scenario-A
  Scenario B witness $w = (0, \frac{\pi}{2}, \pi, \frac{\pi}{4})$ satisfying
  `VertexCriteriaSystem w`, `IsVertexScenarioB w`, $A = \frac{\sqrt{2}}{2} \neq 0$, and yielding a
  nonzero torus toric code ground state on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$).
- `halfPiBiasWeights`, `halfPiBiasParams`, `halfPiBias_phases`, `halfPiBias_isToricGroundState`,
  `halfPiBias_ne_zero`, `halfPiBias_satisfies_restriction`: concrete $b = \frac{\pi}{2}$ ground
  state solution (Appendix B) with $A_+ = 1 \neq -1 = A_-$ satisfying Equation (50).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-! ### Trivial and Scenario A Instantiations -/

/-- The trivial FRRBM parameter set $(a, b_v, w_{v,j}, b_f, w_{f,j}) =
(0, 0, 0, 0, \frac{\pi}{4} i)$ (Section 8). -/
noncomputable def trivialFRRBMParams : FRRBMParams :=
  rescaledVertexParams 0 (fun _ ↦ 0)

@[simp]
lemma trivialFRRBMParams_a : trivialFRRBMParams.a = 0 := by
  unfold trivialFRRBMParams; simp

@[simp]
lemma trivialFRRBMParams_bv : trivialFRRBMParams.bv = 0 := by
  unfold trivialFRRBMParams; simp

@[simp]
lemma trivialFRRBMParams_wv (j : Fin 4) : trivialFRRBMParams.wv j = 0 := by
  unfold trivialFRRBMParams; simp

@[simp]
lemma trivialFRRBMParams_bf : trivialFRRBMParams.bf = 0 := by
  unfold trivialFRRBMParams; simp

@[simp]
lemma trivialFRRBMParams_wf (j : Fin 4) :
    trivialFRRBMParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold trivialFRRBMParams; simp

/-- The trivial vertex weights $w = (0, 0, 0, 0)$ satisfy `VertexCriteriaSystem` as well as
both Scenario A and Scenario B with $A = 1$. -/
theorem trivialVertexWeights_satisfy_criteria :
    VertexCriteriaSystem (fun _ ↦ (0 : ℂ)) ∧
    IsVertexScenarioA (fun _ ↦ (0 : ℂ)) ∧
    IsVertexScenarioB (fun _ ↦ (0 : ℂ)) ∧
    vertexPhaseA (fun _ ↦ (0 : ℂ)) = 1 := by
  refine ⟨vertexCriteriaSystem_of_even_halfPi (fun _ ↦ 0) (fun _ ↦ by simp) ⟨0, rfl⟩,
    (isVertexScenarioA_def _).mpr ⟨Equiv.refl _, 0, fun _ ↦ 0, by simp, by simp, by simp, by simp⟩,
    (isVertexScenarioB_def _).mpr
      ⟨Equiv.refl _, 0, 0, 0, 0, by simp, by simp, by simp, Or.inl ⟨0, by simp⟩⟩,
    by simp⟩

/-- The anisotropic Scenario A parameter set $(a, b_v, w_{v,j}, b_f, w_{f,j}) =
(0, 0, (0, 0, \frac{\pi}{2}i, \frac{\pi}{2}i), 0, \frac{\pi}{4}i)$ (Section 6). -/
noncomputable def anisotropicScenarioAParams : FRRBMParams :=
  rescaledVertexParams 0 (fun j ↦ if j = 0 ∨ j = 1 then 0 else Real.pi / 2)

@[simp]
lemma anisotropicScenarioAParams_a : anisotropicScenarioAParams.a = 0 := by
  unfold anisotropicScenarioAParams; simp

@[simp]
lemma anisotropicScenarioAParams_bv : anisotropicScenarioAParams.bv = 0 := by
  unfold anisotropicScenarioAParams; simp

@[simp]
lemma anisotropicScenarioAParams_wv_zero : anisotropicScenarioAParams.wv 0 = 0 := by
  unfold anisotropicScenarioAParams; simp

@[simp]
lemma anisotropicScenarioAParams_wv_one : anisotropicScenarioAParams.wv 1 = 0 := by
  unfold anisotropicScenarioAParams; simp

@[simp]
lemma anisotropicScenarioAParams_wv_two :
    anisotropicScenarioAParams.wv 2 = (Real.pi / 2 : ℂ) * Complex.I := by
  unfold anisotropicScenarioAParams; simp [mul_comm]

@[simp]
lemma anisotropicScenarioAParams_wv_three :
    anisotropicScenarioAParams.wv 3 = (Real.pi / 2 : ℂ) * Complex.I := by
  unfold anisotropicScenarioAParams; simp [mul_comm]

@[simp]
lemma anisotropicScenarioAParams_bf : anisotropicScenarioAParams.bf = 0 := by
  unfold anisotropicScenarioAParams; simp

@[simp]
lemma anisotropicScenarioAParams_wf (j : Fin 4) :
    anisotropicScenarioAParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold anisotropicScenarioAParams; simp

/-- The anisotropic Scenario A vertex weights $w = (0, 0, \frac{\pi}{2}, \frac{\pi}{2})$
satisfy `VertexCriteriaSystem` and `IsVertexScenarioA` with $A = -1$. -/
theorem anisotropicScenarioAWeights_satisfy_criteria :
    let w : Fin 4 → ℂ := fun j ↦ if j = 0 ∨ j = 1 then 0 else Real.pi / 2
    VertexCriteriaSystem w ∧ IsVertexScenarioA w ∧ vertexPhaseA w = -1 := by
  intro w
  let n : Fin 4 → ℤ := fun j ↦ if j = 0 ∨ j = 1 then 0 else 1
  have hwn : ∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2) := fun j ↦ by
    fin_cases j <;> simp [w, n]
  refine ⟨vertexCriteriaSystem_of_even_halfPi n hwn ⟨1, by simp [n]⟩,
    (isVertexScenarioA_def _).mpr ⟨Equiv.refl _, 0, n, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [w, n]
  · simp [w, n]
  · simp [w, n]
  · simp [w, n]
  · rw [vertexPhaseA_def]
    have harg : w 0 + w 1 + w 2 + w 3 = Real.pi := by
      simp only [w, ↓reduceIte, or_true, true_or, Fin.reduceEq, or_self]
      ring
    rw [harg, Complex.cos_pi]

/-- Identification of `dengIsotropicParams` with the isotropic Scenario A parameter set
`rescaledVertexParams 0 (fun _ ↦ Real.pi / 2)`. -/
lemma dengIsotropicParams_eq_rescaled :
    dengIsotropicParams = rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ)) := by
  have ha : dengIsotropicParams.a = (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))).a := by
    simp
  have hbv : dengIsotropicParams.bv =
      (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))).bv := by simp
  have hwv : dengIsotropicParams.wv =
      (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))).wv := by
    funext j; simp [mul_comm]
  have hbf : dengIsotropicParams.bf =
      (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))).bf := by simp
  have hwf : dengIsotropicParams.wf =
      (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))).wf := by
    funext j; simp
  cases h1 : dengIsotropicParams
  cases h2 : rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))
  rw [h1] at ha hbv hwv hbf hwf
  rw [h2] at ha hbv hwv hbf hwf
  simp only [FRRBMParams.mk.injEq] at *
  exact ⟨ha, hbv, hwv, hbf, hwf⟩

/-- The isotropic Scenario A vertex weights $w = (\frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2},
\frac{\pi}{2})$ satisfy `VertexCriteriaSystem` and `IsVertexScenarioA` with $A = 1$, and yield
a non-zero toric code ground state on any $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem dengScenarioA_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    VertexCriteriaSystem (fun _ ↦ (Real.pi / 2 : ℂ)) ∧
    IsVertexScenarioA (fun _ ↦ (Real.pi / 2 : ℂ)) ∧
    vertexPhaseA (fun _ ↦ (Real.pi / 2 : ℂ)) = 1 ∧
    IsToricGroundState Lx Ly
      (frrbmState (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))) Lx Ly) ∧
    frrbmState (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))) Lx Ly ≠ 0 := by
  refine ⟨vertexCriteriaSystem_of_even_halfPi (fun _ ↦ 1) (fun _ ↦ by simp) ⟨2, rfl⟩,
    (isVertexScenarioA_def _).mpr ⟨Equiv.refl _, 0, fun _ ↦ 1, by simp, by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · rw [vertexPhaseA_def]
    have harg : (Real.pi / 2 : ℂ) + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi := by
      ring
    rw [harg, Complex.cos_two_pi]
  · rw [← dengIsotropicParams_eq_rescaled]
    exact dengIsotropic_isToricGroundState Lx Ly hLx hLy
  · rw [← dengIsotropicParams_eq_rescaled]
    exact dengIsotropic_ne_zero Lx Ly

/-! ### Concrete Non-Scenario-A Scenario B Ground-State Solution -/

/-- Rescaled Scenario B vertex weights $w = (0, \frac{\pi}{2}, \pi, \frac{\pi}{4})$ with three
weights in $\frac{\pi}{2}\mathbb{Z}$ and $w_3 = \frac{\pi}{4} \notin \frac{\pi}{2}\mathbb{Z}$. -/
noncomputable def mixedScenarioBWeights : Fin 4 → ℂ :=
  ![0, (Real.pi / 2 : ℂ), (Real.pi : ℂ), (Real.pi / 4 : ℂ)]

@[simp]
lemma mixedScenarioBWeights_zero : mixedScenarioBWeights 0 = 0 := by
  unfold mixedScenarioBWeights; rfl

@[simp]
lemma mixedScenarioBWeights_one : mixedScenarioBWeights 1 = (Real.pi / 2 : ℂ) := by
  unfold mixedScenarioBWeights; rfl

@[simp]
lemma mixedScenarioBWeights_two : mixedScenarioBWeights 2 = (Real.pi : ℂ) := by
  unfold mixedScenarioBWeights; rfl

@[simp]
lemma mixedScenarioBWeights_three : mixedScenarioBWeights 3 = (Real.pi / 4 : ℂ) := by
  unfold mixedScenarioBWeights; rfl

/-- Full FRRBM parameter set associated with `mixedScenarioBWeights` and $b_v = 0$. -/
noncomputable def mixedScenarioBParams : FRRBMParams :=
  rescaledVertexParams 0 mixedScenarioBWeights

@[simp]
lemma mixedScenarioBParams_a : mixedScenarioBParams.a = 0 := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_bv : mixedScenarioBParams.bv = 0 := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_wv_zero : mixedScenarioBParams.wv 0 = 0 := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_wv_one :
    mixedScenarioBParams.wv 1 = Complex.I * (Real.pi / 2 : ℂ) := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_wv_two :
    mixedScenarioBParams.wv 2 = Complex.I * (Real.pi : ℂ) := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_wv_three :
    mixedScenarioBParams.wv 3 = Complex.I * (Real.pi / 4 : ℂ) := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_bf : mixedScenarioBParams.bf = 0 := by
  unfold mixedScenarioBParams; simp

@[simp]
lemma mixedScenarioBParams_wf (j : Fin 4) :
    mixedScenarioBParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold mixedScenarioBParams; simp

/-- The non-trivial Scenario B weights $w = (0, \frac{\pi}{2}, \pi, \frac{\pi}{4})$ satisfy
`VertexCriteriaSystem`, `IsVertexScenarioB`, $A = \frac{\sqrt{2}}{2} \neq 0$, and do **not** lie
in Scenario A. -/
theorem mixedScenarioBWeights_satisfy_criteria :
    VertexCriteriaSystem mixedScenarioBWeights ∧
    IsVertexScenarioB mixedScenarioBWeights ∧
    vertexPhaseA mixedScenarioBWeights = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ∧
    vertexPhaseA mixedScenarioBWeights ≠ 0 ∧
    ¬ IsVertexScenarioA mixedScenarioBWeights := by
  have hA_val : vertexPhaseA mixedScenarioBWeights = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [vertexPhaseA_def, mixedScenarioBWeights_zero, mixedScenarioBWeights_one,
      mixedScenarioBWeights_two, mixedScenarioBWeights_three]
    have harg : (0 : ℂ) + Real.pi / 2 + Real.pi + Real.pi / 4 =
        -(Real.pi / 4 : ℂ) + 2 * Real.pi := by ring
    rw [harg, Complex.cos_add_two_pi, Complex.cos_neg,
      show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hA_ne : vertexPhaseA mixedScenarioBWeights ≠ 0 := by
    rw [hA_val]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hCrit : VertexCriteriaSystem mixedScenarioBWeights := by
    refine vertexCriteriaSystem_of_three_halfPi_perm (Equiv.refl _) 0 1 2 ?_ ?_ ?_ hA_ne
    · simp
    · simp
    · simp; ring
  have hScenB : IsVertexScenarioB mixedScenarioBWeights :=
    (isVertexScenarioB_def _).mpr ⟨Equiv.refl _, 0, 0, 1, 2,
      by simp, by simp, by simp; ring,
      Or.inl ⟨0, by simp⟩⟩
  have hNotA : ¬ IsVertexScenarioA mixedScenarioBWeights := by
    intro hA
    obtain ⟨n, hwn, _, _⟩ := (vertexScenarioA_classification hCrit hA).2
    have h3 : (Real.pi / 4 : ℝ) = (n 3 : ℝ) * (Real.pi / 2) := by
      apply Complex.ofReal_injective
      simpa [mixedScenarioBWeights_three] using hwn 3
    have h2 : (2 * n 3 : ℤ) = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hr : ((2 * n 3 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        have hmul : 4 * (Real.pi / 4) = 4 * ((n 3 : ℝ) * (Real.pi / 2)) :=
          congr_arg (4 * ·) h3
        have hdiff : Real.pi * (1 - 2 * (n 3 : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h0 | h1
        · exact False.elim (hpi h0)
        · linarith
      exact Int.cast_injective hr
    omega
  exact ⟨hCrit, hScenB, hA_val, hA_ne, hNotA⟩

/-- On every $L_x \times L_y$ torus ($L_x, L_y \ge 2$), the concrete Scenario B parameter set
`mixedScenarioBParams` yields an exact 2D toric code ground state. -/
theorem mixedScenarioB_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState mixedScenarioBParams Lx Ly) := by
  unfold mixedScenarioBParams
  exact rescaledVertexParams_isToricGroundState_of_vertexCriteriaSystem
    mixedScenarioBWeights_satisfy_criteria.1 Lx Ly hLx hLy

/-- The concrete Scenario B FRRBM state `frrbmState mixedScenarioBParams Lx Ly` is non-zero. -/
theorem mixedScenarioB_ne_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmState mixedScenarioBParams Lx Ly ≠ 0 := by
  intro hzero
  have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp (configS1 Lx Ly)) hzero
  simp only [frrbmState_apply, WithLp.ofLp_zero, Pi.zero_apply] at hval
  apply (frrbmWave_rescaled_configS1_ne_zero_iff 0 mixedScenarioBWeights Lx Ly).mpr _ hval
  rw [vertexPhaseANeg_zero]
  exact mixedScenarioBWeights_satisfy_criteria.2.2.2.1

/-! ### Concrete $b = \frac{\pi}{2}$ Ground-State Solution (Appendix B) -/

/-- Rescaled vertex weights $w = (0, \frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2})$ paired with
bias $b = \frac{\pi}{2}$ (Appendix B). -/
noncomputable def halfPiBiasWeights : Fin 4 → ℂ :=
  ![0, (Real.pi / 2 : ℂ), (Real.pi / 2 : ℂ), (Real.pi / 2 : ℂ)]

@[simp]
lemma halfPiBiasWeights_zero : halfPiBiasWeights 0 = 0 := by
  unfold halfPiBiasWeights; rfl

@[simp]
lemma halfPiBiasWeights_one : halfPiBiasWeights 1 = (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasWeights; rfl

@[simp]
lemma halfPiBiasWeights_two : halfPiBiasWeights 2 = (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasWeights; rfl

@[simp]
lemma halfPiBiasWeights_three : halfPiBiasWeights 3 = (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasWeights; rfl

/-- Full FRRBM parameter set `rescaledVertexParams (Real.pi / 2) halfPiBiasWeights`
with bias $b = \frac{\pi}{2}$ (Appendix B). -/
noncomputable def halfPiBiasParams : FRRBMParams :=
  rescaledVertexParams (Real.pi / 2) halfPiBiasWeights

@[simp]
lemma halfPiBiasParams_a : halfPiBiasParams.a = 0 := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_bv : halfPiBiasParams.bv = Complex.I * (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_wv_zero : halfPiBiasParams.wv 0 = 0 := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_wv_one : halfPiBiasParams.wv 1 = Complex.I * (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_wv_two : halfPiBiasParams.wv 2 = Complex.I * (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_wv_three : halfPiBiasParams.wv 3 = Complex.I * (Real.pi / 2 : ℂ) := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_bf : halfPiBiasParams.bf = 0 := by
  unfold halfPiBiasParams; simp

@[simp]
lemma halfPiBiasParams_wf (j : Fin 4) :
    halfPiBiasParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold halfPiBiasParams; simp

/-- Exact $A_+$ and $A_-$ phases for $(b, w) = (\frac{\pi}{2}, (0, \frac{\pi}{2}, \frac{\pi}{2},
\frac{\pi}{2}))$: $A_+ = \cos(2\pi) = 1$ while $A_- = \cos(-\pi) = -1$. -/
theorem halfPiBias_phases :
    vertexPhaseAPos (Real.pi / 2) halfPiBiasWeights = 1 ∧
    vertexPhaseANeg (Real.pi / 2) halfPiBiasWeights = -1 := by
  constructor
  · rw [vertexPhaseAPos_def, halfPiBiasWeights_zero, halfPiBiasWeights_one,
      halfPiBiasWeights_two, halfPiBiasWeights_three]
    have harg : (Real.pi / 2 : ℂ) + 0 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 =
        2 * Real.pi := by ring
    rw [harg, Complex.cos_two_pi]
  · rw [vertexPhaseANeg_def, halfPiBiasWeights_zero, halfPiBiasWeights_one,
      halfPiBiasWeights_two, halfPiBiasWeights_three]
    have harg : (Real.pi / 2 : ℂ) - 0 - Real.pi / 2 - Real.pi / 2 - Real.pi / 2 =
        -Real.pi := by ring
    rw [harg, Complex.cos_neg, Complex.cos_pi]

/-- On every $L_x \times L_y$ torus ($L_x, L_y \ge 2$), `halfPiBiasParams` yields an exact 2D toric
code ground state with $b = \frac{\pi}{2}$ (Appendix B). -/
theorem halfPiBias_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState halfPiBiasParams Lx Ly) := by
  unfold halfPiBiasParams
  refine rescaledVertexParams_isToricGroundState_of_all_halfPi (Real.pi / 2) ![0, 1, 1, 1] ?_
    Lx Ly hLx hLy
  intro j
  fin_cases j <;> simp

/-- The $b = \frac{\pi}{2}$ ground state `frrbmState halfPiBiasParams Lx Ly` is non-zero. -/
theorem halfPiBias_ne_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmState halfPiBiasParams Lx Ly ≠ 0 := by
  intro hzero
  have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp (configS1 Lx Ly)) hzero
  simp only [frrbmState_apply, WithLp.ofLp_zero, Pi.zero_apply] at hval
  apply (frrbmWave_rescaled_configS1_ne_zero_iff (Real.pi / 2) halfPiBiasWeights Lx Ly).mpr _ hval
  rw [halfPiBias_phases.2]
  norm_num

/-- `halfPiBiasParams` satisfies the $b$-restriction identity Equation (50):
$\cos^4(\frac{\pi}{2} - \sum w_j) = \cos^4(\frac{\pi}{2} + \sum w_j)$. -/
theorem halfPiBias_satisfies_restriction :
    Complex.cos ((Real.pi / 2 : ℂ) - halfPiBiasWeights 0 - halfPiBiasWeights 1 -
      halfPiBiasWeights 2 - halfPiBiasWeights 3) ^ 4 =
      Complex.cos ((Real.pi / 2 : ℂ) + halfPiBiasWeights 0 + halfPiBiasWeights 1 +
        halfPiBiasWeights 2 + halfPiBiasWeights 3) ^ 4 := by
  have hgs33 : IsToricGroundState 3 3
      (frrbmState (rescaledVertexParams (Real.pi / 2) halfPiBiasWeights) 3 3) :=
    halfPiBias_isToricGroundState 3 3 (by norm_num) (by norm_num)
  have hgs44 : IsToricGroundState 4 4
      (frrbmState (rescaledVertexParams (Real.pi / 2) halfPiBiasWeights) 4 4) :=
    halfPiBias_isToricGroundState 4 4 (by norm_num) (by norm_num)
  have hAm : vertexPhaseANeg (Real.pi / 2) halfPiBiasWeights ≠ 0 := by
    rw [halfPiBias_phases.2]; norm_num
  have hS1 :
      frrbmWave (rescaledVertexParams (Real.pi / 2) halfPiBiasWeights) 4 4 (configS1 4 4) ≠ 0 :=
    (frrbmWave_rescaled_configS1_ne_zero_iff (Real.pi / 2) halfPiBiasWeights 4 4).mpr hAm
  exact vertexBiasRestriction_of_isToricGroundState hgs33 hgs44 hS1

end

end Papers.arxiv_2407_01451
