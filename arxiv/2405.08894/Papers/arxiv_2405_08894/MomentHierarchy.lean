module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.ScalingConditions

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Compactified Polynomial Formulation, Relaxed Moments, and Hierarchy Convergence

This module formalizes Section 3.3 of Marek Tyburec, Michal Kočvara, Marouan Handa, and Jan
Zeman, *Global weight optimization of frame structures under free-vibration eigenvalue
constraints* (`arXiv:2405.08894`).

## Main declarations

- Compactified and `[-1, 1]`-scaled problem `\label{eq:opt_po}`:
  `FrameProblem.scaleVar`, `FrameProblem.unscaleVar`, `FrameProblem.scaledWeight`,
  `FrameProblem.IsScaledOptFeasible`, `FrameProblem.scaledOptVal`,
  `FrameProblem.scaledOptVal_eq_sdpOptVal`, `FrameProblem.scaledOpt_minimizer_iff`.
- Block-diagonal polynomial matrix encoding and Archimedean property (Proposition at L614):
  `FrameGIdx`, `FrameProblem.framePolyG`, `FrameProblem.scaledWeightPoly`,
  `FrameProblem.framePolyG_isSymm`, `FrameProblem.posSemidef_framePolyG_eval_iff`,
  `FrameProblem.framePolyG_isMatrixArchimedean`, `FrameProblem.tendsto_frameLasserreVal`.
- Relaxed monomial areas `\label{eq:rel_a_1}`–`\label{eq:rel_a_3}` and Proposition
  `\label{prop:inertia}`:
  `FrameProblem.relaxedArea1`, `FrameProblem.relaxedArea2`, `FrameProblem.relaxedArea3`,
  `FrameProblem.relaxedArea_eq_zero_of_relaxedArea1_eq_zero`,
  `FrameProblem.relaxedArea1_pos_of_relaxedArea2_pos`,
  `FrameProblem.relaxedArea1_pos_of_relaxedArea3_pos`.
- Lifted matrix inequalities from relaxed moments:
  `FrameProblem.box_nonneg_of_momentFeasible`, `FrameProblem.liftedStiffness`,
  `FrameProblem.fv_relaxed_posSemidef_of_momentFeasible`,
  `FrameProblem.static_relaxed_posSemidef_of_momentFeasible`
  (upper-bound extraction `\label{th:ub}`, and global `ε`-optimality
  continue in `HierarchyUpperBounds.lean`, and `\label{th:convergence_up}` continues in
  `HierarchyConvergence.lean`).
-/

public section

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

namespace FrameProblem

/-! ### Compactification and `[-1, 1]` Variable Scaling -/

section ScaledCompactification

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}

/-- Scaled objective `\label{eq:opt_objective_po}`: `(wBar / 2) (n_e + ∑ e, a_{s,e})`. -/
@[expose] noncomputable def scaledWeight [Fintype Elem] (wBar : ℝ) (a_s : Elem → ℝ) : ℝ :=
  wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, a_s e)

theorem scaledWeight_def [Fintype Elem] (wBar : ℝ) (a_s : Elem → ℝ) :
    scaledWeight wBar a_s = wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, a_s e) := rfl

section WithFrame

variable [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Rescaled cross-section area mapping `a_s ∈ [-1, 1]^{n_e}` to
`a_e = (wBar / (2 ρ_e ℓ_e)) (a_{s,e} + 1)`. -/
@[expose] noncomputable def scaleVar (wBar : ℝ) (a_s : Elem → ℝ) (e : Elem) : ℝ :=
  wBar / (2 * P.density e * P.len e) * (a_s e + 1)

omit [Fintype Elem] in
theorem scaleVar_def (wBar : ℝ) (a_s : Elem → ℝ) (e : Elem) :
    P.scaleVar wBar a_s e = wBar / (2 * P.density e * P.len e) * (a_s e + 1) := rfl

/-- Inverse scaling mapping `a_e` to `a_{s,e} = (2 ρ_e ℓ_e / wBar) a_e - 1`. -/
@[expose] noncomputable def unscaleVar (wBar : ℝ) (a : Elem → ℝ) (e : Elem) : ℝ :=
  2 * P.density e * P.len e / wBar * a e - 1

omit [Fintype Elem] in
theorem unscaleVar_def (wBar : ℝ) (a : Elem → ℝ) (e : Elem) :
    P.unscaleVar wBar a e = 2 * P.density e * P.len e / wBar * a e - 1 := rfl

omit [Fintype Elem] in
theorem scaleVar_unscaleVar {wBar : ℝ} (hw : wBar ≠ 0) (a : Elem → ℝ) :
    P.scaleVar wBar (P.unscaleVar wBar a) = a := by
  ext e
  have hρ : P.density e ≠ 0 := (P.densityPos e).ne'
  have hl : P.len e ≠ 0 := (P.lenPos e).ne'
  simp only [scaleVar_def, unscaleVar_def]
  field_simp [hw, hρ, hl]
  ring

omit [Fintype Elem] in
theorem unscaleVar_scaleVar {wBar : ℝ} (hw : wBar ≠ 0) (a_s : Elem → ℝ) :
    P.unscaleVar wBar (P.scaleVar wBar a_s) = a_s := by
  ext e
  have hρ : P.density e ≠ 0 := (P.densityPos e).ne'
  have hl : P.len e ≠ 0 := (P.lenPos e).ne'
  simp only [scaleVar_def, unscaleVar_def]
  field_simp [hw, hρ, hl]
  ring

theorem weight_scaleVar (wBar : ℝ) (a_s : Elem → ℝ) :
    P.weight (P.scaleVar wBar a_s) = scaledWeight wBar a_s := by
  rw [weight_def, scaledWeight_def]
  have hterm : ∀ e : Elem, P.density e * P.len e * P.scaleVar wBar a_s e =
      wBar / 2 * (a_s e + 1) := fun e ↦ by
    have hρ : P.density e ≠ 0 := (P.densityPos e).ne'
    have hl : P.len e ≠ 0 := (P.lenPos e).ne'
    rw [scaleVar_def]
    field_simp [hρ, hl]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-- Feasibility predicate for the compactified scaled formulation `\label{eq:opt_po}`. -/
@[expose] def IsScaledOptFeasible (wBar : ℝ) (a_s : Elem → ℝ) : Prop :=
  (∀ j : Lfv, (P.vibK j (P.scaleVar wBar a_s) -
      P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)).PosSemidef) ∧
    (∀ j : Ls, (P.staticBlock j (P.scaleVar wBar a_s)).PosSemidef) ∧
    0 ≤ 2 - (Fintype.card Elem : ℝ) - ∑ e : Elem, a_s e ∧
    (∀ e : Elem, 0 ≤ 1 - a_s e ^ 2)

theorem isScaledOptFeasible_def (wBar : ℝ) (a_s : Elem → ℝ) :
    P.IsScaledOptFeasible wBar a_s =
      ((∀ j : Lfv, (P.vibK j (P.scaleVar wBar a_s) -
          P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)).PosSemidef) ∧
        (∀ j : Ls, (P.staticBlock j (P.scaleVar wBar a_s)).PosSemidef) ∧
        0 ≤ 2 - (Fintype.card Elem : ℝ) - ∑ e : Elem, a_s e ∧
        (∀ e : Elem, 0 ≤ 1 - a_s e ^ 2)) := rfl

/-- Optimal objective value of `\label{eq:opt_po}`. -/
@[expose] noncomputable def scaledOptVal (wBar : ℝ) : ℝ :=
  sInf {w : ℝ | ∃ a_s : Elem → ℝ, P.IsScaledOptFeasible wBar a_s ∧ w = scaledWeight wBar a_s}

theorem scaledOptVal_def (wBar : ℝ) :
    P.scaledOptVal wBar =
      sInf {w : ℝ | ∃ a_s : Elem → ℝ, P.IsScaledOptFeasible wBar a_s ∧
        w = scaledWeight wBar a_s} := rfl

theorem isSdpFeasible_scaleVar_of_scaledOptFeasible {wBar : ℝ} (hw : 0 < wBar) {a_s : Elem → ℝ}
    (h : P.IsScaledOptFeasible wBar a_s) :
    P.IsSdpFeasible (P.scaleVar wBar a_s) ∧ P.weight (P.scaleVar wBar a_s) ≤ wBar := by
  rcases h with ⟨hfv, hst, hwt, hbox⟩
  have ha : ∀ e, 0 ≤ P.scaleVar wBar a_s e := fun e ↦ by
    have hsq : a_s e ^ 2 ≤ 1 ^ 2 := by simpa only [one_pow] using (sub_nonneg.mp (hbox e))
    have hle : -1 ≤ a_s e := (abs_le_of_sq_le_sq' hsq zero_le_one).1
    rw [scaleVar_def]
    exact mul_nonneg (div_nonneg hw.le (by positivity [P.densityPos e, P.lenPos e])) (by linarith)
  refine ⟨(P.isSdpFeasible_def _).mpr ⟨ha, hfv, hst⟩, ?_⟩
  rw [P.weight_scaleVar, scaledWeight_def]
  have hsum : (Fintype.card Elem : ℝ) + ∑ e : Elem, a_s e ≤ 2 := by linarith
  nlinarith

theorem isScaledOptFeasible_unscaleVar_of_sdpFeasible {wBar : ℝ} (hw : 0 < wBar) {a : Elem → ℝ}
    (hsdp : P.IsSdpFeasible a) (hle : P.weight a ≤ wBar) :
    P.IsScaledOptFeasible wBar (P.unscaleVar wBar a) := by
  rw [isSdpFeasible_def] at hsdp
  rcases hsdp with ⟨ha, hfv, hst⟩
  rw [isScaledOptFeasible_def, P.scaleVar_unscaleVar hw.ne']
  refine ⟨hfv, hst, ?_, fun e ↦ ?_⟩
  · have hwt : P.weight (P.scaleVar wBar (P.unscaleVar wBar a)) ≤ wBar := by
      rwa [P.scaleVar_unscaleVar hw.ne']
    rw [P.weight_scaleVar, scaledWeight_def] at hwt
    have hsum : (Fintype.card Elem : ℝ) + ∑ e : Elem, P.unscaleVar wBar a e ≤ 2 := by
      nlinarith
    linarith
  · have hterm_le : P.density e * P.len e * a e ≤ P.weight a := by
      rw [weight_def]
      refine Finset.single_le_sum (f := fun e' ↦ P.density e' * P.len e' * a e')
        (fun e' _ ↦ mul_nonneg (mul_nonneg (P.densityPos e').le (P.lenPos e').le) (ha e'))
        (Finset.mem_univ e)
    have hbound : 0 ≤ 2 * P.density e * P.len e / wBar * a e :=
      mul_nonneg (div_nonneg (by positivity [P.densityPos e, P.lenPos e]) hw.le) (ha e)
    have hupper : 2 * P.density e * P.len e / wBar * a e ≤ 2 := by
      have h1 : 2 * (P.density e * P.len e * a e) ≤ 2 * wBar := by linarith [hterm_le, hle]
      rw [div_mul_eq_mul_div, div_le_iff₀ hw]
      linarith
    have hu_eq : P.unscaleVar wBar a e = 2 * P.density e * P.len e / wBar * a e - 1 := rfl
    have hsq : P.unscaleVar wBar a e ^ 2 ≤ 1 := by nlinarith [hu_eq]
    linarith

/-- Equivalence of optimal values between `\label{eq:opt}` and `\label{eq:opt_po}` (`L610`). -/
theorem scaledOptVal_eq_sdpOptVal {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) :
    P.scaledOptVal wBar = P.sdpOptVal := by
  have ha₀_s : P.IsScaledOptFeasible wBar (P.unscaleVar wBar a₀) :=
    P.isScaledOptFeasible_unscaleVar_of_sdpFeasible hw ha₀ hw₀
  have hbdd_sdp : BddBelow {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a} :=
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact P.weight_nonneg ha.1⟩
  have hbdd_sc : BddBelow {w : ℝ | ∃ a_s : Elem → ℝ, P.IsScaledOptFeasible wBar a_s ∧
      w = scaledWeight wBar a_s} := ⟨0, by
    rintro _ ⟨a_s, hs, rfl⟩
    rw [← P.weight_scaleVar wBar a_s]
    exact P.weight_nonneg (P.isSdpFeasible_scaleVar_of_scaledOptFeasible hw hs).1.1⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨P.weight a₀, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    by_cases hle : P.weight a ≤ wBar
    · refine csInf_le hbdd_sc ⟨P.unscaleVar wBar a,
        P.isScaledOptFeasible_unscaleVar_of_sdpFeasible hw ha hle, ?_⟩
      rw [← P.weight_scaleVar, P.scaleVar_unscaleVar hw.ne']
    · have hs_le : P.scaledOptVal wBar ≤ P.weight a₀ := by
        refine csInf_le hbdd_sc ⟨P.unscaleVar wBar a₀, ha₀_s, ?_⟩
        rw [← P.weight_scaleVar, P.scaleVar_unscaleVar hw.ne']
      linarith
  · refine le_csInf ⟨scaledWeight wBar (P.unscaleVar wBar a₀),
        P.unscaleVar wBar a₀, ha₀_s, rfl⟩ ?_
    rintro _ ⟨a_s, hs, rfl⟩
    rw [← P.weight_scaleVar]
    exact csInf_le hbdd_sdp ⟨P.scaleVar wBar a_s,
      (P.isSdpFeasible_scaleVar_of_scaledOptFeasible hw hs).1, rfl⟩

/-- Exact equivalence of global minimizer sets between `\label{eq:opt_po}` and `\label{eq:opt}`
(`L610`). -/
theorem scaledOpt_minimizer_iff {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) (a_s : Elem → ℝ) :
    (P.IsScaledOptFeasible wBar a_s ∧ scaledWeight wBar a_s = P.scaledOptVal wBar) ↔
      (P.IsSdpFeasible (P.scaleVar wBar a_s) ∧
        P.weight (P.scaleVar wBar a_s) = P.sdpOptVal) := by
  have hval := P.scaledOptVal_eq_sdpOptVal hw ha₀ hw₀
  have hsdp_le_wBar : P.sdpOptVal ≤ wBar := by
    have hbdd : BddBelow {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a} :=
      ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact P.weight_nonneg ha.1⟩
    exact (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans hw₀
  rw [hval]
  constructor
  · rintro ⟨hs, heq⟩
    exact ⟨(P.isSdpFeasible_scaleVar_of_scaledOptFeasible hw hs).1,
      by rw [P.weight_scaleVar, heq]⟩
  · rintro ⟨hsdp, heq⟩
    have hle : P.weight (P.scaleVar wBar a_s) ≤ wBar := heq ▸ hsdp_le_wBar
    have hs := P.isScaledOptFeasible_unscaleVar_of_sdpFeasible hw hsdp hle
    rw [P.unscaleVar_scaleVar hw.ne'] at hs
    exact ⟨hs, by rw [← P.weight_scaleVar, heq]⟩

end WithFrame

end ScaledCompactification

/-! ### Polynomial Matrix Encoding & Archimedean Property -/

section PolynomialEncoding

/-- Combined block index type for the polynomial matrix inequality of `\label{eq:opt_po}`:
free-vibration blocks (`Lfv`), static compliance blocks (`Ls`), the tightening weight block
(`Unit`), and box bound blocks (`Elem`). -/
abbrev FrameGIdx (Elem Ls Lfv : Type*) (DofS : Ls → Type*) (DofV : Lfv → Type*) :=
  (Σ j : Lfv, DofV j) ⊕ (Σ j : Ls, Fin 1 ⊕ DofS j) ⊕ Unit ⊕ Elem

/-- Polynomial scaled weight objective `\label{eq:opt_objective_po}`. -/
@[expose] noncomputable def scaledWeightPoly (Elem : Type*) [Fintype Elem] (wBar : ℝ) :
    MvPolynomial Elem ℝ :=
  C (wBar / 2) * (C (Fintype.card Elem : ℝ) + ∑ e : Elem, X e)

theorem scaledWeightPoly_def (Elem : Type*) [Fintype Elem] (wBar : ℝ) :
    scaledWeightPoly Elem wBar = C (wBar / 2) * (C (Fintype.card Elem : ℝ) + ∑ e : Elem, X e) :=
  rfl

theorem eval_scaledWeightPoly {Elem : Type*} [Fintype Elem] (wBar : ℝ) (a_s : Elem → ℝ) :
    eval a_s (scaledWeightPoly Elem wBar) = scaledWeight wBar a_s := by
  simp [scaledWeightPoly, scaledWeight_def]

/-- Tightening weight constraint polynomial `\label{eq:opt_weight_po}`:
`2 - n_e - ∑ e, X e`. -/
@[expose] noncomputable def weightPoly (Elem : Type*) [Fintype Elem] : MvPolynomial Elem ℝ :=
  C (2 - (Fintype.card Elem : ℝ)) - ∑ e : Elem, X e

theorem weightPoly_def (Elem : Type*) [Fintype Elem] :
    weightPoly Elem = C (2 - (Fintype.card Elem : ℝ)) - ∑ e : Elem, X e := rfl

theorem eval_weightPoly {Elem : Type*} [Fintype Elem] (a_s : Elem → ℝ) :
    eval a_s (weightPoly Elem) = 2 - (Fintype.card Elem : ℝ) - ∑ e : Elem, a_s e := by
  simp [weightPoly]

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Polynomial scaling factor `(wBar / (2 ρ_e ℓ_e)) (X e + 1)` representing `a_e`. -/
@[expose] noncomputable def scalePoly (wBar : ℝ) (e : Elem) : MvPolynomial Elem ℝ :=
  C (wBar / (2 * P.density e * P.len e)) * (X e + 1)

omit [Fintype Elem] in
theorem scalePoly_def (wBar : ℝ) (e : Elem) :
    P.scalePoly wBar e = C (wBar / (2 * P.density e * P.len e)) * (X e + 1) := rfl

omit [Fintype Elem] in
theorem eval_scalePoly (wBar : ℝ) (e : Elem) (a_s : Elem → ℝ) :
    eval a_s (P.scalePoly wBar e) = P.scaleVar wBar a_s e := by
  simp [scalePoly, scaleVar_def]

/-- Polynomial stiffness matrix `K(a_s)` in scaled variables `a_s`. -/
@[expose] noncomputable def polyStiffnessPoly {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ)
    (wBar : ℝ) : Matrix n n (MvPolynomial Elem ℝ) :=
  ∑ e : Elem, (P.scalePoly wBar e • (K1 e).map C +
    (P.scalePoly wBar e) ^ 2 • (K2 e).map C +
    (P.scalePoly wBar e) ^ 3 • (K3 e).map C)

theorem polyStiffnessPoly_def {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ) (wBar : ℝ) :
    P.polyStiffnessPoly K1 K2 K3 wBar =
      ∑ e : Elem, (P.scalePoly wBar e • (K1 e).map C +
        (P.scalePoly wBar e) ^ 2 • (K2 e).map C +
        (P.scalePoly wBar e) ^ 3 • (K3 e).map C) := rfl

/-- Polynomial mass matrix `M(a_s)` in scaled variables `a_s`. -/
@[expose] noncomputable def affineMassPoly {n : Type*} (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (wBar : ℝ) : Matrix n n (MvPolynomial Elem ℝ) :=
  M0.map C + ∑ e : Elem, P.scalePoly wBar e • (M1 e).map C

theorem affineMassPoly_def {n : Type*} (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (wBar : ℝ) :
    P.affineMassPoly M0 M1 wBar = M0.map C + ∑ e : Elem, P.scalePoly wBar e • (M1 e).map C := rfl

/-- Polynomial compliance block `\label{eq:opt_static_po}` in scaled variables `a_s`. -/
@[expose] noncomputable def staticBlockPoly (wBar : ℝ) (j : Ls) :
    Matrix (Fin 1 ⊕ DofS j) (Fin 1 ⊕ DofS j) (MvPolynomial Elem ℝ) :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ C (P.cBar j))
    (Matrix.of fun _ k ↦ C (-P.force j k))
    (Matrix.of fun i _ ↦ C (-P.force j i))
    (P.polyStiffnessPoly (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) wBar)

theorem staticBlockPoly_def (wBar : ℝ) (j : Ls) :
    P.staticBlockPoly wBar j =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ C (P.cBar j))
        (Matrix.of fun _ k ↦ C (-P.force j k))
        (Matrix.of fun i _ ↦ C (-P.force j i))
        (P.polyStiffnessPoly (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) wBar) := rfl

/-- Polynomial free-vibration block `\label{eq:opt_fv_po}` in scaled variables `a_s`. -/
@[expose] noncomputable def vibBlockPoly (wBar : ℝ) (j : Lfv) :
    Matrix (DofV j) (DofV j) (MvPolynomial Elem ℝ) :=
  P.polyStiffnessPoly (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) wBar -
    (C (P.lambdaBar j) : MvPolynomial Elem ℝ) • P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar

theorem vibBlockPoly_def (wBar : ℝ) (j : Lfv) :
    P.vibBlockPoly wBar j =
      P.polyStiffnessPoly (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) wBar -
        (C (P.lambdaBar j) : MvPolynomial Elem ℝ) •
          P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar := rfl

/-- Combined block-diagonal polynomial matrix `G(a_s)` encoding `\label{eq:opt_fv_po}`–
`\label{eq:opt_nonneg_po}` (`Proposition` at L614). -/
@[expose] noncomputable def framePolyG (wBar : ℝ) :
    Matrix (FrameGIdx Elem Ls Lfv DofS DofV) (FrameGIdx Elem Ls Lfv DofS DofV)
      (MvPolynomial Elem ℝ) :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl ⟨j, r⟩, Sum.inl ⟨j', s⟩ =>
        @dite _ (j = j') (Classical.propDecidable _)
          (fun h ↦ P.vibBlockPoly wBar j r (h ▸ s)) (fun _ ↦ 0)
    | Sum.inr (Sum.inl ⟨j, r⟩), Sum.inr (Sum.inl ⟨j', s⟩) =>
        @dite _ (j = j') (Classical.propDecidable _)
          (fun h ↦ P.staticBlockPoly wBar j r (h ▸ s)) (fun _ ↦ 0)
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inl _)) => weightPoly Elem
    | Sum.inr (Sum.inr (Sum.inr e)), Sum.inr (Sum.inr (Sum.inr e')) =>
        @ite _ (e = e') (Classical.propDecidable _) (1 - X e ^ 2) 0
    | _, _ => 0

theorem framePolyG_apply_box (wBar : ℝ) (e : Elem) :
    P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e)))
      (Sum.inr (Sum.inr (Sum.inr e))) = 1 - X e ^ 2 := by
  simp [framePolyG]

theorem framePolyG_apply_eq_zero_or (wBar : ℝ) (p q : FrameGIdx Elem Ls Lfv DofS DofV) :
    P.framePolyG wBar p q = 0 ∨
    (∃ (j : Lfv) (r s : DofV j), p = Sum.inl ⟨j, r⟩ ∧ q = Sum.inl ⟨j, s⟩ ∧
      P.framePolyG wBar p q = P.vibBlockPoly wBar j r s) ∨
    (∃ (j : Ls) (r s : Fin 1 ⊕ DofS j),
      p = Sum.inr (Sum.inl ⟨j, r⟩) ∧ q = Sum.inr (Sum.inl ⟨j, s⟩) ∧
      P.framePolyG wBar p q = P.staticBlockPoly wBar j r s) ∨
    P.framePolyG wBar p q = weightPoly Elem ∨
    (∃ e : Elem, P.framePolyG wBar p q = 1 - X e ^ 2) := by
  rcases p with ⟨j, r⟩ | ⟨j, r⟩ | ⟨⟩ | e <;> rcases q with ⟨j', s⟩ | ⟨j', s⟩ | ⟨⟩ | e'
  · dsimp [framePolyG]
    by_cases h : j = j'
    · subst h
      exact Or.inr <| Or.inl ⟨j, r, s, rfl, rfl, by simp⟩
    · exact Or.inl (by simp [h])
  all_goals try exact Or.inl rfl
  · dsimp [framePolyG]
    by_cases h : j = j'
    · subst h
      exact Or.inr <| Or.inr <| Or.inl ⟨j, r, s, rfl, rfl, by simp⟩
    · exact Or.inl (by simp [h])
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
  · dsimp [framePolyG]
    by_cases h : e = e'
    · subst h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨e, by simp⟩
    · exact Or.inl (by simp [h])

theorem map_eval_polyStiffnessPoly {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ)
    (wBar : ℝ) (a_s : Elem → ℝ) :
    (P.polyStiffnessPoly K1 K2 K3 wBar).map (eval a_s) =
      polyStiffness K1 K2 K3 (P.scaleVar wBar a_s) := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.map_apply, polyStiffnessPoly, polyStiffness_def, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_add, map_mul, map_pow,
    eval_C, P.eval_scalePoly]

theorem map_eval_affineMassPoly {n : Type*} (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ)
    (wBar : ℝ) (a_s : Elem → ℝ) :
    (P.affineMassPoly M0 M1 wBar).map (eval a_s) =
      affineMass M0 M1 (P.scaleVar wBar a_s) := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.map_apply, affineMassPoly, affineMass_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, eval_C,
    P.eval_scalePoly]

theorem map_eval_staticBlockPoly (wBar : ℝ) (j : Ls) (a_s : Elem → ℝ) :
    (P.staticBlockPoly wBar j).map (eval a_s) = P.staticBlock j (P.scaleVar wBar a_s) := by
  refine Matrix.ext fun p q ↦ ?_
  rcases p with i | i <;> rcases q with k | k
  · simp [staticBlockPoly, staticBlock_def, complianceBlock_def]
  · simp [staticBlockPoly, staticBlock_def, complianceBlock_def]
  · simp [staticBlockPoly, staticBlock_def, complianceBlock_def]
  · have hk := congrFun (congrFun (P.map_eval_polyStiffnessPoly
      (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) wBar a_s) i) k
    simpa [staticBlockPoly, staticBlock_def, complianceBlock_def, staticK_def] using hk

theorem map_eval_vibBlockPoly (wBar : ℝ) (j : Lfv) (a_s : Elem → ℝ) :
    (P.vibBlockPoly wBar j).map (eval a_s) =
      P.vibK j (P.scaleVar wBar a_s) - P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s) := by
  refine Matrix.ext fun p q ↦ ?_
  have hk := congrFun (congrFun (P.map_eval_polyStiffnessPoly
    (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) wBar a_s) p) q
  have hm := congrFun (congrFun (P.map_eval_affineMassPoly
    (P.mass0 j) (P.mass1 j) wBar a_s) p) q
  simp only [Matrix.map_apply] at hk hm
  simp only [Matrix.map_apply, vibBlockPoly, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_mul, eval_C, hk, hm, vibK_def, vibM_def]

private lemma polyStiffnessPoly_isSymm {n : Type*} {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) (wBar : ℝ) :
    (P.polyStiffnessPoly K1 K2 K3 wBar).IsSymm := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.transpose_apply, polyStiffnessPoly, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro e _
  have s1 := Matrix.isHermitian_iff_isSymm.mp (hK1 e).isHermitian
  have s2 := Matrix.isHermitian_iff_isSymm.mp (hK2 e).isHermitian
  have s3 := Matrix.isHermitian_iff_isSymm.mp (hK3 e).isHermitian
  have e1 : K1 e q p = K1 e p q := congrFun (congrFun s1 p) q
  have e2 : K2 e q p = K2 e p q := congrFun (congrFun s2 p) q
  have e3 : K3 e q p = K3 e p q := congrFun (congrFun s3 p) q
  rw [e1, e2, e3]

private lemma affineMassPoly_isSymm {n : Type*} {M0 : Matrix n n ℝ}
    {M1 : Elem → Matrix n n ℝ} (hM0 : M0.PosSemidef) (hM1 : ∀ e, (M1 e).PosSemidef)
    (wBar : ℝ) :
    (P.affineMassPoly M0 M1 wBar).IsSymm := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.transpose_apply, affineMassPoly, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have s0 : M0 q p = M0 p q := congrFun (congrFun
    (Matrix.isHermitian_iff_isSymm.mp hM0.isHermitian) p) q
  rw [s0]
  congr 1
  apply Finset.sum_congr rfl; intro e _
  have s1 : M1 e q p = M1 e p q := congrFun (congrFun
    (Matrix.isHermitian_iff_isSymm.mp (hM1 e).isHermitian) p) q
  rw [s1]

theorem framePolyG_isSymm (wBar : ℝ) : (P.framePolyG wBar).IsSymm := by
  refine Matrix.ext fun p q ↦ ?_
  rw [Matrix.transpose_apply]
  rcases p with ⟨j, r⟩ | ⟨j, r⟩ | ⟨⟩ | e <;> rcases q with ⟨j', s⟩ | ⟨j', s⟩ | ⟨⟩ | e'
  · dsimp [framePolyG]
    by_cases h : j = j'
    · subst h
      simp only [↓reduceDIte]
      have hsK := P.polyStiffnessPoly_isSymm (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j) wBar
      have hsM := P.affineMassPoly_isSymm (P.mass0PSD j) (P.mass1PSD j) wBar
      have eK := congrFun (congrFun hsK r) s
      have eM := congrFun (congrFun hsM r) s
      simp only [Matrix.transpose_apply] at eK eM
      simp only [vibBlockPoly, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eK, eM]
    · have h' : j' ≠ j := fun hh ↦ h hh.symm
      simp [h, h']
  all_goals try rfl
  · dsimp [framePolyG]
    by_cases h : j = j'
    · subst h
      simp only [↓reduceDIte]
      have hsK := P.polyStiffnessPoly_isSymm (P.staticK1PSD j) (P.staticK2PSD j)
        (P.staticK3PSD j) wBar
      rcases r with r | r <;> rcases s with s | s <;>
        simp only [staticBlockPoly, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      exact congrFun (congrFun hsK r) s
    · have h' : j' ≠ j := fun hh ↦ h hh.symm
      simp [h, h']
  · dsimp [framePolyG]
    by_cases h : e = e'
    · subst h; simp
    · have h' : e' ≠ e := fun hh ↦ h hh.symm
      simp [h, h']

/-- Equivalence between PSD evaluation of `framePolyG` and `IsScaledOptFeasible`. -/
theorem posSemidef_framePolyG_eval_iff [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)]
    (wBar : ℝ) (a_s : Elem → ℝ) :
    ((P.framePolyG wBar).map (eval a_s)).PosSemidef ↔ P.IsScaledOptFeasible wBar a_s := by
  classical
  let _ := Fintype.ofFinite Ls
  let _ := Fintype.ofFinite Lfv
  let _ := fun j ↦ Fintype.ofFinite (DofS j)
  let _ := fun j ↦ Fintype.ofFinite (DofV j)
  have hHerm : ((P.framePolyG wBar).map (eval a_s)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext p q
    have hs := congrFun (congrFun (P.framePolyG_isSymm wBar) p) q
    simpa [Matrix.transpose_apply] using congrArg (eval a_s) hs
  have hquad : ∀ z : FrameGIdx Elem Ls Lfv DofS DofV → ℝ,
      dotProduct z (((P.framePolyG wBar).map (eval a_s)).mulVec z) =
        (∑ j : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j, r⟩))
          ((P.vibK j (P.scaleVar wBar a_s) -
            P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)).mulVec
            (fun r ↦ z (Sum.inl ⟨j, r⟩)))) +
        (∑ j : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j, r⟩)))
          ((P.staticBlock j (P.scaleVar wBar a_s)).mulVec
            (fun r ↦ z (Sum.inr (Sum.inl ⟨j, r⟩))))) +
        z (Sum.inr (Sum.inr (Sum.inl ()))) *
          eval a_s (weightPoly Elem) * z (Sum.inr (Sum.inr (Sum.inl ()))) +
        ∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) *
          (1 - a_s e ^ 2) * z (Sum.inr (Sum.inr (Sum.inr e))) := fun z ↦ by
    have hsplit : ∀ f : FrameGIdx Elem Ls Lfv DofS DofV → ℝ,
        (∑ p : FrameGIdx Elem Ls Lfv DofS DofV, f p) =
          (∑ j : Lfv, ∑ r : DofV j, f (Sum.inl ⟨j, r⟩)) +
          (∑ j : Ls, ∑ r : Fin 1 ⊕ DofS j, f (Sum.inr (Sum.inl ⟨j, r⟩))) +
          f (Sum.inr (Sum.inr (Sum.inl ()))) +
          ∑ e : Elem, f (Sum.inr (Sum.inr (Sum.inr e))) := fun f ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_sigma, Fintype.sum_unique (ι := Unit)]
      ring
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
    rw [hsplit]
    have hl1 : (∑ j : Lfv, ∑ r : DofV j, z (Sum.inl ⟨j, r⟩) *
          ∑ q : FrameGIdx Elem Ls Lfv DofS DofV,
            eval a_s (P.framePolyG wBar (Sum.inl ⟨j, r⟩) q) * z q) =
        ∑ j : Lfv, ∑ r : DofV j, z (Sum.inl ⟨j, r⟩) *
          ∑ s : DofV j, (P.vibK j (P.scaleVar wBar a_s) -
            P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)) r s *
              z (Sum.inl ⟨j, s⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [hsplit]
      have hsub1 : (∑ j' : Lfv, ∑ s : DofV j',
            eval a_s (P.framePolyG wBar (Sum.inl ⟨j, r⟩) (Sum.inl ⟨j', s⟩)) *
              z (Sum.inl ⟨j', s⟩)) =
          ∑ s : DofV j, (P.vibK j (P.scaleVar wBar a_s) -
            P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)) r s *
              z (Sum.inl ⟨j, s⟩) := by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hm := congrFun (congrFun (P.map_eval_vibBlockPoly wBar j a_s) r) s
          simp only [Matrix.map_apply] at hm
          simp [framePolyG, hm]
        · intro j' _ hjj'
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [framePolyG, Ne.symm hjj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hzero_rest :
          (∑ j' : Ls, ∑ s : Fin 1 ⊕ DofS j',
            eval a_s (P.framePolyG wBar (Sum.inl ⟨j, r⟩) (Sum.inr (Sum.inl ⟨j', s⟩))) *
              z (Sum.inr (Sum.inl ⟨j', s⟩))) = 0 ∧
          eval a_s (P.framePolyG wBar (Sum.inl ⟨j, r⟩) (Sum.inr (Sum.inr (Sum.inl ())))) *
              z (Sum.inr (Sum.inr (Sum.inl ()))) = 0 ∧
          (∑ e : Elem, eval a_s (P.framePolyG wBar (Sum.inl ⟨j, r⟩)
              (Sum.inr (Sum.inr (Sum.inr e)))) *
              z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 := by
        refine ⟨Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [framePolyG],
          by simp [framePolyG],
          Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]⟩
      rw [hsub1, hzero_rest.1, hzero_rest.2.1, hzero_rest.2.2, add_zero, add_zero, add_zero]
    have hl2 : (∑ j : Ls, ∑ r : Fin 1 ⊕ DofS j, z (Sum.inr (Sum.inl ⟨j, r⟩)) *
          ∑ q : FrameGIdx Elem Ls Lfv DofS DofV,
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩)) q) * z q) =
        ∑ j : Ls, ∑ r : Fin 1 ⊕ DofS j, z (Sum.inr (Sum.inl ⟨j, r⟩)) *
          ∑ s : Fin 1 ⊕ DofS j, P.staticBlock j (P.scaleVar wBar a_s) r s *
            z (Sum.inr (Sum.inl ⟨j, s⟩)) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [hsplit]
      have hsub2 : (∑ j' : Ls, ∑ s : Fin 1 ⊕ DofS j',
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩))
              (Sum.inr (Sum.inl ⟨j', s⟩))) *
              z (Sum.inr (Sum.inl ⟨j', s⟩))) =
          ∑ s : Fin 1 ⊕ DofS j, P.staticBlock j (P.scaleVar wBar a_s) r s *
            z (Sum.inr (Sum.inl ⟨j, s⟩)) := by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hm := congrFun (congrFun (P.map_eval_staticBlockPoly wBar j a_s) r) s
          simp only [Matrix.map_apply] at hm
          simp [framePolyG, hm]
        · intro j' _ hjj'
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [framePolyG, Ne.symm hjj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hzero_rest :
          (∑ j' : Lfv, ∑ s : DofV j',
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩)) (Sum.inl ⟨j', s⟩)) *
              z (Sum.inl ⟨j', s⟩)) = 0 ∧
          eval a_s (P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩))
              (Sum.inr (Sum.inr (Sum.inl ())))) *
              z (Sum.inr (Sum.inr (Sum.inl ()))) = 0 ∧
          (∑ e : Elem, eval a_s (P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩))
              (Sum.inr (Sum.inr (Sum.inr e)))) *
              z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 := by
        refine ⟨Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [framePolyG],
          by simp [framePolyG],
          Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]⟩
      rw [hsub2, hzero_rest.1, hzero_rest.2.1, hzero_rest.2.2, zero_add, add_zero, add_zero]
    have hl3 : z (Sum.inr (Sum.inr (Sum.inl ()))) *
          ∑ q : FrameGIdx Elem Ls Lfv DofS DofV,
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inl ()))) q) * z q =
        z (Sum.inr (Sum.inr (Sum.inl ()))) * eval a_s (weightPoly Elem) *
          z (Sum.inr (Sum.inr (Sum.inl ()))) := by
      have hinner : (∑ q : FrameGIdx Elem Ls Lfv DofS DofV,
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inl ()))) q) * z q) =
          eval a_s (weightPoly Elem) * z (Sum.inr (Sum.inr (Sum.inl ()))) := by
        rw [hsplit]
        have hz1 : (∑ j' : Lfv, ∑ s : DofV j',
              eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inl ⟨j', s⟩)) *
                z (Sum.inl ⟨j', s⟩)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]
        have hz2 : (∑ j' : Ls, ∑ s : Fin 1 ⊕ DofS j',
              eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inl ())))
                (Sum.inr (Sum.inl ⟨j', s⟩))) *
                z (Sum.inr (Sum.inl ⟨j', s⟩))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]
        have hz4 : (∑ e : Elem,
              eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inl ())))
                (Sum.inr (Sum.inr (Sum.inr e)))) *
                z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]
        rw [hz1, hz2, hz4, zero_add, zero_add, add_zero]
        simp [framePolyG]
      rw [hinner]
      ring
    have hl4 : (∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) *
          ∑ q : FrameGIdx Elem Ls Lfv DofS DofV,
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e))) q) * z q) =
        ∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) * (1 - a_s e ^ 2) *
          z (Sum.inr (Sum.inr (Sum.inr e))) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hsplit]
      have hz1 : (∑ j' : Lfv, ∑ s : DofV j',
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e))) (Sum.inl ⟨j', s⟩)) *
              z (Sum.inl ⟨j', s⟩)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]
      have hz2 : (∑ j' : Ls, ∑ s : Fin 1 ⊕ DofS j',
            eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e)))
              (Sum.inr (Sum.inl ⟨j', s⟩))) *
              z (Sum.inr (Sum.inl ⟨j', s⟩))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [framePolyG]
      have hz3 : eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e)))
            (Sum.inr (Sum.inr (Sum.inl ())))) *
            z (Sum.inr (Sum.inr (Sum.inl ()))) = 0 := by simp [framePolyG]
      have hdiag : (∑ e' : Elem, eval a_s (P.framePolyG wBar (Sum.inr (Sum.inr (Sum.inr e)))
              (Sum.inr (Sum.inr (Sum.inr e')))) * z (Sum.inr (Sum.inr (Sum.inr e')))) =
            (1 - a_s e ^ 2) * z (Sum.inr (Sum.inr (Sum.inr e))) := by
        rw [Finset.sum_eq_single e]
        · simp [framePolyG]
        · intro e' _ hee'; simp [framePolyG, Ne.symm hee']
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [hz1, hz2, hz3, hdiag, zero_add, zero_add, zero_add]
      ring
    rw [hl1, hl2, hl3, hl4]
  constructor
  · intro hG
    rw [isScaledOptFeasible_def]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, fun e ↦ ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · rw [← P.map_eval_vibBlockPoly wBar j a_s, Matrix.isHermitian_iff_isSymm]
        ext r s
        have hsK := P.polyStiffnessPoly_isSymm (P.vibK1PSD j) (P.vibK2PSD j)
          (P.vibK3PSD j) wBar
        have hsM := P.affineMassPoly_isSymm (P.mass0PSD j) (P.mass1PSD j) wBar
        have eK := congrFun (congrFun hsK r) s
        have eM := congrFun (congrFun hsM r) s
        simp only [Matrix.transpose_apply] at eK eM
        simp only [Matrix.map_apply, Matrix.transpose_apply, vibBlockPoly, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, eK, eM]
      · rw [star_trivial]
        let z : FrameGIdx Elem Ls Lfv DofS DofV → ℝ := fun p ↦ match p with
          | Sum.inl ⟨j', r⟩ => if h : j' = j then v (h ▸ r) else 0
          | _ => 0
        have hqz := hG.dotProduct_mulVec_nonneg z
        rw [star_trivial, hquad z] at hqz
        have h1 : (∑ j' : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j', r⟩))
              ((P.vibK j' (P.scaleVar wBar a_s) -
                P.lambdaBar j' • P.vibM j' (P.scaleVar wBar a_s)).mulVec
                (fun r ↦ z (Sum.inl ⟨j', r⟩)))) =
            dotProduct v ((P.vibK j (P.scaleVar wBar a_s) -
              P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)).mulVec v) := by
          rw [Finset.sum_eq_single j]
          · have hzv : (fun r ↦ z (Sum.inl ⟨j, r⟩)) = v := by ext r; simp [z]
            rw [hzv]
          · intro j' _ hjj'
            have hz0 : (fun r ↦ z (Sum.inl ⟨j', r⟩)) = 0 := by ext r; simp [z, hjj']
            rw [hz0, zero_dotProduct]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h2 : (∑ j' : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩)))
              ((P.staticBlock j' (P.scaleVar wBar a_s)).mulVec
                (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩))))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
        have h4 : (∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) * (1 - a_s e ^ 2) *
              z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [z]
        simpa [z, h1, h2, h4] using hqz
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · rw [← P.map_eval_staticBlockPoly wBar j a_s, Matrix.isHermitian_iff_isSymm]
        ext r s
        have hsK := P.polyStiffnessPoly_isSymm (P.staticK1PSD j) (P.staticK2PSD j)
          (P.staticK3PSD j) wBar
        rcases r with r | r <;> rcases s with s | s <;>
          simp only [Matrix.map_apply, Matrix.transpose_apply, staticBlockPoly,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        exact congrArg (eval a_s) (congrFun (congrFun hsK r) s)
      · rw [star_trivial]
        let z : FrameGIdx Elem Ls Lfv DofS DofV → ℝ := fun p ↦ match p with
          | Sum.inr (Sum.inl ⟨j', r⟩) => if h : j' = j then v (h ▸ r) else 0
          | _ => 0
        have hqz := hG.dotProduct_mulVec_nonneg z
        rw [star_trivial, hquad z] at hqz
        have h1 : (∑ j' : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j', r⟩))
              ((P.vibK j' (P.scaleVar wBar a_s) -
                P.lambdaBar j' • P.vibM j' (P.scaleVar wBar a_s)).mulVec
                (fun r ↦ z (Sum.inl ⟨j', r⟩)))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
        have h2 : (∑ j' : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩)))
              ((P.staticBlock j' (P.scaleVar wBar a_s)).mulVec
                (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩))))) =
            dotProduct v ((P.staticBlock j (P.scaleVar wBar a_s)).mulVec v) := by
          rw [Finset.sum_eq_single j]
          · have hzv : (fun r ↦ z (Sum.inr (Sum.inl ⟨j, r⟩))) = v := by ext r; simp [z]
            rw [hzv]
          · intro j' _ hjj'
            have hz0 : (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩))) = 0 := by ext r; simp [z, hjj']
            rw [hz0, zero_dotProduct]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h4 : (∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) * (1 - a_s e ^ 2) *
              z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [z]
        simpa [z, h1, h2, h4] using hqz
    · let z : FrameGIdx Elem Ls Lfv DofS DofV → ℝ := fun p ↦ match p with
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | _ => 0
      have hqz := hG.dotProduct_mulVec_nonneg z
      rw [star_trivial, hquad z] at hqz
      have h1 : (∑ j' : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j', r⟩))
            ((P.vibK j' (P.scaleVar wBar a_s) -
              P.lambdaBar j' • P.vibM j' (P.scaleVar wBar a_s)).mulVec
              (fun r ↦ z (Sum.inl ⟨j', r⟩)))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
      have h2 : (∑ j' : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩)))
            ((P.staticBlock j' (P.scaleVar wBar a_s)).mulVec
              (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩))))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
      have h4 : (∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) * (1 - a_s e ^ 2) *
            z (Sum.inr (Sum.inr (Sum.inr e)))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [z]
      rw [h1, h2, h4, eval_weightPoly] at hqz
      simpa [z] using hqz
    · let z : FrameGIdx Elem Ls Lfv DofS DofV → ℝ := fun p ↦ match p with
        | Sum.inr (Sum.inr (Sum.inr e')) => if e' = e then 1 else 0
        | _ => 0
      have hqz := hG.dotProduct_mulVec_nonneg z
      rw [star_trivial, hquad z] at hqz
      have h1 : (∑ j' : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j', r⟩))
            ((P.vibK j' (P.scaleVar wBar a_s) -
              P.lambdaBar j' • P.vibM j' (P.scaleVar wBar a_s)).mulVec
              (fun r ↦ z (Sum.inl ⟨j', r⟩)))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
      have h2 : (∑ j' : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩)))
            ((P.staticBlock j' (P.scaleVar wBar a_s)).mulVec
              (fun r ↦ z (Sum.inr (Sum.inl ⟨j', r⟩))))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [z, dotProduct]
      have h4 : (∑ e' : Elem, z (Sum.inr (Sum.inr (Sum.inr e'))) * (1 - a_s e' ^ 2) *
            z (Sum.inr (Sum.inr (Sum.inr e')))) = 1 - a_s e ^ 2 := by
        rw [Finset.sum_eq_single e]
        · simp [z]
        · intro e' _ hee'; simp [z, hee']
        · intro h; exact absurd (Finset.mem_univ e) h
      simpa [z, h1, h2, h4] using hqz
  · intro hs
    rcases hs with ⟨hfv, hst, hwt, hbox⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
    rw [star_trivial, hquad z]
    have h1 : 0 ≤ ∑ j : Lfv, dotProduct (fun r ↦ z (Sum.inl ⟨j, r⟩))
        ((P.vibK j (P.scaleVar wBar a_s) -
          P.lambdaBar j • P.vibM j (P.scaleVar wBar a_s)).mulVec
          (fun r ↦ z (Sum.inl ⟨j, r⟩))) :=
      Finset.sum_nonneg fun j _ ↦ by
        simpa only [star_trivial] using (hfv j).dotProduct_mulVec_nonneg _
    have h2 : 0 ≤ ∑ j : Ls, dotProduct (fun r ↦ z (Sum.inr (Sum.inl ⟨j, r⟩)))
        ((P.staticBlock j (P.scaleVar wBar a_s)).mulVec
          (fun r ↦ z (Sum.inr (Sum.inl ⟨j, r⟩)))) :=
      Finset.sum_nonneg fun j _ ↦ by
        simpa only [star_trivial] using (hst j).dotProduct_mulVec_nonneg _
    have h3 : 0 ≤ z (Sum.inr (Sum.inr (Sum.inl ()))) * eval a_s (weightPoly Elem) *
        z (Sum.inr (Sum.inr (Sum.inl ()))) := by
      rw [eval_weightPoly]
      have hsq : 0 ≤ z (Sum.inr (Sum.inr (Sum.inl ()))) * z (Sum.inr (Sum.inr (Sum.inl ()))) :=
        mul_self_nonneg _
      nlinarith
    have h4 : 0 ≤ ∑ e : Elem, z (Sum.inr (Sum.inr (Sum.inr e))) * (1 - a_s e ^ 2) *
        z (Sum.inr (Sum.inr (Sum.inr e))) :=
      Finset.sum_nonneg fun e _ ↦ by
        have hsq : 0 ≤ z (Sum.inr (Sum.inr (Sum.inr e))) * z (Sum.inr (Sum.inr (Sum.inr e))) :=
          mul_self_nonneg _
        nlinarith [hbox e]
    linarith

/-- **Proposition at L614**: the compactified optimization problem `\label{eq:opt_po}` satisfies the
matrix Archimedean assumption. -/
theorem framePolyG_isMatrixArchimedean [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] (wBar : ℝ) :
    IsMatrixArchimedean (P.framePolyG wBar) := by
  classical
  let q : Elem → FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ := fun e p ↦
    if p = Sum.inr (Sum.inr (Sum.inr e)) then 1 else 0
  let S : Matrix (FrameGIdx Elem Ls Lfv DofS DofV) (FrameGIdx Elem Ls Lfv DofS DofV)
      (MvPolynomial Elem ℝ) :=
    ∑ e : Elem, Matrix.vecMulVec (q e) (q e)
  refine ⟨0, 0, S, isBoundedDegreeSOS_zero 0, ?_, ?_⟩
  · exact isMatrixSOS_iff.mpr ⟨Fintype.card Elem, fun k p ↦ q ((Fintype.equivFin Elem).symm k) p,
      fun k p ↦ by
        dsimp [q]; split_ifs <;> simp,
      by
        simpa [S] using (Fintype.sum_equiv (Fintype.equivFin Elem).symm _ _ fun _ ↦ rfl).symm⟩
  · have hinner_eq : matrixFrobInner S (P.framePolyG wBar) = ∑ e : Elem, (1 - X e ^ 2) := by
      simp only [S, matrixFrobInner_sum_left, matrixFrobInner_vecMulVec_left]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, q]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
        · simp [framePolyG]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [zero_add, hinner_eq]
    have heval : ∀ x : Elem → ℝ,
        eval x (∑ e : Elem, (1 - X e ^ 2)) = (Fintype.card Elem : ℝ) - ∑ e : Elem, x e ^ 2 :=
      fun x ↦ by
        simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    let R : ℝ := Real.sqrt (Fintype.card Elem : ℝ)
    have hclosed : IsClosed {x : Elem → ℝ | 0 ≤ eval x (∑ e : Elem, (1 - X e ^ 2))} := by
      have hcont : Continuous (fun x : Elem → ℝ ↦ eval x (∑ e : Elem, (1 - X e ^ 2))) := by
        simp_rw [heval]
        refine continuous_const.sub (continuous_finsetSum _ fun e _ ↦ ?_)
        exact (continuous_apply e).pow 2
      exact isClosed_Ici.preimage hcont
    have hsub : {x : Elem → ℝ | 0 ≤ eval x (∑ e : Elem, (1 - X e ^ 2))} ⊆
        Set.pi Set.univ fun _ ↦ Set.Icc (-R) R := fun x hx e _ ↦ by
      rw [Set.mem_ofPred_eq, heval] at hx
      have hsq : x e ^ 2 ≤ ∑ e' : Elem, x e' ^ 2 :=
        Finset.single_le_sum (fun e' _ ↦ sq_nonneg (x e')) (Finset.mem_univ e)
      have hle : x e ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith
      exact abs_le_of_sq_le_sq' hle (Real.sqrt_nonneg _)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Matrix moment–SOS hierarchy convergence to `P.sdpOptVal` (`\label{th:convergence}` applied
to `\label{eq:opt_po}`). -/
theorem tendsto_frameLasserreVal [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
    {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ} (ha₀ : P.IsSdpFeasible a₀)
    (hw₀ : P.weight a₀ ≤ wBar) :
    Tendsto (fun r ↦ matrixLasserreVal (scaledWeightPoly Elem wBar) (P.framePolyG wBar) r)
      atTop (𝓝 P.sdpOptVal) := by
  have hK : ∃ a_s : Elem → ℝ, ((P.framePolyG wBar).map (eval a_s)).PosSemidef :=
    ⟨P.unscaleVar wBar a₀, (P.posSemidef_framePolyG_eval_iff wBar _).mpr
      (P.isScaledOptFeasible_unscaleVar_of_sdpFeasible hw ha₀ hw₀)⟩
  have hopt_eq : matrixOptVal (scaledWeightPoly Elem wBar) (P.framePolyG wBar) = P.sdpOptVal := by
    rw [matrixOptVal_def, ← P.scaledOptVal_eq_sdpOptVal hw ha₀ hw₀, scaledOptVal_def]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, P.posSemidef_framePolyG_eval_iff, eval_scaledWeightPoly]
  rw [← hopt_eq]
  exact tendsto_matrixLasserreVal (P.framePolyG_isSymm wBar)
    (P.framePolyG_isMatrixArchimedean wBar) hK

end PolynomialEncoding

/-! ### Relaxed Area Monomials (`\label{eq:rel_a_1}`–`\label{eq:rel_a_3}`) and Inertia -/

section RelaxedMomentsAndInertia

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- First-order relaxed cross-section area `a_{\mathrm{rel}, e}^{\langle 1\rangle}`. -/
@[expose] noncomputable def relaxedArea1 (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (e : Elem) : ℝ :=
  wBar / (2 * P.density e * P.len e) * (L (X e) + 1)

omit [Fintype Elem] in
theorem relaxedArea1_def (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ) (e : Elem) :
    P.relaxedArea1 wBar L e = wBar / (2 * P.density e * P.len e) * (L (X e) + 1) := rfl

/-- Second-order relaxed cross-section area `a_{\mathrm{rel}, e}^{\langle 2\rangle}`. -/
@[expose] noncomputable def relaxedArea2 (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (e : Elem) : ℝ :=
  (1 / 4 : ℝ) * (wBar ^ 2 / (P.density e * P.len e) ^ 2) *
    (L (X e ^ 2) + 2 * L (X e) + 1)

omit [Fintype Elem] in
theorem relaxedArea2_def (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ) (e : Elem) :
    P.relaxedArea2 wBar L e = (1 / 4 : ℝ) * (wBar ^ 2 / (P.density e * P.len e) ^ 2) *
      (L (X e ^ 2) + 2 * L (X e) + 1) := rfl

/-- Third-order relaxed cross-section area `a_{\mathrm{rel}, e}^{\langle 3\rangle}`. -/
@[expose] noncomputable def relaxedArea3 (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (e : Elem) : ℝ :=
  (1 / 8 : ℝ) * (wBar ^ 3 / (P.density e * P.len e) ^ 3) *
    (L (X e ^ 3) + 3 * L (X e ^ 2) + 3 * L (X e) + 1)

omit [Fintype Elem] in
theorem relaxedArea3_def (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ) (e : Elem) :
    P.relaxedArea3 wBar L e = (1 / 8 : ℝ) * (wBar ^ 3 / (P.density e * P.len e) ^ 3) *
      (L (X e ^ 3) + 3 * L (X e ^ 2) + 3 * L (X e) + 1) := rfl

omit [Fintype Elem] in
theorem relaxedArea1_eq_linear (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (hL1 : L 1 = 1) (e : Elem) :
    P.relaxedArea1 wBar L e = L (P.scalePoly wBar e) := by
  rw [relaxedArea1_def, scalePoly, ← smul_eq_C_mul, map_smul, map_add, hL1, smul_eq_mul]

omit [Fintype Elem] in
theorem relaxedArea2_eq_linear (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (hL1 : L 1 = 1) (e : Elem) :
    P.relaxedArea2 wBar L e = L (P.scalePoly wBar e ^ 2) := by
  have hc : (wBar / (2 * P.density e * P.len e)) ^ 2 =
      (1 / 4 : ℝ) * (wBar ^ 2 / (P.density e * P.len e) ^ 2) := by ring
  have hpoly : P.scalePoly wBar e ^ 2 =
      C ((1 / 4 : ℝ) * (wBar ^ 2 / (P.density e * P.len e) ^ 2)) *
        (X e ^ 2 + C 2 * X e + 1) := by
    rw [scalePoly, mul_pow, ← map_pow, hc]
    simp only [map_ofNat]
    ring
  rw [hpoly, ← smul_eq_C_mul, map_smul, map_add, map_add, ← smul_eq_C_mul, map_smul, hL1,
    smul_eq_mul, smul_eq_mul, relaxedArea2_def]

omit [Fintype Elem] in
theorem relaxedArea3_eq_linear (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (hL1 : L 1 = 1) (e : Elem) :
    P.relaxedArea3 wBar L e = L (P.scalePoly wBar e ^ 3) := by
  have hc : (wBar / (2 * P.density e * P.len e)) ^ 3 =
      (1 / 8 : ℝ) * (wBar ^ 3 / (P.density e * P.len e) ^ 3) := by ring
  have hpoly : P.scalePoly wBar e ^ 3 =
      C ((1 / 8 : ℝ) * (wBar ^ 3 / (P.density e * P.len e) ^ 3)) *
        (X e ^ 3 + C 3 * X e ^ 2 + C 3 * X e + 1) := by
    rw [scalePoly, mul_pow, ← map_pow, hc]
    simp only [map_ofNat]
    ring
  rw [hpoly, ← smul_eq_C_mul, map_smul, map_add, map_add, map_add, ← smul_eq_C_mul, map_smul,
    ← smul_eq_C_mul, map_smul, hL1, smul_eq_mul, smul_eq_mul, smul_eq_mul, relaxedArea3_def]

theorem weight_relaxedArea1_eq (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ) (hL1 : L 1 = 1) :
    P.weight (P.relaxedArea1 wBar L) = L (scaledWeightPoly Elem wBar) := by
  rw [weight_def, scaledWeightPoly, ← smul_eq_C_mul, map_smul, map_add,
    ← mul_one (C (Fintype.card Elem : ℝ)), ← smul_eq_C_mul, map_smul, hL1, map_sum]
  have hterm : ∀ e : Elem, P.density e * P.len e * P.relaxedArea1 wBar L e =
      wBar / 2 * (L (X e) + 1) := fun e ↦ by
    have hρ : P.density e ≠ 0 := (P.densityPos e).ne'
    have hl : P.len e ≠ 0 := (P.lenPos e).ne'
    rw [relaxedArea1_def]
    field_simp [hρ, hl]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul, mul_one]
  ring

omit [Fintype Elem] in
private lemma deg_quad_le_two (a b : ℝ) (e : Elem) :
    (C a * (X e + 1) + C b * X e ^ 2 : MvPolynomial Elem ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans <| max_le ?_ ?_
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans <| max_le ((totalDegree_X e).le.trans (by omega)) (by simp)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ 2).trans (by rw [totalDegree_X])

end RelaxedMomentsAndInertia

section RelaxedInertiaFinite

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  (P : FrameProblem Elem Ls Lfv DofS DofV)

theorem relaxedArea1_nonneg [Finite Elem] {r : ℕ} (hr : 1 ≤ r) {wBar : ℝ} (hw : 0 ≤ wBar)
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hM : (momentMatrix r L).PosSemidef)
    {e : Elem} (hbox : 0 ≤ L (1 - X e ^ 2)) :
    0 ≤ P.relaxedArea1 wBar L e := by
  have hX2_le : L (X e ^ 2) ≤ 1 := by
    rw [map_sub, hL1] at hbox
    linarith
  have hvar : 0 ≤ L ((C (L (X e)) - X e) ^ 2) := by
    refine (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq ?_)
    have hsub : C (L (X e)) - X e = C (L (X e)) + C (-1 : ℝ) * X e := by
      simp only [map_neg, map_one]; ring
    rw [hsub]
    refine (totalDegree_add _ _).trans <| max_le (by simp) ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X e).le.trans hr
  have hvar_eq : L ((C (L (X e)) - X e) ^ 2) = L (X e ^ 2) - L (X e) ^ 2 := by
    have hsq : (C (L (X e)) - X e) ^ 2 = C (L (X e) ^ 2) - C (2 * L (X e)) * X e + X e ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]
      ring
    rw [hsq, map_add, map_sub, ← mul_one (C (L (X e) ^ 2)), ← smul_eq_C_mul, map_smul, hL1,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    ring
  rw [hvar_eq] at hvar
  have hsq_le : L (X e) ^ 2 ≤ 1 ^ 2 := by simpa only [one_pow] using (by linarith : L (X e) ^ 2 ≤ 1)
  have hge_neg1 : -1 ≤ L (X e) := (abs_le_of_sq_le_sq' hsq_le zero_le_one).1
  rw [relaxedArea1_def]
  exact mul_nonneg (div_nonneg hw (by positivity [P.densityPos e, P.lenPos e])) (by linarith)

theorem relaxedArea2_nonneg [Finite Elem] {r : ℕ} (hr : 1 ≤ r) (wBar : ℝ)
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hM : (momentMatrix r L).PosSemidef)
    (e : Elem) :
    0 ≤ P.relaxedArea2 wBar L e := by
  rw [P.relaxedArea2_eq_linear wBar L hL1 e]
  refine (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans <| max_le ((totalDegree_X e).le.trans hr) (by simp)

/-- **Inertia / vanishing propagation (`\label{prop:inertia}`, contrapositive form)**:
if `relaxedArea1 = 0`, then `relaxedArea2 = 0` (for `1 ≤ r`) and `relaxedArea3 = 0` (for `2 ≤ r`).
-/
theorem relaxedArea_eq_zero_of_relaxedArea1_eq_zero [Finite Elem] {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) {e : Elem} (hbox : 0 ≤ L (1 - X e ^ 2))
    (h1_zero : P.relaxedArea1 wBar L e = 0) :
    P.relaxedArea2 wBar L e = 0 ∧ (2 ≤ r → P.relaxedArea3 wBar L e = 0) := by
  have hcoeff : 0 < wBar / (2 * P.density e * P.len e) :=
    div_pos hw (by positivity [P.densityPos e, P.lenPos e])
  rw [relaxedArea1_def] at h1_zero
  have hLX : L (X e) = -1 := by
    have := (mul_eq_zero.mp h1_zero).resolve_left hcoeff.ne'
    linarith
  have hX2_le : L (X e ^ 2) ≤ 1 := by
    rw [map_sub, hL1] at hbox; linarith
  have hXp1_nn : 0 ≤ L ((X e + 1) ^ 2) := by
    refine (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq ?_)
    exact (totalDegree_add _ _).trans <| max_le ((totalDegree_X e).le.trans hr1) (by simp)
  have hXp1_eq : L ((X e + 1) ^ 2) = L (X e ^ 2) + 2 * L (X e) + 1 := by
    have hsq : (X e + 1 : MvPolynomial Elem ℝ) ^ 2 = X e ^ 2 + C 2 * X e + 1 := by
      simp only [map_ofNat]; ring
    rw [hsq, map_add, map_add, ← smul_eq_C_mul, map_smul, hL1, smul_eq_mul]
  rw [hXp1_eq, hLX] at hXp1_nn
  have hLX2 : L (X e ^ 2) = 1 := by linarith
  have h2_zero : P.relaxedArea2 wBar L e = 0 := by
    rw [relaxedArea2_def, hLX, hLX2]
    ring
  refine ⟨h2_zero, fun hr2 ↦ ?_⟩
  have hX3_eq : L (X e ^ 3) = -1 := by
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (L (X e ^ 3) + 1) + L (X e ^ 4) := fun t ↦ by
      have hsos := (posSemidef_momentMatrix_iff.mp hM) _
        (isBoundedDegreeSOS_sq ((deg_quad_le_two t 1 e).trans hr2))
      have hsq : (C t * (X e + 1) + C 1 * X e ^ 2 : MvPolynomial Elem ℝ) ^ 2 =
          C (t ^ 2) * (X e + 1) ^ 2 + C (2 * t) * (X e ^ 3 + X e ^ 2) + X e ^ 4 := by
        simp only [map_one, map_pow, map_mul, map_ofNat]; ring
      rw [hsq, map_add, map_add, ← smul_eq_C_mul, map_smul, ← smul_eq_C_mul, map_smul, map_add,
        hXp1_eq, hLX, hLX2] at hsos
      rw [smul_eq_mul, smul_eq_mul] at hsos
      have hzero : (1 + 2 * (-1 : ℝ) + 1 : ℝ) = 0 := by norm_num
      rw [hzero, mul_zero, zero_add] at hsos
      exact hsos
    by_contra hne
    have hsum_ne : L (X e ^ 3) + 1 ≠ 0 := fun h0 ↦ hne (by linarith)
    let t₀ : ℝ := -(L (X e ^ 4) + 1) / (2 * (L (X e ^ 3) + 1))
    have hcontra := hquad t₀
    have hmul : 2 * t₀ * (L (X e ^ 3) + 1) = -(L (X e ^ 4) + 1) := by
      dsimp only [t₀]; field_simp [hsum_ne]
    linarith
  rw [relaxedArea3_def, hLX, hLX2, hX3_eq]
  ring

/-- **Proposition `\label{prop:inertia}` (degree-2 part)**: strict positivity of `relaxedArea2`
implies strict positivity of `relaxedArea1`. -/
theorem relaxedArea1_pos_of_relaxedArea2_pos [Finite Elem] {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) {e : Elem} (hbox : 0 ≤ L (1 - X e ^ 2))
    (h2 : 0 < P.relaxedArea2 wBar L e) :
    0 < P.relaxedArea1 wBar L e := by
  have h1nn := P.relaxedArea1_nonneg hr1 hw.le hL1 hM hbox
  refine lt_of_le_of_ne h1nn fun h0 ↦ ?_
  have hz := (P.relaxedArea_eq_zero_of_relaxedArea1_eq_zero hr1 hw hL1 hM hbox h0.symm).1
  linarith

/-- **Proposition `\label{prop:inertia}` (degree-3 part)**: for `2 ≤ r`, strict positivity of
`relaxedArea3` implies strict positivity of `relaxedArea1`. -/
theorem relaxedArea1_pos_of_relaxedArea3_pos [Finite Elem] {r : ℕ} (hr2 : 2 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) {e : Elem} (hbox : 0 ≤ L (1 - X e ^ 2))
    (h3 : 0 < P.relaxedArea3 wBar L e) :
    0 < P.relaxedArea1 wBar L e := by
  have h1nn := P.relaxedArea1_nonneg (by omega) hw.le hL1 hM hbox
  refine lt_of_le_of_ne h1nn fun h0 ↦ ?_
  have hz := (P.relaxedArea_eq_zero_of_relaxedArea1_eq_zero (by omega) hw hL1 hM hbox h0.symm).2 hr2
  linarith

end RelaxedInertiaFinite

/-! ### Lifted Matrix Inequalities, Upper Bounds,
and Convergence -/

section RelaxationUpperBoundsAndConvergence

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
  (P : FrameProblem Elem Ls Lfv DofS DofV)

theorem box_nonneg_of_momentFeasible {r : ℕ} {wBar : ℝ} {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L) (e : Elem) :
    0 ≤ L (1 - X e ^ 2) := by
  classical
  let q : FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ := fun p ↦
    if p = Sum.inr (Sum.inr (Sum.inr e)) then 1 else 0
  have hS : IsMatrixSOS (r - matrixHalfDegree (P.framePolyG wBar)) (Matrix.vecMulVec q q) :=
    isMatrixSOS_vecMulVec fun p ↦ by dsimp [q]; split_ifs <;> simp
  have hnn := (posSemidef_matrixLocalizingMatrix_iff (P.framePolyG_isSymm wBar)).mp
    hL.2.2 _ hS
  rw [matrixFrobInner_vecMulVec_left] at hnn
  have heq : dotProduct q ((P.framePolyG wBar).mulVec q) = 1 - X e ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, q]
    rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
      · simp [framePolyG]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq] at hnn

/-- Lifted stiffness matrix `∑ e, (a₁_e K^{(1)}_e + a₂_e K^{(2)}_e + a₃_e K^{(3)}_e)`
appearing in `\label{eq:fvrelaxed}` and `\label{prop:feasibleub}`. -/
@[expose] noncomputable def liftedStiffness {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ)
    (a1 a2 a3 : Elem → ℝ) : Matrix n n ℝ :=
  ∑ e : Elem, (a1 e • K1 e + a2 e • K2 e + a3 e • K3 e)

theorem liftedStiffness_def {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ) (a1 a2 a3 : Elem → ℝ) :
    liftedStiffness K1 K2 K3 a1 a2 a3 =
      ∑ e : Elem, (a1 e • K1 e + a2 e • K2 e + a3 e • K3 e) := rfl

omit [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
private lemma eval_lifted_polyStiffness {n : Type*} [Fintype n]
    (K1 K2 K3 : Elem → Matrix n n ℝ) (wBar : ℝ) (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ)
    (hL1 : L 1 = 1) (c : n → ℝ) :
    L (dotProduct (fun i ↦ C (c i))
      ((P.polyStiffnessPoly K1 K2 K3 wBar).mulVec (fun i ↦ C (c i)))) =
      dotProduct c ((liftedStiffness K1 K2 K3
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).mulVec c) := by
  have hmap : ∀ M : Matrix n n ℝ,
      dotProduct (fun i ↦ C (c i))
          ((M.map (C : ℝ →+* MvPolynomial Elem ℝ)).mulVec (fun i ↦ C (c i))) =
        C (dotProduct c (M.mulVec c)) := fun M ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
  have hpoly : dotProduct (fun i ↦ C (c i))
      ((P.polyStiffnessPoly K1 K2 K3 wBar).mulVec (fun i ↦ C (c i))) =
      ∑ e : Elem,
        (P.scalePoly wBar e * C (dotProduct c ((K1 e).mulVec c)) +
         P.scalePoly wBar e ^ 2 * C (dotProduct c ((K2 e).mulVec c)) +
         P.scalePoly wBar e ^ 3 * C (dotProduct c ((K3 e).mulVec c))) := by
    simp only [polyStiffnessPoly, Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hmap]
  have hRHS : dotProduct c ((liftedStiffness K1 K2 K3
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).mulVec c) =
      ∑ e : Elem, (P.relaxedArea1 wBar L e * dotProduct c ((K1 e).mulVec c) +
        P.relaxedArea2 wBar L e * dotProduct c ((K2 e).mulVec c) +
        P.relaxedArea3 wBar L e * dotProduct c ((K3 e).mulVec c)) := by
    simp only [liftedStiffness_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hpoly, map_sum, hRHS]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_add, map_add, mul_comm (P.scalePoly wBar e), ← smul_eq_C_mul, map_smul,
    mul_comm (P.scalePoly wBar e ^ 2), ← smul_eq_C_mul, map_smul,
    mul_comm (P.scalePoly wBar e ^ 3), ← smul_eq_C_mul, map_smul,
    ← P.relaxedArea1_eq_linear wBar L hL1 e, ← P.relaxedArea2_eq_linear wBar L hL1 e,
    ← P.relaxedArea3_eq_linear wBar L hL1 e, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm (P.relaxedArea1 wBar L e), mul_comm (P.relaxedArea2 wBar L e),
    mul_comm (P.relaxedArea3 wBar L e)]

omit [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
private lemma eval_lifted_affineMass {n : Type*} [Fintype n]
    (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ) (wBar : ℝ)
    (L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ) (hL1 : L 1 = 1) (c : n → ℝ) :
    L (dotProduct (fun i ↦ C (c i))
      ((P.affineMassPoly M0 M1 wBar).mulVec (fun i ↦ C (c i)))) =
      dotProduct c ((affineMass M0 M1 (P.relaxedArea1 wBar L)).mulVec c) := by
  have hmap : ∀ M : Matrix n n ℝ,
      dotProduct (fun i ↦ C (c i))
          ((M.map (C : ℝ →+* MvPolynomial Elem ℝ)).mulVec (fun i ↦ C (c i))) =
        C (dotProduct c (M.mulVec c)) := fun M ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
  have hpoly : dotProduct (fun i ↦ C (c i))
      ((P.affineMassPoly M0 M1 wBar).mulVec (fun i ↦ C (c i))) =
      C (dotProduct c (M0.mulVec c)) +
        ∑ e : Elem, P.scalePoly wBar e * C (dotProduct c ((M1 e).mulVec c)) := by
    simp only [affineMassPoly, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hmap]
  have hRHS : dotProduct c ((affineMass M0 M1 (P.relaxedArea1 wBar L)).mulVec c) =
      dotProduct c (M0.mulVec c) +
        ∑ e : Elem, P.relaxedArea1 wBar L e * dotProduct c ((M1 e).mulVec c) := by
    simp only [affineMass_def, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hpoly, map_add, ← mul_one (C (dotProduct c (M0.mulVec c))), ← smul_eq_C_mul, map_smul, hL1,
    smul_eq_mul, mul_one, map_sum, hRHS]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_comm (P.scalePoly wBar e), ← smul_eq_C_mul, map_smul,
    ← P.relaxedArea1_eq_linear wBar L hL1 e, smul_eq_mul, mul_comm]

/-- Extraction of the lifted free-vibration LMI `\label{eq:fvrelaxed}` from a feasible order-`r`
moment functional (`L708-711`). -/
theorem fv_relaxed_posSemidef_of_momentFeasible {r : ℕ} {wBar : ℝ}
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Lfv) :
    (liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j)
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L) -
      P.lambdaBar j • P.vibM j (P.relaxedArea1 wBar L)).PosSemidef := by
  classical
  have hK_herm : (liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j)
      (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp only [liftedStiffness_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro e _
    have s1 : P.vibK1 j e b a = P.vibK1 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.vibK1PSD j e).isHermitian) a) b
    have s2 : P.vibK2 j e b a = P.vibK2 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.vibK2PSD j e).isHermitian) a) b
    have s3 : P.vibK3 j e b a = P.vibK3 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.vibK3PSD j e).isHermitian) a) b
    rw [s1, s2, s3]
  have hM_herm : (P.vibM j (P.relaxedArea1 wBar L)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp only [vibM_def, affineMass_def, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have s0 : P.mass0 j b a = P.mass0 j a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.mass0PSD j).isHermitian) a) b
    rw [s0]
    congr 1
    apply Finset.sum_congr rfl; intro e _
    have s1 : P.mass1 j e b a = P.mass1 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.mass1PSD j e).isHermitian) a) b
    rw [s1]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hK_herm.sub (hM_herm.smul (IsSelfAdjoint.all (P.lambdaBar j)))) fun c ↦ ?_
  rw [star_trivial]
  let q : FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ := fun p ↦ match p with
    | Sum.inl ⟨j', r⟩ => if h : j' = j then C (c (h ▸ r)) else 0
    | _ => 0
  have hS : IsMatrixSOS (r - matrixHalfDegree (P.framePolyG wBar)) (Matrix.vecMulVec q q) :=
    isMatrixSOS_vecMulVec fun p ↦ by
      rcases p with ⟨j', r⟩ | _ | _ | _
      · dsimp [q]; split_ifs <;> simp
      all_goals simp [q]
  have hnn := (posSemidef_matrixLocalizingMatrix_iff (P.framePolyG_isSymm wBar)).mp
    hL.2.2 _ hS
  rw [matrixFrobInner_vecMulVec_left] at hnn
  have hq_inr : ∀ p : (Σ j : Ls, Fin 1 ⊕ DofS j) ⊕ Unit ⊕ Elem, q (Sum.inr p) = 0 :=
    fun _ ↦ rfl
  have heq : dotProduct q ((P.framePolyG wBar).mulVec q) =
      dotProduct (fun i ↦ C (c i)) ((P.vibBlockPoly wBar j).mulVec (fun i ↦ C (c i))) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [hq_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hqr : q (Sum.inl ⟨j, r⟩) = C (c r) := by simp [q]
      rw [hqr]
      congr 1
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp_rw [hq_inr, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hqs : q (Sum.inl ⟨j, s⟩) = C (c s) := by simp [q]
        simp [framePolyG, hqs]
      · intro j' _ hjj'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [q, hjj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro j' _ hjj'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [q, hjj']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hL_eq : L (dotProduct (fun i ↦ C (c i))
        ((P.vibBlockPoly wBar j).mulVec (fun i ↦ C (c i)))) =
      dotProduct c ((liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j)
          (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L) -
        P.lambdaBar j • P.vibM j (P.relaxedArea1 wBar L)).mulVec c) := by
    have hpoly : dotProduct (fun i ↦ C (c i)) ((P.vibBlockPoly wBar j).mulVec (fun i ↦ C (c i))) =
        dotProduct (fun i ↦ C (c i))
          ((P.polyStiffnessPoly (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) wBar).mulVec
            (fun i ↦ C (c i))) -
        (C (P.lambdaBar j) : MvPolynomial Elem ℝ) * dotProduct (fun i ↦ C (c i))
          ((P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar).mulVec (fun i ↦ C (c i))) := by
      rw [vibBlockPoly, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [hpoly, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      P.eval_lifted_polyStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) wBar L hL.1 c,
      P.eval_lifted_affineMass (P.mass0 j) (P.mass1 j) wBar L hL.1 c]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      vibM_def]
  rw [heq, hL_eq] at hnn
  exact hnn

/-- Extraction of the lifted static compliance block (`L743-748`) from a feasible order-`r`
moment functional. -/
theorem static_relaxed_posSemidef_of_momentFeasible {r : ℕ} {wBar : ℝ}
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Ls) :
    (complianceBlock (P.cBar j) (P.force j)
      (liftedStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j)
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L))).PosSemidef := by
  classical
  have hK_herm : (liftedStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j)
      (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp only [liftedStiffness_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro e _
    have s1 : P.staticK1 j e b a = P.staticK1 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.staticK1PSD j e).isHermitian) a) b
    have s2 : P.staticK2 j e b a = P.staticK2 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.staticK2PSD j e).isHermitian) a) b
    have s3 : P.staticK3 j e b a = P.staticK3 j e a b := congrFun (congrFun
      (Matrix.isHermitian_iff_isSymm.mp (P.staticK3PSD j e).isHermitian) a) b
    rw [s1, s2, s3]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (complianceBlock_isHermitian _ _ hK_herm) fun z ↦ ?_
  rw [star_trivial]
  let q : FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ := fun p ↦ match p with
    | Sum.inr (Sum.inl ⟨j', r⟩) => if h : j' = j then C (z (h ▸ r)) else 0
    | _ => 0
  have hS : IsMatrixSOS (r - matrixHalfDegree (P.framePolyG wBar)) (Matrix.vecMulVec q q) :=
    isMatrixSOS_vecMulVec fun p ↦ by
      rcases p with _ | ⟨j', r⟩ | _ | _
      · simp [q]
      · dsimp [q]; split_ifs <;> simp
      all_goals simp [q]
  have hnn := (posSemidef_matrixLocalizingMatrix_iff (P.framePolyG_isSymm wBar)).mp
    hL.2.2 _ hS
  rw [matrixFrobInner_vecMulVec_left] at hnn
  have heq : dotProduct q ((P.framePolyG wBar).mulVec q) =
      dotProduct (fun i ↦ C (z i)) ((P.staticBlockPoly wBar j).mulVec (fun i ↦ C (z i))) := by
    have hsplit : ∀ f : FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ,
        (∑ p : FrameGIdx Elem Ls Lfv DofS DofV, f p) =
          (∑ j' : Lfv, ∑ r : DofV j', f (Sum.inl ⟨j', r⟩)) +
          (∑ j' : Ls, ∑ r : Fin 1 ⊕ DofS j', f (Sum.inr (Sum.inl ⟨j', r⟩))) +
          (∑ p : Unit ⊕ Elem, f (Sum.inr (Sum.inr p))) := fun f ↦ by
      simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
      ring
    simp only [dotProduct, Matrix.mulVec]
    rw [hsplit]
    have hz1 : (∑ j' : Lfv, ∑ r : DofV j',
        q (Sum.inl ⟨j', r⟩) * ∑ q_1, P.framePolyG wBar (Sum.inl ⟨j', r⟩) q_1 * q q_1) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [q]
    have hz3 : (∑ p : Unit ⊕ Elem,
        q (Sum.inr (Sum.inr p)) *
          ∑ q_1, P.framePolyG wBar (Sum.inr (Sum.inr p)) q_1 * q q_1) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rcases p with ⟨⟩ | _ <;> simp [q]
    rw [hz1, zero_add, hz3, add_zero, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hq_diag : q (Sum.inr (Sum.inl ⟨j, r⟩)) = C (z r) := by simp [q]
      rw [hq_diag]
      congr 1
      rw [hsplit]
      have hz1' : (∑ j' : Lfv, ∑ s : DofV j',
          P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩)) (Sum.inl ⟨j', s⟩) *
            q (Sum.inl ⟨j', s⟩)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [q]
      have hz3' : (∑ p : Unit ⊕ Elem,
          P.framePolyG wBar (Sum.inr (Sum.inl ⟨j, r⟩)) (Sum.inr (Sum.inr p)) *
            q (Sum.inr (Sum.inr p))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by rcases p with ⟨⟩ | _ <;> simp [q]
      rw [hz1', zero_add, hz3', add_zero, Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hqs : q (Sum.inr (Sum.inl ⟨j, s⟩)) = C (z s) := by simp [q]
        simp [framePolyG, hqs]
      · intro j' _ hjj'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [q, hjj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro j' _ hjj'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [q, hjj']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hL_eq : L (dotProduct (fun i ↦ C (z i))
        ((P.staticBlockPoly wBar j).mulVec (fun i ↦ C (z i)))) =
      dotProduct z ((complianceBlock (P.cBar j) (P.force j)
        (liftedStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j)
          (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L)
          (P.relaxedArea3 wBar L))).mulVec z) := by
    have hz_eq : z = Sum.elim (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) := by
      ext i
      rcases i with i | i
      · rw [Fin.eq_zero i]; rfl
      · rfl
    have hCz : (fun i : Fin 1 ⊕ DofS j ↦ (C (z i) : MvPolynomial Elem ℝ)) =
        Sum.elim (fun _ : Fin 1 ↦ (C (z (Sum.inl 0)) : MvPolynomial Elem ℝ))
          (fun k ↦ (C (z (Sum.inr k)) : MvPolynomial Elem ℝ)) := by
      refine funext fun i ↦ ?_
      rcases i with i | i
      · rw [Fin.eq_zero i]; rfl
      · rfl
    have hpoly : dotProduct (fun i ↦ (C (z i) : MvPolynomial Elem ℝ))
        ((P.staticBlockPoly wBar j).mulVec (fun i ↦ C (z i))) =
        (C (P.cBar j * z (Sum.inl 0) ^ 2 -
          2 * z (Sum.inl 0) * dotProduct (P.force j) (z ∘ Sum.inr)) : MvPolynomial Elem ℝ) +
        dotProduct (fun k ↦ C ((z ∘ Sum.inr) k))
          ((P.polyStiffnessPoly (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) wBar).mulVec
            (fun k ↦ C ((z ∘ Sum.inr) k))) := by
      rw [hCz, staticBlockPoly, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      rw [dotProduct_add, dotProduct_add]
      have h1 : dotProduct (fun _ : Fin 1 ↦ (C (z (Sum.inl 0)) : MvPolynomial Elem ℝ))
          ((Matrix.of fun _ _ ↦ (C (P.cBar j) : MvPolynomial Elem ℝ)).mulVec
            (fun _ : Fin 1 ↦ C (z (Sum.inl 0)))) =
          C (P.cBar j * z (Sum.inl 0) ^ 2) := by
        simp [dotProduct, Matrix.mulVec, map_mul, map_pow]
        ring
      have h2 : dotProduct (fun _ : Fin 1 ↦ (C (z (Sum.inl 0)) : MvPolynomial Elem ℝ))
          ((Matrix.of fun _ k ↦ (C (-P.force j k) : MvPolynomial Elem ℝ)).mulVec
            (fun k ↦ C (z (Sum.inr k)))) =
          C (-(z (Sum.inl 0) * dotProduct (P.force j) (z ∘ Sum.inr))) := by
        simp [dotProduct, Matrix.mulVec, map_sum, map_neg, map_mul, Finset.mul_sum]
      have h3 : dotProduct (fun k ↦ (C (z (Sum.inr k)) : MvPolynomial Elem ℝ))
          ((Matrix.of fun i _ ↦ (C (-P.force j i) : MvPolynomial Elem ℝ)).mulVec
            (fun _ : Fin 1 ↦ C (z (Sum.inl 0)))) =
          C (-(z (Sum.inl 0) * dotProduct (P.force j) (z ∘ Sum.inr))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Function.comp_def, map_sum, map_neg, map_mul]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, h3, ← add_assoc, add_assoc (C _), ← map_add, ← map_add]
      congr 2
      simp only [Function.comp_def]
      ring
    rw [hpoly, map_add,
      ← mul_one (C (P.cBar j * z (Sum.inl 0) ^ 2 -
        2 * z (Sum.inl 0) * dotProduct (P.force j) (z ∘ Sum.inr))),
      ← smul_eq_C_mul, map_smul, hL.1, smul_eq_mul, mul_one,
      P.eval_lifted_polyStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) wBar L hL.1
        (z ∘ Sum.inr)]
    conv_rhs => rw [hz_eq]
    rw [dotProduct_complianceBlock_sumElim]
  rw [heq, hL_eq] at hnn
  exact hnn

end RelaxationUpperBoundsAndConvergence

end FrameProblem

end Papers.arxiv_2405_08894
