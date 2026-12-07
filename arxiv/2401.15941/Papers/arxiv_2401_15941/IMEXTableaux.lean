module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Globally Stiffly Accurate IMEX-RK Tableaux for Radiation Diffusion

Global stiff accuracy and additive non-autonomous ODE stage equations for implicit–explicit
Runge–Kutta (IMEX-RK) methods under standard Lean axioms, together with the first-, second-, and
third-order double Butcher tableaux used in the conservative LDG-IMEX radiation diffusion schemes
of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, Section 2.2 and Appendix A).

## Main declarations

- **Global stiff accuracy and additive ODE stage systems**:
  `Papers.arxiv_2401_15941.IsGloballyStifflyAccurate`,
  `Papers.arxiv_2401_15941.isGloballyStifflyAccurate_iff_isStifflyAccurate_of_isIMEXOrderOne`,
  `Papers.arxiv_2401_15941.exists_isStifflyAccurate_not_isGloballyStifflyAccurate`,
  `Papers.arxiv_2401_15941.IsIMEXStageSolution`,
  `Papers.arxiv_2401_15941.imexStageOut`,
  `Papers.arxiv_2401_15941.imexStageOut_eq_last_of_isGloballyStifflyAccurate`,
  `Papers.arxiv_2401_15941.isIMEXStageSolution_iff_of_isDIRKExplicit`.
- **Appendix A IMEX-RK tableaux**:
  - Tableau A.1 (2-stage, 1st order): `imexOrder1Tableau`,
    `imexOrder1Tableau_isDIRKExplicit`, `imexOrder1Tableau_isNodeConsistent`,
    `imexOrder1Tableau_isGloballyStifflyAccurate`, `imexOrder1Tableau_isIMEXOrderOne`,
    `not_imexOrder1Tableau_isIMEXOrderTwo`, `imexOrder1Tableau_implicit_diag_nonneg`,
    `imexOrder1Tableau_implicit_diag_succ_pos`, `imexOrder1Tableau_explicit_weights_last`.
  - Tableau A.2 (3-stage, 2nd order): `imexOrder2Tableau`, `imexOrder2Tableau_hasSharedNodes`,
    `imexOrder2Tableau_isDIRKExplicit`, `imexOrder2Tableau_isNodeConsistent`,
    `imexOrder2Tableau_isGloballyStifflyAccurate`, `imexOrder2Tableau_isIMEXOrderTwo`,
    `not_imexOrder2Tableau_isIMEXOrderThree`, `imexOrder2Tableau_implicit_diag_nonneg`,
    `imexOrder2Tableau_implicit_diag_succ_pos`, `imexOrder2Tableau_explicit_weights_last`.
  - Tableau A.3 (5-stage, 3rd order): `imexOrder3Tableau`,
    `imexOrder3Tableau_isDIRKExplicit`, `imexOrder3Tableau_isNodeConsistent`,
    `imexOrder3Tableau_isGloballyStifflyAccurate`, `imexOrder3Tableau_isIMEXOrderThree`,
    `imexOrder3Tableau_implicit_diag_nonneg`, `imexOrder3Tableau_implicit_diag_succ_pos`,
    `imexOrder3Tableau_explicit_weights_last`.
- **First-order IMEX Euler reduction**:
  `imexOrder1Tableau_isIMEXStageSolution_iff`, `imexOrder1Tableau_imexStageOut_eq_imexEuler`,
  `imexEuler_iff_exists_imexOrder1Tableau_stage`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 2.2 (Eqs. (2.6)–(2.7) and global stiff accuracy, lines 276–316):
    `IsGloballyStifflyAccurate`, `IsIMEXStageSolution`, `imexStageOut`,
    `imexStageOut_eq_last_of_isGloballyStifflyAccurate`,
    `isGloballyStifflyAccurate_iff_isStifflyAccurate_of_isIMEXOrderOne`,
    `isIMEXStageSolution_iff_of_isDIRKExplicit`.
  - Section 2.1–2.2 connection (lines 227–266, 281–316):
    `imexOrder1Tableau_isIMEXStageSolution_iff`, `imexOrder1Tableau_imexStageOut_eq_imexEuler`,
    `imexEuler_iff_exists_imexOrder1Tableau_stage`.
  - Appendix A (lines 1481–1522):
    - Tableau A.1: `imexOrder1Tableau` and its verification lemmas.
    - Tableau A.2: `imexOrder2Tableau` and its verification lemmas.
    - Tableau A.3: `imexOrder3Tableau` and its verification lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open IMEXButcherTableau

/-! ### Global Stiff Accuracy and Additive ODE Stage Systems -/

section GlobalStiffAccuracy

variable {s : ℕ}

/-- An `(s + 1)`-stage IMEX Butcher tableau is globally stiffly accurate if it is stiffly accurate
(`a_{s, j} = b_j` and `â_{s, j} = b̂_j` for all `j`) and both final stage abscissas satisfy
`c_s = 1` and `ĉ_s = 1`. -/
def IsGloballyStifflyAccurate (T : IMEXButcherTableau (s + 1)) : Prop :=
  T.IsStifflyAccurate ∧ T.implicit.nodes (Fin.last s) = 1 ∧ T.explicit.nodes (Fin.last s) = 1

/-- Definitional unfolding of `IsGloballyStifflyAccurate`. -/
lemma isGloballyStifflyAccurate_def (T : IMEXButcherTableau (s + 1)) :
    IsGloballyStifflyAccurate T =
      (T.IsStifflyAccurate ∧ T.implicit.nodes (Fin.last s) = 1 ∧
        T.explicit.nodes (Fin.last s) = 1) := by rfl

@[simp, grind =] lemma isGloballyStifflyAccurate_iff {T : IMEXButcherTableau (s + 1)} :
    IsGloballyStifflyAccurate T ↔
      T.IsStifflyAccurate ∧ T.implicit.nodes (Fin.last s) = 1 ∧
        T.explicit.nodes (Fin.last s) = 1 := Iff.rfl

/-- For an `(s + 1)`-stage node-consistent, order-1 IMEX Butcher tableau, stiff accuracy
already implies `c_s = ĉ_s = 1`, hence global stiff accuracy. -/
theorem isGloballyStifflyAccurate_iff_isStifflyAccurate_of_isIMEXOrderOne
    {T : IMEXButcherTableau (s + 1)} (hNC : T.IsNodeConsistent) (hOrd1 : T.IsIMEXOrderOne) :
    IsGloballyStifflyAccurate T ↔ T.IsStifflyAccurate := by
  rw [isGloballyStifflyAccurate_iff]
  refine ⟨fun h ↦ h.1, fun hSA ↦ ⟨hSA, ?_, ?_⟩⟩
  · have hci := (ButcherTableau.isNodeConsistent_iff.mp
      (isNodeConsistent_iff.mp hNC).1) (Fin.last s)
    have hbi := ButcherTableau.isOrderOne_iff.mp (isIMEXOrderOne_iff.mp hOrd1).1
    have hSAi := ButcherTableau.isStifflyAccurate_iff.mp (isStifflyAccurate_iff.mp hSA).1
    rw [hci, Finset.sum_congr rfl fun j _ ↦ hSAi j, hbi]
  · have hce := (ButcherTableau.isNodeConsistent_iff.mp
      (isNodeConsistent_iff.mp hNC).2.1) (Fin.last s)
    have hbe := ButcherTableau.isOrderOne_iff.mp (isIMEXOrderOne_iff.mp hOrd1).2
    have hSAe := ButcherTableau.isStifflyAccurate_iff.mp (isStifflyAccurate_iff.mp hSA).2
    rw [hce, Finset.sum_congr rfl fun j _ ↦ hSAe j, hbe]

/-- Sharpness witness: without order-1 quadrature (`∑ b_i = 1`), stiff accuracy and node
consistency do not imply global stiff accuracy. -/
theorem exists_isStifflyAccurate_not_isGloballyStifflyAccurate :
    ∃ T : IMEXButcherTableau 1,
      T.IsNodeConsistent ∧ T.IsStifflyAccurate ∧ ¬ IsGloballyStifflyAccurate T := by
  let B0 : ButcherTableau 1 := ⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  refine ⟨⟨B0, B0⟩, ?_, ?_, ?_⟩
  · rw [isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff, hasSharedNodes_iff]
    exact ⟨fun _ ↦ by simp [B0], fun _ ↦ by simp [B0], rfl⟩
  · rw [isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro hGSA
    have hc := (isGloballyStifflyAccurate_iff.mp hGSA).2.1
    change (0 : ℝ) = 1 at hc
    norm_num at hc

end GlobalStiffAccuracy

section AdditiveODEStages

variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A stage tuple `Y : Fin s → E` solves the `s`-stage additive ODE IMEX-RK stage equations at
time `t`, step size `dt`, and initial value `y₀` for `y' = L(t, y) + N(t, y)`:
`Y i = y₀ + dt • ∑_j â_{ij} • N(t + ĉ_j * dt, Y j) + dt • ∑_j a_{ij} • L(t + c_j * dt, Y j)`. -/
def IsIMEXStageSolution (T : IMEXButcherTableau s) (L N : ℝ → E → E)
    (t dt : ℝ) (y₀ : E) (Y : Fin s → E) : Prop :=
  ∀ i : Fin s,
    Y i = y₀ +
      dt • ∑ j : Fin s, T.explicit.matrix i j • N (t + T.explicit.nodes j * dt) (Y j) +
      dt • ∑ j : Fin s, T.implicit.matrix i j • L (t + T.implicit.nodes j * dt) (Y j)

lemma isIMEXStageSolution_def (T : IMEXButcherTableau s) (L N : ℝ → E → E)
    (t dt : ℝ) (y₀ : E) (Y : Fin s → E) :
    IsIMEXStageSolution T L N t dt y₀ Y =
      ∀ i : Fin s,
        Y i = y₀ +
          dt • ∑ j : Fin s, T.explicit.matrix i j • N (t + T.explicit.nodes j * dt) (Y j) +
          dt • ∑ j : Fin s, T.implicit.matrix i j • L (t + T.implicit.nodes j * dt) (Y j) := by
  rfl

@[simp, grind =] lemma isIMEXStageSolution_iff {T : IMEXButcherTableau s} {L N : ℝ → E → E}
    {t dt : ℝ} {y₀ : E} {Y : Fin s → E} :
    IsIMEXStageSolution T L N t dt y₀ Y ↔
      ∀ i : Fin s,
        Y i = y₀ +
          dt • ∑ j : Fin s, T.explicit.matrix i j • N (t + T.explicit.nodes j * dt) (Y j) +
          dt • ∑ j : Fin s, T.implicit.matrix i j • L (t + T.implicit.nodes j * dt) (Y j) :=
  Iff.rfl

/-- The final update `y_{n+1}` of an `s`-stage additive ODE IMEX-RK step:
`y₀ + dt • ∑_i b̂_i • N(t + ĉ_i * dt, Y i) + dt • ∑_i b_i • L(t + c_i * dt, Y i)`. -/
def imexStageOut (T : IMEXButcherTableau s) (L N : ℝ → E → E)
    (t dt : ℝ) (y₀ : E) (Y : Fin s → E) : E :=
  y₀ +
    dt • ∑ i : Fin s, T.explicit.weights i • N (t + T.explicit.nodes i * dt) (Y i) +
    dt • ∑ i : Fin s, T.implicit.weights i • L (t + T.implicit.nodes i * dt) (Y i)

lemma imexStageOut_def (T : IMEXButcherTableau s) (L N : ℝ → E → E) (t dt : ℝ) :
    imexStageOut T L N t dt = fun y₀ Y ↦
      y₀ +
        dt • ∑ i : Fin s, T.explicit.weights i • N (t + T.explicit.nodes i * dt) (Y i) +
        dt • ∑ i : Fin s, T.implicit.weights i • L (t + T.implicit.nodes i * dt) (Y i) := by
  rfl

@[simp, grind =] lemma imexStageOut_apply (T : IMEXButcherTableau s) (L N : ℝ → E → E)
    (t dt : ℝ) (y₀ : E) (Y : Fin s → E) :
    imexStageOut T L N t dt y₀ Y =
      y₀ +
        dt • ∑ i : Fin s, T.explicit.weights i • N (t + T.explicit.nodes i * dt) (Y i) +
        dt • ∑ i : Fin s, T.implicit.weights i • L (t + T.implicit.nodes i * dt) (Y i) := by
  rfl

/-- For any globally stiffly accurate `(s + 1)`-stage IMEX Butcher tableau, the final update
`imexStageOut` of any stage solution coincides identically with the last internal stage
`Y (Fin.last s)`. -/
theorem imexStageOut_eq_last_of_isGloballyStifflyAccurate {T : IMEXButcherTableau (s + 1)}
    {L N : ℝ → E → E} {t dt : ℝ} {y₀ : E} {Y : Fin (s + 1) → E}
    (hGSA : IsGloballyStifflyAccurate T) (hY : IsIMEXStageSolution T L N t dt y₀ Y) :
    imexStageOut T L N t dt y₀ Y = Y (Fin.last s) := by
  have hSA := (isGloballyStifflyAccurate_iff.mp hGSA).1
  have hSAi := ButcherTableau.isStifflyAccurate_iff.mp (isStifflyAccurate_iff.mp hSA).1
  have hSAe := ButcherTableau.isStifflyAccurate_iff.mp (isStifflyAccurate_iff.mp hSA).2
  have hlast := (isIMEXStageSolution_iff.mp hY) (Fin.last s)
  rw [imexStageOut_apply, hlast]
  have hexp :
      (∑ i : Fin (s + 1), T.explicit.weights i • N (t + T.explicit.nodes i * dt) (Y i)) =
        ∑ j : Fin (s + 1),
          T.explicit.matrix (Fin.last s) j • N (t + T.explicit.nodes j * dt) (Y j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSAe j]
  have himp :
      (∑ i : Fin (s + 1), T.implicit.weights i • L (t + T.implicit.nodes i * dt) (Y i)) =
        ∑ j : Fin (s + 1),
          T.implicit.matrix (Fin.last s) j • L (t + T.implicit.nodes j * dt) (Y j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSAi j]
  rw [hexp, himp]

private lemma sum_eq_filter_lt_of_isExplicit' {T : ButcherTableau (s + 1)}
    (hE : T.IsExplicit) (i : Fin (s + 1)) (g : Fin (s + 1) → E) :
    (∑ j : Fin (s + 1), T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [ButcherTableau.isExplicit_iff.mp hE i j hle, zero_smul]

private lemma sum_eq_filter_le_of_isDiagonallyImplicit {T : ButcherTableau (s + 1)}
    (hDI : T.IsDiagonallyImplicit) (i : Fin (s + 1)) (g : Fin (s + 1) → E) :
    (∑ j : Fin (s + 1), T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hlt : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [ButcherTableau.isDiagonallyImplicit_iff.mp hDI i j hlt, zero_smul]

/-- For a DIRK–explicit `(s + 1)`-stage IMEX Butcher tableau whose initial implicit diagonal entry
vanishes (`a_{0,0} = 0`), `IsIMEXStageSolution` is equivalent to `Y 0 = y₀` together with the
triangular stage equations summing over `j < i` for `N` and `j ≤ i` for `L`. -/
theorem isIMEXStageSolution_iff_of_isDIRKExplicit {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (ha0 : T.implicit.matrix 0 0 = 0)
    (L N : ℝ → E → E) (t dt : ℝ) (y₀ : E) (Y : Fin (s + 1) → E) :
    IsIMEXStageSolution T L N t dt y₀ Y ↔
      Y 0 = y₀ ∧ ∀ i : Fin (s + 1), i ≠ 0 →
        Y i = y₀ +
          dt • ∑ j ∈ Finset.univ.filter (· < i),
            T.explicit.matrix i j • N (t + T.explicit.nodes j * dt) (Y j) +
          dt • ∑ j ∈ Finset.univ.filter (· ≤ i),
            T.implicit.matrix i j • L (t + T.implicit.nodes j * dt) (Y j) := by
  have hDI := (isDIRKExplicit_iff.mp hDIRK).1
  have hE := (isDIRKExplicit_iff.mp hDIRK).2
  rw [isIMEXStageSolution_iff]
  have hf0 : Finset.univ.filter (· < (0 : Fin (s + 1))) = ∅ := by ext j; simp
  have hfle0 : Finset.univ.filter (· ≤ (0 : Fin (s + 1))) = {0} := by ext j; simp
  constructor
  · intro h
    refine ⟨?_, fun i _ ↦ ?_⟩
    · have h0 := h 0
      rw [sum_eq_filter_lt_of_isExplicit' hE 0, sum_eq_filter_le_of_isDiagonallyImplicit hDI 0,
        hf0, hfle0, Finset.sum_empty, Finset.sum_singleton, ha0, zero_smul, smul_zero,
        add_zero, add_zero] at h0
      exact h0
    · have hi := h i
      rwa [sum_eq_filter_lt_of_isExplicit' hE i,
        sum_eq_filter_le_of_isDiagonallyImplicit hDI i] at hi
  · rintro ⟨h0, hpos⟩ i
    rcases eq_or_ne i 0 with rfl | hne
    · rw [sum_eq_filter_lt_of_isExplicit' hE 0, sum_eq_filter_le_of_isDiagonallyImplicit hDI 0,
        hf0, hfle0, Finset.sum_empty, Finset.sum_singleton, ha0, zero_smul, smul_zero,
        add_zero, add_zero]
      exact h0
    · rw [sum_eq_filter_lt_of_isExplicit' hE i, sum_eq_filter_le_of_isDiagonallyImplicit hDI i]
      exact hpos i hne

end AdditiveODEStages

/-! ### Radiation Diffusion Appendix A IMEX-RK Tableaux -/

section TableauA1

/-- The 2-stage, 1st-order globally stiffly accurate IMEX-RK Butcher tableau `ARS(1,1,1)`
used in the radiation diffusion discretization, reused from `ars111Tableau`. -/
def imexOrder1Tableau : IMEXButcherTableau 2 := ars111Tableau

lemma imexOrder1Tableau_def : imexOrder1Tableau = ars111Tableau := by rfl

/-- `imexOrder1Tableau` is DIRK–explicit. -/
theorem imexOrder1Tableau_isDIRKExplicit : imexOrder1Tableau.IsDIRKExplicit := by
  rw [imexOrder1Tableau_def]; exact ars111Tableau_isDIRKExplicit

/-- `imexOrder1Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem imexOrder1Tableau_isNodeConsistent : imexOrder1Tableau.IsNodeConsistent := by
  rw [imexOrder1Tableau_def]; exact ars111Tableau_isNodeConsistent

/-- `imexOrder1Tableau` satisfies the classical order-1 IMEX conditions. -/
theorem imexOrder1Tableau_isIMEXOrderOne : imexOrder1Tableau.IsIMEXOrderOne := by
  rw [imexOrder1Tableau_def]; exact ars111Tableau_isIMEXOrderOne

/-- `imexOrder1Tableau` is globally stiffly accurate. -/
theorem imexOrder1Tableau_isGloballyStifflyAccurate :
    IsGloballyStifflyAccurate imexOrder1Tableau :=
  (isGloballyStifflyAccurate_iff_isStifflyAccurate_of_isIMEXOrderOne
    imexOrder1Tableau_isNodeConsistent imexOrder1Tableau_isIMEXOrderOne).mpr
    (by rw [imexOrder1Tableau_def]; exact ars111Tableau_isStifflyAccurate)

/-- `imexOrder1Tableau` does not satisfy the order-2 IMEX conditions. -/
theorem not_imexOrder1Tableau_isIMEXOrderTwo : ¬ imexOrder1Tableau.IsIMEXOrderTwo := by
  rw [imexOrder1Tableau_def]; exact not_ars111Tableau_isIMEXOrderTwo

/-- Every implicit diagonal entry of `imexOrder1Tableau` is nonnegative. -/
theorem imexOrder1Tableau_implicit_diag_nonneg (i : Fin 2) :
    0 ≤ imexOrder1Tableau.implicit.matrix i i := by
  rw [imexOrder1Tableau_def]
  fin_cases i <;> simp

/-- Every positive-stage implicit diagonal entry `a_{i+1, i+1}` of `imexOrder1Tableau` is
strictly positive. -/
theorem imexOrder1Tableau_implicit_diag_succ_pos (i : Fin 1) :
    0 < imexOrder1Tableau.implicit.matrix i.succ i.succ := by
  rw [imexOrder1Tableau_def]
  fin_cases i
  simp

/-- The explicit weight at the final stage of `imexOrder1Tableau` vanishes (`b̂_2 = 0`). -/
@[simp, grind =] theorem imexOrder1Tableau_explicit_weights_last :
    imexOrder1Tableau.explicit.weights (Fin.last 1) = 0 := by
  rw [imexOrder1Tableau_def]; exact ars111Tableau_explicit_weights_one

end TableauA1

section TableauA2

/-- The 3-stage, 2nd-order globally stiffly accurate IMEX-RK Butcher tableau with `γ = 1 / 2`:
implicit matrix rows `(0, 0, 0)`, `(0, 1/2, 0)`, `(1/2, 0, 1/2)` with `b = (1/2, 0, 1/2)`,
explicit matrix rows `(0, 0, 0)`, `(1/2, 0, 0)`, `(0, 1, 0)` with `b̂ = (0, 1, 0)`, and
shared nodes `c = ĉ = (0, 1/2, 1)`. -/
noncomputable def imexOrder2Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => 1 / 2
        | 2, 0 => 1 / 2
        | 2, 2 => 1 / 2
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 2 | 1 => 0 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 2, 1 => 1
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 0
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 }

lemma imexOrder2Tableau_def :
    imexOrder2Tableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => 1 / 2
            | 2, 0 => 1 / 2
            | 2, 2 => 1 / 2
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 1 / 2 | 1 => 0 | _ => 1 / 2,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => 1 / 2
            | 2, 1 => 1
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩⟩ := by rfl

@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_zero_zero :
    imexOrder2Tableau.implicit.matrix 0 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_zero_one :
    imexOrder2Tableau.implicit.matrix 0 1 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_zero_two :
    imexOrder2Tableau.implicit.matrix 0 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_one_zero :
    imexOrder2Tableau.implicit.matrix 1 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_one_one :
    imexOrder2Tableau.implicit.matrix 1 1 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_one_two :
    imexOrder2Tableau.implicit.matrix 1 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_two_zero :
    imexOrder2Tableau.implicit.matrix 2 0 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_two_one :
    imexOrder2Tableau.implicit.matrix 2 1 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_matrix_two_two :
    imexOrder2Tableau.implicit.matrix 2 2 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_weights_zero :
    imexOrder2Tableau.implicit.weights 0 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_weights_one :
    imexOrder2Tableau.implicit.weights 1 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_weights_two :
    imexOrder2Tableau.implicit.weights 2 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_nodes_zero :
    imexOrder2Tableau.implicit.nodes 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_nodes_one :
    imexOrder2Tableau.implicit.nodes 1 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_implicit_nodes_two :
    imexOrder2Tableau.implicit.nodes 2 = 1 := by rfl

@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_zero_zero :
    imexOrder2Tableau.explicit.matrix 0 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_zero_one :
    imexOrder2Tableau.explicit.matrix 0 1 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_zero_two :
    imexOrder2Tableau.explicit.matrix 0 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_one_zero :
    imexOrder2Tableau.explicit.matrix 1 0 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_one_one :
    imexOrder2Tableau.explicit.matrix 1 1 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_one_two :
    imexOrder2Tableau.explicit.matrix 1 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_two_zero :
    imexOrder2Tableau.explicit.matrix 2 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_two_one :
    imexOrder2Tableau.explicit.matrix 2 1 = 1 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_matrix_two_two :
    imexOrder2Tableau.explicit.matrix 2 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_weights_zero :
    imexOrder2Tableau.explicit.weights 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_weights_one :
    imexOrder2Tableau.explicit.weights 1 = 1 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_weights_two :
    imexOrder2Tableau.explicit.weights 2 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_nodes_zero :
    imexOrder2Tableau.explicit.nodes 0 = 0 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_nodes_one :
    imexOrder2Tableau.explicit.nodes 1 = 1 / 2 := by rfl
@[simp, grind =] lemma imexOrder2Tableau_explicit_nodes_two :
    imexOrder2Tableau.explicit.nodes 2 = 1 := by rfl

/-- `imexOrder2Tableau` has shared stage nodes `c = ĉ`. -/
theorem imexOrder2Tableau_hasSharedNodes : imexOrder2Tableau.HasSharedNodes := by rfl

/-- `imexOrder2Tableau` is DIRK–explicit. -/
theorem imexOrder2Tableau_isDIRKExplicit : imexOrder2Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- `imexOrder2Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem imexOrder2Tableau_isNodeConsistent : imexOrder2Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, imexOrder2Tableau_hasSharedNodes⟩
  · fin_cases i <;> simp [Fin.sum_univ_three]; norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three]

/-- `imexOrder2Tableau` is globally stiffly accurate. -/
theorem imexOrder2Tableau_isGloballyStifflyAccurate :
    IsGloballyStifflyAccurate imexOrder2Tableau := by
  rw [isGloballyStifflyAccurate_iff,
    IMEXButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff]
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simp, by simp⟩ <;> fin_cases j <;> simp

/-- `imexOrder2Tableau` satisfies the classical and coupled order-2 IMEX conditions. -/
theorem imexOrder2Tableau_isIMEXOrderTwo : imexOrder2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes imexOrder2Tableau_hasSharedNodes,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Fin.sum_univ_three]
  norm_num

/-- `imexOrder2Tableau` does not satisfy the order-3 IMEX conditions. -/
theorem not_imexOrder2Tableau_isIMEXOrderThree : ¬ imexOrder2Tableau.IsIMEXOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp
    ((IMEXButcherTableau.isIMEXOrderThree_iff.mp h).2.1)).2.1
  simp [Fin.sum_univ_three] at h3

/-- Every implicit diagonal entry of `imexOrder2Tableau` is nonnegative. -/
theorem imexOrder2Tableau_implicit_diag_nonneg (i : Fin 3) :
    0 ≤ imexOrder2Tableau.implicit.matrix i i := by
  fin_cases i <;> simp

/-- Every positive-stage implicit diagonal entry `a_{i+1, i+1}` of `imexOrder2Tableau` is
strictly positive. -/
theorem imexOrder2Tableau_implicit_diag_succ_pos (i : Fin 2) :
    0 < imexOrder2Tableau.implicit.matrix i.succ i.succ := by
  fin_cases i <;> simp

/-- The explicit weight at the final stage of `imexOrder2Tableau` vanishes (`b̂_3 = 0`). -/
@[simp, grind =] theorem imexOrder2Tableau_explicit_weights_last :
    imexOrder2Tableau.explicit.weights (Fin.last 2) = 0 :=
  imexOrder2Tableau_explicit_weights_two

end TableauA2

section TableauA3

/-- The 5-stage, 3rd-order globally stiffly accurate IMEX-RK Butcher tableau `ARS(4,4,3)`
used in the radiation diffusion discretization, reused from `ars443Tableau`. -/
noncomputable def imexOrder3Tableau : IMEXButcherTableau 5 := ars443Tableau

lemma imexOrder3Tableau_def : imexOrder3Tableau = ars443Tableau := by rfl

/-- `imexOrder3Tableau` is DIRK–explicit. -/
theorem imexOrder3Tableau_isDIRKExplicit : imexOrder3Tableau.IsDIRKExplicit := by
  rw [imexOrder3Tableau_def]; exact ars443Tableau_isDIRKExplicit

/-- `imexOrder3Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem imexOrder3Tableau_isNodeConsistent : imexOrder3Tableau.IsNodeConsistent := by
  rw [imexOrder3Tableau_def]; exact ars443Tableau_isNodeConsistent

/-- `imexOrder3Tableau` satisfies all classical and coupled order-3 IMEX conditions. -/
theorem imexOrder3Tableau_isIMEXOrderThree : imexOrder3Tableau.IsIMEXOrderThree := by
  rw [imexOrder3Tableau_def]; exact ars443Tableau_isIMEXOrderThree

/-- `imexOrder3Tableau` is globally stiffly accurate. -/
theorem imexOrder3Tableau_isGloballyStifflyAccurate :
    IsGloballyStifflyAccurate imexOrder3Tableau :=
  (isGloballyStifflyAccurate_iff_isStifflyAccurate_of_isIMEXOrderOne
    imexOrder3Tableau_isNodeConsistent imexOrder3Tableau_isIMEXOrderThree.isIMEXOrderOne).mpr
    (by rw [imexOrder3Tableau_def]; exact ars443Tableau_isStifflyAccurate)

/-- Every implicit diagonal entry of `imexOrder3Tableau` is nonnegative. -/
theorem imexOrder3Tableau_implicit_diag_nonneg (i : Fin 5) :
    0 ≤ imexOrder3Tableau.implicit.matrix i i := by
  rw [imexOrder3Tableau_def]
  cases i using Fin.cases with
  | zero => rw [ars443Tableau_implicit_col_zero 0]
  | succ k => rw [ars443Tableau_implicit_diag_succ k]; norm_num

/-- Every positive-stage implicit diagonal entry `a_{i+1, i+1}` of `imexOrder3Tableau` is
strictly positive. -/
theorem imexOrder3Tableau_implicit_diag_succ_pos (i : Fin 4) :
    0 < imexOrder3Tableau.implicit.matrix i.succ i.succ := by
  rw [imexOrder3Tableau_def, ars443Tableau_implicit_diag_succ i]
  norm_num

/-- The explicit weight at the final stage of `imexOrder3Tableau` vanishes (`b̂_5 = 0`). -/
@[simp, grind =] theorem imexOrder3Tableau_explicit_weights_last :
    imexOrder3Tableau.explicit.weights (Fin.last 4) = 0 := by
  rw [imexOrder3Tableau_def, ars443Tableau_def]; rfl

end TableauA3

/-! ### First-Order IMEX Euler Reduction -/

section FirstOrderReduction

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Exact stage characterization of `imexOrder1Tableau` for `y' = L(t, y) + N(t, y)`:
stage 0 equals `y₀` and stage 1 satisfies the backward–forward IMEX Euler update
`Y 1 = y₀ + dt • (N t y₀ + L (t + dt) (Y 1))`. -/
theorem imexOrder1Tableau_isIMEXStageSolution_iff {L N : ℝ → E → E}
    {t dt : ℝ} {y₀ : E} {Y : Fin 2 → E} :
    IsIMEXStageSolution imexOrder1Tableau L N t dt y₀ Y ↔
      Y 0 = y₀ ∧ Y 1 = y₀ + dt • (N t y₀ + L (t + dt) (Y 1)) := by
  rw [isIMEXStageSolution_iff, imexOrder1Tableau_def, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, ars111Tableau_explicit_matrix_zero_zero,
    ars111Tableau_explicit_matrix_zero_one, ars111Tableau_explicit_matrix_one_zero,
    ars111Tableau_explicit_matrix_one_one, ars111Tableau_implicit_matrix_zero_zero,
    ars111Tableau_implicit_matrix_zero_one, ars111Tableau_implicit_matrix_one_zero,
    ars111Tableau_implicit_matrix_one_one, ars111Tableau_explicit_nodes_zero,
    ars111Tableau_implicit_nodes_one, zero_smul, one_smul, zero_mul, one_mul, zero_add, add_zero,
    smul_zero, smul_add, add_assoc]
  exact and_congr_right fun h0 ↦ by rw [h0]

/-- Applying `imexOrder1Tableau` to an additive ODE `y' = L(t, y) + N(t, y)` yields the
single-step IMEX Euler update `y₁ = y₀ + dt • (N t y₀ + L (t + dt) y₁)`, where
`y₁ = imexStageOut imexOrder1Tableau L N t dt y₀ Y`. -/
theorem imexOrder1Tableau_imexStageOut_eq_imexEuler {L N : ℝ → E → E}
    {t dt : ℝ} {y₀ : E} {Y : Fin 2 → E}
    (hY : IsIMEXStageSolution imexOrder1Tableau L N t dt y₀ Y) :
    imexStageOut imexOrder1Tableau L N t dt y₀ Y =
      y₀ + dt • (N t y₀ + L (t + dt) (imexStageOut imexOrder1Tableau L N t dt y₀ Y)) := by
  have hlast : imexStageOut imexOrder1Tableau L N t dt y₀ Y = Y 1 :=
    imexStageOut_eq_last_of_isGloballyStifflyAccurate
      imexOrder1Tableau_isGloballyStifflyAccurate hY
  rw [hlast]
  exact (imexOrder1Tableau_isIMEXStageSolution_iff.mp hY).2

/-- Converse bridge between single-step IMEX Euler and `imexOrder1Tableau`: a state `y₁` solves the
IMEX Euler equation `y₁ = y₀ + dt • (N t y₀ + L (t + dt) y₁)` if and only if it is the stage
readout of an `imexOrder1Tableau` stage solution. -/
theorem imexEuler_iff_exists_imexOrder1Tableau_stage {L N : ℝ → E → E}
    {t dt : ℝ} {y₀ y₁ : E} :
    y₁ = y₀ + dt • (N t y₀ + L (t + dt) y₁) ↔
      ∃ Y : Fin 2 → E,
        IsIMEXStageSolution imexOrder1Tableau L N t dt y₀ Y ∧
          imexStageOut imexOrder1Tableau L N t dt y₀ Y = y₁ := by
  constructor
  · intro h
    refine ⟨fun i ↦ match i.1 with | 0 => y₀ | _ => y₁, ?_, ?_⟩
    · rw [imexOrder1Tableau_isIMEXStageSolution_iff]
      exact ⟨rfl, h⟩
    · have hY : IsIMEXStageSolution imexOrder1Tableau L N t dt y₀
          (fun i ↦ match i.1 with | 0 => y₀ | _ => y₁) :=
        imexOrder1Tableau_isIMEXStageSolution_iff.mpr ⟨rfl, h⟩
      exact imexStageOut_eq_last_of_isGloballyStifflyAccurate
        imexOrder1Tableau_isGloballyStifflyAccurate hY
  · rintro ⟨Y, hY, rfl⟩
    exact imexOrder1Tableau_imexStageOut_eq_imexEuler hY

end FirstOrderReduction

end Papers.arxiv_2401_15941
