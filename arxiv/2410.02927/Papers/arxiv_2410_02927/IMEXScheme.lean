module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_2410_02927.LDGQuadrature
public import Papers.arxiv_2410_02927.ParabolicPDE

/-!
# IMEX Runge–Kutta Time-Marching, Calvo–de Frutos–Novo Tableau, and IMEX-LDG Step

Formalization of Section 2.2 (`\label{subsec:IMEX}`, lines 221–283) of González-Tabernero,
López-Salas, Castro-Díaz, and García-Rodríguez (`arXiv:2410.02927`), covering:
1. General `(s + 1)`-stage IMEX-RK scheme (`IsIMEXTimeStages`, `imexTimeOut`) and reduction to
   `IMEXButcherTableau.IsDAEStageSolution` (`isIMEXTimeStages_autonomous_iff_isDAEStageSolution`).
2. 4-stage 3rd-order Calvo–de Frutos–Novo IMEX-RK tableau (`calvo3Tableau`): shared nodes,
   DIRK–explicit structure, node consistency, implicit stiff accuracy vs. non-stiff-accuracy of
   the explicit part, `IsIMEXOrderThree`, and the rational approximation bound for `dirk3Nu`.
3. Fully discrete variational IMEX-LDG step (`IsCalvo3LDGStep`), equivalence with `calvo3Tableau`
   weights, cancellation of implicit `D` terms between `u³` and `uNext`, steady constant
   solutions, and non-vacuity witnesses on `witnessMesh`.

## Main declarations

* `IsIMEXTimeStages`, `imexTimeOut`, `imexTimeOut_autonomous_eq_odeStageOut`,
  `isIMEXTimeStages_autonomous_iff_isDAEStageSolution`.
* `calvo3Alpha1`, `calvo3Alpha2`, `calvo3Tableau`, `calvo3Tableau_hasSharedNodes`,
  `calvo3Tableau_isDIRKExplicit`, `calvo3Tableau_isNodeConsistent`,
  `calvo3Tableau_implicit_isStifflyAccurate`, `not_calvo3Tableau_explicit_isStifflyAccurate`,
  `calvo3Tableau_isIMEXOrderThree`, `calvo3Nu_approx`, `calvo3Nu_rational_ne_root`.
* `IsCalvo3LDGStep`, `isCalvo3LDGStep_iff_tableau_weights`, `isCalvo3LDGStep_implicit_diff_match`,
  `constTensorPoly`, `constLDG`, `isCalvo3LDGStep_const`, `isFirstOrderPDESystem2D_const`.
* `witnessDiffOp`, `witnessConvOp`, `witness_calvo3_ode_unique`,
  `witness_calvo3_imex_stages_unique`, `witness_isCalvo3LDGStep_const`.

## Source correspondence

* `main.tex` (Section 2.2 `\label{subsec:IMEX}`, lines 221–283):
  - Eq. (2.16) (`\label{eq:IMEX_eq_general_ni}`, 233–243): `IsIMEXTimeStages`, `imexTimeOut`,
    `imexTimeOut_autonomous_eq_odeStageOut`, `isIMEXTimeStages_autonomous_iff_isDAEStageSolution`.
  - Calvo–de Frutos–Novo tableau (256–267): `calvo3Alpha1`, `calvo3Alpha2`, `calvo3Tableau`,
    `calvo3Tableau_hasSharedNodes`, `calvo3Tableau_isDIRKExplicit`,
    `calvo3Tableau_isNodeConsistent`, `calvo3Tableau_implicit_isStifflyAccurate`,
    `not_calvo3Tableau_explicit_isStifflyAccurate`, `calvo3Tableau_isIMEXOrderThree`,
    `calvo3Nu_approx`.
  - Eqs. (2.17)–(2.21) (`\label{eq:imex1}`–`\label{eq:imexq12_123}`, 268–278): `IsCalvo3LDGStep`,
    `isCalvo3LDGStep_iff_tableau_weights`, `isCalvo3LDGStep_implicit_diff_match`.

-/

@[expose] public section

open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis

namespace Papers.arxiv_2410_02927

/-! ### 1. General `(s + 1)`-Stage IMEX-RK Time-Marching Scheme -/

section GeneralIMEXStages

section MonoidStages
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Stage relation for a general `(s + 1)`-stage non-autonomous IMEX Runge–Kutta time-marching
step (`\label{eq:IMEX_eq_general_ni}`): `U 0 = u₀`, and for each `i : Fin s`, stage `U i.succ`
updates `u₀` by `τ`-scaled explicit contributions `ξ (U j) (t₀ + ĉ_j τ)` (`j < i.succ`) and
implicit contributions `ψ (U j) (t₀ + c_j τ)` (`j ≤ i.succ`). -/
def IsIMEXTimeStages (T : IMEXButcherTableau (s + 1)) (ξ ψ : E → ℝ → E)
    (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E) : Prop :=
  U 0 = u₀ ∧
    ∀ i : Fin s,
      U i.succ = u₀ +
        τ • ∑ j ∈ Finset.univ.filter (· < i.succ),
          T.explicit.matrix i.succ j • ξ (U j) (t₀ + T.explicit.nodes j * τ) +
        τ • ∑ j ∈ Finset.univ.filter (· ≤ i.succ),
          T.implicit.matrix i.succ j • ψ (U j) (t₀ + T.implicit.nodes j * τ)

lemma isIMEXTimeStages_def (T : IMEXButcherTableau (s + 1)) (ξ ψ : E → ℝ → E)
    (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E) : IsIMEXTimeStages T ξ ψ τ t₀ u₀ U = (U 0 = u₀ ∧
      ∀ i : Fin s, U i.succ = u₀ +
        τ • ∑ j ∈ Finset.univ.filter (· < i.succ),
          T.explicit.matrix i.succ j • ξ (U j) (t₀ + T.explicit.nodes j * τ) +
        τ • ∑ j ∈ Finset.univ.filter (· ≤ i.succ),
          T.implicit.matrix i.succ j • ψ (U j) (t₀ + T.implicit.nodes j * τ)) := rfl

@[simp, grind =]
lemma isIMEXTimeStages_iff {T : IMEXButcherTableau (s + 1)} {ξ ψ : E → ℝ → E}
    {τ t₀ : ℝ} {u₀ : E} {U : Fin (s + 1) → E} : IsIMEXTimeStages T ξ ψ τ t₀ u₀ U ↔ U 0 = u₀ ∧
      ∀ i : Fin s, U i.succ = u₀ +
        τ • ∑ j ∈ Finset.univ.filter (· < i.succ),
          T.explicit.matrix i.succ j • ξ (U j) (t₀ + T.explicit.nodes j * τ) +
        τ • ∑ j ∈ Finset.univ.filter (· ≤ i.succ),
          T.implicit.matrix i.succ j • ψ (U j) (t₀ + T.implicit.nodes j * τ) := Iff.rfl

/-- Time-step readout `u^{n+1}` of an `(s + 1)`-stage non-autonomous IMEX Runge–Kutta step. -/
def imexTimeOut (T : IMEXButcherTableau (s + 1)) (ξ ψ : E → ℝ → E)
    (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E) : E :=
  u₀ + τ • ∑ i : Fin (s + 1), T.explicit.weights i • ξ (U i) (t₀ + T.explicit.nodes i * τ) +
    τ • ∑ i : Fin (s + 1), T.implicit.weights i • ψ (U i) (t₀ + T.implicit.nodes i * τ)

lemma imexTimeOut_def (T : IMEXButcherTableau (s + 1)) (ξ ψ : E → ℝ → E) (τ t₀ : ℝ) (u₀ : E) :
    imexTimeOut T ξ ψ τ t₀ u₀ = fun U ↦ u₀ +
      τ • ∑ i : Fin (s + 1), T.explicit.weights i • ξ (U i) (t₀ + T.explicit.nodes i * τ) +
      τ • ∑ i : Fin (s + 1), T.implicit.weights i • ψ (U i) (t₀ + T.implicit.nodes i * τ) := rfl

@[simp, grind =]
lemma imexTimeOut_apply (T : IMEXButcherTableau (s + 1)) (ξ ψ : E → ℝ → E)
    (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E) : imexTimeOut T ξ ψ τ t₀ u₀ U = u₀ +
      τ • ∑ i : Fin (s + 1), T.explicit.weights i • ξ (U i) (t₀ + T.explicit.nodes i * τ) +
      τ • ∑ i : Fin (s + 1), T.implicit.weights i • ψ (U i) (t₀ + T.implicit.nodes i * τ) := rfl

/-- For autonomous `ξ` and autonomous linear `ψ x _ = L x`, `imexTimeOut` coincides with
`IMEXButcherTableau.odeStageOut`. -/
theorem imexTimeOut_autonomous_eq_odeStageOut (T : IMEXButcherTableau (s + 1))
    {ξ ψ : E → ℝ → E} (L : E →ₗ[ℝ] E) (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E)
    (hξ : ∀ x t, ξ x t = ξ x 0) (hψ : ∀ x t, ψ x t = L x) :
    imexTimeOut T ξ ψ τ t₀ u₀ U = T.odeStageOut L (fun x ↦ ξ x 0) τ u₀ U := by
  rw [imexTimeOut_apply, IMEXButcherTableau.odeStageOut_apply]
  have h1 : (∑ i : Fin (s + 1), T.explicit.weights i • ξ (U i) (t₀ + T.explicit.nodes i * τ)) =
      ∑ i : Fin (s + 1), T.explicit.weights i • ξ (U i) 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hξ]
  have h2 : (∑ i : Fin (s + 1), T.implicit.weights i • ψ (U i) (t₀ + T.implicit.nodes i * τ)) =
      ∑ i : Fin (s + 1), T.implicit.weights i • L (U i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hψ]
  rw [h1, h2, add_right_comm]

end MonoidStages

section GroupEquiv
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_filter_lt_eq_sum_of_isExplicit {T : ButcherTableau (s + 1)}
    (hE : T.IsExplicit) (i : Fin (s + 1)) (g : Fin (s + 1) → E) :
    (∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j) =
      ∑ j : Fin (s + 1), T.matrix i j • g j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hij : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [(ButcherTableau.isExplicit_iff.mp hE) i j hij, zero_smul]

private lemma sum_filter_le_eq_sum_of_isDiagonallyImplicit {T : ButcherTableau (s + 1)}
    (hDI : T.IsDiagonallyImplicit) (i : Fin (s + 1)) (g : Fin (s + 1) → E) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j) =
      ∑ j : Fin (s + 1), T.matrix i j • g j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hij : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [(ButcherTableau.isDiagonallyImplicit_iff.mp hDI) i j hij, zero_smul]

/-- For a DIRK–explicit `(s + 1)`-stage IMEX Butcher tableau with `a_{00} = 0`, autonomous
explicit operator `ξ`, and autonomous linear implicit operator `ψ x _ = L x`, the general
IMEX stage relation `IsIMEXTimeStages` is equivalent to `IMEXButcherTableau.IsDAEStageSolution`
with identity mass operator `LinearMap.id` together with `U 0 = u₀`. -/
theorem isIMEXTimeStages_autonomous_iff_isDAEStageSolution
    {T : IMEXButcherTableau (s + 1)} (hDIRK : T.IsDIRKExplicit)
    (himp0 : T.implicit.matrix 0 0 = 0) {ξ ψ : E → ℝ → E} {L : E →ₗ[ℝ] E}
    (τ t₀ : ℝ) (u₀ : E) (U : Fin (s + 1) → E)
    (hξ : ∀ x t, ξ x t = ξ x 0) (hψ : ∀ x t, ψ x t = L x) :
    IsIMEXTimeStages T ξ ψ τ t₀ u₀ U ↔
      T.IsDAEStageSolution LinearMap.id L (fun x ↦ ξ x 0) τ u₀ U ∧ U 0 = u₀ := by
  obtain ⟨hDI, hExp⟩ := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  rw [isIMEXTimeStages_iff, IMEXButcherTableau.isDAEStageSolution_iff, Fin.forall_fin_succ]
  simp only [LinearMap.id_apply]
  have himp_zero_row : (∑ j : Fin (s + 1), T.implicit.matrix 0 j • L (U j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hpos
    · rw [himp0, zero_smul]
    · rw [(ButcherTableau.isDiagonallyImplicit_iff.mp hDI) 0 j hpos, zero_smul]
  have hexp_zero_row : (∑ j : Fin (s + 1), T.explicit.matrix 0 j • ξ (U j) 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [(ButcherTableau.isExplicit_iff.mp hExp) 0 j (Fin.zero_le j), zero_smul]
  have hsucc_eq : ∀ i : Fin s,
      (U i.succ = u₀ +
          τ • ∑ j ∈ Finset.univ.filter (· < i.succ),
            T.explicit.matrix i.succ j • ξ (U j) (t₀ + T.explicit.nodes j * τ) +
          τ • ∑ j ∈ Finset.univ.filter (· ≤ i.succ),
            T.implicit.matrix i.succ j • ψ (U j) (t₀ + T.implicit.nodes j * τ)) ↔
        (U i.succ - τ • ∑ j : Fin (s + 1), T.implicit.matrix i.succ j • L (U j) =
          u₀ + τ • ∑ j : Fin (s + 1), T.explicit.matrix i.succ j • ξ (U j) 0) := by
    intro i
    have hsum_exp :
        (∑ j ∈ Finset.univ.filter (· < i.succ),
          T.explicit.matrix i.succ j • ξ (U j) (t₀ + T.explicit.nodes j * τ)) =
          ∑ j : Fin (s + 1), T.explicit.matrix i.succ j • ξ (U j) 0 := by
      simp_rw [hξ]
      exact sum_filter_lt_eq_sum_of_isExplicit hExp i.succ (fun j ↦ ξ (U j) 0)
    have hsum_imp :
        (∑ j ∈ Finset.univ.filter (· ≤ i.succ),
          T.implicit.matrix i.succ j • ψ (U j) (t₀ + T.implicit.nodes j * τ)) =
          ∑ j : Fin (s + 1), T.implicit.matrix i.succ j • L (U j) := by
      simp_rw [hψ]
      exact sum_filter_le_eq_sum_of_isDiagonallyImplicit hDI i.succ (fun j ↦ L (U j))
    rw [hsum_exp, hsum_imp, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨h0, hsucc⟩
    refine ⟨⟨?_, fun i ↦ (hsucc_eq i).mp (hsucc i)⟩, h0⟩
    rw [himp_zero_row, hexp_zero_row, smul_zero, sub_zero, add_zero, h0]
  · rintro ⟨⟨_, hsucc⟩, h0⟩
    exact ⟨h0, fun i ↦ (hsucc_eq i).mpr (hsucc i)⟩

end GroupEquiv
end GeneralIMEXStages

/-! ### 2. Calvo–de Frutos–Novo 4-Stage 3rd-Order IMEX-RK Tableau -/

section Calvo3Tableau

/-- First explicit coupling parameter `α₁ = -0.35 = -7 / 20` of the 4-stage 3rd-order
Calvo–de Frutos–Novo IMEX-RK tableau. -/
noncomputable def calvo3Alpha1 : ℝ := -(7 / 20 : ℝ)

lemma calvo3Alpha1_def : calvo3Alpha1 = -(7 / 20 : ℝ) := rfl

/-- Second explicit coupling parameter
`α₂ = (1/3 - 2 γ² - 2 β₂ α₁ γ) / (γ (1 - γ))` of `calvo3Tableau`, where `γ = dirk3Nu` and
`β₂ = dirk3Beta2`. -/
noncomputable def calvo3Alpha2 : ℝ :=
  (1 / 3 - 2 * dirk3Nu ^ 2 - 2 * dirk3Beta2 * calvo3Alpha1 * dirk3Nu) / (dirk3Nu * (1 - dirk3Nu))

lemma calvo3Alpha2_def :
    calvo3Alpha2 =
      (1 / 3 - 2 * dirk3Nu ^ 2 - 2 * dirk3Beta2 * calvo3Alpha1 * dirk3Nu) /
        (dirk3Nu * (1 - dirk3Nu)) := rfl

/-- The 4-stage 3rd-order Calvo–de Frutos–Novo IMEX-RK tableau (lines 258–267 of `main.tex`),
with shared nodes `c = ĉ = (0, γ, (1 + γ)/2, 1)`, weights `b = b̂ = (0, β₁, β₂, γ)`,
implicit 3-stage stiffly accurate SDIRK sub-tableau padded at stage `0`, and explicit matrix `Â`.
-/
noncomputable def calvo3Tableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
        | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => dirk3Nu | 2, 0 => (1 + dirk3Nu) / 2 - calvo3Alpha1 | 2, 1 => calvo3Alpha1
        | 3, 1 => 1 - calvo3Alpha2 | 3, 2 => calvo3Alpha2 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }

lemma calvo3Tableau_def :
    calvo3Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with
            | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
            | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦ match i.1, j.1 with
            | 1, 0 => dirk3Nu | 2, 0 => (1 + dirk3Nu) / 2 - calvo3Alpha1 | 2, 1 => calvo3Alpha1
            | 3, 1 => 1 - calvo3Alpha2 | 3, 2 => calvo3Alpha2 | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩⟩ :=
  rfl

@[simp, grind =] lemma calvo3Tableau_implicit_matrix_zero_zero :
    calvo3Tableau.implicit.matrix 0 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_zero_one :
    calvo3Tableau.implicit.matrix 0 1 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_zero_two :
    calvo3Tableau.implicit.matrix 0 2 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_zero_three :
    calvo3Tableau.implicit.matrix 0 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_one_zero :
    calvo3Tableau.implicit.matrix 1 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_one_one :
    calvo3Tableau.implicit.matrix 1 1 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_one_two :
    calvo3Tableau.implicit.matrix 1 2 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_one_three :
    calvo3Tableau.implicit.matrix 1 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_two_zero :
    calvo3Tableau.implicit.matrix 2 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_two_one :
    calvo3Tableau.implicit.matrix 2 1 = (1 - dirk3Nu) / 2 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_two_two :
    calvo3Tableau.implicit.matrix 2 2 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_two_three :
    calvo3Tableau.implicit.matrix 2 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_three_zero :
    calvo3Tableau.implicit.matrix 3 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_three_one :
    calvo3Tableau.implicit.matrix 3 1 = dirk3Beta1 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_three_two :
    calvo3Tableau.implicit.matrix 3 2 = dirk3Beta2 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_matrix_three_three :
    calvo3Tableau.implicit.matrix 3 3 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_weights_zero :
    calvo3Tableau.implicit.weights 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_weights_one :
    calvo3Tableau.implicit.weights 1 = dirk3Beta1 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_weights_two :
    calvo3Tableau.implicit.weights 2 = dirk3Beta2 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_weights_three :
    calvo3Tableau.implicit.weights 3 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_nodes_zero :
    calvo3Tableau.implicit.nodes 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_nodes_one :
    calvo3Tableau.implicit.nodes 1 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_nodes_two :
    calvo3Tableau.implicit.nodes 2 = (1 + dirk3Nu) / 2 := rfl
@[simp, grind =] lemma calvo3Tableau_implicit_nodes_three :
    calvo3Tableau.implicit.nodes 3 = 1 := rfl

@[simp, grind =] lemma calvo3Tableau_explicit_matrix_zero_zero :
    calvo3Tableau.explicit.matrix 0 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_zero_one :
    calvo3Tableau.explicit.matrix 0 1 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_zero_two :
    calvo3Tableau.explicit.matrix 0 2 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_zero_three :
    calvo3Tableau.explicit.matrix 0 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_one_zero :
    calvo3Tableau.explicit.matrix 1 0 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_one_one :
    calvo3Tableau.explicit.matrix 1 1 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_one_two :
    calvo3Tableau.explicit.matrix 1 2 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_one_three :
    calvo3Tableau.explicit.matrix 1 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_two_zero :
    calvo3Tableau.explicit.matrix 2 0 = (1 + dirk3Nu) / 2 - calvo3Alpha1 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_two_one :
    calvo3Tableau.explicit.matrix 2 1 = calvo3Alpha1 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_two_two :
    calvo3Tableau.explicit.matrix 2 2 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_two_three :
    calvo3Tableau.explicit.matrix 2 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_three_zero :
    calvo3Tableau.explicit.matrix 3 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_three_one :
    calvo3Tableau.explicit.matrix 3 1 = 1 - calvo3Alpha2 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_three_two :
    calvo3Tableau.explicit.matrix 3 2 = calvo3Alpha2 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_matrix_three_three :
    calvo3Tableau.explicit.matrix 3 3 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_weights_zero :
    calvo3Tableau.explicit.weights 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_weights_one :
    calvo3Tableau.explicit.weights 1 = dirk3Beta1 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_weights_two :
    calvo3Tableau.explicit.weights 2 = dirk3Beta2 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_weights_three :
    calvo3Tableau.explicit.weights 3 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_nodes_zero :
    calvo3Tableau.explicit.nodes 0 = 0 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_nodes_one :
    calvo3Tableau.explicit.nodes 1 = dirk3Nu := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_nodes_two :
    calvo3Tableau.explicit.nodes 2 = (1 + dirk3Nu) / 2 := rfl
@[simp, grind =] lemma calvo3Tableau_explicit_nodes_three :
    calvo3Tableau.explicit.nodes 3 = 1 := rfl

/-- The third-order stiffly accurate SDIRK parameter `dirk3Nu` satisfies `dirk3Nu ≠ 1`. -/
theorem dirk3Nu_ne_one : dirk3Nu ≠ 1 := by
  have hle : dirk3Nu ≤ 1 / 2 := dirk3Nu_mem_Icc.2
  linarith

/-- Sum of the terminal DIRK3 weights: `dirk3Beta1 + dirk3Beta2 + dirk3Nu = 1`. -/
theorem dirk3Beta1_add_beta2_add_nu : dirk3Beta1 + dirk3Beta2 + dirk3Nu = 1 := by
  rw [dirk3Beta1_def, dirk3Beta2_def]
  ring

@[grind =] lemma calvo3Tableau_implicit_matrix_apply (i j : Fin 4) :
    calvo3Tableau.implicit.matrix i j = match i.1, j.1 with
      | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
      | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0 := rfl

@[grind =] lemma calvo3Tableau_implicit_weights_apply (i : Fin 4) :
    calvo3Tableau.implicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := rfl

@[grind =] lemma calvo3Tableau_implicit_nodes_apply (i : Fin 4) :
    calvo3Tableau.implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := rfl

@[grind =] lemma calvo3Tableau_explicit_matrix_apply (i j : Fin 4) :
    calvo3Tableau.explicit.matrix i j = match i.1, j.1 with
      | 1, 0 => dirk3Nu | 2, 0 => (1 + dirk3Nu) / 2 - calvo3Alpha1 | 2, 1 => calvo3Alpha1
      | 3, 1 => 1 - calvo3Alpha2 | 3, 2 => calvo3Alpha2 | _, _ => 0 := rfl

@[grind =] lemma calvo3Tableau_explicit_weights_apply (i : Fin 4) :
    calvo3Tableau.explicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := rfl

@[grind =] lemma calvo3Tableau_explicit_nodes_apply (i : Fin 4) :
    calvo3Tableau.explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := rfl

/-- `calvo3Tableau` has identical explicit and implicit quadrature weights `b̂ = b`. -/
theorem calvo3Tableau_explicit_weights_eq_implicit :
    calvo3Tableau.explicit.weights = calvo3Tableau.implicit.weights := rfl

/-- `calvo3Tableau` has shared stage nodes `c = ĉ`. -/
theorem calvo3Tableau_hasSharedNodes : calvo3Tableau.HasSharedNodes := rfl

/-- `calvo3Tableau` is DIRK–explicit. -/
theorem calvo3Tableau_isDIRKExplicit : calvo3Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- `calvo3Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem calvo3Tableau_isNodeConsistent : calvo3Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, calvo3Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;>
    simp [Fin.sum_univ_four, dirk3Beta1_def, dirk3Beta2_def] <;>
    ring

/-- The implicit tableau of `calvo3Tableau` is stiffly accurate. -/
theorem calvo3Tableau_implicit_isStifflyAccurate : calvo3Tableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- The explicit tableau of `calvo3Tableau` is not stiffly accurate (`â_{3,3} = 0 ≠ γ = b̂_3`). -/
theorem not_calvo3Tableau_explicit_isStifflyAccurate :
    ¬ calvo3Tableau.explicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro h
  have h3 : calvo3Tableau.explicit.matrix 3 3 = calvo3Tableau.explicit.weights 3 := h 3
  rw [calvo3Tableau_explicit_matrix_three_three, calvo3Tableau_explicit_weights_three] at h3
  exact dirk3Nu_ne_zero h3.symm

/-- `calvo3Tableau` is not jointly stiffly accurate because its explicit component fails stiff
accuracy at stage `3`. -/
theorem not_calvo3Tableau_isStifflyAccurate : ¬ calvo3Tableau.IsStifflyAccurate := fun hSA ↦
  not_calvo3Tableau_explicit_isStifflyAccurate hSA.2

/-- `calvo3Tableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem calvo3Tableau_isIMEXOrderThree : calvo3Tableau.IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes calvo3Tableau_hasSharedNodes,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have h1mNu : 1 - dirk3Nu ≠ 0 := by linarith [dirk3Nu_mem_Icc.2]
  have hpoly := dirk3Nu_poly
  have himp :
      (∑ i : Fin 4, calvo3Tableau.implicit.weights i = 1) ∧
      (∑ i : Fin 4, calvo3Tableau.implicit.weights i * calvo3Tableau.implicit.nodes i = 1 / 2) ∧
      (∑ i : Fin 4,
        calvo3Tableau.implicit.weights i * calvo3Tableau.implicit.nodes i ^ 2 = 1 / 3) ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        calvo3Tableau.implicit.weights i * calvo3Tableau.implicit.matrix i j *
          calvo3Tableau.implicit.nodes j = 1 / 6) := by
    simp only [Fin.sum_univ_four, calvo3Tableau_implicit_weights_zero,
      calvo3Tableau_implicit_weights_one, calvo3Tableau_implicit_weights_two,
      calvo3Tableau_implicit_weights_three, calvo3Tableau_implicit_nodes_zero,
      calvo3Tableau_implicit_nodes_one, calvo3Tableau_implicit_nodes_two,
      calvo3Tableau_implicit_nodes_three, calvo3Tableau_implicit_matrix_zero_zero,
      calvo3Tableau_implicit_matrix_zero_one, calvo3Tableau_implicit_matrix_zero_two,
      calvo3Tableau_implicit_matrix_zero_three, calvo3Tableau_implicit_matrix_one_zero,
      calvo3Tableau_implicit_matrix_one_one, calvo3Tableau_implicit_matrix_one_two,
      calvo3Tableau_implicit_matrix_one_three, calvo3Tableau_implicit_matrix_two_zero,
      calvo3Tableau_implicit_matrix_two_one, calvo3Tableau_implicit_matrix_two_two,
      calvo3Tableau_implicit_matrix_two_three, calvo3Tableau_implicit_matrix_three_zero,
      calvo3Tableau_implicit_matrix_three_one, calvo3Tableau_implicit_matrix_three_two,
      calvo3Tableau_implicit_matrix_three_three, dirk3Beta1_def, dirk3Beta2_def]
    refine ⟨by ring, ?_, ?_, ?_⟩
    · linear_combination -(1 / 8 : ℝ) * hpoly
    · linear_combination (-(3 / 16 : ℝ) * dirk3Nu + 1 / 48) * hpoly
    · linear_combination (-(3 / 8 : ℝ) * dirk3Nu + 1 / 6) * hpoly
  have hexp_tall :
      (∑ i : Fin 4, ∑ j : Fin 4, calvo3Tableau.explicit.weights i *
        calvo3Tableau.explicit.matrix i j * calvo3Tableau.explicit.nodes j = 1 / 6) := by
    simp only [Fin.sum_univ_four, calvo3Tableau_explicit_weights_zero,
      calvo3Tableau_explicit_weights_one, calvo3Tableau_explicit_weights_two,
      calvo3Tableau_explicit_weights_three, calvo3Tableau_explicit_nodes_zero,
      calvo3Tableau_explicit_nodes_one, calvo3Tableau_explicit_nodes_two,
      calvo3Tableau_explicit_nodes_three, calvo3Tableau_explicit_matrix_zero_zero,
      calvo3Tableau_explicit_matrix_zero_one, calvo3Tableau_explicit_matrix_zero_two,
      calvo3Tableau_explicit_matrix_zero_three, calvo3Tableau_explicit_matrix_one_zero,
      calvo3Tableau_explicit_matrix_one_one, calvo3Tableau_explicit_matrix_one_two,
      calvo3Tableau_explicit_matrix_one_three, calvo3Tableau_explicit_matrix_two_zero,
      calvo3Tableau_explicit_matrix_two_one, calvo3Tableau_explicit_matrix_two_two,
      calvo3Tableau_explicit_matrix_two_three, calvo3Tableau_explicit_matrix_three_zero,
      calvo3Tableau_explicit_matrix_three_one, calvo3Tableau_explicit_matrix_three_two,
      calvo3Tableau_explicit_matrix_three_three, calvo3Alpha2_def]
    field_simp [dirk3Nu_ne_zero, h1mNu]
    ring
  have hweq : calvo3Tableau.explicit.weights = calvo3Tableau.implicit.weights := rfl
  have hneq : calvo3Tableau.explicit.nodes = calvo3Tableau.implicit.nodes := rfl
  refine ⟨⟨⟨himp.1, himp.2.1⟩, himp.2.2.1, himp.2.2.2⟩, ⟨⟨?_, ?_⟩, ?_, hexp_tall⟩, ?_, ?_⟩ <;>
    [simpa only [hweq] using himp.1; simpa only [hweq, hneq] using himp.2.1;
     simpa only [hweq, hneq] using himp.2.2.1; simpa only [hweq, hneq] using hexp_tall;
     simpa only [hweq] using himp.2.2.2]

/-- Tight approximation bound `|dirk3Nu - 1767732205903 / 4055673282236| < 1e-12` linking the
exact algebraic root `dirk3Nu` to the rational value printed in `main.tex` line 267. -/
theorem calvo3Nu_approx : |dirk3Nu - 1767732205903 / 4055673282236| < (1e-12 : ℝ) := by
  rw [abs_lt]
  constructor <;> linarith [dirk3Nu_gt, dirk3Nu_lt]

/-- The rational value `1767732205903 / 4055673282236` stated alongside the cubic equation on
line 267 of `main.tex` is a rational approximation, not an exact root of `6x³ - 18x² + 9x - 1`. -/
theorem calvo3Nu_rational_ne_root :
    6 * (1767732205903 / 4055673282236 : ℝ) ^ 3 -
      18 * (1767732205903 / 4055673282236 : ℝ) ^ 2 +
      9 * (1767732205903 / 4055673282236 : ℝ) - 1 ≠ 0 := by
  norm_num

end Calvo3Tableau

/-! ### 3. Fully Discrete Variational IMEX-LDG Stage Equations -/

section VariationalIMEXLDG

/-- Fully discrete variational IMEX-LDG step (`\label{eq:imex1}`–`\label{eq:imexq12_123}`) using
the 4-stage 3rd-order Calvo–de Frutos–Novo IMEX-RK scheme over an `N × M` rectangular mesh `mesh`
and polynomial degree `k`, with stage boundary traces `ω : Fin 4 → ℝ → ℝ → ℝ`, time step `τ`,
input `uₙ`, intermediate stages `(u₁, u₂, u₃)`, output `uNext`, and auxiliary gradients
`(q₁₁, q₂₁, q₁₂, q₂₂, q₁₃, q₂₃)`. -/
def IsCalvo3LDGStep {N M k : ℕ} (mesh : RectMesh N M) (f₁ f₂ : ℝ → ℝ)
    (α : ℝ → ℝ → ℝ → ℝ → ℝ) (g₁ g₂ : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (ω : Fin 4 → ℝ → ℝ → ℝ) (τ : ℝ)
    (uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ : LDGSpace N M k) : Prop :=
  ∀ v r₁ r₂ : LDGSpace N M k,
    globalInner mesh (ldgEval mesh u₁) (ldgEval mesh v) =
      globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
        dirk3Nu * τ * (globalLdgC mesh f₁ f₂ α (ω 0) uₙ v + globalLdgH mesh h uₙ v) +
        dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v ∧
    globalInner mesh (ldgEval mesh u₂) (ldgEval mesh v) =
      globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
        ((1 + dirk3Nu) / 2 - calvo3Alpha1) * τ *
          (globalLdgC mesh f₁ f₂ α (ω 0) uₙ v + globalLdgH mesh h uₙ v) +
        calvo3Alpha1 * τ * (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
        ((1 - dirk3Nu) / 2) * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
        dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v ∧
    globalInner mesh (ldgEval mesh u₃) (ldgEval mesh v) =
      globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
        (1 - calvo3Alpha2) * τ * (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
        calvo3Alpha2 * τ * (globalLdgC mesh f₁ f₂ α (ω 2) u₂ v + globalLdgH mesh h u₂ v) +
        dirk3Beta1 * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
        dirk3Beta2 * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v +
        dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 3) u₃ q₁₃ q₂₃ v ∧
    globalInner mesh (ldgEval mesh uNext) (ldgEval mesh v) =
      globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
        dirk3Beta1 * τ * (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
        dirk3Beta2 * τ * (globalLdgC mesh f₁ f₂ α (ω 2) u₂ v + globalLdgH mesh h u₂ v) +
        dirk3Nu * τ * (globalLdgC mesh f₁ f₂ α (ω 3) u₃ v + globalLdgH mesh h u₃ v) +
        dirk3Beta1 * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
        dirk3Beta2 * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v +
        dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 3) u₃ q₁₃ q₂₃ v ∧
    globalInner mesh (ldgEval mesh q₁₁) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 1) u₁ r₁ ∧
    globalInner mesh (ldgEval mesh q₂₁) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 1) u₁ r₂ ∧
    globalInner mesh (ldgEval mesh q₁₂) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 2) u₂ r₁ ∧
    globalInner mesh (ldgEval mesh q₂₂) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 2) u₂ r₂ ∧
    globalInner mesh (ldgEval mesh q₁₃) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 3) u₃ r₁ ∧
    globalInner mesh (ldgEval mesh q₂₃) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 3) u₃ r₂

lemma isCalvo3LDGStep_iff {N M k : ℕ} {mesh : RectMesh N M} {f₁ f₂ : ℝ → ℝ}
    {α : ℝ → ℝ → ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {ω : Fin 4 → ℝ → ℝ → ℝ} {τ : ℝ}
    {uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ : LDGSpace N M k} :
    IsCalvo3LDGStep mesh f₁ f₂ α g₁ g₂ h ω τ uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ ↔
      ∀ v r₁ r₂ : LDGSpace N M k,
        globalInner mesh (ldgEval mesh u₁) (ldgEval mesh v) =
          globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
            dirk3Nu * τ * (globalLdgC mesh f₁ f₂ α (ω 0) uₙ v + globalLdgH mesh h uₙ v) +
            dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v ∧
        globalInner mesh (ldgEval mesh u₂) (ldgEval mesh v) =
          globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
            ((1 + dirk3Nu) / 2 - calvo3Alpha1) * τ *
              (globalLdgC mesh f₁ f₂ α (ω 0) uₙ v + globalLdgH mesh h uₙ v) +
            calvo3Alpha1 * τ * (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
            ((1 - dirk3Nu) / 2) * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
            dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v ∧
        globalInner mesh (ldgEval mesh u₃) (ldgEval mesh v) =
          globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
            (1 - calvo3Alpha2) * τ *
              (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
            calvo3Alpha2 * τ * (globalLdgC mesh f₁ f₂ α (ω 2) u₂ v + globalLdgH mesh h u₂ v) +
            dirk3Beta1 * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
            dirk3Beta2 * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v +
            dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 3) u₃ q₁₃ q₂₃ v ∧
        globalInner mesh (ldgEval mesh uNext) (ldgEval mesh v) =
          globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
            dirk3Beta1 * τ * (globalLdgC mesh f₁ f₂ α (ω 1) u₁ v + globalLdgH mesh h u₁ v) +
            dirk3Beta2 * τ * (globalLdgC mesh f₁ f₂ α (ω 2) u₂ v + globalLdgH mesh h u₂ v) +
            dirk3Nu * τ * (globalLdgC mesh f₁ f₂ α (ω 3) u₃ v + globalLdgH mesh h u₃ v) +
            dirk3Beta1 * τ * globalLdgD mesh g₁ g₂ (ω 1) u₁ q₁₁ q₂₁ v +
            dirk3Beta2 * τ * globalLdgD mesh g₁ g₂ (ω 2) u₂ q₁₂ q₂₂ v +
            dirk3Nu * τ * globalLdgD mesh g₁ g₂ (ω 3) u₃ q₁₃ q₂₃ v ∧
        globalInner mesh (ldgEval mesh q₁₁) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 1) u₁ r₁ ∧
        globalInner mesh (ldgEval mesh q₂₁) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 1) u₁ r₂ ∧
        globalInner mesh (ldgEval mesh q₁₂) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 2) u₂ r₁ ∧
        globalInner mesh (ldgEval mesh q₂₂) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 2) u₂ r₂ ∧
        globalInner mesh (ldgEval mesh q₁₃) (ldgEval mesh r₁) = globalLdgK1 mesh (ω 3) u₃ r₁ ∧
        globalInner mesh (ldgEval mesh q₂₃) (ldgEval mesh r₂) = globalLdgK2 mesh (ω 3) u₃ r₂ :=
  Iff.rfl

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Exact equivalence between the explicit variational equations of `IsCalvo3LDGStep` and their
Butcher-tableau summation formulation in terms of `calvo3Tableau.explicit` and
`calvo3Tableau.implicit`. -/
theorem isCalvo3LDGStep_iff_tableau_weights {N M k : ℕ} (mesh : RectMesh N M) (f₁ f₂ : ℝ → ℝ)
    (α : ℝ → ℝ → ℝ → ℝ → ℝ) (g₁ g₂ : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (ω : Fin 4 → ℝ → ℝ → ℝ) (τ : ℝ)
    (uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ : LDGSpace N M k) :
    IsCalvo3LDGStep mesh f₁ f₂ α g₁ g₂ h ω τ uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ ↔
      let uStage : Fin 4 → LDGSpace N M k := ![uₙ, u₁, u₂, u₃]
      let q₁Stage : Fin 4 → LDGSpace N M k := ![0, q₁₁, q₁₂, q₁₃]
      let q₂Stage : Fin 4 → LDGSpace N M k := ![0, q₂₁, q₂₂, q₂₃]
      ∀ v r₁ r₂ : LDGSpace N M k,
        (∀ i : Fin 3,
          globalInner mesh (ldgEval mesh (uStage i.succ)) (ldgEval mesh v) =
            globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
              τ * ∑ j : Fin 4, calvo3Tableau.explicit.matrix i.succ j *
                (globalLdgC mesh f₁ f₂ α (ω j) (uStage j) v +
                  globalLdgH mesh h (uStage j) v) +
              τ * ∑ j : Fin 4, calvo3Tableau.implicit.matrix i.succ j *
                globalLdgD mesh g₁ g₂ (ω j) (uStage j) (q₁Stage j) (q₂Stage j) v) ∧
        globalInner mesh (ldgEval mesh uNext) (ldgEval mesh v) =
          globalInner mesh (ldgEval mesh uₙ) (ldgEval mesh v) +
            τ * ∑ j : Fin 4, calvo3Tableau.explicit.weights j *
              (globalLdgC mesh f₁ f₂ α (ω j) (uStage j) v +
                globalLdgH mesh h (uStage j) v) +
            τ * ∑ j : Fin 4, calvo3Tableau.implicit.weights j *
              globalLdgD mesh g₁ g₂ (ω j) (uStage j) (q₁Stage j) (q₂Stage j) v ∧
        ∀ i : Fin 3,
          globalInner mesh (ldgEval mesh (q₁Stage i.succ)) (ldgEval mesh r₁) =
            globalLdgK1 mesh (ω i.succ) (uStage i.succ) r₁ ∧
          globalInner mesh (ldgEval mesh (q₂Stage i.succ)) (ldgEval mesh r₂) =
            globalLdgK2 mesh (ω i.succ) (uStage i.succ) r₂ := by
  dsimp only
  rw [isCalvo3LDGStep_iff]
  refine forall₃_congr fun v r₁ r₂ ↦ ?_
  simp only [forall_fin_three, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl,
    calvo3Tableau_explicit_matrix_one_zero, calvo3Tableau_explicit_matrix_one_one,
    calvo3Tableau_explicit_matrix_one_two, calvo3Tableau_explicit_matrix_one_three,
    calvo3Tableau_explicit_matrix_two_zero, calvo3Tableau_explicit_matrix_two_one,
    calvo3Tableau_explicit_matrix_two_two, calvo3Tableau_explicit_matrix_two_three,
    calvo3Tableau_explicit_matrix_three_zero, calvo3Tableau_explicit_matrix_three_one,
    calvo3Tableau_explicit_matrix_three_two, calvo3Tableau_explicit_matrix_three_three,
    calvo3Tableau_implicit_matrix_one_zero, calvo3Tableau_implicit_matrix_one_one,
    calvo3Tableau_implicit_matrix_one_two, calvo3Tableau_implicit_matrix_one_three,
    calvo3Tableau_implicit_matrix_two_zero, calvo3Tableau_implicit_matrix_two_one,
    calvo3Tableau_implicit_matrix_two_two, calvo3Tableau_implicit_matrix_two_three,
    calvo3Tableau_implicit_matrix_three_zero, calvo3Tableau_implicit_matrix_three_one,
    calvo3Tableau_implicit_matrix_three_two, calvo3Tableau_implicit_matrix_three_three,
    calvo3Tableau_explicit_weights_zero, calvo3Tableau_explicit_weights_one,
    calvo3Tableau_explicit_weights_two, calvo3Tableau_explicit_weights_three,
    calvo3Tableau_implicit_weights_zero, calvo3Tableau_implicit_weights_one,
    calvo3Tableau_implicit_weights_two, calvo3Tableau_implicit_weights_three,
    zero_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, hq11, hq21, hq12, hq22, hq13, hq23⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨hq11, hq21⟩, ⟨hq12, hq22⟩, ⟨hq13, hq23⟩⟩ <;>
      [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> ring
  · rintro ⟨⟨h1, h2, h3⟩, h4, ⟨hq11, hq21⟩, ⟨hq12, hq22⟩, ⟨hq13, hq23⟩⟩
    refine ⟨?_, ?_, ?_, ?_, hq11, hq21, hq12, hq22, hq13, hq23⟩ <;>
      [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> ring

/-- **Stiff-accuracy diffusive match vs. explicit mismatch**: in `calvo3Tableau`, the last implicit
row equals `implicit.weights` while the last explicit row differs from `explicit.weights` (at stage
`3`, `0 ≠ dirk3Nu`). Consequently, for any `IsCalvo3LDGStep` solution, all implicit `D` terms cancel
in `(uNext, v) - (u₃, v)`, leaving only the explicit `C + H` weight differences. -/
theorem isCalvo3LDGStep_implicit_diff_match {N M k : ℕ} {mesh : RectMesh N M}
    {f₁ f₂ : ℝ → ℝ} {α : ℝ → ℝ → ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {ω : Fin 4 → ℝ → ℝ → ℝ} {τ : ℝ}
    {uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃ : LDGSpace N M k}
    (hStep : IsCalvo3LDGStep mesh f₁ f₂ α g₁ g₂ h ω τ
      uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃) :
    (∀ j : Fin 4, calvo3Tableau.implicit.matrix 3 j = calvo3Tableau.implicit.weights j) ∧
    calvo3Tableau.explicit.matrix 3 3 ≠ calvo3Tableau.explicit.weights 3 ∧
    ∀ v : LDGSpace N M k,
      globalInner mesh (ldgEval mesh uNext) (ldgEval mesh v) -
          globalInner mesh (ldgEval mesh u₃) (ldgEval mesh v) =
        τ * ∑ j : Fin 4,
          (calvo3Tableau.explicit.weights j - calvo3Tableau.explicit.matrix 3 j) *
            (globalLdgC mesh f₁ f₂ α (ω j) (![uₙ, u₁, u₂, u₃] j) v +
              globalLdgH mesh h (![uₙ, u₁, u₂, u₃] j) v) := by
  refine ⟨fun j ↦ calvo3Tableau_implicit_isStifflyAccurate j, ?_, fun v ↦ ?_⟩
  · simp only [calvo3Tableau_explicit_matrix_three_three, calvo3Tableau_explicit_weights_three]
    exact dirk3Nu_ne_zero.symm
  have ht := ((isCalvo3LDGStep_iff_tableau_weights mesh f₁ f₂ α g₁ g₂ h ω τ
      uₙ u₁ u₂ u₃ uNext q₁₁ q₂₁ q₁₂ q₂₂ q₁₃ q₂₃).mp hStep) v 0 0
  have h3 := ht.1 2
  have hnext := ht.2.1
  have hsucc2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [show (![uₙ, u₁, u₂, u₃] (Fin.succ 2)) = u₃ from rfl, hsucc2] at h3
  have himp :
      (∑ j : Fin 4, calvo3Tableau.implicit.weights j *
        globalLdgD mesh g₁ g₂ (ω j) (![uₙ, u₁, u₂, u₃] j)
          (![0, q₁₁, q₁₂, q₁₃] j) (![0, q₂₁, q₂₂, q₂₃] j) v) =
        ∑ j : Fin 4, calvo3Tableau.implicit.matrix 3 j *
          globalLdgD mesh g₁ g₂ (ω j) (![uₙ, u₁, u₂, u₃] j)
            (![0, q₁₁, q₁₂, q₁₃] j) (![0, q₂₁, q₂₂, q₂₃] j) v :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, calvo3Tableau_implicit_isStifflyAccurate j]
  rw [hnext, h3, himp]
  simp only [Fin.sum_univ_four, Fin.isValue]
  ring

end VariationalIMEXLDG

/-! ### 4. Constant Steady States and Continuous PDE Connection -/

section ConstantStates

/-- Constant bivariate polynomial of value `c` in `TensorPoly2D k`. -/
noncomputable def constTensorPoly (k : ℕ) (c : ℝ) : TensorPoly2D k :=
  ⟨MvPolynomial.C c, by simp, by simp⟩

lemma constTensorPoly_def (k : ℕ) (c : ℝ) :
    constTensorPoly k c = ⟨MvPolynomial.C c, by simp, by simp⟩ := rfl

@[simp, grind =]
lemma evalTensorPoly_constTensorPoly (k : ℕ) (c a b : ℝ) :
    evalTensorPoly (constTensorPoly k c) a b = c := by
  simp [constTensorPoly_def, evalTensorPoly_apply]

@[simp, grind =]
lemma pderivX_constTensorPoly (k : ℕ) (c : ℝ) : pderivX (constTensorPoly k c) = 0 := by
  ext; simp [constTensorPoly_def]

@[simp, grind =]
lemma pderivY_constTensorPoly (k : ℕ) (c : ℝ) : pderivY (constTensorPoly k c) = 0 := by
  ext; simp [constTensorPoly_def]

/-- Cellwise constant function `c` in `LDGSpace N M k`. -/
noncomputable def constLDG (N M k : ℕ) (c : ℝ) : LDGSpace N M k :=
  fun _ _ ↦ constTensorPoly k c

lemma constLDG_def (N M k : ℕ) (c : ℝ) : constLDG N M k c = fun _ _ ↦ constTensorPoly k c := rfl

@[simp, grind =]
lemma constLDG_apply (N M k : ℕ) (c : ℝ) (i : Fin N) (j : Fin M) :
    constLDG N M k c i j = constTensorPoly k c := rfl

private lemma evalTensorPoly_zero_val (k : ℕ) (a b : ℝ) :
    evalTensorPoly (0 : TensorPoly2D k) a b = 0 := by
  rw [evalTensorPoly_apply, show (0 : TensorPoly2D k).1 = 0 from rfl, map_zero]

private lemma globalInner_const_zero_left {N M k : ℕ} (mesh : RectMesh N M)
    (v : LDGSpace N M k) :
    globalInner mesh (ldgEval mesh (0 : LDGSpace N M k)) (ldgEval mesh v) = 0 := by
  rw [globalInner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [rectInner_ldgEval_eq, rectInner_apply]
  simp only [Pi.zero_apply, evalTensorPoly_zero_val, zero_mul, intervalIntegral.integral_zero]

private lemma globalLdgC_const {N M k : ℕ} (mesh : RectMesh N M) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (α : ℝ → ℝ → ℝ → ℝ → ℝ)
    (c : ℝ) (v : LDGSpace N M k) :
    globalLdgC mesh f₁ f₂ α (fun _ _ ↦ c) (constLDG N M k c) v = 0 := by
  rw [globalLdgC_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ldgC_eq_neg_rectInner_div_of_continuous mesh f₁ f₂ α (fun _ _ ↦ c)
      (constLDG N M k c) v i j hf₁ hf₂
      (fun _ _ _ ↦ by simp [westInTrace_apply, eastInTrace_apply])
      (fun _ _ _ ↦ by simp [eastInTrace_apply, westInTrace_apply])
      (fun _ _ _ ↦ by simp [southInTrace_apply, northInTrace_apply])
      (fun _ _ _ ↦ by simp [northInTrace_apply, southInTrace_apply])
      (fun _ _ _ ↦ by simp [eastInTrace_apply]) (fun _ _ _ ↦ by simp [westInTrace_apply])
      (fun _ _ _ ↦ by simp [northInTrace_apply]) (fun _ _ _ ↦ by simp [southInTrace_apply]),
    rectInner_apply]
  simp only [constLDG_apply, evalTensorPoly_constTensorPoly, curriedDiv2D_const, zero_mul,
    intervalIntegral.integral_zero, neg_zero]

private lemma globalLdgD_const {N M k : ℕ} (mesh : RectMesh N M) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : ContDiff ℝ 1 (Function.uncurry g₁)) (hg₂ : ContDiff ℝ 1 (Function.uncurry g₂))
    (c : ℝ) (v : LDGSpace N M k) :
    globalLdgD mesh g₁ g₂ (fun _ _ ↦ c) (constLDG N M k c) 0 0 v = 0 := by
  rw [globalLdgD_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ldgD_eq_rectInner_div_of_continuous mesh g₁ g₂ (fun _ _ ↦ c)
      (constLDG N M k c) 0 0 v i j hg₁ hg₂
      (fun _ _ _ ↦ by simp [westInTrace_apply, eastInTrace_apply, evalTensorPoly_zero_val])
      (fun _ _ _ ↦ by simp [westInTrace_apply, eastInTrace_apply, evalTensorPoly_zero_val])
      (fun _ _ _ ↦ by simp [southInTrace_apply, northInTrace_apply, evalTensorPoly_zero_val])
      (fun _ _ _ ↦ by simp [southInTrace_apply, northInTrace_apply, evalTensorPoly_zero_val])
      (fun _ _ _ ↦ by simp [eastInTrace_apply]) (fun _ _ _ ↦ by simp [northInTrace_apply]),
    rectInner_apply]
  simp only [Pi.zero_apply, evalTensorPoly_zero_val, curriedDiv2D_const, zero_mul,
    intervalIntegral.integral_zero]

private lemma globalLdgH_const {N M k : ℕ} (mesh : RectMesh N M) {h : ℝ → ℝ} {c : ℝ}
    (hc : h c = 0) (v : LDGSpace N M k) :
    globalLdgH mesh h (constLDG N M k c) v = 0 := by
  rw [globalLdgH_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ldgH_apply, rectInner_apply]
  simp only [constLDG_apply, evalTensorPoly_constTensorPoly, hc, zero_mul,
    intervalIntegral.integral_zero]

private lemma globalLdgK1_const {N M k : ℕ} (mesh : RectMesh N M) (c : ℝ) (r₁ : LDGSpace N M k) :
    globalLdgK1 mesh (fun _ _ ↦ c) (constLDG N M k c) r₁ = 0 := by
  rw [globalLdgK1_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ldgK1_eq_rectInner_derivX_of_continuous_bc mesh (fun _ _ ↦ c) (constLDG N M k c) r₁ i j
      (fun _ _ _ ↦ by simp [eastInTrace_apply, westInTrace_apply])
      (fun _ _ _ ↦ by simp [westInTrace_apply]) (fun _ _ _ ↦ by simp [eastInTrace_apply]),
    rectInner_ldgEval_eq, rectInner_apply]
  simp only [ldgDerivX_apply, constLDG_apply, pderivX_constTensorPoly, evalTensorPoly_zero_val,
    zero_mul, intervalIntegral.integral_zero]

private lemma globalLdgK2_const {N M k : ℕ} (mesh : RectMesh N M) (c : ℝ) (r₂ : LDGSpace N M k) :
    globalLdgK2 mesh (fun _ _ ↦ c) (constLDG N M k c) r₂ = 0 := by
  rw [globalLdgK2_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ldgK2_eq_rectInner_derivY_of_continuous_bc mesh (fun _ _ ↦ c) (constLDG N M k c) r₂ i j
      (fun _ _ _ ↦ by simp [northInTrace_apply, southInTrace_apply])
      (fun _ _ _ ↦ by simp [southInTrace_apply]) (fun _ _ _ ↦ by simp [northInTrace_apply]),
    rectInner_ldgEval_eq, rectInner_apply]
  simp only [ldgDerivY_apply, constLDG_apply, pderivY_constTensorPoly, evalTensorPoly_zero_val,
    zero_mul, intervalIntegral.integral_zero]

/-- Any steady constant state `u ≡ c` with compatible boundary value `ω ≡ c` and vanishing
source `h c = 0` solves `IsCalvo3LDGStep` with zero auxiliary gradients for every `C¹` flux pair
`(f₁, f₂)` and diffusion pair `(g₁, g₂)` on any mesh `mesh : RectMesh N M` and time step `τ`. -/
theorem isCalvo3LDGStep_const {N M k : ℕ} (mesh : RectMesh N M) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (α : ℝ → ℝ → ℝ → ℝ → ℝ)
    {g₁ g₂ : ℝ → ℝ → ℝ} (hg₁ : ContDiff ℝ 1 (Function.uncurry g₁))
    (hg₂ : ContDiff ℝ 1 (Function.uncurry g₂)) {h : ℝ → ℝ} {c : ℝ} (hc : h c = 0) (τ : ℝ) :
    IsCalvo3LDGStep mesh f₁ f₂ α g₁ g₂ h (fun _ _ _ ↦ c) τ
      (constLDG N M k c) (constLDG N M k c) (constLDG N M k c)
      (constLDG N M k c) (constLDG N M k c) 0 0 0 0 0 0 := by
  rw [isCalvo3LDGStep_iff]
  intro v r₁ r₂
  simp only [globalLdgC_const mesh hf₁ hf₂ α c v, globalLdgH_const mesh hc v,
    globalLdgD_const mesh hg₁ hg₂ c v, globalLdgK1_const mesh c r₁, globalLdgK2_const mesh c r₂,
    globalInner_const_zero_left mesh r₁, globalInner_const_zero_left mesh r₂,
    add_zero, mul_zero, true_and]

/-- Continuous counterpart on `[mesh.xMin, mesh.xMax] × [mesh.yMin, mesh.yMax]`: a steady
constant field `u(x, y, t) ≡ c` with `h c = 0` solves `IsFirstOrderPDESystem2D` for any
fluxes `(f₁, f₂, g₁, g₂)` and `T > 0`. -/
theorem isFirstOrderPDESystem2D_const {N M : ℕ} (mesh : RectMesh N M) (f₁ f₂ : ℝ → ℝ)
    (g₁ g₂ : ℝ → ℝ → ℝ) {h : ℝ → ℝ} {c T : ℝ} (hc : h c = 0) (hT : 0 < T) :
    IsFirstOrderPDESystem2D f₁ f₂ g₁ g₂ (fun u _ _ _ ↦ h u) (fun _ _ ↦ c) (fun _ _ _ ↦ c)
      mesh.xMin mesh.xMax mesh.yMin mesh.yMax T
      (fun _ _ _ ↦ c) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  rw [isFirstOrderPDESystem2D_iff]
  refine ⟨mesh.xMin_lt_xMax, mesh.yMin_lt_yMax, hT, fun p _ t _ ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  refine ⟨differentiableAt_const c, differentiableAt_const c, differentiableAt_const (f₁ c),
    differentiableAt_const (f₂ c), differentiableAt_const (g₁ 0 0), differentiableAt_const (g₂ 0 0),
    ?_, ?_, ?_⟩
  · rw [curriedPartialX_const]
  · rw [curriedPartialY_const]
  · simp only [curriedDiv2D_const, neg_zero, add_zero, hc]
    exact hasDerivAt_const t c

end ConstantStates

/-! ### 5. Non-Vacuity Witnesses on `witnessMesh` -/

section Witnesses

/-- Discrete 5-point Dirichlet diffusion operator on the `2 × 2` cell space `Fin 2 → Fin 2 → ℝ`
associated with `witnessMesh`, scaled by `witnessMesh.dx` and `witnessMesh.dy`. -/
noncomputable def witnessDiffOp : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) where
  toFun u i j :=
    (u (1 - i) j - 2 * u i j) / witnessMesh.dx i ^ 2 +
      (u i (1 - j) - 2 * u i j) / witnessMesh.dy j ^ 2
  map_add' u v := by ext i j; simp only [Pi.add_apply]; ring
  map_smul' c u := by ext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma witnessDiffOp_apply (u : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    witnessDiffOp u i j =
      (u (1 - i) j - 2 * u i j) / witnessMesh.dx i ^ 2 +
        (u i (1 - j) - 2 * u i j) / witnessMesh.dy j ^ 2 := rfl

/-- Discrete linear upwind-style convection operator on `Fin 2 → Fin 2 → ℝ` associated with
`witnessMesh` and advection speeds `(c₁, c₂)`. -/
noncomputable def witnessConvOp (c₁ c₂ : ℝ) (u : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦
    -c₁ * (u i j - u (1 - i) j) / witnessMesh.dx i -
      c₂ * (u i j - u i (1 - j)) / witnessMesh.dy j

lemma witnessConvOp_apply (c₁ c₂ : ℝ) (u : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    witnessConvOp c₁ c₂ u i j =
      -c₁ * (u i j - u (1 - i) j) / witnessMesh.dx i -
        c₂ * (u i j - u i (1 - j)) / witnessMesh.dy j := rfl

private lemma injective_id_sub_witnessDiffOp {c : ℝ} (hc : 0 ≤ c) :
    Function.Injective ((LinearMap.id : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ)) -
      c • witnessDiffOp) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun p ↦ |u p.1 p.2|) ⟨(0, 0), Finset.mem_univ _⟩
  have hrow := congrFun (congrFun hu i₀) j₀
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, witnessDiffOp_apply, Pi.zero_apply] at hrow
  let ax : ℝ := c / witnessMesh.dx i₀ ^ 2
  let ay : ℝ := c / witnessMesh.dy j₀ ^ 2
  have hax : 0 ≤ ax := div_nonneg hc (sq_nonneg _)
  have hay : 0 ≤ ay := div_nonneg hc (sq_nonneg _)
  have hbal : (1 + 2 * ax + 2 * ay) * u i₀ j₀ = ax * u (1 - i₀) j₀ + ay * u i₀ (1 - j₀) := by
    dsimp only [ax, ay]
    linear_combination hrow
  have hle : (1 + 2 * ax + 2 * ay) * |u i₀ j₀| ≤ (ax + ay) * |u i₀ j₀| := by
    have h1 : (1 + 2 * ax + 2 * ay) * |u i₀ j₀| = |(1 + 2 * ax + 2 * ay) * u i₀ j₀| := by
      symm; rw [abs_mul, abs_of_pos (by linarith)]
    have h2 : |ax * u (1 - i₀) j₀ + ay * u i₀ (1 - j₀)| ≤
        ax * |u (1 - i₀) j₀| + ay * |u i₀ (1 - j₀)| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hax, abs_of_nonneg hay])
    have h3 : ax * |u (1 - i₀) j₀| + ay * |u i₀ (1 - j₀)| ≤ (ax + ay) * |u i₀ j₀| := by
      have hm1 : |u (1 - i₀) j₀| ≤ |u i₀ j₀| := hmax (1 - i₀, j₀) (Finset.mem_univ _)
      have hm2 : |u i₀ (1 - j₀)| ≤ |u i₀ j₀| := hmax (i₀, 1 - j₀) (Finset.mem_univ _)
      nlinarith
    exact (h1.trans (congrArg abs hbal)).trans_le (h2.trans h3)
  have hzero : |u i₀ j₀| = 0 := by nlinarith [abs_nonneg (u i₀ j₀)]
  ext i j; exact abs_nonpos_iff.mp (hzero ▸ hmax (i, j) (Finset.mem_univ _))

/-- **Unique solvability witness for `calvo3Tableau`**: on the `2 × 2` spatial grid over
`witnessMesh`, the semi-discrete linear convection-diffusion stage system
`calvo3Tableau.IsDAEStageSolution LinearMap.id witnessDiffOp (witnessConvOp c₁ c₂) dt u₀` admits
a unique stage solution for every `dt ≥ 0`, advection speeds `c₁, c₂`, and initial state `u₀`. -/
theorem witness_calvo3_ode_unique {c₁ c₂ dt : ℝ} (hdt : 0 ≤ dt) (u₀ : Fin 2 → Fin 2 → ℝ) :
    ∃! X : Fin 4 → (Fin 2 → Fin 2 → ℝ),
      calvo3Tableau.IsDAEStageSolution LinearMap.id witnessDiffOp
        (witnessConvOp c₁ c₂) dt u₀ X := by
  refine calvo3Tableau.existsUnique_isDAEStageSolution calvo3Tableau_isDIRKExplicit
    LinearMap.id witnessDiffOp (witnessConvOp c₁ c₂) dt u₀ fun i ↦ ?_
  have hinj : Function.Injective
      ((LinearMap.id : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ)) -
        (dt * calvo3Tableau.implicit.matrix i i) • witnessDiffOp) := by
    fin_cases i
    · rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, calvo3Tableau_implicit_matrix_zero_zero,
        mul_zero, zero_smul, sub_zero]
      exact fun _ _ h ↦ h
    · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, calvo3Tableau_implicit_matrix_one_one]
      exact injective_id_sub_witnessDiffOp (mul_nonneg hdt dirk3Nu_pos.le)
    · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, calvo3Tableau_implicit_matrix_two_two]
      exact injective_id_sub_witnessDiffOp (mul_nonneg hdt dirk3Nu_pos.le)
    · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, calvo3Tableau_implicit_matrix_three_three]
      exact injective_id_sub_witnessDiffOp (mul_nonneg hdt dirk3Nu_pos.le)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Unique solvability of `IsIMEXTimeStages` on `witnessMesh`**: for the autonomous
convection-diffusion operators `(witnessConvOp c₁ c₂, witnessDiffOp)` and `dt ≥ 0`, there
exists a unique `calvo3Tableau` stage tuple satisfying `IsIMEXTimeStages`. -/
theorem witness_calvo3_imex_stages_unique {c₁ c₂ dt : ℝ} (hdt : 0 ≤ dt) (t₀ : ℝ)
    (u₀ : Fin 2 → Fin 2 → ℝ) :
    ∃! U : Fin 4 → (Fin 2 → Fin 2 → ℝ),
      IsIMEXTimeStages calvo3Tableau (fun u _ ↦ witnessConvOp c₁ c₂ u)
        (fun u _ ↦ witnessDiffOp u) dt t₀ u₀ U := by
  obtain ⟨X, hX, hXuniq⟩ := witness_calvo3_ode_unique (c₁ := c₁) (c₂ := c₂) hdt u₀
  have hiff : ∀ U,
      IsIMEXTimeStages calvo3Tableau (fun u _ ↦ witnessConvOp c₁ c₂ u)
          (fun u _ ↦ witnessDiffOp u) dt t₀ u₀ U ↔
        calvo3Tableau.IsDAEStageSolution LinearMap.id witnessDiffOp
          (witnessConvOp c₁ c₂) dt u₀ U ∧ U 0 = u₀ :=
    fun U ↦ isIMEXTimeStages_autonomous_iff_isDAEStageSolution calvo3Tableau_isDIRKExplicit
      calvo3Tableau_implicit_matrix_zero_zero dt t₀ u₀ U (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hX0 : X 0 = u₀ := by
    have h0 := (IMEXButcherTableau.isDAEStageSolution_iff.mp hX) 0
    simp only [LinearMap.id_apply, Fin.sum_univ_four, calvo3Tableau_implicit_matrix_zero_zero,
      calvo3Tableau_implicit_matrix_zero_one, calvo3Tableau_implicit_matrix_zero_two,
      calvo3Tableau_implicit_matrix_zero_three, calvo3Tableau_explicit_matrix_zero_zero,
      calvo3Tableau_explicit_matrix_zero_one, calvo3Tableau_explicit_matrix_zero_two,
      calvo3Tableau_explicit_matrix_zero_three, zero_smul, smul_zero, sub_zero, add_zero] at h0
    exact h0
  exact ⟨X, (hiff X).mpr ⟨hX, hX0⟩, fun U hU ↦ hXuniq U ((hiff U).mp hU).1⟩

/-- **Non-vacuity witness for `IsCalvo3LDGStep` on `witnessMesh`**: on the `2 × 2` uniform mesh
on `[-1, 1]²` with quadratic polynomials (`k = 2`), any steady constant `constLDG 2 2 2 c`
with matching boundary trace `fun _ _ _ ↦ c` satisfies `IsCalvo3LDGStep` for linear
convection-diffusion `f₁ u = u`, `f₂ u = u`, `g₁ q₁ _ = q₁`, `g₂ _ q₂ = q₂`, `h _ = 0`
at any time step `τ`. -/
theorem witness_isCalvo3LDGStep_const (c τ : ℝ) :
    IsCalvo3LDGStep witnessMesh (fun u ↦ u) (fun u ↦ u) (fun _ _ _ _ ↦ 1)
      (fun q₁ _ ↦ q₁) (fun _ q₂ ↦ q₂) (fun _ ↦ 0) (fun _ _ _ ↦ c) τ
      (constLDG 2 2 2 c) (constLDG 2 2 2 c) (constLDG 2 2 2 c)
      (constLDG 2 2 2 c) (constLDG 2 2 2 c) 0 0 0 0 0 0 :=
  isCalvo3LDGStep_const witnessMesh (by fun_prop) (by fun_prop) (fun _ _ _ _ ↦ 1)
    (by fun_prop) (by fun_prop) rfl τ

end Witnesses

end Papers.arxiv_2410_02927
