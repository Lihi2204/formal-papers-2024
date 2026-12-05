module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuh-Hwa Franklin Liu and Su-Chuan Shih,
   "Algorithms for Multi-Criteria Decision-Making and Efficiency Analysis Problems",
   arXiv:2406.06090 (v1), https://arxiv.org/abs/2406.06090v1.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2406_06090.PTModel
public import Papers.arxiv_2406_06090.TScModel

/-!
# Four-Phase VGA Procedure: Phase 1–4 Theory, LP Sensitivity, and Formulation Notes

Formalization of the four-phase Virtual Gap Analysis (VGA) procedure from Section 4 of Liu and
Shih (2024), `arXiv:2406.06090v1`.

## Main declarations

- **Phase 1 (Efficient vs. inefficient dichotomy & first SIC scalar)**: `IsPTEfficient`,
  `isPTEfficient_iff_tapObj_eq_zero`, `isPTEfficient_iff_exists_zero_virtualGap`,
  `isPTEfficient_iff_forall_ptPrimalOptimal`, `isPTEfficient_iff_stepII_efficiency_eq_one`,
  `pt_pos_virtualGap_of_not_isPTEfficient`, `pt_efficient_or_pos_virtualGap`,
  `isPTEfficient_self_dualOptimal`.
- **Phase 2 (Linking Step I/II of PT and TS1, Theorem 10, Eqs. (90)–(91))**:
  `pt_ts1_stepI_linked`, `pt_primalOptimal_zero_w_is_ts1_primalOptimal`,
  `pt_ts1_zero_w_stepII_eq`, `ts1_stepII_ne_pt_of_ne_zero_w`,
  `exists_pt_ts1_equal_primal_counterexample`.
- **Phase 3 (Concavity, LP supergradient sensitivity, Theorem 11, Eqs. (92)–(93))**:
  `isTScDualFeasible_convex_comb`, `isTScDualFeasible_of_mem_uIcc`, `tsc_optimal_tapObj_concave`,
  `tsc_supergradient_ineq`, `tsc_supergradient_antitone`, `tsc_pt_gap_le_mul_sub`,
  `tsc_sic_direction_of_pos_w`, `tsc_sic_direction_of_neg_w`, `tsc_same_basis_solutions`,
  `tsc_same_basis_stepII_distinct`, `exists_thm11_reversed_sign_counterexample`,
  `exists_eq93_stepII_primal_equal_counterexample`.
- **Phase 4 (Final scalar selection in the feasible interval, Theorem 12)**:
  `phase4_final_scalar_applicable`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
- `\label{sec:4.1}`: Phase 1 efficiency dichotomy and first SIC scalar.
- `\label{sec:4.2}`, `\label{thm:10}`, `\label{Eq:90}`–`\label{Eq:91}`: Phase 2 linking of PT and
  TS1 in Steps I and II.
- `\label{sec:4.3}`, `\label{thm:11}`, `\label{Eq:92}`–`\label{Eq:93}`: Phase 3 LP sensitivity
  analysis for the second SIC scalar and basis comparison.
- `\label{sec:4.4}`, `\label{thm:12}`: Phase 4 choice of final SIC scalar `κ_o^z` in the feasible
  interval.

## Formulation notes

- Eqs. (90)–(91) assert strict primal inequalities
  `(v_o^{PT#}, u_o^{PT#}) ≠ (v_o^{TS1#}, u_o^{TS1#})`, `τ_o^{TS1★} ≠ τ_o^{PT★}`,
  `Δ_o^{TS1★} ≠ Δ_o^{PT★}`, `(v_o^{PT★}, u_o^{PT★}) ≠ (v_o^{TS1★}, u_o^{TS1★})`, and
  `E_o^{PT★} ≠ E_o^{TS1★}`. Universally, `(vPT, uPT, 0)` is TS1 primal optimal with identical
  Step-II quantities (`pt_primalOptimal_zero_w_is_ts1_primalOptimal`, `pt_ts1_zero_w_stepII_eq`),
  and on a concrete `DecisionMatrix (Fin 1) (Fin 1) (Fin 4)` with `n ≥ 2(m+s)` and strict
  inefficiency `δ = 3 > 0`, `w = 0` is the unique TS1 primal optimum so every Step-I and Step-II
  PT and TS1 primal optimum coincides (`exists_pt_ts1_equal_primal_counterexample`).
- The proof of Theorem 11 writes that `w_o^{TS1★} > 0` and `w_o^{TS2★} > 0` imply
  `κ_o^1 < κ_o^c < κ_o^2`. Because `w` is a supergradient of the concave function `κ ↦ δ(κ)` and
  `κ_o^1` maximizes `δ`, `0 < w` on a strict perturbation off the PT maximum forces `κ < κ_o^1`
  (`tsc_sic_direction_of_pos_w`). `exists_thm11_reversed_sign_counterexample` constructs a genuine
  `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` with `n = 6 = 2(m+s)` where `w_o^{TS1★} > 0`,
  `w_o^{TS2★} > 0`, `κ_o^2 < κ_o^c < κ_o^1`, and no `κ > κ_o^1` is TSc dual feasible.
- Eq. (93) asserts strict Step-II primal inequalities `τ_o^{TS1★} ≠ τ_o^{TS2★}`,
  `(v_o^{TS1★}, u_o^{TS1★}) ≠ (v_o^{TS2★}, u_o^{TS2★})`, and `w_o^{TS1★} ≠ w_o^{TS2★}` across
  `κ_o^1 ≠ κ_o^2`. On a shared Step-I optimal basis `(v, u, w)` with `w ≠ 0`, Step-II primal
  distinctness requires `(1 - γ₁) * κ₁ ≠ (1 - γ₂) * κ₂` (`tsc_same_basis_stepII_distinct`); when
  both active adjustments are pure input contractions (`P₁ = P₂ = 0`, so `γ₁ = γ₂ = 1`),
  `exists_eq93_stepII_primal_equal_counterexample` constructs a `DecisionMatrix (Fin 2) (Fin 1)
  (Fin 6)` with `n = 6 = 2(m+s)` where all three Step-II primal quantities coincide.
-/

@[expose] public section

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. Phase 1: Efficient vs. Inefficient DMU Dichotomy and First SIC Scalar -/

section Phase1

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- A DMU `o` is PT-efficient when every PT dual feasible adjustment has zero Step-I TAP
objective `tapObj 1 Q P = 0`. -/
def IsPTEfficient (D : DecisionMatrix I R J) (o : J) : Prop :=
  ∀ π Q P, IsPTDualFeasible D o π Q P → tapObj 1 Q P = 0

section
variable {D : DecisionMatrix I R J} {o : J}

theorem isPTEfficient_def :
    IsPTEfficient D o = (∀ π Q P, IsPTDualFeasible D o π Q P → tapObj 1 Q P = 0) := rfl

@[simp, grind =] theorem isPTEfficient_iff :
    IsPTEfficient D o ↔ ∀ π Q P, IsPTDualFeasible D o π Q P → tapObj 1 Q P = 0 := .rfl

/-- PT efficiency is independent of any strictly positive goal price `τ > 0`. -/
theorem isPTEfficient_iff_tapObj_eq_zero {τ : ℝ} (hτ : 0 < τ) :
    IsPTEfficient D o ↔ ∀ π Q P, IsPTDualFeasible D o π Q P → tapObj τ Q P = 0 := by
  rw [isPTEfficient_iff]
  refine forall₃_congr fun π Q P ↦ imp_congr_right fun _ ↦ ?_
  rw [show tapObj τ Q P = τ * tapObj 1 Q P by rw [tapObj_eq_mul_sum, tapObj_one], mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hτ.ne'⟩

/-- Under `[Nonempty I]`, DMU `o` is PT-efficient iff there exists a Step-I PT primal feasible
multiplier pair `(v, u)` attaining zero virtual gap `ptVirtualGap D v u o = 0`. -/
theorem isPTEfficient_iff_exists_zero_virtualGap [Nonempty I] :
    IsPTEfficient D o ↔ ∃ v u, IsPTPrimalFeasible D o 1 v u ∧ ptVirtualGap D v u o = 0 := by
  constructor
  · intro hEff
    obtain ⟨v, u, π, Q, P, hP, hD, hEq⟩ := exists_ptPrimalOptimal_and_ptDualOptimal D o 1
    exact ⟨v, u, hP.feasible, hEq.trans (hEff π Q P hD.feasible)⟩
  · rintro ⟨v, u, hP, hGap⟩ π Q P hD
    exact le_antisymm ((pt_weak_duality hD hP).trans_eq hGap)
      (tapObj_nonneg zero_le_one hD.q_nonneg hD.p_nonneg)

/-- Under `[Nonempty I]` and `0 < τ`, DMU `o` is PT-efficient iff every PT primal optimal solution
`(v, u)` at `τ` has zero virtual gap, unit efficiency, and zero inefficiency. -/
theorem isPTEfficient_iff_forall_ptPrimalOptimal [Nonempty I]
    {τ : ℝ} (hτ : 0 < τ) :
    IsPTEfficient D o ↔
      ∀ v u, IsPTPrimalOptimal D o τ v u →
        ptVirtualGap D v u o = 0 ∧ ptEfficiency D v u o = 1 ∧ ptInefficiency D v u o = 0 := by
  constructor
  · intro hEff v u hP
    obtain ⟨π, Q, P, hD, hEq⟩ := exists_ptDualOptimal_of_ptPrimalOptimal hP
    have hTap : tapObj τ Q P = 0 :=
      (isPTEfficient_iff_tapObj_eq_zero hτ).mp hEff π Q P hD.feasible
    have hGap : ptVirtualGap D v u o = 0 := hEq.symm.trans hTap
    have hIn : 0 < pvInput D v o := pvInput_pos_of_ptPrimalFeasible hτ hP.feasible
    have hIneff : ptInefficiency D v u o = 0 := by rw [ptInefficiency_def, hGap, zero_div]
    have hSum := ptEfficiency_add_ptInefficiency (D := D) (v := v) (u := u) (o := o) hIn.ne'
    exact ⟨hGap, by linarith, hIneff⟩
  · intro hAll
    obtain ⟨v, u, π, Q, P, hP, hD, hEq⟩ := exists_ptPrimalOptimal_and_ptDualOptimal D o τ
    have hTap0 : tapObj τ Q P = 0 := hEq.symm.trans (hAll v u hP).1
    rw [isPTEfficient_iff_tapObj_eq_zero hτ]
    intro π' Q' P' hD'
    exact le_antisymm ((hD.le_tapObj hD').trans_eq hTap0)
      (tapObj_nonneg hτ.le hD'.q_nonneg hD'.p_nonneg)

/-- Step-II efficiency characterization of `IsPTEfficient`: DMU `o` is PT-efficient iff every
Step-II normalized PT primal optimal pair has zero virtual gap, unit efficiency, and zero
inefficiency. -/
theorem isPTEfficient_iff_stepII_efficiency_eq_one [Nonempty I] [Nonempty R] :
    IsPTEfficient D o ↔
      ∀ v u, IsPTPrimalOptimal D o 1 v u →
        let v' := ptStepIIV D v o
        let u' := ptStepIIU D v u o
        ptVirtualGap D v' u' o = 0 ∧ ptEfficiency D v' u' o = 1 ∧
          ptInefficiency D v' u' o = 0 := by
  rw [isPTEfficient_iff_forall_ptPrimalOptimal zero_lt_one]
  refine forall₂_congr fun v u ↦ imp_congr_right fun hP ↦ ?_
  obtain ⟨ht, -, -, -, -, -, -⟩ := pt_stepII_primalOptimal hP
  obtain ⟨hEff, -, -, -, -, -, -, -⟩ := pt_stepII_efficiency_bounds hP
  have hIneff : ptInefficiency D (ptStepIIV D v o) (ptStepIIU D v u o) o =
      ptInefficiency D v u o := by
    rw [ptStepIIV_def, ptStepIIU_def, ptInefficiency_smul ht.ne']
  simp only [ptVirtualGap_ptStepII, mul_eq_zero, ht.ne', false_or, hEff, hIneff]

/-- If DMU `o` is not PT-efficient, then every PT primal optimal solution at `0 < τ` has strictly
positive virtual gap, efficiency strictly below `1`, and strictly positive inefficiency. -/
theorem pt_pos_virtualGap_of_not_isPTEfficient [Nonempty I] [Nonempty R] {τ : ℝ} (hτ : 0 < τ)
    (hNotEff : ¬ IsPTEfficient D o) {v : I → ℝ} {u : R → ℝ} (hP : IsPTPrimalOptimal D o τ v u) :
    0 < ptVirtualGap D v u o ∧ 0 < ptEfficiency D v u o ∧ ptEfficiency D v u o < 1 ∧
      0 < ptInefficiency D v u o := by
  rw [isPTEfficient_iff_tapObj_eq_zero hτ] at hNotEff
  push Not at hNotEff
  obtain ⟨π₀, Q₀, P₀, hD₀, hNe⟩ := hNotEff
  have hTapPos : 0 < tapObj τ Q₀ P₀ :=
    lt_of_le_of_ne (tapObj_nonneg hτ.le hD₀.q_nonneg hD₀.p_nonneg) (Ne.symm hNe)
  have hGapPos : 0 < ptVirtualGap D v u o := hTapPos.trans_le (pt_weak_duality hD₀ hP.feasible)
  have hInPos : 0 < pvInput D v o := pvInput_pos_of_ptPrimalFeasible hτ hP.feasible
  obtain ⟨hEffPos, -, -, -, hSum⟩ := pt_efficiency_bounds hτ hP.feasible
  have hIneffPos : 0 < ptInefficiency D v u o := by
    rw [ptInefficiency_def]; exact div_pos hGapPos hInPos
  exact ⟨hGapPos, hEffPos, by linarith, hIneffPos⟩

/-- **Phase 1 Dichotomy**: every DMU `o` is either PT-efficient (zero virtual gap, efficiency `1`)
or admits an optimal Step-I PT primal-dual pair with strictly positive virtual gap, strictly
positive TAP objective, pure technical efficiency in `(0, 1)`, and strictly positive first SIC
scalar `κ₁ = firstSICScalar π > 0`. -/
theorem pt_efficient_or_pos_virtualGap [Nonempty I] [Nonempty R]
    (D : DecisionMatrix I R J) (o : J) :
    IsPTEfficient D o ∨
      ∃ v u π Q P, IsPTPrimalOptimal D o 1 v u ∧ IsPTDualOptimal D o 1 π Q P ∧
        0 < ptVirtualGap D v u o ∧ 0 < tapObj 1 Q P ∧
        0 < ptEfficiency D v u o ∧ ptEfficiency D v u o < 1 ∧
        0 < ptInefficiency D v u o ∧ 0 < firstSICScalar π := by
  by_cases hEff : IsPTEfficient D o
  · exact Or.inl hEff
  · right
    obtain ⟨v, u, π, Q, P, hP, hD, hEq⟩ := exists_ptPrimalOptimal_and_ptDualOptimal D o 1
    obtain ⟨hGapPos, hEffPos, hEffLt, hIneffPos⟩ :=
      pt_pos_virtualGap_of_not_isPTEfficient zero_lt_one hEff hP
    exact ⟨v, u, π, Q, P, hP, hD, hGapPos, hEq ▸ hGapPos, hEffPos, hEffLt, hIneffPos,
      firstSICScalar_pos_of_ptDualFeasible hD.feasible⟩

/-- For a PT-efficient DMU `o`, self-evaluation `(Pi.single o 1, 0, 0)` is PT dual optimal at
every goal price `τ`, with zero TAP objective and unit first SIC scalar `κ₁ = 1`. -/
theorem isPTEfficient_self_dualOptimal [DecidableEq J] (τ : ℝ) (hEff : IsPTEfficient D o) :
    IsPTDualOptimal D o τ (Pi.single o 1) 0 0 ∧
      tapObj τ (0 : I → ℝ) (0 : R → ℝ) = 0 ∧
      firstSICScalar (Pi.single o (1 : ℝ)) = 1 := by
  have hSelf := ptDual_self_feasible D o
  refine ⟨isPTDualOptimal_iff.mpr ⟨hSelf, fun π' Q' P' hD' ↦ ?_⟩, tapObj_zero_right τ, ?_⟩
  · have h1 := hEff π' Q' P' hD'
    rw [tapObj_zero_right, tapObj_eq_mul_sum, ← tapObj_one, h1, mul_zero]
  · simp [firstSICScalar_def, Pi.single_apply]

end
end Phase1

/-! ### 2. Phase 2: Linking PT and TS1 (Theorem 10, Eqs. (90)–(91)) and Erratum Counterexample -/

section Phase2

section Linking
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Let `(π, Q, P)` be PT dual optimal at DMU `o` with first SIC scalar `κ₁ = firstSICScalar π`.
Then:
1. `(π, Q, P)` is also TS1 dual optimal at `κ₁`.
2. Every TS1 dual optimal `(π', Q', P')` at `κ₁` attains the same TAP objective and is PT dual
   optimal.
3. All four optimal primal and dual values coincide: `tscObj = ptVirtualGap = tapObj`. -/
theorem pt_ts1_stepI_linked {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsPTDualOptimal D o τ π Q P) :
    let κ₁ := firstSICScalar π
    IsTScDualOptimal D o κ₁ τ π Q P ∧
      (∀ π' Q' P', IsTScDualOptimal D o κ₁ τ π' Q' P' →
        tapObj τ Q' P' = tapObj τ Q P ∧ IsPTDualOptimal D o τ π' Q' P') ∧
      (∀ vPT uPT vTS uTS wTS,
        IsPTPrimalOptimal D o τ vPT uPT → IsTScPrimalOptimal D o κ₁ τ vTS uTS wTS →
          tscObj D o κ₁ vTS uTS wTS = ptVirtualGap D vPT uPT o ∧
            ptVirtualGap D vPT uPT o = tapObj τ Q P) := by
  intro κ₁
  have hTSFeas : IsTScDualFeasible D o κ₁ π Q P :=
    isTScDualFeasible_iff.mpr ⟨hD.feasible, (firstSICScalar_def π).symm⟩
  have hTSOpt : IsTScDualOptimal D o κ₁ τ π Q P :=
    isTScDualOptimal_iff.mpr ⟨hTSFeas, fun _ _ _ h' ↦ hD.le_tapObj h'.ptFeasible⟩
  refine ⟨hTSOpt, fun π' Q' P' hD' ↦ ?_, fun vPT uPT vTS uTS wTS hPPT hPTS ↦ ?_⟩
  · have hEq : tapObj τ Q' P' = tapObj τ Q P :=
      le_antisymm (hD.le_tapObj hD'.feasible.ptFeasible) (hD'.le_tapObj hTSFeas)
    refine ⟨hEq, isPTDualOptimal_iff.mpr ⟨hD'.feasible.ptFeasible, fun _ _ _ h'' ↦ ?_⟩⟩
    exact (hD.le_tapObj h'').trans_eq hEq.symm
  · have hPT := pt_strong_duality_eq hPPT hD
    have hTS := tsc_strong_duality_eq hPTS hTSOpt
    exact ⟨hTS.trans hPT.symm, hPT⟩

/-- **Universal TS1 Zero-Scalar-Price Optimality**: whenever `κ₁ = firstSICScalar π` for a PT dual
optimal `(π, Q, P)`, EVERY PT primal optimal `(v, u)` lifts directly to a TS1 primal optimal
solution `(v, u, 0)` with `w = 0`, matching `avInput`, `avOutput`, `tscGoalScale`, `tscEfficiency`,
and `tscInefficiency` identically to the PT model. -/
theorem pt_primalOptimal_zero_w_is_ts1_primalOptimal {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
    (hD : IsPTDualOptimal D o τ π Q P) (hP : IsPTPrimalOptimal D o τ v u) (γ : ℝ) :
    let κ₁ := firstSICScalar π
    IsTScPrimalOptimal D o κ₁ τ v u 0 ∧
      avInput D v γ (κ₁ * 0) o = pvInput D v o ∧
      avOutput D u γ (κ₁ * 0) o = pvOutput D u o ∧
      tscGoalScale D o κ₁ v γ 0 = ptGoalScale D v o ∧
      tscEfficiency D v u γ (κ₁ * 0) o = ptEfficiency D v u o ∧
      tscInefficiency D v u γ (κ₁ * 0) o = ptInefficiency D v u o := by
  intro κ₁
  have hTSFeasD : IsTScDualFeasible D o κ₁ π Q P :=
    isTScDualFeasible_iff.mpr ⟨hD.feasible, (firstSICScalar_def π).symm⟩
  have hTSFeasP : IsTScPrimalFeasible D o τ v u 0 :=
    isTScPrimalFeasible_iff.mpr ⟨fun j ↦ by
      rw [tscVirtualGap_def, add_zero, ← ptVirtualGap_def]; exact hP.feasible.gap_nonneg j,
      hP.feasible.input_ge, hP.feasible.output_ge⟩
  have hObj : tscObj D o κ₁ v u 0 = tapObj τ Q P := by
    rw [tscObj_def, mul_zero, add_zero, ← ptVirtualGap_def]
    exact pt_strong_duality_eq hP hD
  have hAvIn : avInput D v γ (κ₁ * 0) o = pvInput D v o := by simp [avInput_def]
  have hAvOut : avOutput D u γ (κ₁ * 0) o = pvOutput D u o := by simp [avOutput_def]
  refine ⟨tsc_primalOptimal_of_eq hTSFeasP hTSFeasD hObj, hAvIn, hAvOut, ?_, ?_, ?_⟩
  · rw [tscGoalScale_def, ptGoalScale_def, hAvIn]
  · rw [tscEfficiency_def, ptEfficiency_def, hAvIn, hAvOut]
  · rw [tscInefficiency_def, ptInefficiency_def, hAvIn, hAvOut, ptVirtualGap_def]

/-- Step-II specialization of `pt_primalOptimal_zero_w_is_ts1_primalOptimal`: normalizing the
`w = 0` TS1 optimal solution yields the exact same Step-II goal price, multipliers, virtual gap,
and efficiency score as Step II of the PT model. -/
theorem pt_ts1_zero_w_stepII_eq [Nonempty I] {D : DecisionMatrix I R J} {o : J}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
    (hD : IsPTDualOptimal D o 1 π Q P) (hP : IsPTPrimalOptimal D o 1 v u) (γ : ℝ) :
    let κ₁ := firstSICScalar π
    let tPT := ptStepIIGoalPrice D v o
    let tTS := tscGoalScale D o κ₁ v γ 0
    tTS = tPT ∧
      IsTScPrimalOptimal D o κ₁ tTS (tTS • v) (tTS • u) (tTS * 0) ∧
      tTS • v = ptStepIIV D v o ∧ tTS • u = ptStepIIU D v u o ∧
      tscObj D o κ₁ (tTS • v) (tTS • u) (tTS * 0) =
        ptVirtualGap D (ptStepIIV D v o) (ptStepIIU D v u o) o ∧
      tscEfficiency D (tTS • v) (tTS • u) γ (κ₁ * (tTS * 0)) o =
        ptEfficiency D (ptStepIIV D v o) (ptStepIIU D v u o) o := by
  intro κ₁ tPT tTS
  obtain ⟨_, hAvIn, _, hScale, _, -⟩ :=
    pt_primalOptimal_zero_w_is_ts1_primalOptimal hD hP γ
  have hInPos : 0 < pvInput D v o := pvInput_pos_of_ptPrimalFeasible zero_lt_one hP.feasible
  have hAvPos : 0 < avInput D v γ (κ₁ * 0) o := hAvIn.symm ▸ hInPos
  have htEq : tTS = tPT := hScale.trans (ptStepIIGoalPrice_def D v o).symm
  have htPos : 0 < tTS := by
    rw [show tTS = tscGoalScale D o κ₁ v γ 0 from rfl, tscGoalScale_def]
    exact div_pos one_pos hAvPos
  have htPTPos : 0 < tPT := htEq ▸ htPos
  have hD2 : IsPTDualOptimal D o tPT π Q P := (pt_stepII_dualOptimal hP.feasible hD).1
  have hP2 : IsPTPrimalOptimal D o tPT (tPT • v) (tPT • u) := by
    simpa only [mul_one] using (isPTPrimalOptimal_smul_iff htPTPos).mpr hP
  have hTS2 : IsTScPrimalOptimal D o κ₁ tTS (tTS • v) (tTS • u) (tTS * 0) := by
    rw [htEq, mul_zero]
    exact (pt_primalOptimal_zero_w_is_ts1_primalOptimal hD2 hP2 γ).1
  refine ⟨htEq, hTS2, by rw [ptStepIIV_def, ← ptStepIIGoalPrice_def, htEq],
    by rw [ptStepIIU_def, ← ptStepIIGoalPrice_def, htEq], ?_, ?_⟩
  · rw [tscObj_smul, tscObj_def, mul_zero, add_zero, ← ptVirtualGap_def,
      ptVirtualGap_ptStepII, ← ptStepIIGoalPrice_def, htEq]
  · rw [tscEfficiency_def, avInput_def, avOutput_def]
    simp only [mul_zero, add_zero, sub_zero, pvOutput_smul, pvInput_smul]
    rw [mul_div_mul_left _ _ htPos.ne', ← ptEfficiency_def, ptStepIIV_def, ptStepIIU_def,
      ptEfficiency_smul (by rw [← hScale]; exact htPos.ne')]

/-- Exact algebraic comparison of PT and TS1 in Steps I and II when a TS1 primal optimal solution
`(vTS, uTS, wTS)` has nonzero scalar price `wTS ≠ 0` and `0 ≤ γ ≤ 1`:
1. In Step I, `ptVirtualGap D vTS uTS o = ptVirtualGap D vPT uPT o - κ₁ * wTS`, so `κ₁ ≠ 0` and
   `wTS ≠ 0` force `(vTS, uTS) ≠ (vPT, uPT)`.
2. In Step II, the differences in objective and efficiency are exactly `(tTS - tPT) * tapObj 1 Q P`
   and `(tPT - tTS) * tapObj 1 Q P`, so `tTS ≠ tPT` and `0 < tapObj 1 Q P` yield distinct Step-II
   objectives and distinct Step-II efficiency scores. -/
theorem ts1_stepII_ne_pt_of_ne_zero_w [Nonempty I] [Nonempty R] {D : DecisionMatrix I R J}
    {o : J} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    {vPT vTS : I → ℝ} {uPT uTS : R → ℝ} {wTS γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hD : IsPTDualOptimal D o 1 π Q P) (hPPT : IsPTPrimalOptimal D o 1 vPT uPT)
    (hPTS : IsTScPrimalOptimal D o (firstSICScalar π) 1 vTS uTS wTS) :
    let κ₁ := firstSICScalar π
    let tPT := ptStepIIGoalPrice D vPT o
    let tTS := tscGoalScale D o κ₁ vTS γ wTS
    ptVirtualGap D vTS uTS o = ptVirtualGap D vPT uPT o - κ₁ * wTS ∧
      (κ₁ ≠ 0 → wTS ≠ 0 → (vTS, uTS) ≠ (vPT, uPT)) ∧
      tscObj D o κ₁ (tTS • vTS) (tTS • uTS) (tTS * wTS) -
        ptVirtualGap D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
        (tTS - tPT) * tapObj 1 Q P ∧
      tscEfficiency D (tTS • vTS) (tTS • uTS) γ (κ₁ * (tTS * wTS)) o -
        ptEfficiency D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
        (tPT - tTS) * tapObj 1 Q P ∧
      (tTS ≠ tPT → 0 < tapObj 1 Q P →
        tscObj D o κ₁ (tTS • vTS) (tTS • uTS) (tTS * wTS) ≠
          ptVirtualGap D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o ∧
        tscEfficiency D (tTS • vTS) (tTS • uTS) γ (κ₁ * (tTS * wTS)) o ≠
          ptEfficiency D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o) := by
  intro κ₁ tPT tTS
  obtain ⟨hTS1Opt, -, hLink⟩ := pt_ts1_stepI_linked hD
  obtain ⟨hObjEq, hPTEq⟩ := hLink vPT uPT vTS uTS wTS hPPT hPTS
  have hGapSub : ptVirtualGap D vTS uTS o = ptVirtualGap D vPT uPT o - κ₁ * wTS := by
    rw [tscObj_def, ← ptVirtualGap_def] at hObjEq; linarith
  have hInPTPos : 0 < pvInput D vPT o := pvInput_pos_of_ptPrimalFeasible zero_lt_one hPPT.feasible
  have hInPT2 : pvInput D (ptStepIIV D vPT o) o = 1 := by
    rw [pvInput_ptStepIIV, ptGoalScale_def, one_div_mul_cancel hInPTPos.ne']
  obtain ⟨-, -, hAvIn2⟩ := tsc_stepII_primalOptimal hγ0 hγ1 hPTS hTS1Opt.feasible
  have hObjTS2 : tscObj D o κ₁ (tTS • vTS) (tTS • uTS) (tTS * wTS) = tTS * tapObj 1 Q P := by
    rw [tscObj_smul, hObjEq, hPTEq]
  have hObjPT2 : ptVirtualGap D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
      tPT * tapObj 1 Q P := by
    rw [ptVirtualGap_ptStepII, ← ptStepIIGoalPrice_def, hPTEq]
  have hEffTS2 : tscEfficiency D (tTS • vTS) (tTS • uTS) γ (κ₁ * (tTS * wTS)) o =
      1 - tTS * tapObj 1 Q P := by
    rw [tscEfficiency_def, hAvIn2, div_one]
    linarith [avInput_sub_avOutput_eq_tscObj D o κ₁ (tTS • vTS) (tTS • uTS) γ (tTS * wTS)]
  have hEffPT2 : ptEfficiency D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
      1 - tPT * tapObj 1 Q P := by
    rw [ptEfficiency_def, hInPT2, div_one]
    have hvg := ptVirtualGap_def D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o
    linarith
  have hDiffObj : tscObj D o κ₁ (tTS • vTS) (tTS • uTS) (tTS * wTS) -
      ptVirtualGap D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
      (tTS - tPT) * tapObj 1 Q P := by
    rw [hObjTS2, hObjPT2]; ring
  have hDiffEff : tscEfficiency D (tTS • vTS) (tTS • uTS) γ (κ₁ * (tTS * wTS)) o -
      ptEfficiency D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o =
      (tPT - tTS) * tapObj 1 Q P := by
    rw [hEffTS2, hEffPT2]; ring
  refine ⟨hGapSub, fun hκ hw hPair ↦ ?_, hDiffObj, hDiffEff, fun hNe hTapPos ↦ ?_⟩
  · have hvEq : vTS = vPT := congrArg Prod.fst hPair
    have huEq : uTS = uPT := congrArg Prod.snd hPair
    rw [hvEq, huEq] at hGapSub
    exact mul_ne_zero hκ hw (by linarith)
  · refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
    · have h0 : (tTS - tPT) * tapObj 1 Q P = 0 := by linarith
      exact hNe (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hTapPos.ne'))
    · have h0 : (tPT - tTS) * tapObj 1 Q P = 0 := by linarith
      exact hNe (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hTapPos.ne')).symm

end Linking

section Eq90Erratum

private noncomputable def ceEq90Input : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 3

private noncomputable def ceEq90Output : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 1

private noncomputable def ceEq90Matrix : DecisionMatrix (Fin 1) (Fin 1) (Fin 4) where
  input := ceEq90Input
  output := ceEq90Output
  input_pos i j := by fin_cases i; fin_cases j <;> simp [ceEq90Input]
  output_pos r j := by fin_cases r; fin_cases j <;> simp [ceEq90Output]

/-- Counterexample showing that on a strictly positive `DecisionMatrix (Fin 1) (Fin 1) (Fin 4)`
(`n = 4 = 2(m+s)`) at an inefficient DMU `o = 0` with `δ = 3 > 0`, taking the interior PT dual
optimal intensity `π#` with `κ₁ = 3/2 ∈ (1, 2)`:
- every PT primal optimal `(vPT, uPT)` equals `(![2], ![1])`,
- every TS1 primal optimal `(vTS, uTS, wTS)` at `κ₁ = 3/2` has `wTS = 0`, `vTS = vPT`, and
  `uTS = uPT`, and
- every Step-II quantity (`τ★ = 1/4`, `v★ = ![1/2]`, `u★ = ![1/4]`, `Δ★ = 3/4`, `E★ = 1/4`) is
  identical between PT and TS1. -/
theorem exists_pt_ts1_equal_primal_counterexample :
    ∃ (D : DecisionMatrix (Fin 1) (Fin 1) (Fin 4)) (o : Fin 4)
      (π : Fin 4 → ℝ) (Q : Fin 1 → ℝ) (P : Fin 1 → ℝ),
      IsPTDualOptimal D o 1 π Q P ∧ 0 < tapObj 1 Q P ∧
      let κ₁ := firstSICScalar π
      ∀ (vPT vTS : Fin 1 → ℝ) (uPT uTS : Fin 1 → ℝ) (wTS : ℝ),
        IsPTPrimalOptimal D o 1 vPT uPT → IsTScPrimalOptimal D o κ₁ 1 vTS uTS wTS →
        wTS = 0 ∧ vTS = vPT ∧ uTS = uPT ∧
        let γ := tapInputShare Q P
        let tPT := ptStepIIGoalPrice D vPT o
        let tTS := tscGoalScale D o κ₁ vTS γ wTS
        tTS = tPT ∧ tTS • vTS = ptStepIIV D vPT o ∧ tTS • uTS = ptStepIIU D vPT uPT o ∧
        tscObj D o κ₁ (tTS • vTS) (tTS • uTS) (tTS * wTS) =
          ptVirtualGap D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o ∧
        tscEfficiency D (tTS • vTS) (tTS • uTS) γ (κ₁ * (tTS * wTS)) o =
          ptEfficiency D (ptStepIIV D vPT o) (ptStepIIU D vPT uPT o) o := by
  let π : Fin 4 → ℝ := ![0, 1, 1 / 2, 0]; let Q : Fin 1 → ℝ := ![0]; let P : Fin 1 → ℝ := ![3]
  let v0 : Fin 1 → ℝ := ![2]; let u0 : Fin 1 → ℝ := ![1]
  have hD : IsPTDualFeasible ceEq90Matrix 0 π Q P := isPTDualFeasible_iff.mpr
    ⟨fun i ↦ by fin_cases i; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Input, π, Q]; norm_num,
     fun r ↦ by fin_cases r; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Output, π, P]; norm_num,
     fun j ↦ by fin_cases j <;> simp [π], fun i ↦ by fin_cases i; simp [Q],
     fun r ↦ by fin_cases r; simp [P]⟩
  have hP : IsPTPrimalFeasible ceEq90Matrix 0 1 v0 u0 := isPTPrimalFeasible_iff.mpr
    ⟨fun j ↦ by
      fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, ceEq90Matrix,
        ceEq90Input, ceEq90Output, v0, u0] <;> norm_num,
     fun i ↦ by fin_cases i; simp [ceEq90Matrix, ceEq90Input, v0]; norm_num,
     fun r ↦ by fin_cases r; simp [ceEq90Matrix, ceEq90Output, u0]⟩
  have hEq : tapObj 1 Q P = ptVirtualGap ceEq90Matrix v0 u0 0 := by
    simp [tapObj_def, ptVirtualGap_def, pvInput_def, pvOutput_def, ceEq90Matrix, ceEq90Input,
      ceEq90Output, Q, P, v0, u0]; norm_num
  have hDopt : IsPTDualOptimal ceEq90Matrix 0 1 π Q P := pt_dualOptimal_of_eq hD hP hEq
  have hTapVal : tapObj 1 Q P = 3 := by simp [tapObj_def, Q, P]
  have hκ1 : firstSICScalar π = 3 / 2 := by
    simp [firstSICScalar_def, Fin.sum_univ_succ, π]; norm_num
  let πa : Fin 4 → ℝ := ![0, 0, 1, 0]; let πb : Fin 4 → ℝ := ![0, 2, 0, 0]
  have hDa : IsTScDualFeasible ceEq90Matrix 0 1 πa Q P := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Input, πa, Q],
       fun r ↦ by
         fin_cases r; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Output, πa, P]; norm_num,
       fun j ↦ by fin_cases j <;> simp [πa], fun i ↦ by fin_cases i; simp [Q],
       fun r ↦ by fin_cases r; simp [P]⟩, by simp [Fin.sum_univ_succ, πa]⟩
  have hDb : IsTScDualFeasible ceEq90Matrix 0 2 πb Q P := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Input, πb, Q],
       fun r ↦ by
         fin_cases r; simp [Fin.sum_univ_succ, ceEq90Matrix, ceEq90Output, πb, P]; norm_num,
       fun j ↦ by fin_cases j <;> simp [πb], fun i ↦ by fin_cases i; simp [Q],
       fun r ↦ by fin_cases r; simp [P]⟩, by simp [Fin.sum_univ_succ, πb]⟩
  have hUniqPT : ∀ v u, IsPTPrimalOptimal ceEq90Matrix 0 1 v u → v = v0 ∧ u = u0 := by
    intro v u hPopt
    have hGap := (pt_strong_duality_eq hPopt hDopt).trans hTapVal
    have h1 := hPopt.feasible.gap_nonneg 1
    have hu := hPopt.feasible.output_ge 0
    simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ceEq90Matrix, ceEq90Input, ceEq90Output, Matrix.of_apply] at hGap h1 hu
    have hu0 : u 0 = 1 := by linarith
    have hv0 : v 0 = 2 := by linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hv0, funext fun r ↦ by fin_cases r; exact hu0⟩
  refine ⟨ceEq90Matrix, 0, π, Q, P, hDopt, by linarith, fun vPT vTS uPT uTS wTS hPPT hPTS ↦ ?_⟩
  obtain ⟨hvPT, huPT⟩ := hUniqPT vPT uPT hPPT
  have hTSObj : tscObj ceEq90Matrix 0 (firstSICScalar π) vTS uTS wTS = 3 := by
    have h1 := (pt_ts1_stepI_linked hDopt).2.2 vPT uPT vTS uTS wTS hPPT hPTS
    linarith [h1.1, h1.2]
  have hWeakA := tsc_weak_duality hDa hPTS.feasible
  have hWeakB := tsc_weak_duality hDb hPTS.feasible
  rw [hTapVal, tscObj_def] at hWeakA hWeakB
  rw [tscObj_def, hκ1] at hTSObj
  have hw0 : wTS = 0 := by linarith
  have hTS_as_PT : IsPTPrimalOptimal ceEq90Matrix 0 1 vTS uTS := by
    have hFeas : IsPTPrimalFeasible ceEq90Matrix 0 1 vTS uTS := isPTPrimalFeasible_iff.mpr
      ⟨fun j ↦ by
        have hg := hPTS.feasible.gap_nonneg j
        rwa [tscVirtualGap_def, hw0, add_zero, ← ptVirtualGap_def] at hg,
       hPTS.feasible.input_ge, hPTS.feasible.output_ge⟩
    refine pt_primalOptimal_of_eq hFeas hD ?_
    rw [hTapVal, ptVirtualGap_def]; linarith
  obtain ⟨hvTS, huTS⟩ := hUniqPT vTS uTS hTS_as_PT
  have hvEq : vTS = vPT := hvTS.trans hvPT.symm
  have huEq : uTS = uPT := huTS.trans huPT.symm
  subst hw0; subst hvEq; subst huEq
  obtain ⟨htEq, -, hv2, hu2, hObj2, hEff2⟩ :=
    pt_ts1_zero_w_stepII_eq hDopt hPPT (tapInputShare Q P)
  exact ⟨rfl, rfl, rfl, htEq, hv2, hu2, hObj2, hEff2⟩

end Eq90Erratum

end Phase2

/-! ### 3. Phase 3: Concavity, LP Sensitivity, Theorem 11, and Erratum Counterexample -/

section Phase3

section ConvexityAndSupergradient
variable {I R J : Type*} [Fintype J]

/-- Convexity of the feasible SIC domain: a convex combination of TSc dual feasible solutions at
`κa` and `κb` is TSc dual feasible at `(1 - t) * κa + t * κb` with affine TAP objective. -/
theorem isTScDualFeasible_convex_comb [Fintype I] [Fintype R] {D : DecisionMatrix I R J} {o : J}
    {κa κb t : ℝ} {πa πb : J → ℝ} {Qa Qb : I → ℝ} {Pa Pb : R → ℝ}
    (hA : IsTScDualFeasible D o κa πa Qa Pa) (hB : IsTScDualFeasible D o κb πb Qb Pb)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let πt : J → ℝ := fun j ↦ (1 - t) * πa j + t * πb j
    let Qt : I → ℝ := fun i ↦ (1 - t) * Qa i + t * Qb i
    let Pt : R → ℝ := fun r ↦ (1 - t) * Pa r + t * Pb r
    IsTScDualFeasible D o ((1 - t) * κa + t * κb) πt Qt Pt ∧
      ∀ τ, tapObj τ Qt Pt = (1 - t) * tapObj τ Qa Pa + t * tapObj τ Qb Pb := by
  intro πt Qt Pt
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hFeas : IsTScDualFeasible D o ((1 - t) * κa + t * κb) πt Qt Pt :=
    isTScDualFeasible_iff.mpr ⟨isPTDualFeasible_iff.mpr ⟨fun i ↦ by
      have hiA := hA.ptFeasible.input_eq i
      have hiB := hB.ptFeasible.input_eq i
      have hSum : (∑ j, D.input i j * πt j) =
          (1 - t) * (∑ j, D.input i j * πa j) + t * (∑ j, D.input i j * πb j) := by
        simp only [πt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hSum]; dsimp only [Qt]
      calc (1 - t) * (∑ j, D.input i j * πa j) + t * (∑ j, D.input i j * πb j) +
            ((1 - t) * Qa i + t * Qb i) * D.input i o
          = (1 - t) * ((∑ j, D.input i j * πa j) + Qa i * D.input i o) +
            t * ((∑ j, D.input i j * πb j) + Qb i * D.input i o) := by ring
        _ = D.input i o := by rw [hiA, hiB]; ring,
     fun r ↦ by
      have hrA := hA.ptFeasible.output_eq r
      have hrB := hB.ptFeasible.output_eq r
      have hSum : (∑ j, D.output r j * πt j) =
          (1 - t) * (∑ j, D.output r j * πa j) + t * (∑ j, D.output r j * πb j) := by
        simp only [πt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hSum]; dsimp only [Pt]
      calc -((1 - t) * (∑ j, D.output r j * πa j) + t * (∑ j, D.output r j * πb j)) +
            ((1 - t) * Pa r + t * Pb r) * D.output r o
          = (1 - t) * (-(∑ j, D.output r j * πa j) + Pa r * D.output r o) +
            t * (-(∑ j, D.output r j * πb j) + Pb r * D.output r o) := by ring
        _ = -D.output r o := by rw [hrA, hrB]; ring,
     fun j ↦ add_nonneg (mul_nonneg h1t (hA.ptFeasible.pi_nonneg j))
       (mul_nonneg ht0 (hB.ptFeasible.pi_nonneg j)),
     fun i ↦ add_nonneg (mul_nonneg h1t (hA.ptFeasible.q_nonneg i))
       (mul_nonneg ht0 (hB.ptFeasible.q_nonneg i)),
     fun r ↦ add_nonneg (mul_nonneg h1t (hA.ptFeasible.p_nonneg r))
       (mul_nonneg ht0 (hB.ptFeasible.p_nonneg r))⟩,
     by
      simp only [πt, Finset.sum_add_distrib, ← Finset.mul_sum, hA.sum_pi_eq, hB.sum_pi_eq]⟩
  refine ⟨hFeas, fun τ ↦ ?_⟩
  simp only [tapObj_def, Qt, Pt, add_mul, Finset.sum_add_distrib]
  have hQ : (∑ i, (1 - t) * Qa i * τ) = (1 - t) * ∑ i, Qa i * τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ' : (∑ i, t * Qb i * τ) = t * ∑ i, Qb i * τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP : (∑ r, (1 - t) * Pa r * τ) = (1 - t) * ∑ r, Pa r * τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP' : (∑ r, t * Pb r * τ) = t * ∑ r, Pb r * τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hQ, hQ', hP, hP']; ring

/-- Any scalar `κz ∈ Set.uIcc κa κb` between two TSc-feasible endpoints `κa, κb` is itself
TSc dual feasible, and for any `τ : ℝ` admits a feasible triple with `tapObj` at least the
minimum of the two endpoint `tapObj` values. -/
theorem isTScDualFeasible_of_mem_uIcc [Fintype I] [Fintype R] {D : DecisionMatrix I R J} {o : J}
    {κa κb κz τ : ℝ} {πa πb : J → ℝ} {Qa Qb : I → ℝ} {Pa Pb : R → ℝ}
    (hA : IsTScDualFeasible D o κa πa Qa Pa) (hB : IsTScDualFeasible D o κb πb Qb Pb)
    (hMem : κz ∈ Set.uIcc κa κb) :
    ∃ πz Qz Pz, IsTScDualFeasible D o κz πz Qz Pz ∧
      min (tapObj τ Qa Pa) (tapObj τ Qb Pb) ≤ tapObj τ Qz Pz := by
  by_cases hEq : κa = κb
  · have hz : κz = κa := by
      rw [hEq, Set.uIcc_self, Set.mem_singleton_iff] at hMem; exact hMem.trans hEq.symm
    exact ⟨πa, Qa, Pa, hz ▸ hA, min_le_left _ _⟩
  · let t : ℝ := (κz - κa) / (κb - κa)
    have hDen : κb - κa ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    have ht0 : 0 ≤ t := by
      rcases lt_or_gt_of_ne hEq with hlt | hgt
      · rw [Set.uIcc_of_le hlt.le, Set.mem_Icc] at hMem
        exact div_nonneg (sub_nonneg.mpr hMem.1) (sub_nonneg.mpr hlt.le)
      · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc] at hMem
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hMem.2) (sub_nonpos.mpr hgt.le)
    have ht1 : t ≤ 1 := by
      rcases lt_or_gt_of_ne hEq with hlt | hgt
      · rw [Set.uIcc_of_le hlt.le, Set.mem_Icc] at hMem
        exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc] at hMem
        have hNeg : κb - κa < 0 := sub_neg.mpr hgt
        exact (div_le_iff_of_neg hNeg).mpr (by linarith)
    have hComb : (1 - t) * κa + t * κb = κz := by
      dsimp only [t]; field_simp [hDen]; ring
    obtain ⟨hFeas, hTap⟩ := isTScDualFeasible_convex_comb hA hB ht0 ht1
    rw [hComb] at hFeas
    refine ⟨_, _, _, hFeas, ?_⟩
    rw [hTap τ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hMinA := mul_le_mul_of_nonneg_left (min_le_left (tapObj τ Qa Pa) (tapObj τ Qb Pb)) h1t
    have hMinB := mul_le_mul_of_nonneg_left (min_le_right (tapObj τ Qa Pa) (tapObj τ Qb Pb)) ht0
    linarith

variable [Fintype I] [Fintype R]

/-- **Concavity of Optimal TSc TAP**: the optimal TSc TAP value is a concave function of the SIC
scalar `κ`. -/
theorem tsc_optimal_tapObj_concave {D : DecisionMatrix I R J} {o : J} {κa κb t τ : ℝ}
    {πa πb πt : J → ℝ} {Qa Qb Qt : I → ℝ} {Pa Pb Pt : R → ℝ}
    (hA : IsTScDualFeasible D o κa πa Qa Pa) (hB : IsTScDualFeasible D o κb πb Qb Pb)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hOpt : IsTScDualOptimal D o ((1 - t) * κa + t * κb) τ πt Qt Pt) :
    (1 - t) * tapObj τ Qa Pa + t * tapObj τ Qb Pb ≤ tapObj τ Qt Pt := by
  obtain ⟨hFeas, hTap⟩ := isTScDualFeasible_convex_comb hA hB ht0 ht1
  exact (hTap τ).symm.trans_le (hOpt.le_tapObj hFeas)

/-- **LP Supergradient Sensitivity Inequality**: because TSc primal feasibility is independent of
`κ`, every TSc primal feasible `(v, u, w)` and any TSc dual feasible `(π', Q', P')` at `κ'` satisfy
`tapObj τ Q' P' - tscObj D o κ v u w ≤ w * (κ' - κ)`. -/
theorem tsc_supergradient_ineq {D : DecisionMatrix I R J} {o : J} (κ : ℝ) {κ' τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π' : J → ℝ} {Q' : I → ℝ} {P' : R → ℝ}
    (hP : IsTScPrimalFeasible D o τ v u w) (hD' : IsTScDualFeasible D o κ' π' Q' P') :
    tapObj τ Q' P' - tscObj D o κ v u w ≤ w * (κ' - κ) := by
  have hWeak := tsc_weak_duality hD' hP
  have hShift : tscObj D o κ' v u w = tscObj D o κ v u w + w * (κ' - κ) := by
    rw [tscObj_def, tscObj_def]; ring
  linarith

/-- **Supergradient Antitonicity & Monotonicity of `δ(κ)`**: across two SIC scalars `κa < κb`,
optimal scalar prices are nonincreasing (`wb ≤ wa`); moreover `0 < wb` implies `δ(κa) < δ(κb)` and
`wa < 0` implies `δ(κb) < δ(κa)`. -/
theorem tsc_supergradient_antitone {D : DecisionMatrix I R J} {o : J} {κa κb τ : ℝ}
    {va vb : I → ℝ} {ua ub : R → ℝ} {wa wb : ℝ}
    {πa πb : J → ℝ} {Qa Qb : I → ℝ} {Pa Pb : R → ℝ}
    (hPa : IsTScPrimalOptimal D o κa τ va ua wa) (hDa : IsTScDualOptimal D o κa τ πa Qa Pa)
    (hPb : IsTScPrimalOptimal D o κb τ vb ub wb) (hDb : IsTScDualOptimal D o κb τ πb Qb Pb)
    (hlt : κa < κb) :
    wb ≤ wa ∧
      (0 < wb → tapObj τ Qa Pa < tapObj τ Qb Pb) ∧
      (wa < 0 → tapObj τ Qb Pb < tapObj τ Qa Pa) := by
  have h1 := tsc_supergradient_ineq κa hPa.feasible hDb.feasible
  have h2 := tsc_supergradient_ineq κb hPb.feasible hDa.feasible
  rw [tsc_strong_duality_eq hPa hDa] at h1
  rw [tsc_strong_duality_eq hPb hDb] at h2
  have hDiffPos : 0 < κb - κa := sub_pos.mpr hlt
  refine ⟨by nlinarith, fun hwb ↦ ?_, fun hwa ↦ ?_⟩
  · have : wb * (κa - κb) < 0 := mul_neg_of_pos_of_neg hwb (sub_neg.mpr hlt)
    linarith
  · have : wa * (κb - κa) < 0 := mul_neg_of_neg_of_pos hwa hDiffPos
    linarith

/-- Comparison of any TSc optimum at `κ` with the PT optimum at `κ₁ = firstSICScalar π#`:
`0 ≤ tapObj τ Q# P# - tapObj τ Q P ≤ w * (κ₁ - κ)`. -/
theorem tsc_pt_gap_le_mul_sub {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π0 π : J → ℝ} {Q0 Q : I → ℝ} {P0 P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hPT : IsPTDualOptimal D o τ π0 Q0 P0)
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P) :
    0 ≤ tapObj τ Q0 P0 - tapObj τ Q P ∧
      tapObj τ Q0 P0 - tapObj τ Q P ≤ w * (firstSICScalar π0 - κ) := by
  have h0 : tapObj τ Q P ≤ tapObj τ Q0 P0 := hPT.le_tapObj hD.feasible.ptFeasible
  have hTS0 : IsTScDualFeasible D o (firstSICScalar π0) π0 Q0 P0 :=
    isTScDualFeasible_iff.mpr ⟨hPT.feasible, (firstSICScalar_def π0).symm⟩
  have hSup := tsc_supergradient_ineq κ hP.feasible hTS0
  rw [tsc_strong_duality_eq hP hD] at hSup
  exact ⟨sub_nonneg.mpr h0, hSup⟩

/-- **Positive `w` Perturbation Direction**: on any strict perturbation off the PT maximum
(`tapObj τ Q P < tapObj τ Q0 P0`), a strictly positive scalar price `0 < w` forces `κ < κ₁`. -/
theorem tsc_sic_direction_of_pos_w {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π0 π : J → ℝ} {Q0 Q : I → ℝ} {P0 P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hPT : IsPTDualOptimal D o τ π0 Q0 P0)
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P)
    (hStrict : tapObj τ Q P < tapObj τ Q0 P0) (hw : 0 < w) :
    κ < firstSICScalar π0 := by
  have hSup := (tsc_pt_gap_le_mul_sub hPT hP hD).2
  have hPos : 0 < w * (firstSICScalar π0 - κ) := lt_of_lt_of_le (sub_pos.mpr hStrict) hSup
  linarith [(mul_pos_iff_of_pos_left hw).mp hPos]

/-- **Negative `w` Perturbation Direction**: on any strict perturbation off the PT maximum
(`tapObj τ Q P < tapObj τ Q0 P0`), a strictly negative scalar price `w < 0` forces `κ₁ < κ`. -/
theorem tsc_sic_direction_of_neg_w {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π0 π : J → ℝ} {Q0 Q : I → ℝ} {P0 P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hPT : IsPTDualOptimal D o τ π0 Q0 P0)
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P)
    (hStrict : tapObj τ Q P < tapObj τ Q0 P0) (hw : w < 0) :
    firstSICScalar π0 < κ := by
  have hSup := (tsc_pt_gap_le_mul_sub hPT hP hD).2
  have hPos : 0 < w * (firstSICScalar π0 - κ) := lt_of_lt_of_le (sub_pos.mpr hStrict) hSup
  have hNeg : firstSICScalar π0 - κ < 0 := by nlinarith
  linarith

/-- **Common Reference-Peer Basis Comparison**: if a single Step-I primal solution `(v, u, w)`
with `w ≠ 0` is simultaneously TSc primal optimal at two distinct scalars `κ₁ ≠ κ₂`, then the
optimal objectives differ and any dual optimal solutions at `κ₁` and `κ₂` have distinct
intensities `π₁ ≠ π₂`, distinct adjustments `(Q₁, P₁) ≠ (Q₂, P₂)`, and distinct triples
`(π₁, Q₁, P₁) ≠ (π₂, Q₂, P₂)`. -/
theorem tsc_same_basis_solutions {D : DecisionMatrix I R J} {o : J} {κ₁ κ₂ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    {π₁ π₂ : J → ℝ} {Q₁ Q₂ : I → ℝ} {P₁ P₂ : R → ℝ}
    (hκ : κ₁ ≠ κ₂) (hw : w ≠ 0)
    (hP1 : IsTScPrimalOptimal D o κ₁ τ v u w) (hP2 : IsTScPrimalOptimal D o κ₂ τ v u w)
    (hD1 : IsTScDualOptimal D o κ₁ τ π₁ Q₁ P₁) (hD2 : IsTScDualOptimal D o κ₂ τ π₂ Q₂ P₂) :
    tscObj D o κ₁ v u w ≠ tscObj D o κ₂ v u w ∧
      tapObj τ Q₁ P₁ ≠ tapObj τ Q₂ P₂ ∧
      π₁ ≠ π₂ ∧ (Q₁, P₁) ≠ (Q₂, P₂) ∧ (π₁, Q₁, P₁) ≠ (π₂, Q₂, P₂) := by
  have hObjNe : tscObj D o κ₁ v u w ≠ tscObj D o κ₂ v u w := by
    intro hEq
    rw [tscObj_def, tscObj_def] at hEq
    exact mul_ne_zero (sub_ne_zero.mpr hκ) hw (by linarith)
  have hTapNe : tapObj τ Q₁ P₁ ≠ tapObj τ Q₂ P₂ := by
    rw [← tsc_strong_duality_eq hP1 hD1, ← tsc_strong_duality_eq hP2 hD2]; exact hObjNe
  have hPiNe : π₁ ≠ π₂ := fun hEq ↦
    hκ (hD1.feasible.sum_pi_eq.symm.trans ((congrArg (fun f : J → ℝ ↦ ∑ j, f j) hEq).trans
      hD2.feasible.sum_pi_eq))
  have hQPNe : (Q₁, P₁) ≠ (Q₂, P₂) := fun hEq ↦ by
    have hQ : Q₁ = Q₂ := congrArg Prod.fst hEq
    have hP : P₁ = P₂ := congrArg Prod.snd hEq
    exact hTapNe (by rw [hQ, hP])
  have hTripleNe : (π₁, Q₁, P₁) ≠ (π₂, Q₂, P₂) := fun hEq ↦ hPiNe (congrArg Prod.fst hEq)
  exact ⟨hObjNe, hTapNe, hPiNe, hQPNe, hTripleNe⟩

end ConvexityAndSupergradient

section SameBasisStepII
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [Nonempty I] [Nonempty R]

/-- Step-II companion to `tsc_same_basis_solutions`: when a common Step-I optimal solution
`(v, u, w)` with `w ≠ 0` is paired with TSc dual-feasible solutions at `κ₁` and `κ₂` with
`0 ≤ γ₁, γ₂ ≤ 1` and distinct input-scalar shares `(1 - γ₁) * κ₁ ≠ (1 - γ₂) * κ₂`, Step-II
normalization yields optimal Step-II solutions at distinct goal prices `t₁ ≠ t₂`, distinct scalar
prices `t₁ * w ≠ t₂ * w`, and distinct multiplier pairs `(t₁ • v, t₁ • u) ≠ (t₂ • v, t₂ • u)`. -/
theorem tsc_same_basis_stepII_distinct {D : DecisionMatrix I R J} {o : J}
    {κ₁ κ₂ : ℝ} {v : I → ℝ} {u : R → ℝ} {w γ₁ γ₂ : ℝ}
    {π₁ π₂ : J → ℝ} {Q₁ Q₂ : I → ℝ} {P₁ P₂ : R → ℝ}
    (hw : w ≠ 0) (hγ1_0 : 0 ≤ γ₁) (hγ1_1 : γ₁ ≤ 1) (hγ2_0 : 0 ≤ γ₂) (hγ2_1 : γ₂ ≤ 1)
    (hP1 : IsTScPrimalOptimal D o κ₁ 1 v u w) (hP2 : IsTScPrimalOptimal D o κ₂ 1 v u w)
    (hD1 : IsTScDualFeasible D o κ₁ π₁ Q₁ P₁) (hD2 : IsTScDualFeasible D o κ₂ π₂ Q₂ P₂)
    (hShareNe : (1 - γ₁) * κ₁ ≠ (1 - γ₂) * κ₂) :
    let t₁ := tscGoalScale D o κ₁ v γ₁ w
    let t₂ := tscGoalScale D o κ₂ v γ₂ w
    IsTScPrimalOptimal D o κ₁ t₁ (t₁ • v) (t₁ • u) (t₁ * w) ∧
      IsTScPrimalOptimal D o κ₂ t₂ (t₂ • v) (t₂ • u) (t₂ * w) ∧
      t₁ ≠ t₂ ∧ t₁ * w ≠ t₂ * w ∧ (t₁ • v, t₁ • u) ≠ (t₂ • v, t₂ • u) := by
  intro t₁ t₂
  obtain ⟨_, hOpt1, -⟩ := tsc_stepII_primalOptimal hγ1_0 hγ1_1 hP1 hD1
  obtain ⟨_, hOpt2, -⟩ := tsc_stepII_primalOptimal hγ2_0 hγ2_1 hP2 hD2
  have hAvNe : avInput D v γ₁ (κ₁ * w) o ≠ avInput D v γ₂ (κ₂ * w) o := by
    intro hAvEq
    rw [avInput_def, avInput_def] at hAvEq
    have hMul : ((1 - γ₁) * κ₁) * w = ((1 - γ₂) * κ₂) * w := by linarith
    exact hShareNe (mul_right_cancel₀ hw hMul)
  have htNe : t₁ ≠ t₂ := by
    intro hEq
    dsimp only [t₁, t₂] at hEq
    rw [tscGoalScale_def, tscGoalScale_def, one_div, one_div, inv_inj] at hEq
    exact hAvNe hEq
  refine ⟨hOpt1, hOpt2, htNe, fun hEq ↦ htNe (mul_right_cancel₀ hw hEq), fun hPair ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hvi : t₁ * v i₀ = t₂ * v i₀ := congrFun (congrArg Prod.fst hPair) i₀
  exact htNe (mul_right_cancel₀ ((tsc_price_pos zero_lt_one hP1.feasible).1 i₀).ne' hvi)

end SameBasisStepII

section Thm11Erratum

private noncomputable def ceThm11Input : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 2 | 0, 5 => 3
    | 1, 0 => 4 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 3

private noncomputable def ceThm11Output : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 5 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 2

private noncomputable def ceThm11Matrix : DecisionMatrix (Fin 2) (Fin 1) (Fin 6) where
  input := ceThm11Input
  output := ceThm11Output
  input_pos i j := by fin_cases i <;> fin_cases j <;> simp [ceThm11Input]
  output_pos r j := by fin_cases r; fin_cases j <;> simp [ceThm11Output]

/-- Counterexample on a strictly positive `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` with
`n = 6 = 2(m+s)` and six distinct DMUs showing that at DMU `o = 0`:
- `κ₁ = 2` is the first SIC scalar of a PT dual optimal solution `(π₁, Q₁, P₁)` with `δ = 19/2 > 0`,
- no scalar `κ > κ₁` is TSc dual feasible at all, and
- at `κ₁ = 2`, `κc = 1`, and `κ₂ = 1/2` (so `κ₂ < κc < κ₁`, not `κ₁ < κc < κ₂`), the Step-I
  and Step-II TSc primal optimal scalar prices satisfy `0 < w^{TS1#}`, `0 < w^{TS2#}`,
  `0 < w^{TS1★}`, and `0 < w^{TS2★}`, with strictly increasing TAP
  `tapObj 1 Q₂ P₂ < tapObj 1 Qc Pc < tapObj 1 Q₁ P₁`. -/
theorem exists_thm11_reversed_sign_counterexample :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (o : Fin 6)
      (κ₁ κc κ₂ : ℝ) (v : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : ℝ)
      (π₁ πc π₂ : Fin 6 → ℝ) (Q₁ Qc Q₂ : Fin 2 → ℝ) (P₁ Pc P₂ : Fin 1 → ℝ),
      IsPTDualOptimal D o 1 π₁ Q₁ P₁ ∧ κ₁ = firstSICScalar π₁ ∧
      IsTScPrimalOptimal D o κ₁ 1 v u w ∧ IsTScDualOptimal D o κ₁ 1 π₁ Q₁ P₁ ∧
      IsTScPrimalOptimal D o κc 1 v u w ∧ IsTScDualOptimal D o κc 1 πc Qc Pc ∧
      IsTScPrimalOptimal D o κ₂ 1 v u w ∧ IsTScDualOptimal D o κ₂ 1 π₂ Q₂ P₂ ∧
      0 < w ∧
      0 < tscGoalScale D o κ₁ v (tapInputShare Q₁ P₁) w * w ∧
      0 < tscGoalScale D o κ₂ v (tapInputShare Q₂ P₂) w * w ∧
      κ₂ < κc ∧ κc < κ₁ ∧
      tapObj 1 Q₂ P₂ < tapObj 1 Qc Pc ∧ tapObj 1 Qc Pc < tapObj 1 Q₁ P₁ ∧
      (∀ κ, κ₁ < κ → ¬ ∃ π Q P, IsTScDualFeasible D o κ π Q P) := by
  let κ₁ : ℝ := 2; let κc : ℝ := 1; let κ₂ : ℝ := 1 / 2
  let vPT : Fin 2 → ℝ := ![19 / 4, 1 / 4]; let uPT : Fin 1 → ℝ := ![1]
  let v : Fin 2 → ℝ := ![1 / 2, 1 / 4]; let u : Fin 1 → ℝ := ![1]; let w : ℝ := 17 / 4
  let π₁ : Fin 6 → ℝ := ![0, 2, 0, 0, 0, 0]; let Q₁ : Fin 2 → ℝ := ![0, 1 / 2]
  let P₁ : Fin 1 → ℝ := ![9]; let πc : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
  let Qc : Fin 2 → ℝ := ![1 / 2, 3 / 4]; let Pc : Fin 1 → ℝ := ![4]
  let π₂ : Fin 6 → ℝ := ![0, 1 / 2, 0, 0, 0, 0]; let Q₂ : Fin 2 → ℝ := ![3 / 4, 7 / 8]
  let P₂ : Fin 1 → ℝ := ![3 / 2]
  have hPPT : IsPTPrimalFeasible ceThm11Matrix 0 1 vPT uPT := isPTPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def,
        Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, ceThm11Output, vPT, uPT] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ceThm11Matrix, ceThm11Input, vPT]; norm_num,
     fun r ↦ by fin_cases r; simp [ceThm11Matrix, ceThm11Output, uPT]⟩
  have hD1PT : IsPTDualFeasible ceThm11Matrix 0 π₁ Q₁ P₁ := isPTDualFeasible_iff.mpr
    ⟨fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, π₁, Q₁]; norm_num,
     fun r ↦ by
      fin_cases r; simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Output, π₁, P₁]; norm_num,
     fun j ↦ by fin_cases j <;> simp [π₁], fun i ↦ by fin_cases i <;> simp [Q₁],
     fun r ↦ by fin_cases r; simp [P₁]⟩
  have hPTEq : tapObj 1 Q₁ P₁ = ptVirtualGap ceThm11Matrix vPT uPT 0 := by
    simp [tapObj_def, ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceThm11Matrix, ceThm11Input, ceThm11Output, Q₁, P₁, vPT, uPT]; norm_num
  have hD1PTopt : IsPTDualOptimal ceThm11Matrix 0 1 π₁ Q₁ P₁ :=
    pt_dualOptimal_of_eq hD1PT hPPT hPTEq
  have hκ1Eq : κ₁ = firstSICScalar π₁ := by simp [firstSICScalar_def, Fin.sum_univ_succ, π₁, κ₁]
  have hPTS : IsTScPrimalFeasible ceThm11Matrix 0 1 v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def,
        Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, ceThm11Output, v, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ceThm11Matrix, ceThm11Input, v],
     fun r ↦ by fin_cases r; simp [ceThm11Matrix, ceThm11Output, u]⟩
  have hD1 : IsTScDualFeasible ceThm11Matrix 0 κ₁ π₁ Q₁ P₁ :=
    isTScDualFeasible_iff.mpr ⟨hD1PT, by simp [Fin.sum_univ_succ, π₁, κ₁]⟩
  have hDc : IsTScDualFeasible ceThm11Matrix 0 κc πc Qc Pc := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by
        fin_cases i <;> simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, πc, Qc] <;> norm_num,
       fun r ↦ by
        fin_cases r; simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Output, πc, Pc]; norm_num,
       fun j ↦ by fin_cases j <;> simp [πc], fun i ↦ by fin_cases i <;> simp [Qc]; norm_num,
       fun r ↦ by fin_cases r; simp [Pc]⟩, by simp [Fin.sum_univ_succ, πc, κc]⟩
  have hD2 : IsTScDualFeasible ceThm11Matrix 0 κ₂ π₂ Q₂ P₂ := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by
        fin_cases i <;> simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, π₂, Q₂] <;> norm_num,
       fun r ↦ by
        fin_cases r; simp [Fin.sum_univ_succ, ceThm11Matrix, ceThm11Output, π₂, P₂]; norm_num,
       fun j ↦ by fin_cases j <;> simp [π₂], fun i ↦ by fin_cases i <;> simp [Q₂] <;> norm_num,
       fun r ↦ by fin_cases r; simp [P₂]; norm_num⟩, by simp [Fin.sum_univ_succ, π₂, κ₂]⟩
  have hEq1 : tscObj ceThm11Matrix 0 κ₁ v u w = tapObj 1 Q₁ P₁ := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceThm11Matrix, ceThm11Input, ceThm11Output, v, u, w, κ₁, Q₁, P₁]; norm_num
  have hEqc : tscObj ceThm11Matrix 0 κc v u w = tapObj 1 Qc Pc := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceThm11Matrix, ceThm11Input, ceThm11Output, v, u, w, κc, Qc, Pc]; norm_num
  have hEq2 : tscObj ceThm11Matrix 0 κ₂ v u w = tapObj 1 Q₂ P₂ := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceThm11Matrix, ceThm11Input, ceThm11Output, v, u, w, κ₂, Q₂, P₂]; norm_num
  have hPvIn : pvInput ceThm11Matrix v 0 = 2 := by
    simp [pvInput_def, Fin.sum_univ_succ, ceThm11Matrix, ceThm11Input, v]; norm_num
  have hAv1Pos : 0 < avInput ceThm11Matrix v (tapInputShare Q₁ P₁) (κ₁ * w) 0 := by
    have hLe := tapInputShare_le_one hD1PT.q_nonneg hD1PT.p_nonneg; rw [avInput_def, hPvIn]
    linarith [mul_nonneg (sub_nonneg.mpr hLe) (show 0 ≤ κ₁ * w by dsimp only [κ₁, w]; norm_num)]
  have hAv2Pos : 0 < avInput ceThm11Matrix v (tapInputShare Q₂ P₂) (κ₂ * w) 0 := by
    have hLe := tapInputShare_le_one hD2.ptFeasible.q_nonneg hD2.ptFeasible.p_nonneg
    rw [avInput_def, hPvIn]
    linarith [mul_nonneg (sub_nonneg.mpr hLe) (show 0 ≤ κ₂ * w by dsimp only [κ₂, w]; norm_num)]
  have hwPos : 0 < w := by dsimp only [w]; norm_num
  have hInfeas : ∀ κ, κ₁ < κ → ¬ ∃ π Q P, IsTScDualFeasible ceThm11Matrix 0 κ π Q P := by
    rintro κ hGt ⟨π, Q, P, hFeas⟩
    have hRow := hFeas.ptFeasible.input_eq 0
    have hSumLe : ∑ j : Fin 6, π j ≤ ∑ j : Fin 6, ceThm11Matrix.input 0 j * π j :=
      Finset.sum_le_sum fun j _ ↦ by
        have hGe : 1 ≤ ceThm11Matrix.input 0 j := by
          fin_cases j <;> simp [ceThm11Matrix, ceThm11Input]
        nlinarith [hFeas.ptFeasible.pi_nonneg j]
    have hQnn := mul_nonneg (hFeas.ptFeasible.q_nonneg 0) (ceThm11Matrix.input_nonneg 0 0)
    have hx00 : ceThm11Matrix.input 0 0 = 2 := by simp [ceThm11Matrix, ceThm11Input]
    linarith [hFeas.sum_pi_eq]
  have hTapLt1 : tapObj 1 Q₂ P₂ < tapObj 1 Qc Pc := by
    simp [tapObj_def, Fin.sum_univ_succ, Q₂, P₂, Qc, Pc]; norm_num
  have hTapLt2 : tapObj 1 Qc Pc < tapObj 1 Q₁ P₁ := by
    simp [tapObj_def, Fin.sum_univ_succ, Qc, Pc, Q₁, P₁]; norm_num
  exact ⟨ceThm11Matrix, 0, κ₁, κc, κ₂, v, u, w, π₁, πc, π₂, Q₁, Qc, Q₂, P₁, Pc, P₂,
    hD1PTopt, hκ1Eq,
    tsc_primalOptimal_of_eq hPTS hD1 hEq1, tsc_dualOptimal_of_eq hPTS hD1 hEq1,
    tsc_primalOptimal_of_eq hPTS hDc hEqc, tsc_dualOptimal_of_eq hPTS hDc hEqc,
    tsc_primalOptimal_of_eq hPTS hD2 hEq2, tsc_dualOptimal_of_eq hPTS hD2 hEq2,
    hwPos,
    mul_pos (by rw [tscGoalScale_def]; exact div_pos one_pos hAv1Pos) hwPos,
    mul_pos (by rw [tscGoalScale_def]; exact div_pos one_pos hAv2Pos) hwPos,
    by dsimp only [κ₂, κc]; norm_num, by dsimp only [κc, κ₁]; norm_num,
    hTapLt1, hTapLt2, hInfeas⟩

private noncomputable def ceEq93Input : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 9 / 2 | 0, 1 => 1 | 0, 2 => 4 | 0, 3 => 5 | 0, 4 => 6 | 0, 5 => 7
    | 1, 0 => 9 / 2 | 1, 1 => 3 | 1, 2 => 5 / 2 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 7

private noncomputable def ceEq93Output : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 1

private noncomputable def ceEq93Matrix : DecisionMatrix (Fin 2) (Fin 1) (Fin 6) where
  input := ceEq93Input
  output := ceEq93Output
  input_pos i j := by fin_cases i <;> fin_cases j <;> simp [ceEq93Input]
  output_pos r j := by fin_cases r; fin_cases j <;> simp [ceEq93Output]

/-- Counterexample on a strictly positive `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` with
`n = 6 = 2(m+s)` and six distinct DMUs showing that at DMU `o = 0`:
- `κ₁ = 1` is the first SIC scalar of a PT dual optimal solution `(π₁, Q₁, P₁)` with `δ = 5/9 > 0`,
- at distinct SIC scalars `κ₁ = 1` and `κ₂ = 4/3`, a common Step-I primal optimal basis `(v, u, w)`
  with `w = -1/3 ≠ 0` pairs with distinct dual optima `π₁ ≠ π₂` and `(Q₁, P₁) ≠ (Q₂, P₂)`,
- because `P₁ = 0` and `P₂ = 0`, both adjustment shares satisfy `γ₁ = 1` and `γ₂ = 1`, and
- Step-II normalization produces optimal Step-II primal solutions at `κ₁` and `κ₂` with identical
  goal prices `t₁ = t₂`, identical multipliers `(t₁ • v, t₁ • u) = (t₂ • v, t₂ • u)`, and identical
  scalar prices `t₁ * w = t₂ * w`. -/
theorem exists_eq93_stepII_primal_equal_counterexample :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (o : Fin 6)
      (κ₁ κ₂ : ℝ) (v : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : ℝ)
      (π₁ π₂ : Fin 6 → ℝ) (Q₁ Q₂ : Fin 2 → ℝ) (P₁ P₂ : Fin 1 → ℝ),
      IsPTDualOptimal D o 1 π₁ Q₁ P₁ ∧ κ₁ = firstSICScalar π₁ ∧
      κ₁ ≠ κ₂ ∧ w ≠ 0 ∧ 0 < tapObj 1 Q₂ P₂ ∧ tapObj 1 Q₂ P₂ < tapObj 1 Q₁ P₁ ∧
      IsTScPrimalOptimal D o κ₁ 1 v u w ∧ IsTScDualOptimal D o κ₁ 1 π₁ Q₁ P₁ ∧
      IsTScPrimalOptimal D o κ₂ 1 v u w ∧ IsTScDualOptimal D o κ₂ 1 π₂ Q₂ P₂ ∧
      π₁ ≠ π₂ ∧ (Q₁, P₁) ≠ (Q₂, P₂) ∧
      let γ₁ := tapInputShare Q₁ P₁
      let γ₂ := tapInputShare Q₂ P₂
      let t₁ := tscGoalScale D o κ₁ v γ₁ w
      let t₂ := tscGoalScale D o κ₂ v γ₂ w
      0 < avInput D v γ₁ (κ₁ * w) o ∧ 0 < avInput D v γ₂ (κ₂ * w) o ∧
      IsTScPrimalOptimal D o κ₁ t₁ (t₁ • v) (t₁ • u) (t₁ * w) ∧
      IsTScPrimalOptimal D o κ₂ t₂ (t₂ • v) (t₂ • u) (t₂ * w) ∧
      t₁ = t₂ ∧ (t₁ • v, t₁ • u) = (t₂ • v, t₂ • u) ∧ t₁ * w = t₂ * w := by
  let κ₁ : ℝ := 1; let κ₂ : ℝ := 4 / 3
  let vPT : Fin 2 → ℝ := ![2 / 9, 2 / 9]; let uPT : Fin 1 → ℝ := ![13 / 18]
  let v : Fin 2 → ℝ := ![2 / 9, 2 / 9]; let u : Fin 1 → ℝ := ![5 / 9]; let w : ℝ := -1 / 3
  let π₁ : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]; let Q₁ : Fin 2 → ℝ := ![1 / 9, 4 / 9]
  let P₁ : Fin 1 → ℝ := ![0]
  let π₂ : Fin 6 → ℝ := ![0, 2 / 3, 2 / 3, 0, 0, 0]; let Q₂ : Fin 2 → ℝ := ![7 / 27, 5 / 27]
  let P₂ : Fin 1 → ℝ := ![0]
  have hPPT : IsPTPrimalFeasible ceEq93Matrix 0 1 vPT uPT := isPTPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def,
        Fin.sum_univ_succ, ceEq93Matrix, ceEq93Input, ceEq93Output, vPT, uPT] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ceEq93Matrix, ceEq93Input, vPT],
     fun r ↦ by fin_cases r; simp [ceEq93Matrix, ceEq93Output, uPT]; norm_num⟩
  have hD1PT : IsPTDualFeasible ceEq93Matrix 0 π₁ Q₁ P₁ := isPTDualFeasible_iff.mpr
    ⟨fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_succ, ceEq93Matrix, ceEq93Input, π₁, Q₁] <;> norm_num,
     fun r ↦ by
      fin_cases r; simp [Fin.sum_univ_succ, ceEq93Matrix, ceEq93Output, π₁, P₁],
     fun j ↦ by fin_cases j <;> simp [π₁], fun i ↦ by fin_cases i <;> simp [Q₁]; norm_num,
     fun r ↦ by fin_cases r; simp [P₁]⟩
  have hPTEq : tapObj 1 Q₁ P₁ = ptVirtualGap ceEq93Matrix vPT uPT 0 := by
    simp [tapObj_def, ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceEq93Matrix, ceEq93Input, ceEq93Output, Q₁, P₁, vPT, uPT]; norm_num
  have hD1PTopt : IsPTDualOptimal ceEq93Matrix 0 1 π₁ Q₁ P₁ :=
    pt_dualOptimal_of_eq hD1PT hPPT hPTEq
  have hκ1Eq : κ₁ = firstSICScalar π₁ := by simp [firstSICScalar_def, Fin.sum_univ_succ, π₁, κ₁]
  have hPTS : IsTScPrimalFeasible ceEq93Matrix 0 1 v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def,
        Fin.sum_univ_succ, ceEq93Matrix, ceEq93Input, ceEq93Output, v, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ceEq93Matrix, ceEq93Input, v],
     fun r ↦ by fin_cases r; simp [ceEq93Matrix, ceEq93Output, u]; norm_num⟩
  have hD1 : IsTScDualFeasible ceEq93Matrix 0 κ₁ π₁ Q₁ P₁ :=
    isTScDualFeasible_iff.mpr ⟨hD1PT, by simp [Fin.sum_univ_succ, π₁, κ₁]⟩
  have hD2 : IsTScDualFeasible ceEq93Matrix 0 κ₂ π₂ Q₂ P₂ := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by
        fin_cases i <;> simp [Fin.sum_univ_succ, ceEq93Matrix, ceEq93Input, π₂, Q₂] <;> norm_num,
       fun r ↦ by
        fin_cases r; simp [Fin.sum_univ_succ, ceEq93Matrix, ceEq93Output, π₂, P₂]; norm_num,
       fun j ↦ by fin_cases j <;> simp [π₂] <;> norm_num,
       fun i ↦ by fin_cases i <;> simp [Q₂] <;> norm_num,
       fun r ↦ by fin_cases r; simp [P₂]⟩, by simp [Fin.sum_univ_succ, π₂, κ₂]; norm_num⟩
  have hEq1 : tscObj ceEq93Matrix 0 κ₁ v u w = tapObj 1 Q₁ P₁ := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceEq93Matrix, ceEq93Input, ceEq93Output, v, u, w, κ₁, Q₁, P₁]; norm_num
  have hEq2 : tscObj ceEq93Matrix 0 κ₂ v u w = tapObj 1 Q₂ P₂ := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ceEq93Matrix, ceEq93Input, ceEq93Output, v, u, w, κ₂, Q₂, P₂]; norm_num
  have hP1Opt : IsTScPrimalOptimal ceEq93Matrix 0 κ₁ 1 v u w :=
    tsc_primalOptimal_of_eq hPTS hD1 hEq1
  have hP2Opt : IsTScPrimalOptimal ceEq93Matrix 0 κ₂ 1 v u w :=
    tsc_primalOptimal_of_eq hPTS hD2 hEq2
  have hD1Opt : IsTScDualOptimal ceEq93Matrix 0 κ₁ 1 π₁ Q₁ P₁ :=
    tsc_dualOptimal_of_eq hPTS hD1 hEq1
  have hD2Opt : IsTScDualOptimal ceEq93Matrix 0 κ₂ 1 π₂ Q₂ P₂ :=
    tsc_dualOptimal_of_eq hPTS hD2 hEq2
  obtain ⟨-, -, hPiNe, hQPNe, -⟩ := tsc_same_basis_solutions (by dsimp only [κ₁, κ₂]; norm_num)
    (by dsimp only [w]; norm_num) hP1Opt hP2Opt hD1Opt hD2Opt
  have hγ1 : tapInputShare Q₁ P₁ = 1 := by
    simp [tapInputShare_def, Fin.sum_univ_succ, Q₁, P₁]; norm_num
  have hγ2 : tapInputShare Q₂ P₂ = 1 := by
    simp [tapInputShare_def, Fin.sum_univ_succ, Q₂, P₂]; norm_num
  have hPvIn : pvInput ceEq93Matrix v 0 = 2 := by
    simp [pvInput_def, Fin.sum_univ_succ, ceEq93Matrix, ceEq93Input, v]; norm_num
  have hAv1Eq : avInput ceEq93Matrix v (tapInputShare Q₁ P₁) (κ₁ * w) 0 = 2 := by
    rw [avInput_def, hPvIn, hγ1]; ring
  have hAv2Eq : avInput ceEq93Matrix v (tapInputShare Q₂ P₂) (κ₂ * w) 0 = 2 := by
    rw [avInput_def, hPvIn, hγ2]; ring
  have hAv1Pos : 0 < avInput ceEq93Matrix v (tapInputShare Q₁ P₁) (κ₁ * w) 0 := by linarith
  have hAv2Pos : 0 < avInput ceEq93Matrix v (tapInputShare Q₂ P₂) (κ₂ * w) 0 := by linarith
  obtain ⟨_, hOptII1, -⟩ := tsc_stepII_primalOptimal
    (tapInputShare_nonneg hD1.ptFeasible.q_nonneg hD1.ptFeasible.p_nonneg)
    (tapInputShare_le_one hD1.ptFeasible.q_nonneg hD1.ptFeasible.p_nonneg) hP1Opt hD1
  obtain ⟨_, hOptII2, -⟩ := tsc_stepII_primalOptimal
    (tapInputShare_nonneg hD2.ptFeasible.q_nonneg hD2.ptFeasible.p_nonneg)
    (tapInputShare_le_one hD2.ptFeasible.q_nonneg hD2.ptFeasible.p_nonneg) hP2Opt hD2
  have htEq : tscGoalScale ceEq93Matrix 0 κ₁ v (tapInputShare Q₁ P₁) w =
      tscGoalScale ceEq93Matrix 0 κ₂ v (tapInputShare Q₂ P₂) w := by
    rw [tscGoalScale_def, tscGoalScale_def, hAv1Eq, hAv2Eq]
  refine ⟨ceEq93Matrix, 0, κ₁, κ₂, v, u, w, π₁, π₂, Q₁, Q₂, P₁, P₂,
    hD1PTopt, hκ1Eq, by dsimp only [κ₁, κ₂]; norm_num, by dsimp only [w]; norm_num,
    by simp [tapObj_def, Fin.sum_univ_succ, Q₂, P₂]; norm_num,
    by simp [tapObj_def, Fin.sum_univ_succ, Q₁, P₁, Q₂, P₂]; norm_num,
    hP1Opt, hD1Opt, hP2Opt, hD2Opt, hPiNe, hQPNe,
    hAv1Pos, hAv2Pos, hOptII1, hOptII2, htEq, by rw [htEq], by rw [htEq]⟩

end Thm11Erratum

end Phase3

/-! ### 4. Phase 4: Final Scalar Selection in the Feasible Interval -/

section Phase4

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Given any two TSc-feasible SIC endpoints `κa, κb` under `[Nonempty R]` and any goal price
`0 < τ`, every choice of final SIC scalar `κz ∈ Set.uIcc κa κb` is strictly positive (`0 < κz`) and
yields primal and dual optimal `TSz` solutions `(v, u, w)` and `(π, Q, P)` with:
1. Zero duality gap `tscObj D o κz v u w = tapObj τ Q P ≥ min (tapObj τ Qa Pa) (tapObj τ Qb Pb)`,
2. Strictly positive virtual unit prices `v > 0` and `u > 0`,
3. Strictly positive, peer-realizable benchmarks `tscBenchmarkInput > 0` and
   `tscBenchmarkOutput > 0`,
4. Benchmark affected virtual scales lying on the Efficiency Equator
   `tscBenchmarkAvInput = tscBenchmarkAvOutput` for every partition share `γ`. -/
theorem phase4_final_scalar_applicable [Nonempty R] {D : DecisionMatrix I R J} {o : J}
    {κa κb κz τ : ℝ} {πa πb : J → ℝ} {Qa Qb : I → ℝ} {Pa Pb : R → ℝ}
    (hτ : 0 < τ)
    (hA : IsTScDualFeasible D o κa πa Qa Pa) (hB : IsTScDualFeasible D o κb πb Qb Pb)
    (hMem : κz ∈ Set.uIcc κa κb) :
    0 < κz ∧
      ∃ v u w π Q P,
        IsTScPrimalOptimal D o κz τ v u w ∧ IsTScDualOptimal D o κz τ π Q P ∧
        tscObj D o κz v u w = tapObj τ Q P ∧
        min (tapObj τ Qa Pa) (tapObj τ Qb Pb) ≤ tapObj τ Q P ∧
        (∀ i, 0 < v i) ∧ (∀ r, 0 < u r) ∧
        (∀ i, 0 < tscBenchmarkInput D o Q i) ∧ (∀ r, 0 < tscBenchmarkOutput D o P r) ∧
        (∀ i, tscBenchmarkInput D o Q i = ∑ j, D.input i j * π j) ∧
        (∀ r, tscBenchmarkOutput D o P r = ∑ j, D.output r j * π j) ∧
        (∀ γ, tscBenchmarkAvInput D o v Q γ (κz * w) =
          tscBenchmarkAvOutput D o u P γ (κz * w)) := by
  have hκaPos : 0 < κa := by
    have h := firstSICScalar_pos_of_ptDualFeasible hA.ptFeasible
    rwa [firstSICScalar_def, hA.sum_pi_eq] at h
  have hκbPos : 0 < κb := by
    have h := firstSICScalar_pos_of_ptDualFeasible hB.ptFeasible
    rwa [firstSICScalar_def, hB.sum_pi_eq] at h
  have hκzPos : 0 < κz := lt_of_lt_of_le (lt_min hκaPos hκbPos) (Set.mem_Icc.mp hMem).1
  obtain ⟨π0, Q0, P0, hFeas0, hMinLe⟩ := isTScDualFeasible_of_mem_uIcc (τ := τ) hA hB hMem
  obtain ⟨v, u, w, π, Q, P, hPopt, hDopt, hEq⟩ :=
    exists_tscPrimalOptimal_and_tscDualOptimal (τ := τ) ⟨π0, Q0, P0, hFeas0⟩
  obtain ⟨hvPos, huPos⟩ := tsc_price_pos hτ hPopt.feasible
  obtain ⟨hxPos, hyPos⟩ := tscBenchmark_pos hκzPos hDopt.feasible
  exact ⟨hκzPos, v, u, w, π, Q, P, hPopt, hDopt, hEq, hMinLe.trans (hDopt.le_tapObj hFeas0),
    hvPos, huPos, hxPos, hyPos, tscBenchmarkInput_eq_sum hDopt.feasible,
    tscBenchmarkOutput_eq_sum hDopt.feasible,
    tscBenchmarkAvInput_eq_tscBenchmarkAvOutput hPopt hDopt⟩

end Phase4

end Papers.arxiv_2406_06090.VirtualGapAnalysis
