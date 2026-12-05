module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu,
   and Chaoyue Zhao, "A Distributionally Robust Optimization Framework for Stochastic Assessment
   of Power System Flexibility in Economic Dispatch", arXiv:2407.14947 (v1),
   https://arxiv.org/abs/2407.14947v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14947.InnerDuality

/-!
# Stochastic Moment Duality and Exact MILP Subproblem Reformulations

Distributionally robust moment duality and exact mixed-integer linear programming subproblem
reformulations for the stochastic power system flexibility assessment model of Zhao, Fan, Ding,
Liu, and Zhao (`arXiv:2407.14947v1`, Section II-C) under standard Lean axioms:

1. **Stochastic DRO properties, dominance, and moment duality `(4)–(8)`**:
   monotonicity of `worstCaseExpectedViolation`, global dominance `detFlexOpt ≤ stoFlexOpt`,
   epigraph and minimax strong moment duality `(6) = (7) = (8)` with dual multiplier attainment,
   Lipschitz continuity in `lam`, and attainment of `stoFlexOpt` / `stoFlexOptNonneg`.
2. **Minimax substitution `(10)` and exact MILP subproblem reformulation `(11)–(12)`**:
   equivalence `(5b) ↔ (10)`, Glover binary-product lifting `liftToMilpVars`, vertex objective
   identity, exact equality and attainment of `(11)` for both dual variants, and `(5b) ↔ (12)`.

## Main declarations

- `Papers.arxiv_2407_14947.worstCaseExpectedViolation_zero`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolationNonneg_zero`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation_mono_lam`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation_mono_deltaD`,
  `Papers.arxiv_2407_14947.phi_dBar_le_worstCaseExpectedViolation`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation_le_sSup_phi`,
  `Papers.arxiv_2407_14947.IsStoFlexFeasible.anti_lam`,
  `Papers.arxiv_2407_14947.IsStoFlexFeasible.anti_deltaD`,
  `Papers.arxiv_2407_14947.IsStoFlexFeasible.mono_beta`,
  `Papers.arxiv_2407_14947.detFlexOpt_le_stoFlexOpt`,
  `Papers.arxiv_2407_14947.detFlexOptNonneg_le_stoFlexOptNonneg`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation_eq_sInf_epigraph`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation_eq_sInf_minmax`,
  `Papers.arxiv_2407_14947.exists_gamma_meanDualObj_eq_worstCaseExpectedViolation`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolationNonneg_eq_sInf_epigraph`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolationNonneg_eq_sInf_minmax`,
  `Papers.arxiv_2407_14947.exists_gamma_meanDualObj_eq_worstCaseExpectedViolationNonneg`,
  `Papers.arxiv_2407_14947.abs_worstCaseExpectedViolation_sub_le`,
  `Papers.arxiv_2407_14947.continuousOn_worstCaseExpectedViolation`,
  `Papers.arxiv_2407_14947.isGreatest_stoFlexOpt`,
  `Papers.arxiv_2407_14947.isGreatest_stoFlexOptNonneg`.
- `Papers.arxiv_2407_14947.isStoFlexFeasible_iff_exists_gamma_dualminmax`,
  `Papers.arxiv_2407_14947.isStoFlexFeasibleNonneg_iff_exists_gamma_dualminmaxLiteral`,
  `Papers.arxiv_2407_14947.liftToMilpVars`,
  `Papers.arxiv_2407_14947.milpSubproblemObj_eq_dualMasObj_vertex`,
  `Papers.arxiv_2407_14947.sSup_milpSubproblemObj_eq`,
  `Papers.arxiv_2407_14947.exists_isMilpSubproblemFeasibleEq_isGreatest`,
  `Papers.arxiv_2407_14947.sSup_milpSubproblemObj_literal_eq`,
  `Papers.arxiv_2407_14947.exists_isMilpSubproblemFeasibleLiteral_isGreatest`,
  `Papers.arxiv_2407_14947.isStoFlexFeasible_iff_exists_gamma_milp`,
  `Papers.arxiv_2407_14947.isStoFlexFeasibleNonneg_iff_exists_gamma_milpLiteral`.

## Source correspondence

- `arXiv:2407.14947v1`:
  - Section II-C: stochastic DRO monotonicity, dominance, epigraph and
    minimax strong moment duality, Lipschitz continuity, and attainment.
  - Section II-C: minimax dual
    substitution, Glover binary-product linearization, and exact MILP subproblem reformulation.

## Formalization Notes

- As documented in `Papers/arxiv_2407_14947/Defs.lean`, `(9b)` writes
  `A₁ᵀ μ + A₂ᵀ ν ≤ 0` (paired with `x ≥ 0`: `phiNonneg` / `IsDualMasFeasibleLiteral`), whereas
  `(3)` leaves `x` unconstrained (paired with `A₁ᵀ μ + A₂ᵀ ν = 0`:
  `phi` / `IsDualMasFeasibleEq`). Both pairs are proved below.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2407_14947
/-! ### 2. Stochastic DRO Properties, Dominance, and Moment Duality `(4)–(8)` -/

section StochasticMomentDuality

section Helpers

variable {B : Type*}

private lemma clamp_mem_netLoadHyperbox {dBar deltaD : B → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) (ξ : B → ℝ) :
    (fun b ↦ max (dBar b - lam * deltaD b) (min (dBar b + lam * deltaD b) (ξ b))) ∈
      netLoadHyperbox dBar deltaD lam := by
  rw [mem_netLoadHyperbox_iff]
  intro b
  have hprod : 0 ≤ lam * deltaD b := mul_nonneg hlam (hdelta b)
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clamp_le_of_mem_netLoadHyperbox {dBar deltaD : B → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hdelta : ∀ b, 0 ≤ deltaD b)
    {ξ : B → ℝ} (hξ : ξ ∈ netLoadHyperbox dBar deltaD lam₂) (b : B) :
    |ξ b - max (dBar b - lam₁ * deltaD b) (min (dBar b + lam₁ * deltaD b) (ξ b))| ≤
      |lam₂ - lam₁| * deltaD b := by
  rw [mem_netLoadHyperbox_iff] at hξ
  have hprod₁ : 0 ≤ lam₁ * deltaD b := mul_nonneg hlam₁ (hdelta b)
  have hdiff : (lam₂ - lam₁) * deltaD b ≤ |lam₂ - lam₁| * deltaD b :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (hdelta b)
  rcases lt_or_ge (dBar b + lam₁ * deltaD b) (ξ b) with hhi | hhi
  · rw [min_eq_left hhi.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    linarith [(hξ b).2]
  · rw [min_eq_right hhi]
    rcases lt_or_ge (ξ b) (dBar b - lam₁ * deltaD b) with hlo | hlo
    · rw [max_eq_left hlo.le, abs_of_nonpos (by linarith)]
      linarith [(hξ b).1]
    · rw [max_eq_right hlo, sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg _) (hdelta b)

private lemma sSup_integral_droAmbiguitySet_zero [Countable B] (φ : (B → ℝ) → ℝ)
    (dBar deltaD : B → ℝ) :
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD 0) = φ dBar := by
  rw [droAmbiguitySet_def, netLoadHyperbox_zero]
  have hdirac : Measure.dirac dBar ∈ Optimization.meanAmbiguitySet {dBar} dBar :=
    Optimization.dirac_self_mem_meanAmbiguitySet (Set.mem_singleton dBar)
  have heq : ∀ P ∈ Optimization.meanAmbiguitySet {dBar} dBar, ∫ ξ, φ ξ ∂P = φ dBar := by
    intro P hP
    have : IsProbabilityMeasure P := hP.1
    have hae : φ =ᵐ[P] fun _ ↦ φ dBar :=
      (ae_iff.mpr hP.2.1).mono fun ξ hξ ↦ congrArg φ (Set.mem_singleton_iff.mp hξ)
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine le_antisymm (csSup_le ⟨_, Measure.dirac dBar, hdirac, rfl⟩ ?_) ?_
  · rintro _ ⟨P, hP, rfl⟩; exact (heq P hP).le
  · have hbdd : BddAbove ((fun P ↦ ∫ ξ, φ ξ ∂P) '' Optimization.meanAmbiguitySet {dBar} dBar) :=
      ⟨φ dBar, Set.forall_mem_image.mpr fun P hP ↦ (heq P hP).le⟩
    exact (heq _ hdirac).symm.trans_le (le_csSup hbdd ⟨Measure.dirac dBar, hdirac, rfl⟩)

variable [Fintype B]

private lemma meanDualObj_sub_le_of_coordLip {φ : (B → ℝ) → ℝ} {L dBar deltaD : B → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hdelta : ∀ b, 0 ≤ deltaD b)
    (hL0 : ∀ b, 0 ≤ L b) (hLip : ∀ ξ η, |φ ξ - φ η| ≤ ∑ b, L b * |ξ b - η b|)
    (hbdd₁ : ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam₁ • deltaD), φ ξ ≤ C) (γ : B → ℝ) :
    Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam₂) dBar φ γ -
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam₁) dBar φ γ ≤
      (∑ b, (L b + |γ b|) * deltaD b) * |lam₂ - lam₁| := by
  rw [Optimization.meanDualObj_apply, Optimization.meanDualObj_apply]
  have hbddDual₁ : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam₁) := by
    rw [netLoadHyperbox_eq_symBox]; exact Optimization.bddAbove_sub_dotProduct_symBox hbdd₁ γ
  suffices hsSup : sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam₂) ≤
      sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam₁) +
        (∑ b, (L b + |γ b|) * deltaD b) * |lam₂ - lam₁| by linarith
  refine csSup_le ⟨_, dBar, center_mem_netLoadHyperbox hlam₂ hdelta, rfl⟩ ?_
  rintro _ ⟨ξ₂, hξ₂, rfl⟩
  let ξ₁ : B → ℝ := fun b ↦
    max (dBar b - lam₁ * deltaD b) (min (dBar b + lam₁ * deltaD b) (ξ₂ b))
  have hle₁ := le_csSup hbddDual₁ ⟨ξ₁, clamp_mem_netLoadHyperbox hlam₁ hdelta ξ₂, rfl⟩
  have hdot : -(ξ₂ ⬝ᵥ γ) + ξ₁ ⬝ᵥ γ ≤ ∑ b, |γ b| * |ξ₂ b - ξ₁ b| := by
    have heq : -(ξ₂ ⬝ᵥ γ) + ξ₁ ⬝ᵥ γ = ∑ b, -(γ b * (ξ₂ b - ξ₁ b)) := by
      simp only [dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact Finset.sum_le_sum fun b _ ↦ (neg_le_abs _).trans_eq (abs_mul _ _)
  have hstep : (φ ξ₂ - ξ₂ ⬝ᵥ γ) - (φ ξ₁ - ξ₁ ⬝ᵥ γ) ≤
      (∑ b, (L b + |γ b|) * deltaD b) * |lam₂ - lam₁| := by
    calc (φ ξ₂ - ξ₂ ⬝ᵥ γ) - (φ ξ₁ - ξ₁ ⬝ᵥ γ) = (φ ξ₂ - φ ξ₁) + (-(ξ₂ ⬝ᵥ γ) + ξ₁ ⬝ᵥ γ) := by ring
      _ ≤ (∑ b, L b * |ξ₂ b - ξ₁ b|) + ∑ b, |γ b| * |ξ₂ b - ξ₁ b| :=
          add_le_add ((le_abs_self _).trans (hLip ξ₂ ξ₁)) hdot
      _ = ∑ b, (L b + |γ b|) * |ξ₂ b - ξ₁ b| := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (add_mul _ _ _).symm
      _ ≤ ∑ b, (L b + |γ b|) * (|lam₂ - lam₁| * deltaD b) := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (abs_sub_clamp_le_of_mem_netLoadHyperbox hlam₁ hdelta hξ₂ b)
            (add_nonneg (hL0 b) (abs_nonneg _))
      _ = (∑ b, (L b + |γ b|) * deltaD b) * |lam₂ - lam₁| := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma worstCase_oneSided_lip {φ : (B → ℝ) → ℝ} {L dBar deltaD : B → ℝ} {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hdelta : ∀ b, 0 ≤ deltaD b)
    (hL0 : ∀ b, 0 ≤ L b) (hLip : ∀ ξ η, |φ ξ - φ η| ≤ ∑ b, L b * |ξ b - η b|)
    (hf : ∀ lam, ∀ P ∈ droAmbiguitySet dBar deltaD lam, Integrable φ P)
    (hbdd : ∀ lam, ∃ C, ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, φ ξ ≤ C) :
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD lam₂) -
      sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD lam₁) ≤
      (∑ b, (L b + ∑ b', L b') * deltaD b) * |lam₂ - lam₁| := by
  let K : ℝ := ∑ b', L b'
  have hK : 0 ≤ K := Finset.sum_nonneg fun b' _ ↦ hL0 b'
  have hbdd_sym (lam : ℝ) : ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), φ ξ ≤ C :=
    let ⟨C, hC⟩ := hbdd lam; ⟨C, fun ξ hξ ↦ hC ξ (by rwa [netLoadHyperbox_eq_symBox])⟩
  obtain ⟨γ₁, hγ₁K, hγ₁Eq⟩ := Optimization.exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox
    (dBar := dBar) (r := lam₁ • deltaD) (L := L) (φ := φ) (K := K)
    (fun b ↦ mul_nonneg hlam₁ (hdelta b))
    (fun P hP ↦ hf lam₁ P (by rwa [droAmbiguitySet_def, netLoadHyperbox_eq_symBox]))
    (fun ξ _ η _ ↦ hLip ξ η) (hbdd_sym lam₁)
    (fun b ↦ Finset.single_le_sum (fun b' _ ↦ hL0 b') (Finset.mem_univ b)) hK
  rw [← netLoadHyperbox_eq_symBox, ← droAmbiguitySet_def] at hγ₁Eq
  have hW₂_le : sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD lam₂) ≤
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam₂) dBar φ γ₁ :=
    csSup_le ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam₂ hdelta, rfl⟩
      (Set.forall_mem_image.mpr fun P hP ↦ Optimization.integral_le_meanDualObj hP (hf lam₂ P hP)
        (by rw [netLoadHyperbox_eq_symBox]
            exact Optimization.bddAbove_sub_dotProduct_symBox (hbdd_sym lam₂) γ₁))
  have hdiff := meanDualObj_sub_le_of_coordLip hlam₁ hlam₂ hdelta hL0 hLip (hbdd_sym lam₁) γ₁
  have hcoef : (∑ b, (L b + |γ₁ b|) * deltaD b) * |lam₂ - lam₁| ≤
      (∑ b, (L b + K) * deltaD b) * |lam₂ - lam₁| := mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
      (add_le_add_right (abs_le.mpr (hγ₁K b)) (L b)) (hdelta b)) (abs_nonneg _)
  linarith

private lemma continuousOn_Ici_of_lip {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ C * |x - y|) :
    ContinuousOn f (Set.Ici 0) := fun x₀ hx₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦
  ⟨ε / (C + 1), div_pos hε (by linarith), fun x hx hdist ↦ by
    rw [Real.dist_eq] at hdist ⊢
    calc |f x - f x₀| ≤ C * |x - x₀| := hLip hx hx₀
      _ ≤ (C + 1) * |x - x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)⟩

private lemma isGreatest_sublevel_Icc_of_lip {f : ℝ → ℝ} {beta C : ℝ} (hC : 0 ≤ C)
    (hf0 : f 0 ≤ beta)
    (hLip : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ C * |x - y|) :
    IsGreatest {lam : ℝ | lam ∈ Set.Icc (0 : ℝ) 1 ∧ f lam ≤ beta}
      (sSup {lam : ℝ | lam ∈ Set.Icc (0 : ℝ) 1 ∧ f lam ≤ beta}) := by
  let S := {lam : ℝ | lam ∈ Set.Icc (0 : ℝ) 1 ∧ f lam ≤ beta}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hf0⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  have hsup : sSup S ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0, csSup_le hne fun _ h ↦ h.1.2⟩
  refine ⟨⟨hsup, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, fun _ h ↦ le_csSup hbdd h⟩
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨lam, hlamS, hlam_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hδ)
  have hdiff := (le_abs_self _).trans (hLip hsup.1 hlamS.1.1)
  have hCδ : C * |sSup S - lam| ≤ ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd hlamS))]
    calc C * (sSup S - lam) ≤ C * δ := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ ε (by linarith)
  linarith [hlamS.2]

end Helpers

private lemma bddAbove_integral_droAmbiguitySet {B : Type*} {φ : (B → ℝ) → ℝ}
    (dBar deltaD : B → ℝ) (lam : ℝ)
    (hint : ∀ P ∈ Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar,
      Integrable φ P)
    (hbdd : BddAbove (φ '' netLoadHyperbox dBar deltaD lam)) :
    BddAbove ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD lam) :=
  ⟨sSup (φ '' netLoadHyperbox dBar deltaD lam), Set.forall_mem_image.mpr fun P hP ↦
    Optimization.integral_le_sSup_of_mem_meanAmbiguitySet hP (hint P hP) hbdd⟩

section DroMain

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

/-- At `lam = 0`, `worstCaseExpectedViolation` collapses to `phi M dBar`. -/
@[simp] theorem worstCaseExpectedViolation_zero (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) : worstCaseExpectedViolation M dBar deltaD 0 = phi M dBar :=
  sSup_integral_droAmbiguitySet_zero (phi M) dBar deltaD

/-- At `lam = 0`, `worstCaseExpectedViolationNonneg` collapses to `phiNonneg M dBar`. -/
@[simp] theorem worstCaseExpectedViolationNonneg_zero (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) : worstCaseExpectedViolationNonneg M dBar deltaD 0 = phiNonneg M dBar :=
  sSup_integral_droAmbiguitySet_zero (phiNonneg M) dBar deltaD

/-- Monotonicity of `worstCaseExpectedViolation` in `lam` when `0 ≤ lam₁` and `0 ≤ deltaD`. -/
theorem worstCaseExpectedViolation_mono_lam (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolation M dBar deltaD lam₁ ≤
      worstCaseExpectedViolation M dBar deltaD lam₂ :=
  csSup_le_csSup (bddAbove_integral_droAmbiguitySet dBar deltaD lam₂
      (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M hP)
      (bddAbove_phi_netLoadHyperbox M dBar deltaD lam₂))
    ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam₁ hdelta, rfl⟩
    (Set.image_mono (Optimization.meanAmbiguitySet_mono_support
      (netLoadHyperbox_mono_lam hlam hdelta)))

/-- Monotonicity of `worstCaseExpectedViolation` in `deltaD` when `0 ≤ lam`. -/
theorem worstCaseExpectedViolation_mono_deltaD (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD₁ deltaD₂ : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdelta₁ : ∀ b, 0 ≤ deltaD₁ b) (hdelta : ∀ b, deltaD₁ b ≤ deltaD₂ b) :
    worstCaseExpectedViolation M dBar deltaD₁ lam ≤
      worstCaseExpectedViolation M dBar deltaD₂ lam :=
  csSup_le_csSup (bddAbove_integral_droAmbiguitySet dBar deltaD₂ lam
      (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M hP)
      (bddAbove_phi_netLoadHyperbox M dBar deltaD₂ lam))
    ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam hdelta₁, rfl⟩
    (Set.image_mono (Optimization.meanAmbiguitySet_mono_support
      (netLoadHyperbox_mono_deltaD hlam hdelta)))

/-- Lower bound `phi M dBar ≤ worstCaseExpectedViolation M dBar deltaD lam`. -/
theorem phi_dBar_le_worstCaseExpectedViolation (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    phi M dBar ≤ worstCaseExpectedViolation M dBar deltaD lam := by
  have hle := worstCaseExpectedViolation_mono_lam M dBar le_rfl hlam hdelta
  rwa [worstCaseExpectedViolation_zero] at hle

/-- Deterministic upper bound `worstCaseExpectedViolation M dBar deltaD lam ≤ sSup (phi M '' U(λ))`.
-/
theorem worstCaseExpectedViolation_le_sSup_phi (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolation M dBar deltaD lam ≤
      sSup (phi M '' netLoadHyperbox dBar deltaD lam) :=
  csSup_le ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam hdelta, rfl⟩
    (Set.forall_mem_image.mpr fun _ hP ↦ Optimization.integral_le_sSup_of_mem_meanAmbiguitySet hP
      (integrable_phi_of_mem_meanAmbiguitySet M hP)
      (bddAbove_phi_netLoadHyperbox M dBar deltaD lam))

/-- Deterministic upper bound for `worstCaseExpectedViolationNonneg`. -/
theorem worstCaseExpectedViolationNonneg_le_sSup_phiNonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolationNonneg M dBar deltaD lam ≤
      sSup (phiNonneg M '' netLoadHyperbox dBar deltaD lam) :=
  csSup_le ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam hdelta, rfl⟩
    (Set.forall_mem_image.mpr fun _ hP ↦ Optimization.integral_le_sSup_of_mem_meanAmbiguitySet hP
      (integrable_phiNonneg_of_mem_meanAmbiguitySet M hP)
      (bddAbove_phiNonneg_netLoadHyperbox M dBar deltaD lam))

/-- Antitonicity of `IsStoFlexFeasible` in `lam` on `[0, lam₂]`. -/
theorem IsStoFlexFeasible.anti_lam {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam₁ lam₂ : ℝ} (hlam₀ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) (h₂ : IsStoFlexFeasible M dBar deltaD beta lam₂) :
    IsStoFlexFeasible M dBar deltaD beta lam₁ :=
  ⟨⟨hlam₀, hlam.trans h₂.1.2⟩,
    (worstCaseExpectedViolation_mono_lam M dBar hlam₀ hlam hdelta).trans h₂.2⟩

/-- Antitonicity of `IsStoFlexFeasible` in `deltaD`. -/
theorem IsStoFlexFeasible.anti_deltaD {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD₁ deltaD₂ : B → ℝ} {beta lam : ℝ} (hdelta₁ : ∀ b, 0 ≤ deltaD₁ b)
    (hdelta : ∀ b, deltaD₁ b ≤ deltaD₂ b) (h₂ : IsStoFlexFeasible M dBar deltaD₂ beta lam) :
    IsStoFlexFeasible M dBar deltaD₁ beta lam :=
  ⟨h₂.1, (worstCaseExpectedViolation_mono_deltaD M dBar h₂.1.1 hdelta₁ hdelta).trans h₂.2⟩

/-- Monotonicity of `IsStoFlexFeasible` in the violation tolerance `beta`. -/
theorem IsStoFlexFeasible.mono_beta {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta₁ beta₂ lam : ℝ} (hbeta : beta₁ ≤ beta₂)
    (h₁ : IsStoFlexFeasible M dBar deltaD beta₁ lam) :
    IsStoFlexFeasible M dBar deltaD beta₂ lam := ⟨h₁.1, h₁.2.trans hbeta⟩

/-- When `0 ≤ beta`, sign-constrained deterministic feasibility implies stochastic feasibility. -/
theorem IsDetFlexFeasibleNonneg.isStoFlexFeasibleNonneg {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b)
    (hbeta : 0 ≤ beta) (hdet : IsDetFlexFeasibleNonneg M dBar deltaD lam) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam :=
  ⟨hdet.1, ((worstCaseExpectedViolationNonneg_le_sSup_phiNonneg M dBar hdet.1.1 hdelta).trans
    hdet.2).trans hbeta⟩

/-- **Global DRO dominance over deterministic flexibility (from nonemptiness)**. -/
theorem detFlexOpt_le_stoFlexOpt_of_nonempty {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta : ℝ} (hbeta : 0 ≤ beta) (hdelta : ∀ b, 0 ≤ deltaD b)
    (hne : {lam : ℝ | IsDetFlexFeasible M dBar deltaD lam}.Nonempty) :
    detFlexOpt M dBar deltaD ≤ stoFlexOpt M dBar deltaD beta :=
  csSup_le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hne fun _ h ↦ h.isStoFlexFeasible hdelta hbeta

/-- **Global DRO dominance over deterministic flexibility**: `detFlexOpt ≤ stoFlexOpt`. -/
theorem detFlexOpt_le_stoFlexOpt {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta : ℝ} (hbeta : 0 ≤ beta) (hdBar : phi M dBar = 0)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    detFlexOpt M dBar deltaD ≤ stoFlexOpt M dBar deltaD beta :=
  detFlexOpt_le_stoFlexOpt_of_nonempty hbeta hdelta
    ⟨detFlexOpt M dBar deltaD, (isGreatest_detFlexOpt hdBar hdelta).1⟩

/-- **Global DRO dominance over sign-constrained deterministic flexibility (from nonemptiness)**. -/
theorem detFlexOptNonneg_le_stoFlexOptNonneg_of_nonempty {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta : ℝ} (hbeta : 0 ≤ beta) (hdelta : ∀ b, 0 ≤ deltaD b)
    (hne : {lam : ℝ | IsDetFlexFeasibleNonneg M dBar deltaD lam}.Nonempty) :
    detFlexOptNonneg M dBar deltaD ≤ stoFlexOptNonneg M dBar deltaD beta :=
  csSup_le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hne fun _ h ↦ h.isStoFlexFeasibleNonneg hdelta hbeta

/-- **Global DRO dominance over sign-constrained deterministic flexibility**. -/
theorem detFlexOptNonneg_le_stoFlexOptNonneg {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta : ℝ} (hbeta : 0 ≤ beta) (hdBar : phiNonneg M dBar = 0)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    detFlexOptNonneg M dBar deltaD ≤ stoFlexOptNonneg M dBar deltaD beta :=
  detFlexOptNonneg_le_stoFlexOptNonneg_of_nonempty hbeta hdelta
    ⟨detFlexOptNonneg M dBar deltaD, (isGreatest_detFlexOptNonneg hdBar hdelta).1⟩

private lemma symBox_phi_bounded (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), phi M ξ ≤ C :=
  ⟨phi M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|,
    fun _ hξ ↦ phi_le_of_mem_netLoadHyperbox M (by rwa [netLoadHyperbox_eq_symBox])⟩

private lemma symBox_phiNonneg_bounded (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), phiNonneg M ξ ≤ C :=
  ⟨phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|,
    fun _ hξ ↦ phiNonneg_le_of_mem_netLoadHyperbox M (by rwa [netLoadHyperbox_eq_symBox])⟩

/-- **Moment strong duality `(6) = (7)` (epigraph form)** for `worstCaseExpectedViolation`. -/
theorem worstCaseExpectedViolation_eq_sInf_epigraph (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolation M dBar deltaD lam =
      sInf ((fun p : ℝ × (B → ℝ) ↦ p.1 + dBar ⬝ᵥ p.2) ''
        {p | Optimization.IsMeanDualEpigraphFeasible
          (netLoadHyperbox dBar deltaD lam) (phi M) p.1 p.2}) := by
  rw [worstCaseExpectedViolation_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact (Optimization.sInf_epigraph_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phi_bounded M dBar deltaD lam)).symm

/-- **Moment strong duality `(6) = (8)` (minimax form)** for `worstCaseExpectedViolation`. -/
theorem worstCaseExpectedViolation_eq_sInf_minmax (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolation M dBar deltaD lam =
      sInf (Set.range (Optimization.meanDualObj
        (netLoadHyperbox dBar deltaD lam) dBar (phi M))) := by
  rw [worstCaseExpectedViolation_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact (Optimization.sInf_meanDualObj_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phi_bounded M dBar deltaD lam)).symm

/-- **Dual multiplier attainment for `(8)` (`phi`)**. -/
theorem exists_gamma_meanDualObj_eq_worstCaseExpectedViolation (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ γ : B → ℝ, Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phi M) γ =
      worstCaseExpectedViolation M dBar deltaD lam := by
  rw [worstCaseExpectedViolation_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact Optimization.exists_meanDualObj_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phi_bounded M dBar deltaD lam)

/-- **Moment strong duality `(6) = (7)` (epigraph form)** for `worstCaseExpectedViolationNonneg`. -/
theorem worstCaseExpectedViolationNonneg_eq_sInf_epigraph (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolationNonneg M dBar deltaD lam =
      sInf ((fun p : ℝ × (B → ℝ) ↦ p.1 + dBar ⬝ᵥ p.2) ''
        {p | Optimization.IsMeanDualEpigraphFeasible
          (netLoadHyperbox dBar deltaD lam) (phiNonneg M) p.1 p.2}) := by
  rw [worstCaseExpectedViolationNonneg_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact (Optimization.sInf_epigraph_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phiNonneg_bounded M dBar deltaD lam)).symm

/-- **Moment strong duality `(6) = (8)` (minimax form)** for `worstCaseExpectedViolationNonneg`. -/
theorem worstCaseExpectedViolationNonneg_eq_sInf_minmax (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolationNonneg M dBar deltaD lam =
      sInf (Set.range (Optimization.meanDualObj
        (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M))) := by
  rw [worstCaseExpectedViolationNonneg_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact (Optimization.sInf_meanDualObj_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phiNonneg_bounded M dBar deltaD lam)).symm

/-- **Dual multiplier attainment for `(8)` (`phiNonneg`)**. -/
theorem exists_gamma_meanDualObj_eq_worstCaseExpectedViolationNonneg
    (M : ConstraintMatrices B Kx M₁ M₂) (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ γ : B → ℝ,
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M) γ =
        worstCaseExpectedViolationNonneg M dBar deltaD lam := by
  rw [worstCaseExpectedViolationNonneg_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact Optimization.exists_meanDualObj_eq_sSup_integral_symBox (r := lam • deltaD)
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M (by rwa [netLoadHyperbox_eq_symBox]))
    (symBox_phiNonneg_bounded M dBar deltaD lam)

/-- **Global Lipschitz continuity of `worstCaseExpectedViolation` on `[0, ∞)`**. -/
theorem abs_worstCaseExpectedViolation_sub_le (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    |worstCaseExpectedViolation M dBar deltaD lam₁ -
        worstCaseExpectedViolation M dBar deltaD lam₂| ≤
      (∑ b, (coordLipBound M b + ∑ b', coordLipBound M b') * deltaD b) * |lam₁ - lam₂| := by
  rw [worstCaseExpectedViolation_def, worstCaseExpectedViolation_def]
  have hbdd (lam : ℝ) : ∃ C, ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, phi M ξ ≤ C :=
    ⟨_, fun _ hξ ↦ phi_le_of_mem_netLoadHyperbox M hξ⟩
  have h1 := worstCase_oneSided_lip hlam₂ hlam₁ hdelta (coordLipBound_nonneg M) (abs_phi_sub_le M)
    (fun _ _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M hP) hbdd
  have h2 := worstCase_oneSided_lip hlam₁ hlam₂ hdelta (coordLipBound_nonneg M) (abs_phi_sub_le M)
    (fun _ _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M hP) hbdd
  rw [abs_sub_comm lam₂ lam₁] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Global Lipschitz continuity of `worstCaseExpectedViolationNonneg` on `[0, ∞)`**. -/
theorem abs_worstCaseExpectedViolationNonneg_sub_le (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    |worstCaseExpectedViolationNonneg M dBar deltaD lam₁ -
        worstCaseExpectedViolationNonneg M dBar deltaD lam₂| ≤
      (∑ b, (coordLipBound M b + ∑ b', coordLipBound M b') * deltaD b) * |lam₁ - lam₂| := by
  rw [worstCaseExpectedViolationNonneg_def, worstCaseExpectedViolationNonneg_def]
  have hbdd (lam : ℝ) : ∃ C, ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, phiNonneg M ξ ≤ C :=
    ⟨_, fun _ hξ ↦ phiNonneg_le_of_mem_netLoadHyperbox M hξ⟩
  have h1 := worstCase_oneSided_lip hlam₂ hlam₁ hdelta (coordLipBound_nonneg M)
    (abs_phiNonneg_sub_le M) (fun _ _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M hP) hbdd
  have h2 := worstCase_oneSided_lip hlam₁ hlam₂ hdelta (coordLipBound_nonneg M)
    (abs_phiNonneg_sub_le M) (fun _ _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M hP) hbdd
  rw [abs_sub_comm lam₂ lam₁] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

omit [Fintype Kx] in
private lemma stoLipConst_nonneg (M : ConstraintMatrices B Kx M₁ M₂)
    {deltaD : B → ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    0 ≤ ∑ b, (coordLipBound M b + ∑ b', coordLipBound M b') * deltaD b :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (add_nonneg (coordLipBound_nonneg M b)
    (Finset.sum_nonneg fun b' _ ↦ coordLipBound_nonneg M b')) (hdelta b)

/-- Continuity of `worstCaseExpectedViolation M dBar deltaD` on `Set.Ici 0`. -/
theorem continuousOn_worstCaseExpectedViolation (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    ContinuousOn (worstCaseExpectedViolation M dBar deltaD) (Set.Ici 0) :=
  continuousOn_Ici_of_lip (stoLipConst_nonneg M hdelta) fun _ _ hx hy ↦
    abs_worstCaseExpectedViolation_sub_le M dBar hx hy hdelta

/-- **Attainment of optimal stochastic flexibility `stoFlexOpt`**. -/
theorem isGreatest_stoFlexOpt {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ}
    {beta : ℝ} (hdBar : phi M dBar ≤ beta) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsGreatest {lam : ℝ | IsStoFlexFeasible M dBar deltaD beta lam}
      (stoFlexOpt M dBar deltaD beta) :=
  isGreatest_sublevel_Icc_of_lip (stoLipConst_nonneg M hdelta)
    (by rwa [worstCaseExpectedViolation_zero])
    (fun _ _ hx hy ↦ abs_worstCaseExpectedViolation_sub_le M dBar hx hy hdelta)

/-- **Attainment of optimal sign-constrained stochastic flexibility `stoFlexOptNonneg`**. -/
theorem isGreatest_stoFlexOptNonneg {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ}
    {beta : ℝ} (hdBar : phiNonneg M dBar ≤ beta) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsGreatest {lam : ℝ | IsStoFlexFeasibleNonneg M dBar deltaD beta lam}
      (stoFlexOptNonneg M dBar deltaD beta) :=
  isGreatest_sublevel_Icc_of_lip (stoLipConst_nonneg M hdelta)
    (by rwa [worstCaseExpectedViolationNonneg_zero])
    (fun _ _ hx hy ↦ abs_worstCaseExpectedViolationNonneg_sub_le M dBar hx hy hdelta)

end DroMain

end StochasticMomentDuality

/-! ### 3. Minimax Substitution `(10)` and Exact MILP Subproblem Reformulation `(11)–(12)` -/

section MilpSubproblemDuality

section LiftDefs

variable {B M₁ M₂ : Type*}

/-- Canonical lifting of binary direction vectors `(zPos, zNeg)`, inequality dual `μ`, and
nonpositive equality-dual components `(νa, νb)` into `MilpSubproblemVars` via exact products. -/
def liftToMilpVars (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    MilpSubproblemVars B M₁ M₂ where
  zPos := zPos; zNeg := zNeg; μ := μ; νa := νa; νb := νb
  μHatPos b m := zPos b * μ m; μHatNeg b m := zNeg b * μ m
  νHatAPos b m := zPos b * νa m; νHatANeg b m := zNeg b * νa m
  νHatBPos b m := zPos b * νb m; νHatBNeg b m := zNeg b * νb m

lemma liftToMilpVars_def (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    liftToMilpVars zPos zNeg μ νa νb =
      { zPos := zPos, zNeg := zNeg, μ := μ, νa := νa, νb := νb,
        μHatPos := fun b m ↦ zPos b * μ m, μHatNeg := fun b m ↦ zNeg b * μ m,
        νHatAPos := fun b m ↦ zPos b * νa m, νHatANeg := fun b m ↦ zNeg b * νa m,
        νHatBPos := fun b m ↦ zPos b * νb m, νHatBNeg := fun b m ↦ zNeg b * νb m } := rfl

@[simp] lemma liftToMilpVars_zPos (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (liftToMilpVars zPos zNeg μ νa νb).zPos = zPos := rfl
@[simp] lemma liftToMilpVars_zNeg (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (liftToMilpVars zPos zNeg μ νa νb).zNeg = zNeg := rfl
@[simp] lemma liftToMilpVars_μ (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (liftToMilpVars zPos zNeg μ νa νb).μ = μ := rfl
@[simp] lemma liftToMilpVars_ν (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (liftToMilpVars zPos zNeg μ νa νb).ν = νa - νb := rfl

/-- Exact Glover linear-constraint feasibility `(11c)–(11e)` of `liftToMilpVars`. -/
theorem isMilpLinearCons_liftToMilpVars {zPos zNeg : B → ℝ} {μ : M₁ → ℝ} {νa νb : M₂ → ℝ}
    (hz : Optimization.IsBinaryDirPair zPos zNeg)
    (hμ : ∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) (hνa : ∀ m, νa m ∈ Set.Icc (-1 : ℝ) 0)
    (hνb : ∀ m, νb m ∈ Set.Icc (-1 : ℝ) 0) :
    IsMilpLinearCons (liftToMilpVars zPos zNeg μ νa νb) := by
  rw [isMilpLinearCons_iff, liftToMilpVars_def]
  exact ⟨hμ, hνa, hνb,
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.1 b) (hμ m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.2.1 b) (hμ m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.1 b) (hνa m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.2.1 b) (hνa m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.1 b) (hνb m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hz.2.1 b) (hνb m), hz⟩

private lemma lift_ν_eq {B M₁ M₂ : Type*} (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    (liftToMilpVars zPos zNeg μ (fun m ↦ Optimization.nonposPartA (ν m))
      (fun m ↦ Optimization.nonposPartB (ν m))).ν = ν :=
  funext fun m ↦ Optimization.nonposPartA_sub_nonposPartB (ν m)

private lemma isMilpSubproblemFeasibleEq_lift {Kx : Type*} [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {zPos zNeg : B → ℝ} {μ : M₁ → ℝ} {ν : M₂ → ℝ}
    (hz : Optimization.IsBinaryDirPair zPos zNeg) (hμν : IsDualMasFeasibleEq M μ ν) :
    IsMilpSubproblemFeasibleEq M (liftToMilpVars zPos zNeg μ
      (fun m ↦ Optimization.nonposPartA (ν m)) (fun m ↦ Optimization.nonposPartB (ν m))) :=
  ⟨by simpa only [liftToMilpVars_μ, lift_ν_eq] using hμν.1,
    isMilpLinearCons_liftToMilpVars hz hμν.2.1
      (fun m ↦ Optimization.nonposPartA_mem_Icc (hμν.2.2 m))
      (fun m ↦ Optimization.nonposPartB_mem_Icc (hμν.2.2 m))⟩

private lemma isMilpSubproblemFeasibleLiteral_lift {Kx : Type*} [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {zPos zNeg : B → ℝ} {μ : M₁ → ℝ} {ν : M₂ → ℝ}
    (hz : Optimization.IsBinaryDirPair zPos zNeg) (hμν : IsDualMasFeasibleLiteral M μ ν) :
    IsMilpSubproblemFeasibleLiteral M (liftToMilpVars zPos zNeg μ
      (fun m ↦ Optimization.nonposPartA (ν m)) (fun m ↦ Optimization.nonposPartB (ν m))) :=
  ⟨by simpa only [liftToMilpVars_μ, lift_ν_eq] using hμν.1,
    isMilpLinearCons_liftToMilpVars hz hμν.2.1
      (fun m ↦ Optimization.nonposPartA_mem_Icc (hμν.2.2 m))
      (fun m ↦ Optimization.nonposPartB_mem_Icc (hμν.2.2 m))⟩

end LiftDefs

section VertexObj

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]

/-- **Exact vertex objective identity for `(11)`**: for any `v` satisfying `IsMilpLinearCons v`,
`milpSubproblemObj` equals `dualMasObj M ξ v.μ v.ν - ξ ⬝ᵥ γ` evaluated at the hyperbox vertex
`ξ = Optimization.hyperboxVertex dBar deltaD lam v.zPos v.zNeg`. -/
theorem milpSubproblemObj_eq_dualMasObj_vertex (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) {v : MilpSubproblemVars B M₁ M₂}
    (hv : IsMilpLinearCons v) :
    milpSubproblemObj M dBar deltaD lam γ v =
      dualMasObj M (Optimization.hyperboxVertex dBar deltaD lam v.zPos v.zNeg) v.μ v.ν -
        Optimization.hyperboxVertex dBar deltaD lam v.zPos v.zNeg ⬝ᵥ γ := by
  rcases hv with ⟨_, _, _, hμP, hμN, hνaP, hνaN, hνbP, hνbN, hz⟩
  let ξ := Optimization.hyperboxVertex dBar deltaD lam v.zPos v.zNeg
  have hH₁ : (M.H₁ *ᵥ ξ) ⬝ᵥ v.μ =
      ∑ b, ∑ m, (dBar b * M.H₁ m b * v.μ m + lam * deltaD b * M.H₁ m b * v.μHatPos b m -
        lam * deltaD b * M.H₁ m b * v.μHatNeg b m) := by
    calc (M.H₁ *ᵥ ξ) ⬝ᵥ v.μ = ∑ m, ∑ b, M.H₁ m b * (ξ b * v.μ m) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ b, ∑ m, M.H₁ m b * (ξ b * v.μ m) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦ by
            rw [Optimization.hyperboxVertex_mul_eq_of_isBinaryNonposProd hz b (hμP b m) (hμN b m)]
            ring
  have hH₂ : (M.H₂ *ᵥ ξ) ⬝ᵥ v.ν =
      ∑ b, ∑ m, (dBar b * M.H₂ m b * (v.νa m - v.νb m) +
        lam * deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
        lam * deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m)) := by
    calc (M.H₂ *ᵥ ξ) ⬝ᵥ v.ν = ∑ m, ∑ b, M.H₂ m b * (ξ b * v.ν m) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ b, ∑ m, M.H₂ m b * (ξ b * v.ν m) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦ by
            have hterm := Optimization.hyperboxVertex_mul_sub_eq_of_isBinaryNonposProd
              (dBar := dBar) (deltaD := deltaD) (lam := lam) hz b
              (hνaP b m) (hνaN b m) (hνbP b m) (hνbN b m) (MilpSubproblemVars.ν_apply v m)
            dsimp only [ξ]; rw [hterm]; ring
  have hγ : ξ ⬝ᵥ γ = ∑ b, (dBar b * γ b + lam * deltaD b * γ b * v.zPos b -
      lam * deltaD b * γ b * v.zNeg b) := by
    simp only [ξ, dotProduct, Optimization.hyperboxVertex_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [milpSubproblemObj_apply, dualMasObj_apply, add_dotProduct, add_dotProduct,
    ← hH₁, ← hH₂, ← hγ]; ring

private lemma dualMasObj_sub_dotProduct_affine (M : ConstraintMatrices B Kx M₁ M₂)
    (ξ γ : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    dualMasObj M ξ μ ν - ξ ⬝ᵥ γ =
      (M.h₁ ⬝ᵥ μ + M.h₂ ⬝ᵥ ν) + (M.H₁ᵀ *ᵥ μ + M.H₂ᵀ *ᵥ ν - γ) ⬝ᵥ ξ := by
  have h1 : (M.H₁ *ᵥ ξ) ⬝ᵥ μ = (M.H₁ᵀ *ᵥ μ) ⬝ᵥ ξ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (M.H₂ *ᵥ ξ) ⬝ᵥ ν = (M.H₂ᵀ *ᵥ ν) ⬝ᵥ ξ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [dualMasObj_apply, add_dotProduct, add_dotProduct, h1, h2, sub_dotProduct, add_dotProduct,
    dotProduct_comm ξ γ]; ring

private lemma sSup_dualminmax_eq_helper {φ : (B → ℝ) → ℝ}
    {DualFeas : (M₁ → ℝ) → (M₂ → ℝ) → Prop} {dBar deltaD : B → ℝ} {lam : ℝ}
    (M : ConstraintMatrices B Kx M₁ M₂) (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) (h0 : DualFeas 0 0)
    (hweak : ∀ ξ {μ ν}, DualFeas μ ν → dualMasObj M ξ μ ν ≤ φ ξ)
    (hstrong : ∀ ξ, ∃ μ ν, DualFeas μ ν ∧ dualMasObj M ξ μ ν = φ ξ)
    (hbddφ : ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), φ ξ ≤ C) :
    sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) =
      sSup ((fun q : (B → ℝ) × (M₁ → ℝ) × (M₂ → ℝ) ↦ dualMasObj M q.1 q.2.1 q.2.2 - q.1 ⬝ᵥ γ) ''
        {q | q.1 ∈ netLoadHyperbox dBar deltaD lam ∧ DualFeas q.2.1 q.2.2}) := by
  let U := netLoadHyperbox dBar deltaD lam
  let Q := {q : (B → ℝ) × (M₁ → ℝ) × (M₂ → ℝ) | q.1 ∈ U ∧ DualFeas q.2.1 q.2.2}
  have hd : dBar ∈ U := center_mem_netLoadHyperbox hlam hdelta
  have hbddL : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' U) := by
    change BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam)
    rw [netLoadHyperbox_eq_symBox]; exact Optimization.bddAbove_sub_dotProduct_symBox hbddφ γ
  have hle_L : ∀ q ∈ Q, dualMasObj M q.1 q.2.1 q.2.2 - q.1 ⬝ᵥ γ ≤
      sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' U) := fun q hq ↦
    (sub_le_sub_right (hweak q.1 hq.2) _).trans (le_csSup hbddL ⟨q.1, hq.1, rfl⟩)
  have hbddR : BddAbove ((fun q : (B → ℝ) × (M₁ → ℝ) × (M₂ → ℝ) ↦
      dualMasObj M q.1 q.2.1 q.2.2 - q.1 ⬝ᵥ γ) '' Q) :=
    ⟨sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' U), Set.forall_mem_image.mpr hle_L⟩
  refine le_antisymm (csSup_le ⟨_, dBar, hd, rfl⟩ ?_)
    (csSup_le ⟨_, (dBar, 0, 0), ⟨hd, h0⟩, rfl⟩ (Set.forall_mem_image.mpr hle_L))
  rintro _ ⟨ξ, hξ, rfl⟩; dsimp only
  obtain ⟨μ, ν, hμν, hEq⟩ := hstrong ξ
  rw [← hEq]; exact le_csSup hbddR ⟨(ξ, μ, ν), ⟨hξ, hμν⟩, rfl⟩

private lemma exists_milp_isGreatest_and_eq_helper
    {φ : (B → ℝ) → ℝ} {DualFeas : (M₁ → ℝ) → (M₂ → ℝ) → Prop}
    {MilpFeas : MilpSubproblemVars B M₁ M₂ → Prop}
    (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) (hcont : Continuous φ)
    (hweak : ∀ ξ {μ ν}, DualFeas μ ν → dualMasObj M ξ μ ν ≤ φ ξ)
    (hstrong : ∀ ξ, ∃ μ ν, DualFeas μ ν ∧ dualMasObj M ξ μ ν = φ ξ)
    (hproj : ∀ {v}, MilpFeas v → IsMilpLinearCons v ∧ DualFeas v.μ v.ν)
    (hlift : ∀ {zPos zNeg μ ν}, Optimization.IsBinaryDirPair zPos zNeg → DualFeas μ ν →
      MilpFeas (liftToMilpVars zPos zNeg μ
        (fun m ↦ Optimization.nonposPartA (ν m)) (fun m ↦ Optimization.nonposPartB (ν m)))) :
    ∃ v, MilpFeas v ∧
      IsGreatest (milpSubproblemObj M dBar deltaD lam γ '' {w | MilpFeas w})
        (milpSubproblemObj M dBar deltaD lam γ v) ∧
      milpSubproblemObj M dBar deltaD lam γ v =
        sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) := by
  let U := netLoadHyperbox dBar deltaD lam
  have hcontSub : Continuous (fun ξ : B → ℝ ↦ φ ξ - ξ ⬝ᵥ γ) :=
    hcont.sub (by simp only [dotProduct]; fun_prop)
  obtain ⟨ξ₀, hξ₀U, hmax₀⟩ := (isCompact_netLoadHyperbox dBar deltaD lam).exists_isMaxOn
    (netLoadHyperbox_nonempty hlam hdelta) hcontSub.continuousOn
  obtain ⟨μStar, νStar, hμνStar, hEq₀⟩ := hstrong ξ₀
  obtain ⟨zPos, zNeg, hz, hGreatAff⟩ :=
    Optimization.exists_isBinaryDirPair_isGreatest_affine_hyperboxSet hlam hdelta
      (M.h₁ ⬝ᵥ μStar + M.h₂ ⬝ᵥ νStar) (M.H₁ᵀ *ᵥ μStar + M.H₂ᵀ *ᵥ νStar - γ)
  let vStar := liftToMilpVars zPos zNeg μStar
    (fun m ↦ Optimization.nonposPartA (νStar m)) (fun m ↦ Optimization.nonposPartB (νStar m))
  have hvStarFeas : MilpFeas vStar := hlift hz hμνStar
  have hvStarν : vStar.ν = νStar :=
    funext fun m ↦ Optimization.nonposPartA_sub_nonposPartB (νStar m)
  let ξV := Optimization.hyperboxVertex dBar deltaD lam zPos zNeg
  have hξVU : ξV ∈ U := hyperboxVertex_mem_netLoadHyperbox hlam hdelta hz
  have hvStarVal : milpSubproblemObj M dBar deltaD lam γ vStar =
      dualMasObj M ξV μStar νStar - ξV ⬝ᵥ γ := by
    rw [milpSubproblemObj_eq_dualMasObj_vertex M dBar deltaD lam γ (hproj hvStarFeas).1]
    simp [vStar, ξV, hvStarν]
  have hmaxU : IsGreatest ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' U)
      (milpSubproblemObj M dBar deltaD lam γ vStar) := by
    have hge_ξ₀ : φ ξ₀ - ξ₀ ⬝ᵥ γ ≤ milpSubproblemObj M dBar deltaD lam γ vStar := by
      rw [hvStarVal, ← hEq₀, dualMasObj_sub_dotProduct_affine M ξ₀,
        dualMasObj_sub_dotProduct_affine M ξV]
      exact hGreatAff.2 ⟨ξ₀, by rwa [← netLoadHyperbox_def], rfl⟩
    have hEqV : milpSubproblemObj M dBar deltaD lam γ vStar = φ ξV - ξV ⬝ᵥ γ :=
      le_antisymm (by rw [hvStarVal]; exact sub_le_sub_right (hweak ξV hμνStar) _)
        ((hmax₀ hξVU).trans hge_ξ₀)
    exact ⟨⟨ξV, hξVU, hEqV.symm⟩, by rintro _ ⟨ξ, hξ, rfl⟩; exact (hmax₀ hξ).trans hge_ξ₀⟩
  refine ⟨vStar, hvStarFeas, ⟨⟨vStar, hvStarFeas, rfl⟩, ?_⟩, hmaxU.csSup_eq.symm⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hwLin, hwDual⟩ := hproj hw
  rw [milpSubproblemObj_eq_dualMasObj_vertex M dBar deltaD lam γ hwLin]
  exact (sub_le_sub_right (hweak _ hwDual) _).trans
    (hmaxU.2 ⟨_, hyperboxVertex_mem_netLoadHyperbox hlam hdelta hwLin.2.2.2.2.2.2.2.2.2, rfl⟩)

private lemma stoFeas_iff_exists_gamma_of_eq {φ : (B → ℝ) → ℝ} {W : ℝ} {dBar deltaD : B → ℝ}
    {beta lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) {Ψ : (B → ℝ) → ℝ}
    (hΨ : ∀ γ, sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) = Ψ γ)
    (hWmin : W = sInf (Set.range (Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam)
      dBar φ)))
    (hWatt : ∃ γ, Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar φ γ = W)
    (hbddφ : ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), φ ξ ≤ C) :
    W ≤ beta ↔ ∃ γ : B → ℝ, dBar ⬝ᵥ γ + Ψ γ ≤ beta := by
  constructor
  · intro hle
    obtain ⟨γ, hγ⟩ := hWatt
    exact ⟨γ, by rw [← hΨ γ, ← Optimization.meanDualObj_apply, hγ]; exact hle⟩
  · rintro ⟨γ, hγ⟩
    rw [← hΨ γ, ← Optimization.meanDualObj_apply] at hγ
    have hbddBelow : BddBelow (Set.range (Optimization.meanDualObj
        (netLoadHyperbox dBar deltaD lam) dBar φ)) :=
      ⟨φ dBar, Set.forall_mem_range.mpr fun γ' ↦ Optimization.le_meanDualObj_of_mem
        (center_mem_netLoadHyperbox hlam hdelta) (by
          rw [netLoadHyperbox_eq_symBox]
          exact Optimization.bddAbove_sub_dotProduct_symBox hbddφ γ')⟩
    rw [hWmin]; exact (csInf_le hbddBelow ⟨γ, rfl⟩).trans hγ

end VertexObj

section SubproblemExactness

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

/-- **Equivalence `(5b) ↔ (10)` for `IsStoFlexFeasible`**. -/
theorem isStoFlexFeasible_iff_exists_gamma_dualminmax {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasible M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ γ : B → ℝ, dBar ⬝ᵥ γ +
          sSup ((fun q : (B → ℝ) × (M₁ → ℝ) × (M₂ → ℝ) ↦
            dualMasObj M q.1 q.2.1 q.2.2 - q.1 ⬝ᵥ γ) ''
            {q | q.1 ∈ netLoadHyperbox dBar deltaD lam ∧
              IsDualMasFeasibleEq M q.2.1 q.2.2}) ≤ beta :=
  and_congr_right fun hlam ↦ stoFeas_iff_exists_gamma_of_eq hlam.1 hdelta
    (fun γ ↦ sSup_dualminmax_eq_helper M γ hlam.1 hdelta (isDualMasFeasibleEq_zero M)
      (fun ξ _ _ h ↦ dualMasObj_le_phi_of_isDualMasFeasibleEq ξ h)
      (fun ξ ↦ let ⟨_, _, μ, ν, _, hμν, _, hEq⟩ :=
        exists_isViolationPrimalFeasible_and_dualMasEq_eq M ξ; ⟨μ, ν, hμν, hEq⟩)
      (symBox_phi_bounded M dBar deltaD lam))
    (worstCaseExpectedViolation_eq_sInf_minmax M dBar hlam.1 hdelta)
    (exists_gamma_meanDualObj_eq_worstCaseExpectedViolation M dBar hlam.1 hdelta)
    (symBox_phi_bounded M dBar deltaD lam)

/-- **Equivalence `(5b) ↔ (10)` for `IsStoFlexFeasibleNonneg`** (`IsDualMasFeasibleLiteral`). -/
theorem isStoFlexFeasibleNonneg_iff_exists_gamma_dualminmaxLiteral
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam : ℝ}
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ γ : B → ℝ, dBar ⬝ᵥ γ +
          sSup ((fun q : (B → ℝ) × (M₁ → ℝ) × (M₂ → ℝ) ↦
            dualMasObj M q.1 q.2.1 q.2.2 - q.1 ⬝ᵥ γ) ''
            {q | q.1 ∈ netLoadHyperbox dBar deltaD lam ∧
              IsDualMasFeasibleLiteral M q.2.1 q.2.2}) ≤ beta :=
  and_congr_right fun hlam ↦ stoFeas_iff_exists_gamma_of_eq hlam.1 hdelta
    (fun γ ↦ sSup_dualminmax_eq_helper M γ hlam.1 hdelta (isDualMasFeasibleLiteral_zero M)
      (fun ξ _ _ h ↦ dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ h)
      (fun ξ ↦ let ⟨_, _, μ, ν, _, hμν, _, hEq⟩ :=
        exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M ξ; ⟨μ, ν, hμν, hEq⟩)
      (symBox_phiNonneg_bounded M dBar deltaD lam))
    (worstCaseExpectedViolationNonneg_eq_sInf_minmax M dBar hlam.1 hdelta)
    (exists_gamma_meanDualObj_eq_worstCaseExpectedViolationNonneg M dBar hlam.1 hdelta)
    (symBox_phiNonneg_bounded M dBar deltaD lam)

private lemma exists_milpEq_isGreatest_and_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ v, IsMilpSubproblemFeasibleEq M v ∧
      IsGreatest (milpSubproblemObj M dBar deltaD lam γ '' {w | IsMilpSubproblemFeasibleEq M w})
        (milpSubproblemObj M dBar deltaD lam γ v) ∧
      milpSubproblemObj M dBar deltaD lam γ v =
        sSup ((fun ξ ↦ phi M ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) :=
  exists_milp_isGreatest_and_eq_helper (DualFeas := IsDualMasFeasibleEq M)
    (MilpFeas := IsMilpSubproblemFeasibleEq M) M dBar deltaD lam γ hlam hdelta (continuous_phi M)
    (fun ξ _ _ h ↦ dualMasObj_le_phi_of_isDualMasFeasibleEq ξ h)
    (fun ξ ↦ let ⟨_, _, μ, ν, _, hμν, _, hEq⟩ :=
      exists_isViolationPrimalFeasible_and_dualMasEq_eq M ξ; ⟨μ, ν, hμν, hEq⟩)
    (fun hv ↦ ⟨hv.2, hv.isDualMasFeasibleEq⟩)
    (fun hz hμν ↦ isMilpSubproblemFeasibleEq_lift hz hμν)

private lemma exists_milpLiteral_isGreatest_and_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ v, IsMilpSubproblemFeasibleLiteral M v ∧
      IsGreatest (milpSubproblemObj M dBar deltaD lam γ ''
        {w | IsMilpSubproblemFeasibleLiteral M w})
        (milpSubproblemObj M dBar deltaD lam γ v) ∧
      milpSubproblemObj M dBar deltaD lam γ v =
        sSup ((fun ξ ↦ phiNonneg M ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) :=
  exists_milp_isGreatest_and_eq_helper (DualFeas := IsDualMasFeasibleLiteral M)
    (MilpFeas := IsMilpSubproblemFeasibleLiteral M) M dBar deltaD lam γ hlam hdelta
    (continuous_phiNonneg M)
    (fun ξ _ _ h ↦ dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ h)
    (fun ξ ↦ let ⟨_, _, μ, ν, _, hμν, _, hEq⟩ :=
      exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M ξ; ⟨μ, ν, hμν, hEq⟩)
    (fun hv ↦ ⟨hv.2, hv.isDualMasFeasibleLiteral⟩)
    (fun hz hμν ↦ isMilpSubproblemFeasibleLiteral_lift hz hμν)

/-- **Exact MILP subproblem reformulation `(11)` (`IsMilpSubproblemFeasibleEq`)**. -/
theorem sSup_milpSubproblemObj_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    sSup (milpSubproblemObj M dBar deltaD lam γ '' {v | IsMilpSubproblemFeasibleEq M v}) =
      sSup ((fun ξ ↦ phi M ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) :=
  let ⟨_, _, hGreat, hEq⟩ := exists_milpEq_isGreatest_and_eq M dBar γ hlam hdelta
  hGreat.csSup_eq.trans hEq

/-- **Exact MILP subproblem reformulation `(11)` (`IsMilpSubproblemFeasibleLiteral`)**. -/
theorem sSup_milpSubproblemObj_literal_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    sSup (milpSubproblemObj M dBar deltaD lam γ '' {v | IsMilpSubproblemFeasibleLiteral M v}) =
      sSup ((fun ξ ↦ phiNonneg M ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) :=
  let ⟨_, _, hGreat, hEq⟩ := exists_milpLiteral_isGreatest_and_eq M dBar γ hlam hdelta
  hGreat.csSup_eq.trans hEq

/-- **Equivalence `(5b) ↔ (12)` (`IsStoFlexFeasible`)**. -/
theorem isStoFlexFeasible_iff_exists_gamma_milp {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasible M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ γ : B → ℝ, dBar ⬝ᵥ γ +
          sSup (milpSubproblemObj M dBar deltaD lam γ ''
            {v | IsMilpSubproblemFeasibleEq M v}) ≤ beta :=
  and_congr_right fun hlam ↦ stoFeas_iff_exists_gamma_of_eq hlam.1 hdelta
    (fun γ ↦ (sSup_milpSubproblemObj_eq M dBar γ hlam.1 hdelta).symm)
    (worstCaseExpectedViolation_eq_sInf_minmax M dBar hlam.1 hdelta)
    (exists_gamma_meanDualObj_eq_worstCaseExpectedViolation M dBar hlam.1 hdelta)
    (symBox_phi_bounded M dBar deltaD lam)

/-- **Equivalence `(5b) ↔ (12)` (`IsStoFlexFeasibleNonneg`)**. -/
theorem isStoFlexFeasibleNonneg_iff_exists_gamma_milpLiteral {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ γ : B → ℝ, dBar ⬝ᵥ γ +
          sSup (milpSubproblemObj M dBar deltaD lam γ ''
            {v | IsMilpSubproblemFeasibleLiteral M v}) ≤ beta :=
  and_congr_right fun hlam ↦ stoFeas_iff_exists_gamma_of_eq hlam.1 hdelta
    (fun γ ↦ (sSup_milpSubproblemObj_literal_eq M dBar γ hlam.1 hdelta).symm)
    (worstCaseExpectedViolationNonneg_eq_sInf_minmax M dBar hlam.1 hdelta)
    (exists_gamma_meanDualObj_eq_worstCaseExpectedViolationNonneg M dBar hlam.1 hdelta)
    (symBox_phiNonneg_bounded M dBar deltaD lam)

end SubproblemExactness

section MilpAttainment

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Finite Kx] [Fintype M₁] [Fintype M₂]

/-- **Attainment of the MILP subproblem `(11)` (`IsMilpSubproblemFeasibleEq`)**. -/
theorem exists_isMilpSubproblemFeasibleEq_isGreatest (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ v, IsMilpSubproblemFeasibleEq M v ∧
      IsGreatest (milpSubproblemObj M dBar deltaD lam γ '' {w | IsMilpSubproblemFeasibleEq M w})
        (milpSubproblemObj M dBar deltaD lam γ v) := by
  let _ : Fintype Kx := Fintype.ofFinite Kx
  obtain ⟨v, hv, hGreat, _⟩ := exists_milpEq_isGreatest_and_eq M dBar γ hlam hdelta
  exact ⟨v, hv, hGreat⟩

/-- **Attainment of the MILP subproblem `(11)` (`IsMilpSubproblemFeasibleLiteral`)**. -/
theorem exists_isMilpSubproblemFeasibleLiteral_isGreatest (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar : B → ℝ) {deltaD : B → ℝ} {lam : ℝ} (γ : B → ℝ)
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ v, IsMilpSubproblemFeasibleLiteral M v ∧
      IsGreatest (milpSubproblemObj M dBar deltaD lam γ ''
        {w | IsMilpSubproblemFeasibleLiteral M w})
        (milpSubproblemObj M dBar deltaD lam γ v) := by
  let _ : Fintype Kx := Fintype.ofFinite Kx
  obtain ⟨v, hv, hGreat, _⟩ := exists_milpLiteral_isGreatest_and_eq M dBar γ hlam hdelta
  exact ⟨v, hv, hGreat⟩

end MilpAttainment

end MilpSubproblemDuality


end Papers.arxiv_2407_14947
