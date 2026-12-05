module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Papers.arxiv_2407_08571.Metric

import PaperLib.Probability.EmpiricalProcess.VCChaining

/-!
# Generalization Gap and Curated Query-Budget Guarantees for MPR

Formalizes Section 3.1 (`4.statisticaltheory.tex`) and Appendix C (`appendixA.tex`) of Alex
Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani
Vithana, Martina Cardone, and Flavio P. Calmon, *Multi-Group Proportional Representation in
Retrieval* (`arXiv:2407.08571`, NeurIPS 2024 camera-ready):

- Difference-of-suprema inequality (`sSup_sub_sSup_le_sSup_sub`, `sup_integral_sub_sup_integral_le`,
  corresponding to Lemma 1 in Appendix C).
- Uniform-in-retrieval gap bound (`abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy`,
  corresponding to `appendixA.tex:48`).
- Repaired high-probability Rademacher generalization guarantees for empirical MPR
  (`prob_abs_empiricalMpr_sub_mpr_le_of_bdd`, `prob_abs_empiricalMpr_sub_mpr_le`,
  `prob_abs_empiricalMpr_sub_mpr_le_of_neg_eq`, repairing Proposition 1 / Equation (2)).
- Positive-level set family reduction (`posSetFamily`,
  `empiricalSupDiscrepancy_eq_two_mul_indicatorClass`) and repaired log-free VC-dimension
  query-budget sample-complexity guarantees via Haussler packing and dyadic chaining
  (`prob_forall_query_abs_empiricalMpr_sub_mpr_le_vc`,
  `prob_forall_query_abs_empiricalMpr_sub_mpr_le`, repairing Proposition 2 / Equation (3)).

## Formalization notes

- Proposition 1 (Equation (2), `4.statisticaltheory.tex:14`): omits the factor `2` in
  `2 * R_m(C)` and states `√(log(2/δ)/(8m))` after halving the LHS discrepancy in
  `appendixA.tex:56`, and uses one-sided Rademacher complexity without a symmetry assumption. We
  prove the sharp repaired bound
  `2 * absPopulationRademacherComplexity (Fin m) Q C + √(2 * Real.log (1 / δ) / m)`
  (counterexample in `Errata.lean`).
- Proposition 2 (Equation (3), `4.statisticaltheory.tex:24`, `appendixA.tex:96,99`): both the
  printed concentration constant on `log(2M/δ)/ε²` and the Appendix C Sauer–Shelah implication at
  `appendixA.tex:96` fail as written. Replacing Sauer–Shelah with Haussler packing and dyadic
  chaining (`PaperLib.Probability.EmpiricalProcess.VCChaining`) recovers the paper's log-free
  `O((d + log(2M/δ))/ε²)` rate uniformly for all `d ≥ 0` with adjusted universal constants
  (`4900 * d / ε² + 8 * log(2M/δ) / ε² ≤ m`; counterexamples in `Errata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2407_08571

/-! ### 1. Difference of Suprema Lemma (Appendix C, Lemma 1) -/

section SupDiff

/-- Subadditivity of `sSup` difference: `sSup (f '' S) - sSup (g '' S) ≤ sSup ((f - g) '' S)`
whenever the images on the right are bounded above. -/
theorem sSup_sub_sSup_le_sSup_sub {ι : Type*} {S : Set ι} {f g : ι → ℝ}
    (hg : BddAbove (g '' S)) (hfg : BddAbove ((fun c ↦ f c - g c) '' S)) :
    sSup (f '' S) - sSup (g '' S) ≤ sSup ((fun c ↦ f c - g c) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  refine sub_le_iff_le_add.mpr (csSup_le (hne.image f) ?_)
  rintro _ ⟨c, hc, rfl⟩
  have h1 : f c - g c ≤ sSup ((fun c ↦ f c - g c) '' S) := le_csSup hfg ⟨c, hc, rfl⟩
  have h2 : g c ≤ sSup (g '' S) := le_csSup hg ⟨c, hc, rfl⟩
  linarith

/-- Appendix C, Lemma 1 (`appendixA.tex:5-12`): for probability measures `P`, `P'` and measurable
statistics `C` valued in `[0, 1]`,
`sup_{c ∈ C} ∫ c dP - sup_{c ∈ C} ∫ c dP' ≤ sup_{c ∈ C} (∫ c dP - ∫ c dP')`. -/
theorem sup_integral_sub_sup_integral_le {α : Type*} [MeasurableSpace α]
    (P P' : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {C : Set (α → ℝ)} (hmeas : ∀ c ∈ C, Measurable c)
    (hbdd : ∀ c ∈ C, ∀ a, c a ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun c ↦ ∫ a, c a ∂P) '' C) - sSup ((fun c ↦ ∫ a, c a ∂P') '' C) ≤
      sSup ((fun c ↦ ∫ a, c a ∂P - ∫ a, c a ∂P') '' C) := by
  have hint : ∀ (μ : Measure α) [IsProbabilityMeasure μ] {c : α → ℝ},
      c ∈ C → ∫ a, c a ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
    intro μ _ c hc
    have hIc : Integrable c μ := Integrable.of_bound (hmeas c hc).aestronglyMeasurable 1
      (ae_of_all μ fun a ↦ by
        obtain ⟨h0, h1⟩ := hbdd c hc a
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1)
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
        _ ≤ ∫ a, c a ∂μ := integral_mono (integrable_zero α ℝ μ) hIc fun a ↦ (hbdd c hc a).1
    · calc ∫ a, c a ∂μ ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
          integral_mono hIc (integrable_const 1) fun a ↦ (hbdd c hc a).2
        _ = 1 := by simp
  refine sSup_sub_sSup_le_sSup_sub ⟨1, ?_⟩ ⟨1, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (hint P' hc).2
  · rintro _ ⟨c, hc, rfl⟩
    linarith [(hint P hc).2, (hint P' hc).1]

end SupDiff

/-! ### 2. MPR Generalization Bound (Proposition 1, repaired) -/

section GeneralizationBound

private lemma abs_empiricalExpectation_le {α ι : Type*} [Fintype ι] {c : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ a, |c a| ≤ B) (x : ι → α) :
    |empiricalExpectation x c| ≤ B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hB
  · rw [empiricalExpectation_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    calc
      ((Fintype.card ι : ℕ) : ℝ)⁻¹ * |∑ i, c (x i)|
          ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, |c (x i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ _i : ι, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hc (x i))
              (inv_nonneg.mpr hpos.le)
      _ = B := by simp [hpos.ne']

private lemma abs_integral_le_of_bdd {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {c : α → ℝ} (hc_meas : Measurable c) {B : ℝ}
    (hc : ∀ a, |c a| ≤ B) : |∫ a, c a ∂Q| ≤ B := by
  have hint : Integrable c Q := Integrable.of_bound hc_meas.aestronglyMeasurable B
    (ae_of_all Q fun a ↦ by simpa only [Real.norm_eq_abs] using hc a)
  calc |∫ a, c a ∂Q| ≤ ∫ a, |c a| ∂Q := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm c
    _ ≤ ∫ _ : α, B ∂Q := integral_mono hint.abs (integrable_const B) hc
    _ = B := by simp

/-- Appendix C key inequality (`appendixA.tex:48`): for any retrieved sample `xR` and curated
sample `xC`, `|empiricalMpr C xR xC - mpr C xR Q| ≤ empiricalSupDiscrepancy Q C xC`, uniformly
in `xR`. -/
theorem abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy {α ιR ιC : Type*}
    [MeasurableSpace α] [Fintype ιR] [Fintype ιC]
    (Q : Measure α) [IsProbabilityMeasure Q] {C : Set (α → ℝ)}
    (hmeas : ∀ c ∈ C, Measurable c) {B : ℝ} (hbdd : ∀ c ∈ C, ∀ a, |c a| ≤ B)
    (xR : ιR → α) (xC : ιC → α) :
    |empiricalMpr C xR xC - mpr C xR Q| ≤ empiricalSupDiscrepancy Q C xC := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd c₀ hc₀ a₀)
  have hbdd_emp :
      BddAbove ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' C) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le hB (hbdd c hc) xR,
        abs_empiricalExpectation_le hB (hbdd c hc) xC])
  have hbdd_mpr : BddAbove ((fun c ↦ |empiricalExpectation xR c - ∫ a, c a ∂Q|) '' C) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le hB (hbdd c hc) xR,
        abs_integral_le_of_bdd Q (hmeas c hc) (hbdd c hc)])
  have hbdd_disc : BddAbove ((fun c ↦ |empiricalExpectation xC c - ∫ a, c a ∂Q|) '' C) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le hB (hbdd c hc) xC,
        abs_integral_le_of_bdd Q (hmeas c hc) (hbdd c hc)])
  have hdiff_le : ∀ c ∈ C,
      |(|empiricalExpectation xR c - empiricalExpectation xC c| -
        |empiricalExpectation xR c - ∫ a, c a ∂Q|)| ≤ empiricalSupDiscrepancy Q C xC := by
    intro c hc
    have htri : |(|empiricalExpectation xR c - empiricalExpectation xC c| -
        |empiricalExpectation xR c - ∫ a, c a ∂Q|)| ≤
          |empiricalExpectation xC c - ∫ a, c a ∂Q| := by
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm (∫ a, c a ∂Q)] using
        abs_abs_sub_abs_le (empiricalExpectation xR c - empiricalExpectation xC c)
          (empiricalExpectation xR c - ∫ a, c a ∂Q)
    exact htri.trans (le_csSup hbdd_disc ⟨c, hc, rfl⟩)
  have hbdd_diff₁ : BddAbove ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c| -
      |empiricalExpectation xR c - ∫ a, c a ∂Q|) '' C) := by
    refine ⟨empiricalSupDiscrepancy Q C xC, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (le_abs_self _).trans (hdiff_le c hc)
  have hbdd_diff₂ : BddAbove ((fun c ↦ |empiricalExpectation xR c - ∫ a, c a ∂Q| -
      |empiricalExpectation xR c - empiricalExpectation xC c|) '' C) := by
    refine ⟨empiricalSupDiscrepancy Q C xC, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff_le c hc))
  rw [empiricalMpr_def, mpr_eq_sSup]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine (sSup_sub_sSup_le_sSup_sub hbdd_mpr hbdd_diff₁).trans
      (csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact (le_abs_self _).trans (hdiff_le c hc)
  · refine (sSup_sub_sSup_le_sSup_sub hbdd_emp hbdd_diff₂).trans
      (csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact (neg_le_abs _).trans_eq' (neg_sub _ _) |>.trans (hdiff_le c hc)

/-- Repaired Proposition 1 (bounded extension, Section 3.1): for a uniformly bounded class
`∀ c ∈ C, ∀ a, |c a| ≤ B` with a countable pointwise-dense subclass, with probability at least
`1 - δ` over `xC ~ Q^⊗m`,
`|empiricalMpr C xR xC - mpr C xR Q| ≤ 2 * ℜ_m^{abs}(C) + B * √(2 * log (1 / δ) / m)`. -/
theorem prob_abs_empiricalMpr_sub_mpr_le_of_bdd {α ιR : Type*} [MeasurableSpace α] [Fintype ιR]
    (Q : Measure α) [IsProbabilityMeasure Q] {m : ℕ} (hm : 0 < m)
    {C : Set (α → ℝ)} (hsep : HasCountablePointwiseDense C)
    (hmeas : ∀ c ∈ C, Measurable c) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ c ∈ C, ∀ a, |c a| ≤ B) (xR : ιR → α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α |
        |empiricalMpr C xR xC - mpr C xR Q| ≤
          2 * absPopulationRademacherComplexity (Fin m) Q C +
            B * √(2 * Real.log (1 / δ) / (m : ℝ))} := by
  have hpac := measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge Q hm hsep hmeas hB hbdd
    hδ hδ1
  refine hpac.trans (measureReal_mono fun xC hxC ↦ ?_)
  exact (abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy Q hmeas hbdd xR xC).trans hxC

/-- Repaired Proposition 1 (Equation (2), `4.statisticaltheory.tex:8-16`): for binary statistics
`c : α → {-1, 1}` with a countable pointwise-dense subclass, with probability at least `1 - δ`
over `xC ~ Q^⊗m`,
`|empiricalMpr C xR xC - mpr C xR Q| ≤ 2 * ℜ_m^{abs}(C) + √(2 * log (1 / δ) / m)`. -/
theorem prob_abs_empiricalMpr_sub_mpr_le {α ιR : Type*} [MeasurableSpace α] [Fintype ιR]
    (Q : Measure α) [IsProbabilityMeasure Q] {m : ℕ} (hm : 0 < m)
    {C : Set (α → ℝ)} (hsep : HasCountablePointwiseDense C)
    (hmeas : ∀ c ∈ C, Measurable c) (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1)
    (xR : ιR → α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α |
        |empiricalMpr C xR xC - mpr C xR Q| ≤
          2 * absPopulationRademacherComplexity (Fin m) Q C +
            √(2 * Real.log (1 / δ) / (m : ℝ))} := by
  have hbdd : ∀ c ∈ C, ∀ a, |c a| ≤ 1 := fun c hc a ↦ by
    rcases hbin c hc a with h | h <;> simp [h]
  simpa only [one_mul] using
    prob_abs_empiricalMpr_sub_mpr_le_of_bdd Q hm hsep hmeas zero_le_one hbdd xR hδ hδ1

/-- Symmetric-class specialization (`(-·) '' C = C`) replacing absolute population Rademacher
complexity by one-sided `populationRademacherComplexity`. -/
theorem prob_abs_empiricalMpr_sub_mpr_le_of_neg_eq {α ιR : Type*} [MeasurableSpace α] [Fintype ιR]
    (Q : Measure α) [IsProbabilityMeasure Q] {m : ℕ} (hm : 0 < m)
    {C : Set (α → ℝ)} (hsym : (-·) '' C = C) (hsep : HasCountablePointwiseDense C)
    (hmeas : ∀ c ∈ C, Measurable c) (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1)
    (xR : ιR → α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α |
        |empiricalMpr C xR xC - mpr C xR Q| ≤
          2 * populationRademacherComplexity (Fin m) Q C +
            √(2 * Real.log (1 / δ) / (m : ℝ))} := by
  have heq : absPopulationRademacherComplexity (Fin m) Q C =
      populationRademacherComplexity (Fin m) Q C := by
    simp_rw [absPopulationRademacherComplexity_def, populationRademacherComplexity_def,
      absEmpiricalRademacherComplexity_eq_of_neg_eq hsym]
  simpa only [heq] using prob_abs_empiricalMpr_sub_mpr_le Q hm hsep hmeas hbin xR hδ hδ1

end GeneralizationBound

/-! ### 3. Positive-Level Set Reduction and Query Budget Guarantee (Proposition 2, repaired) -/

section QueryBudget

/-- Positive-level set family `{{a | c a = 1} | c ∈ C}` associated with a `{-1, 1}`-valued
function class `C`. -/
def posSetFamily {α : Type*} (C : Set (α → ℝ)) : Set (Set α) :=
  (fun c : α → ℝ ↦ {a : α | c a = 1}) '' C

lemma posSetFamily_def {α : Type*} (C : Set (α → ℝ)) :
    posSetFamily C = (fun c : α → ℝ ↦ {a : α | c a = 1}) '' C := rfl

@[simp]
theorem mem_posSetFamily_iff {α : Type*} {C : Set (α → ℝ)} {S : Set α} :
    S ∈ posSetFamily C ↔ ∃ c ∈ C, {a : α | c a = 1} = S := Iff.rfl

@[simp]
theorem posSetFamily_empty {α : Type*} : posSetFamily (∅ : Set (α → ℝ)) = ∅ := by
  simp [posSetFamily_def]

theorem posSetFamily_mono {α : Type*} {C D : Set (α → ℝ)} (hsub : C ⊆ D) :
    posSetFamily C ⊆ posSetFamily D :=
  Set.image_mono hsub

theorem binary_eq_two_mul_indicator_sub_one {α : Type*} {c : α → ℝ}
    (hbin : ∀ a, c a = 1 ∨ c a = -1) (a : α) :
    c a = 2 * ({x : α | c x = 1}.indicator (1 : α → ℝ) a) - 1 := by
  by_cases ha : c a = 1
  · rw [Set.indicator_of_mem (show a ∈ {x : α | c x = 1} from ha), Pi.one_apply, ha]
    norm_num
  · have hneg : c a = -1 := (hbin a).resolve_left ha
    rw [Set.indicator_of_notMem (show a ∉ {x : α | c x = 1} from ha), hneg]
    norm_num

private lemma abs_diff_binary_eq_two_mul_indicator {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    [Nonempty κ] (Q : Measure α) [IsProbabilityMeasure Q] {c : α → ℝ}
    (hc_meas : Measurable c) (hc_bin : ∀ a, c a = 1 ∨ c a = -1) (x : κ → α) :
    |empiricalExpectation x c - ∫ a, c a ∂Q| =
      2 * |empiricalExpectation x ({a : α | c a = 1}.indicator (1 : α → ℝ)) -
        ∫ a, ({a : α | c a = 1}.indicator (1 : α → ℝ)) a ∂Q| := by
  let S : Set α := {a : α | c a = 1}
  have hS_meas : MeasurableSet S := hc_meas (measurableSet_singleton (1 : ℝ))
  let f : α → ℝ := S.indicator (1 : α → ℝ)
  have hf_meas : Measurable f := measurable_one.indicator hS_meas
  have hf_int : Integrable f Q := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all Q fun a ↦ by
      rw [Real.norm_eq_abs]
      by_cases ha : a ∈ S <;> simp [f, ha])
  have hc_fun : c = fun a ↦ 2 * f a - 1 := funext (binary_eq_two_mul_indicator_sub_one hc_bin)
  have hemp_eq : empiricalExpectation x c = 2 * empiricalExpectation x f - 1 := by
    rw [hc_fun, empiricalExpectation_sub, empiricalExpectation_const_mul,
      empiricalExpectation_const]
  have hint_eq : ∫ a, c a ∂Q = 2 * (∫ a, f a ∂Q) - 1 := by
    rw [hc_fun, integral_sub (hf_int.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hemp_eq, hint_eq]
  have hsub : (2 * empiricalExpectation x f - 1) - (2 * ∫ a, f a ∂Q - 1) =
      2 * (empiricalExpectation x f - ∫ a, f a ∂Q) := by ring
  rw [hsub, abs_mul, abs_of_pos zero_lt_two]

/-- Exact scaling bridge between the `{-1, 1}` discrepancy and the indicator class discrepancy:
`empiricalSupDiscrepancy Q C x =
  2 * empiricalSupDiscrepancy Q (indicatorClass (posSetFamily C)) x`. -/
theorem empiricalSupDiscrepancy_eq_two_mul_indicatorClass {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (Q : Measure α) [IsProbabilityMeasure Q] {C : Set (α → ℝ)}
    (hmeas : ∀ c ∈ C, Measurable c) (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1) (x : κ → α) :
    empiricalSupDiscrepancy Q C x =
      2 * empiricalSupDiscrepancy Q (indicatorClass (posSetFamily C)) x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp
  have hbdd_C : BddAbove ((fun c ↦ |empiricalExpectation x c - ∫ a, c a ∂Q|) '' C) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hb : ∀ a, |c a| ≤ 1 := fun a ↦ by rcases hbin c hc a with h | h <;> simp [h]
    exact (abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le zero_le_one hb x,
        abs_integral_le_of_bdd Q (hmeas c hc) hb])
  have hbdd_I : BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂Q|) ''
      indicatorClass (posSetFamily C)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hb : ∀ a, |f a| ≤ 1 := fun a ↦ abs_le_one_of_mem_indicatorClass hf a
    obtain ⟨S, ⟨c, hc, rfl⟩, rfl⟩ := hf
    have hf_meas : Measurable ({a : α | c a = 1}.indicator (1 : α → ℝ)) :=
      measurable_one.indicator ((hmeas c hc) (measurableSet_singleton 1))
    exact (abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le zero_le_one hb x,
        abs_integral_le_of_bdd Q hf_meas hb])
  have hne_I : (indicatorClass (posSetFamily C)).Nonempty :=
    ⟨_, ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩⟩
  rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    rw [abs_diff_binary_eq_two_mul_indicator Q (hmeas c hc) (hbin c hc) x]
    exact mul_le_mul_of_nonneg_left
      (le_csSup hbdd_I ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩) zero_le_two
  · have hhalf : sSup ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂Q|) ''
        indicatorClass (posSetFamily C)) ≤
        (2 : ℝ)⁻¹ * sSup ((fun c ↦ |empiricalExpectation x c - ∫ a, c a ∂Q|) '' C) := by
      refine csSup_le (hne_I.image _) ?_
      rintro _ ⟨f, ⟨S, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      have hEq := abs_diff_binary_eq_two_mul_indicator Q (hmeas c hc) (hbin c hc) x
      have hle : |empiricalExpectation x c - ∫ a, c a ∂Q| ≤
          sSup ((fun c ↦ |empiricalExpectation x c - ∫ a, c a ∂Q|) '' C) :=
        le_csSup hbdd_C ⟨c, hc, rfl⟩
      linarith
    linarith

private lemma subsingleton_of_hasVCDimLe_posSetFamily_zero {α : Type*} {C : Set (α → ℝ)}
    (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1) (hvc : HasVCDimLe (posSetFamily C) 0) :
    C.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  have hex : ∃ a : α, c₁ a ≠ c₂ a := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨a, ha⟩ := hex
  have hshat : ShattersSet (posSetFamily C) (({a} : Finset α) : Set α) := by
    intro T hT
    rw [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hT
    rcases hbin c₁ hc₁ a with h1 | h1 <;> rcases hbin c₂ hc₂ a with h2 | h2
    · exact (ha (h1.trans h2.symm)).elim
    · rcases hT with rfl | rfl
      · refine ⟨{x | c₂ x = 1}, ⟨c₂, hc₂, rfl⟩, ?_⟩
        ext x
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        linarith
      · refine ⟨{x | c₁ x = 1}, ⟨c₁, hc₁, rfl⟩, ?_⟩
        ext x
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, and_iff_left_iff_imp]
        rintro rfl
        exact h1
    · rcases hT with rfl | rfl
      · refine ⟨{x | c₁ x = 1}, ⟨c₁, hc₁, rfl⟩, ?_⟩
        ext x
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        linarith
      · refine ⟨{x | c₂ x = 1}, ⟨c₂, hc₂, rfl⟩, ?_⟩
        ext x
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, and_iff_left_iff_imp]
        rintro rfl
        exact h2
    · exact (ha (h1.trans h2.symm)).elim
  exact hvc {a} (Finset.card_singleton a) hshat

private lemma measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_baraud {α : Type*}
    [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] {m d : ℕ} (hm : 1 ≤ m)
    (hd : 1 ≤ d) {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ S ∈ 𝒞, MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α |
        (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) + t ≤
          empiricalSupDiscrepancy Q (indicatorClass 𝒞) xC} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hrad : absPopulationRademacherComplexity (Fin m) Q (indicatorClass 𝒞) ≤
      (35 / 4 : ℝ) * √((d : ℝ) / (m : ℝ)) := by
    rw [absPopulationRademacherComplexity_def]
    refine (integral_mono
      (integrable_absEmpiricalRademacherComplexity_of_bdd Q hcount.indicatorClass
        (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
        (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
      (integrable_const _) fun x ↦ by
        simpa only [Fintype.card_fin] using
          hvc.absEmpiricalRademacherComplexity_indicatorClass_le_baraud hd x).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hmean :
      ∫ x : Fin m → α, empiricalSupDiscrepancy Q (indicatorClass 𝒞) x
        ∂Measure.pi (fun _ : Fin m ↦ Q) ≤
        (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) := by
    calc ∫ x : Fin m → α, empiricalSupDiscrepancy Q (indicatorClass 𝒞) x
            ∂Measure.pi (fun _ : Fin m ↦ Q)
        ≤ 2 * absPopulationRademacherComplexity (Fin m) Q (indicatorClass 𝒞) :=
          integral_empiricalSupDiscrepancy_le_two_mul_of_bdd Q hcount.indicatorClass
            (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
            (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
      _ ≤ 2 * ((35 / 4 : ℝ) * √((d : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hrad zero_le_two
      _ = (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) := by ring
  have hint : ∀ f ∈ indicatorClass 𝒞, Integrable f Q := fun f hf ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all Q fun a ↦
        (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hsub : {x : Fin m → α |
      (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) + t ≤
        empiricalSupDiscrepancy Q (indicatorClass 𝒞) x} ⊆
      {x : Fin m → α | t ≤ empiricalSupDiscrepancy Q (indicatorClass 𝒞) x -
        ∫ y, empiricalSupDiscrepancy Q (indicatorClass 𝒞) y
          ∂Measure.pi (fun _ : Fin m ↦ Q)} :=
    fun _ hx ↦ by dsimp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  simpa only [Fintype.card_fin, one_pow, div_one] using
    measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := Fin m) Q hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) hint zero_lt_one
      (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) ht

/-- Repaired log-free finite-sample VC generalization bound over arbitrary query families:
for `1 ≤ m`, `1 ≤ M`, `0 < δ ≤ 1`, and any `d : ℕ` with `HasVCDimLe (posSetFamily C) d`, with
probability at least `1 - δ` over `xC ~ Q^⊗m`, simultaneously for all `q : Fin M`,
`|empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤ 35 * √(d / m) + √(2 * log (2 * M / δ) / m)`. -/
theorem prob_forall_query_abs_empiricalMpr_sub_mpr_le_vc {α ιR : Type*} [MeasurableSpace α]
    [Fintype ιR] (Q : Measure α) [IsProbabilityMeasure Q] {m d M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {C : Set (α → ℝ)} (hsep : HasCountablePointwiseDense C)
    (hmeas : ∀ c ∈ C, Measurable c) (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1)
    (hvc : HasVCDimLe (posSetFamily C) d) (xR : Fin M → ιR → α)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α | ∀ q : Fin M,
        |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤
          35 * √((d : ℝ) / (m : ℝ)) + √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ))} := by
  have hm_pos : 0 < m := hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) / δ := by positivity
  have h2M_ge_one : (1 : ℝ) ≤ 2 * (M : ℝ) / δ := (one_le_div hδ).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / δ) := Real.log_nonneg h2M_ge_one
  have hbdd : ∀ c ∈ C, ∀ a, |c a| ≤ 1 := fun c hc a ↦ by
    rcases hbin c hc a with h | h <;> simp [h]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · -- Case `d = 0`: `C` is subsingleton, so Hoeffding directly gives the concentration tail.
    have hsub_C : C.Subsingleton := subsingleton_of_hasVCDimLe_posSetFamily_zero hbin hvc
    rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
    · have huniv : {xC : Fin m → α | ∀ q : Fin M,
          |empiricalMpr (∅ : Set (α → ℝ)) (xR q) xC - mpr (∅ : Set (α → ℝ)) (xR q) Q| ≤
            35 * √(((0 : ℕ) : ℝ) / (m : ℝ)) + √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ))} =
          Set.univ := by
        ext xC
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro q
        simp only [empiricalMpr_def, mpr_eq_sSup, Set.image_empty, Real.sSup_empty, sub_self,
          abs_zero]
        positivity
      rw [huniv, probReal_univ]
      linarith
    · have hC_eq : C = {c₀} :=
        Set.Subset.antisymm (fun c hc ↦ hsub_C hc hc₀) (Set.singleton_subset_iff.mpr hc₀)
      let r : ℝ := √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ))
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hc₀_Icc : ∀ᵐ z ∂Q, c₀ z ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all Q fun z ↦ by
        rcases hbin c₀ hc₀ z with h | h <;> simp [h]
      have hhoef := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding (P := Q)
        hm_pos (hmeas c₀ hc₀) (by norm_num : (-1 : ℝ) < 1) hc₀_Icc hr_nn
      have hhoef_le : 2 * Real.exp (-2 * (m : ℝ) * r ^ 2 / ((1 : ℝ) - -1) ^ 2) ≤ δ := by
        have harg : -2 * (m : ℝ) * r ^ 2 / ((1 : ℝ) - -1) ^ 2 = -Real.log (2 * (M : ℝ) / δ) := by
          dsimp only [r]
          rw [Real.sq_sqrt (by positivity)]
          field_simp [hm_ne]
          ring
        rw [harg, Real.exp_neg, Real.exp_log h2M_pos]
        have hdiv : 2 * (2 * (M : ℝ) / δ)⁻¹ = δ / (M : ℝ) := by field_simp
        rw [hdiv]
        exact div_le_self hδ.le hM1
      let bad : Set (Fin m → α) :=
        {xC : Fin m → α | r ≤ |empiricalExpectation xC c₀ - ∫ z, c₀ z ∂Q|}
      let good : Set (Fin m → α) :=
        {xC : Fin m → α | ∀ q : Fin M,
          |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤
            35 * √(((0 : ℕ) : ℝ) / (m : ℝ)) + r}
      have huniv : Set.univ ⊆ good ∪ bad := by
        intro xC _
        by_cases hbad : xC ∈ bad
        · exact Or.inr hbad
        · refine Or.inl fun q ↦ ?_
          have hlt : |empiricalExpectation xC c₀ - ∫ z, c₀ z ∂Q| < r := lt_of_not_ge hbad
          have hgap := abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy Q hmeas hbdd (xR q) xC
          rw [hC_eq] at hgap ⊢
          rw [empiricalSupDiscrepancy_singleton] at hgap
          have hzero : 35 * √(((0 : ℕ) : ℝ) / (m : ℝ)) = 0 := by simp
          linarith
      have hun : 1 ≤ (Measure.pi fun _ : Fin m ↦ Q).real good +
          (Measure.pi fun _ : Fin m ↦ Q).real bad :=
        (probReal_univ (μ := Measure.pi fun _ : Fin m ↦ Q)).symm.le.trans
          ((measureReal_mono huniv).trans (measureReal_union_le _ _))
      have hbad_le : (Measure.pi fun _ : Fin m ↦ Q).real bad ≤ δ := hhoef.trans hhoef_le
      change 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real good
      linarith
  · -- Case `1 ≤ d`: Haussler packing + dyadic chaining via `VCChaining` + McDiarmid.
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    obtain ⟨C₀, hsub, hcnt, hlim⟩ := hsep
    have hm₀ : ∀ c ∈ C₀, Measurable c := fun c hc ↦ hmeas c (hsub hc)
    have hb₀ : ∀ c ∈ C₀, ∀ a, c a = 1 ∨ c a = -1 := fun c hc ↦ hbin c (hsub hc)
    have hvc₀ : HasVCDimLe (posSetFamily C₀) d := hvc.mono_left (posSetFamily_mono hsub)
    have hcnt₀ : (posSetFamily C₀).Countable := hcnt.image _
    have hmeas₀ : ∀ S ∈ posSetFamily C₀, MeasurableSet S := by
      rintro S ⟨c, hc, rfl⟩
      exact (hm₀ c hc) (measurableSet_singleton 1)
    let t : ℝ := √(Real.log (2 * (M : ℝ) / δ) / (2 * (m : ℝ)))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have htail := measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_baraud Q hm hd_pos hvc₀
      hcnt₀ hmeas₀ ht_nn
    have hexp_le : Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ := by
      have harg : -2 * (m : ℝ) * t ^ 2 = -Real.log (2 * (M : ℝ) / δ) := by
        dsimp only [t]
        rw [Real.sq_sqrt (by positivity)]
        field_simp [hm_ne]
      rw [harg, Real.exp_neg, Real.exp_log h2M_pos]
      have hdiv : (2 * (M : ℝ) / δ)⁻¹ = δ / (2 * (M : ℝ)) := by field_simp
      rw [hdiv]
      exact div_le_self hδ.le (by linarith)
    have h2t_eq : 2 * t = √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ)) := by
      calc 2 * t = √((2 : ℝ) ^ 2) * √(Real.log (2 * (M : ℝ) / δ) / (2 * (m : ℝ))) := by
            rw [Real.sqrt_sq zero_le_two]
        _ = √((2 : ℝ) ^ 2 * (Real.log (2 * (M : ℝ) / δ) / (2 * (m : ℝ)))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ)) := by congr 1; ring
    let bad : Set (Fin m → α) :=
      {xC : Fin m → α |
        (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) + t ≤
          empiricalSupDiscrepancy Q (indicatorClass (posSetFamily C₀)) xC}
    let good : Set (Fin m → α) :=
      {xC : Fin m → α | ∀ q : Fin M,
        |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤
          35 * √((d : ℝ) / (m : ℝ)) + √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ))}
    have huniv : Set.univ ⊆ good ∪ bad := by
      intro xC _
      by_cases hbad : xC ∈ bad
      · exact Or.inr hbad
      · refine Or.inl fun q ↦ ?_
        have hlt : empiricalSupDiscrepancy Q (indicatorClass (posSetFamily C₀)) xC <
            (35 / 2 : ℝ) * √((d : ℝ) / (m : ℝ)) + t := lt_of_not_ge hbad
        have hgap := abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy Q hmeas hbdd (xR q) xC
        have heq_disc := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin m) Q hsub hmeas
          hbdd hlim xC
        have heq_ind := empiricalSupDiscrepancy_eq_two_mul_indicatorClass Q hm₀ hb₀ xC
        linarith
    have hun : 1 ≤ (Measure.pi fun _ : Fin m ↦ Q).real good +
        (Measure.pi fun _ : Fin m ↦ Q).real bad :=
      (probReal_univ (μ := Measure.pi fun _ : Fin m ↦ Q)).symm.le.trans
        ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    linarith [htail.trans hexp_le]

/-- Repaired Proposition 2 (Query Budget Guarantee, Equation (3), `4.statisticaltheory.tex:20-28`):
for binary statistics `c : α → {-1, 1}` with VC dimension at most `d`
(`HasVCDimLe (posSetFamily C) d`) and a countable pointwise-dense subclass, if `1 ≤ M`, `1 ≤ m`,
and `m ≥ 4900 * d / ε² + 8 * log (2 * M / δ) / ε²`, then with probability at least `1 - δ` over
`xC ~ Q^⊗m`, `∀ q : Fin M, |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤ ε`. -/
theorem prob_forall_query_abs_empiricalMpr_sub_mpr_le {α ιR : Type*} [MeasurableSpace α]
    [Fintype ιR] (Q : Measure α) [IsProbabilityMeasure Q] {m d M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {C : Set (α → ℝ)} (hsep : HasCountablePointwiseDense C)
    (hmeas : ∀ c ∈ C, Measurable c) (hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1)
    (hvc : HasVCDimLe (posSetFamily C) d) (xR : Fin M → ιR → α)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm_budget :
      4900 * (d : ℝ) / ε ^ 2 + 8 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Q).real
      {xC : Fin m → α | ∀ q : Fin M, |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤ ε} := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hterm1_nn : 0 ≤ 4900 * (d : ℝ) / ε ^ 2 := by positivity
  have hterm2_nn : 0 ≤ 8 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 := by positivity
  have hm_vc : 4900 * (d : ℝ) / ε ^ 2 ≤ (m : ℝ) := by linarith
  have hm_conc : 8 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 ≤ (m : ℝ) := by linarith
  have hvc_le : 35 * √((d : ℝ) / (m : ℝ)) ≤ ε / 2 := by
    have hsq : (d : ℝ) / (m : ℝ) ≤ (ε / 70) ^ 2 := by
      have hle := (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_vc
      rw [div_le_iff₀ hm_pos]
      nlinarith
    calc 35 * √((d : ℝ) / (m : ℝ))
        ≤ 35 * √((ε / 70) ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by norm_num)
      _ = 35 * (ε / 70) := by rw [Real.sqrt_sq (by linarith)]
      _ = ε / 2 := by ring
  have hconc_le : √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ)) ≤ ε / 2 := by
    have hsq : 2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ) ≤ (ε / 2) ^ 2 := by
      have hle := (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_conc
      rw [div_le_iff₀ hm_pos]
      nlinarith
    calc √(2 * Real.log (2 * (M : ℝ) / δ) / (m : ℝ))
        ≤ √((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  refine (prob_forall_query_abs_empiricalMpr_sub_mpr_le_vc Q hm hM hsep hmeas hbin hvc xR hδ
    hδ1).trans (measureReal_mono fun xC hxC q ↦ ?_)
  exact (hxC q).trans (by linarith)

end QueryBudget

end Papers.arxiv_2407_08571
