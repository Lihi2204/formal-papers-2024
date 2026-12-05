module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.TwoSidedExcursions

/-!
# Section 4.2 Source Statement Discrepancies and Concrete Three-State Counterexample

Commits standard-Lean-axioms disproofs (both general and on an explicit 3-state irreducible
Markov chain `(errataChainP3, errataChainPi3)` on `Fin 2 ⊕ Fin 1` satisfying every standing
hypothesis) for literal Section 4.2 statement discrepancies in Pierre Collet and Servet Martínez,
*"Maxentropy completion and properties of some partially defined Stationary Markov chains"*
(`arXiv:2402.14019`, `obsres6.7.tex`).

## Main declarations

* `Papers.arxiv_2402_14019.errataChainP3`, `Papers.arxiv_2402_14019.errataChainPi3`,
  `Papers.arxiv_2402_14019.errataChain3_satisfies_hypotheses`: explicit 3-state irreducible
  stationary chain satisfying `(H1)`, `(H2)`, `(blockII P).IsIrreducible`, and
  `(blockEE P).IsIrreducible`.
* `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalGap_neg_one_ne_geometric`,
  `Papers.arxiv_2402_14019.palmStageMeasure_renewalGap_neg_one_ne_geometric`,
  `Papers.arxiv_2402_14019.disproof_source_eqnxid0_at_neg_one`: refutation of literal
  `\label{eqnxid0}` (`n ∈ ℤ \ {0}`) at the straddling interval `n = -1`.
* `Papers.arxiv_2402_14019.palmStageMeasure_eval_neg_one_renewalTime_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_eval_neg_one_ne_piHatI`,
  `Papers.arxiv_2402_14019.disproof_source_eqsecond_at_neg_one`: refutation of literal
  `\label{eqsecond}` (`∀ n ∈ ℤ`) at `n = -1`.
* `Papers.arxiv_2402_14019.literalStageGap`,
  `Papers.arxiv_2402_14019.initStageMeasure_literal_collision_eq`,
  `Papers.arxiv_2402_14019.initStageMeasure_literalStageGap_one_ne_geometric`,
  `Papers.arxiv_2402_14019.disproof_source_literalStageGap`: positive-measure index collision
  and non-geometric gap under the literal offset `S_{n+1} = S_n + τ^n`.
* `Papers.arxiv_2402_14019.twoSidedChainLaw_neg_one_excursion_cond_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_neg_one_excursion_cond_ne_initial`,
  `Papers.arxiv_2402_14019.disproof_source_eqa3_at_neg_one`,
  `Papers.arxiv_2402_14019.excursion_index_card_ne`: refutation of literal `\label{eqa3}` at
  `n = -1` and excursion index count mismatch.

## Source correspondence

* Section 4.2, Equations,,, Figure 2
  (`fig6_04.pdf`), and `obsres6.7.tex` lines 1263, 1279, 1410–1413, 1463, 1490, 1497, 1530–1532.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ConcreteWitness

/-- Stationary distribution $\pi = (1/4, 1/4, 1/2)$ on `Fin 2 ⊕ Fin 1` for the Section 4.2
counterexample witness. -/
@[expose] noncomputable def errataChainPi3 : Fin 2 ⊕ Fin 1 → ℝ :=
  Sum.elim ![1 / 4, 1 / 4] ![1 / 2]

theorem errataChainPi3_def :
    errataChainPi3 = Sum.elim ![1 / 4, 1 / 4] ![1 / 2] := rfl

/-- Transition matrix $P$ on `Fin 2 ⊕ Fin 1` for the Section 4.2 counterexample witness, with
`blockII = !![1/4, 1/2; 1/4, 0]`, `blockIE = !![1/4; 3/4]`, `blockEI = !![1/4, 1/4]`, and
`blockEE = !![1/2]`. -/
@[expose] noncomputable def errataChainP3 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fun a b ↦ match a, b with
  | .inl 0, .inl 0 => 1 / 4
  | .inl 0, .inl 1 => 1 / 2
  | .inl 0, .inr 0 => 1 / 4
  | .inl 1, .inl 0 => 1 / 4
  | .inl 1, .inl 1 => 0
  | .inl 1, .inr 0 => 3 / 4
  | .inr 0, .inl 0 => 1 / 4
  | .inr 0, .inl 1 => 1 / 4
  | .inr 0, .inr 0 => 1 / 2

theorem errataChainP3_def :
    errataChainP3 = (fun a b ↦ match a, b with
      | .inl 0, .inl 0 => 1 / 4
      | .inl 0, .inl 1 => 1 / 2
      | .inl 0, .inr 0 => 1 / 4
      | .inl 1, .inl 0 => 1 / 4
      | .inl 1, .inl 1 => 0
      | .inl 1, .inr 0 => 3 / 4
      | .inr 0, .inl 0 => 1 / 4
      | .inr 0, .inl 1 => 1 / 4
      | .inr 0, .inr 0 => 1 / 2) := rfl

scoped instance instMeasurableSingletonClassFin2SumFin1 :
    MeasurableSingletonClass (Fin 2 ⊕ Fin 1) where
  measurableSet_singleton x := by
    cases x with
    | inl i =>
      exact ⟨show MeasurableSet (Sum.inl ⁻¹' ({Sum.inl i} : Set (Fin 2 ⊕ Fin 1))) by
          rw [show Sum.inl ⁻¹' ({Sum.inl i} : Set (Fin 2 ⊕ Fin 1)) = {i} by ext; simp]
          exact measurableSet_singleton i,
        show MeasurableSet (Sum.inr ⁻¹' ({Sum.inl i} : Set (Fin 2 ⊕ Fin 1))) by
          rw [show Sum.inr ⁻¹' ({Sum.inl i} : Set (Fin 2 ⊕ Fin 1)) = ∅ by ext; simp]
          exact MeasurableSet.empty⟩
    | inr d =>
      exact ⟨show MeasurableSet (Sum.inl ⁻¹' ({Sum.inr d} : Set (Fin 2 ⊕ Fin 1))) by
          rw [show Sum.inl ⁻¹' ({Sum.inr d} : Set (Fin 2 ⊕ Fin 1)) = ∅ by ext; simp]
          exact MeasurableSet.empty,
        show MeasurableSet (Sum.inr ⁻¹' ({Sum.inr d} : Set (Fin 2 ⊕ Fin 1))) by
          rw [show Sum.inr ⁻¹' ({Sum.inr d} : Set (Fin 2 ⊕ Fin 1)) = {d} by ext; simp]
          exact measurableSet_singleton d⟩

theorem errataChain3_isRowStochastic : IsStochasticMatrix errataChainP3 := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases a with i | d <;> rcases b with j | e
    · fin_cases i <;> fin_cases j <;> norm_num [errataChainP3]
    · fin_cases i <;> fin_cases e; all_goals norm_num [errataChainP3]
    · fin_cases d; fin_cases j <;> norm_num [errataChainP3]
    · fin_cases d; fin_cases e; norm_num [errataChainP3]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rcases a with i | d
    · fin_cases i <;> norm_num [errataChainP3]
    · fin_cases d; norm_num [errataChainP3]

theorem errataChain3_isPositiveDist : IsPositiveDist errataChainPi3 := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · rcases a with i | d
    · fin_cases i <;> norm_num [errataChainPi3]
    · fin_cases d; norm_num [errataChainPi3]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [errataChainPi3]

theorem errataChain3_isStationary :
    IsStationaryMeasure errataChainP3 errataChainPi3 := by
  funext b
  change ∑ a : Fin 2 ⊕ Fin 1, errataChainPi3 a * errataChainP3 a b = errataChainPi3 b
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  rcases b with j | e
  · fin_cases j <;> norm_num [errataChainP3, errataChainPi3]
  · fin_cases e; norm_num [errataChainP3, errataChainPi3]

theorem errataChain3_piMassI : piMassI errataChainPi3 = 1 / 2 := by
  rw [piMassI_def, Fin.sum_univ_two]; norm_num [errataChainPi3]

theorem errataChain3_piMassE : piMassE errataChainPi3 = 1 / 2 := by
  rw [piMassE_def, Fin.sum_univ_one]; norm_num [errataChainPi3]

theorem errataChain3_h1 : SatisfiesH1 errataChainP3 errataChainPi3 := by
  intro d i
  fin_cases d; fin_cases i <;> norm_num [errataChainP3, errataChainPi3]

theorem errataChain3_h2 : SatisfiesH2 errataChainP3 errataChainPi3 := by
  intro e
  fin_cases e
  rw [errataChain3_piMassE, Fin.sum_univ_one]
  norm_num [errataChainP3, errataChainPi3]

/-- **Non-vacuity**: `(errataChainP3, errataChainPi3)` satisfies every standing hypothesis of the
paper (row-stochastic, irreducible on `I ⊕ E`, `I`, and `E`, positive stationary vector, `(H1)`,
`(H2)`), with `π(I) = 1/2`, `π(E) = 1/2`, `π̂_I = ![1/2, 1/2]`, and `π̂_E = ![1]`. -/
theorem errataChain3_satisfies_hypotheses :
    IsStochasticMatrix errataChainP3 ∧
      errataChainP3.IsIrreducible ∧
      (blockII errataChainP3).IsIrreducible ∧
      (blockEE errataChainP3).IsIrreducible ∧
      IsPositiveDist errataChainPi3 ∧
      IsStationaryMeasure errataChainP3 errataChainPi3 ∧
      SatisfiesH1 errataChainP3 errataChainPi3 ∧
      SatisfiesH2 errataChainP3 errataChainPi3 ∧
      piMassI errataChainPi3 = 1 / 2 ∧
      piMassE errataChainPi3 = 1 / 2 ∧
      piHatI errataChainPi3 = ![1 / 2, 1 / 2] ∧
      piHatE errataChainPi3 = ![1] := by
  have hP := errataChain3_isRowStochastic
  have hP_irr : errataChainP3.IsIrreducible := by
    refine ⟨hP.1, fun a b ↦ ?_⟩
    let : Quiver (Fin 2 ⊕ Fin 1) := Matrix.toQuiver errataChainP3
    have h0_to : ∀ c : Fin 2 ⊕ Fin 1, 0 < errataChainP3 (.inl 0) c := fun c ↦ by
      rcases c with j | e
      · fin_cases j <;> norm_num [errataChainP3]
      · fin_cases e; norm_num [errataChainP3]
    have h_to0 : ∀ c : Fin 2 ⊕ Fin 1, 0 < errataChainP3 c (.inl 0) := fun c ↦ by
      rcases c with i | d
      · fin_cases i <;> norm_num [errataChainP3]
      · fin_cases d; norm_num [errataChainP3]
    exact ⟨(Quiver.Path.nil.cons (PLift.up (h_to0 a))).cons (PLift.up (h0_to b)), by simp⟩
  have hII_irr : (blockII errataChainP3).IsIrreducible := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [blockII_apply] <;> norm_num [errataChainP3]
    · let : Quiver (Fin 2) := Matrix.toQuiver (blockII errataChainP3)
      have h0_to : ∀ c : Fin 2, 0 < blockII errataChainP3 0 c := fun c ↦ by
        fin_cases c <;> simp only [blockII_apply] <;> norm_num [errataChainP3]
      have h_to0 : ∀ c : Fin 2, 0 < blockII errataChainP3 c 0 := fun c ↦ by
        fin_cases c <;> simp only [blockII_apply] <;> norm_num [errataChainP3]
      exact ⟨(Quiver.Path.nil.cons (PLift.up (h_to0 i))).cons (PLift.up (h0_to j)),
        by simp only [Quiver.Path.length_cons]; omega⟩
  have hEE_irr : (blockEE errataChainP3).IsIrreducible := by
    refine ⟨fun d e ↦ ?_, fun d e ↦ ?_⟩
    · fin_cases d; fin_cases e; simp only [blockEE_apply]; norm_num [errataChainP3]
    · fin_cases d; fin_cases e
      let : Quiver (Fin 1) := Matrix.toQuiver (blockEE errataChainP3)
      have h00 : 0 < blockEE errataChainP3 0 0 := by
        simp only [blockEE_apply]; norm_num [errataChainP3]
      exact ⟨Quiver.Path.nil.cons (PLift.up h00),
        by simp only [Quiver.Path.length_cons]; omega⟩
  have hpiHatI : piHatI errataChainPi3 = ![1 / 2, 1 / 2] := by
    ext i; rw [piHatI_apply, errataChain3_piMassI]
    fin_cases i <;> norm_num [errataChainPi3]
  have hpiHatE : piHatE errataChainPi3 = ![1] := by
    ext d; rw [piHatE_apply, errataChain3_piMassE]
    fin_cases d; norm_num [errataChainPi3]
  exact ⟨hP, hP_irr, hII_irr, hEE_irr, errataChain3_isPositiveDist, errataChain3_isStationary,
    errataChain3_h1, errataChain3_h2, errataChain3_piMassI, errataChain3_piMassE,
    hpiHatI, hpiHatE⟩

end ConcreteWitness

section Disproofs

variable {I E : Type*}

/-- General refutation of literal `\label{eqnxid0}` (`obsres6.7.tex`, lines 1263 & 1497): under
`twoSidedChainLaw`, for any chain with nonempty `I` and `E`, the straddling gap `S^X_0 - S^X_{-1}`
at `n = -1 ∈ ℤ \ {0}` is size-biased, so `ℙ(S^X_0 - S^X_{-1} = 1) = π(I)^2 ≠ π(I)`. -/
theorem twoSidedChainLaw_renewalGap_neg_one_ne_geometric [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (1 : ℤ)} ≠
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (1 - 1)) := by
  have hgap := twoSidedChainLaw_renewalGap_neg_one_eq hP hstat hpi hH1 hH2 (m := 1) le_rfl
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hgap ⊢
  rw [hgap]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hI_lt : piMassI pi < 1 := piMassI_lt_one hpi
  intro heq
  have hsq : (piMassI pi) ^ 2 = piMassI pi :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hI_pos.le).mp heq
  nlinarith

/-- Palm-space version of `twoSidedChainLaw_renewalGap_neg_one_ne_geometric` for `S_0 - S_{-1}`. -/
theorem palmStageMeasure_renewalGap_neg_one_ne_geometric [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (1 : ℤ)} ≠
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (1 - 1)) := by
  have hgap := palmStageMeasure_renewalGap_neg_one_eq hP hstat hpi hH1 (m := 1) le_rfl
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hgap ⊢
  rw [hgap]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hI_lt : piMassI pi < 1 := piMassI_lt_one hpi
  intro heq
  have hsq : (piMassI pi) ^ 2 = piMassI pi :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hI_pos.le).mp heq
  nlinarith

/-- Concrete witness refuting literal `\label{eqnxid0}` (`obsres6.7.tex`, lines 1263 & 1497):
on `(errataChainP3, errataChainPi3)`, at `n = -1 ∈ ℤ \ {0}`, `ℙ(S^X_0 - S^X_{-1} = 1) = 1/4 ≠ 1/2`,
while `n = 0` satisfies `Geometric(1/2)`. -/
theorem disproof_source_eqnxid0_at_neg_one :
    let μ := twoSidedChainLaw errataChain3_isRowStochastic errataChain3_isStationary
      errataChain3_isPositiveDist.isProbDist
    μ {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = 1} = ENNReal.ofReal (1 / 4) ∧
      ENNReal.ofReal (piMassI errataChainPi3 * (piMassE errataChainPi3) ^ (1 - 1)) =
        ENNReal.ofReal (1 / 2) ∧
      μ {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = 1} ≠
        ENNReal.ofReal (piMassI errataChainPi3 * (piMassE errataChainPi3) ^ (1 - 1)) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        μ {x | twoSidedRenewalTimeX (0 + 1) x - twoSidedRenewalTimeX 0 x = (m : ℤ)} =
          ENNReal.ofReal (1 / 2 * (1 / 2 : ℝ) ^ (m - 1))) := by
  intro μ
  have hneg := twoSidedChainLaw_renewalGap_neg_one_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2
    (m := 1) le_rfl
  rw [errataChain3_piMassI] at hneg
  have hval : ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 * (piMassE errataChainPi3) ^ (1 - 1) = 1 / 4 := by
    norm_num
  rw [hval] at hneg
  have hgeo : ENNReal.ofReal (piMassI errataChainPi3 * (piMassE errataChainPi3) ^ (1 - 1)) =
      ENNReal.ofReal (1 / 2) := by
    rw [errataChain3_piMassI]; norm_num
  refine ⟨by simpa [μ] using hneg, hgeo, ?_, fun {m} hm ↦ ?_⟩
  · exact twoSidedChainLaw_renewalGap_neg_one_ne_geometric errataChain3_isRowStochastic
      errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2
  · have hpos := twoSidedChainLaw_renewalGap_eq_geometric errataChain3_isRowStochastic
      errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2
      (n := 0) (by omega) hm
    rwa [errataChain3_piMassI, errataChain3_piMassE] at hpos

/-- Palm-space distribution of `W_{S_{-1}}`:
`ℙ(W_{S_{-1}} = i) = π(i) (1 + ∑_{d ∈ E} P(i, d) / π(I))`. -/
theorem palmStageMeasure_eval_neg_one_renewalTime_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (i : I) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1) ω = .inl i} =
      ENNReal.ofReal (pi (.inl i) * (1 + (∑ d : E, blockIE P i d) / piMassI pi)) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E | x (twoSidedRenewalTimeX (-1) x) = .inl i} := by
    simpa using measurableSet_eval_twoSidedRenewalTimeX (-1) 0 (.inl i)
  rw [← twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1) ω = .inl i})
      fun ω hω ↦ by simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω (-1)],
    twoSidedChainLaw_eval_neg_one_renewalTime_eq hP hstat hpi hH1 hH2 i]

/-- General refutation of literal `\label{eqsecond}` (`obsres6.7.tex`, line 1490): whenever the
exit probability from `i : I` into `E` differs from `π(E)`, `ℙ(X_{S^X_{-1}} = i) ≠ π̂_I(i)`. -/
theorem twoSidedChainLaw_eval_neg_one_ne_piHatI [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {i : I}
    (hne : ∑ d : E, blockIE P i d ≠ piMassE pi) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | x (twoSidedRenewalTimeX (-1) x) = .inl i} ≠
      ENNReal.ofReal (piHatI pi i) := by
  rw [twoSidedChainLaw_eval_neg_one_renewalTime_eq hP hstat hpi hH1 hH2 i]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hpi_i : 0 < pi (.inl i) := hpi.1 (.inl i)
  have hrhs_nn : 0 ≤ piHatI pi i := (piHatI_isPositiveDist hpi.1).1 i |>.le
  have hlhs_nn : 0 ≤ pi (.inl i) * (1 + (∑ d : E, blockIE P i d) / piMassI pi) :=
    mul_nonneg hpi_i.le (add_nonneg zero_le_one
      (div_nonneg (Finset.sum_nonneg fun d _ ↦ hP.1 _ _) hI_pos.le))
  intro heq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp heq
  rw [piHatI_apply, mul_comm (piMassI pi)⁻¹ _] at hreal
  have h1 : 1 + (∑ d : E, blockIE P i d) / piMassI pi = (piMassI pi)⁻¹ :=
    mul_left_cancel₀ hpi_i.ne' hreal
  have hsum : piMassI pi + ∑ d : E, blockIE P i d = 1 := by
    have hmul := congrArg (· * piMassI pi) h1
    field_simp [hI_pos.ne'] at hmul
    exact hmul
  have htot := piMassI_add_piMassE_eq_one hpi.isProbDist
  exact hne (by linarith)

/-- Concrete witness refuting literal `\label{eqsecond}` (`obsres6.7.tex`, line 1490): on
`(errataChainP3, errataChainPi3)`, `ℙ(X_{S^X_{-1}} = .inl 0) = ℙ(W_{S_{-1}} = .inl 0) = 3/8 ≠ 1/2 =
π̂_I(0)`, whereas `0 ≤ n` yields `π̂_I(0) = 1/2`. -/
theorem disproof_source_eqsecond_at_neg_one :
    let μ := twoSidedChainLaw errataChain3_isRowStochastic errataChain3_isStationary
      errataChain3_isPositiveDist.isProbDist
    let μP := palmStageMeasure errataChain3_isRowStochastic errataChain3_isStationary
      errataChain3_isPositiveDist errataChain3_h1
    μ {x | x (twoSidedRenewalTimeX (-1) x) = .inl 0} = ENNReal.ofReal (3 / 8) ∧
      μP {ω | twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1) ω = .inl 0} =
        ENNReal.ofReal (3 / 8) ∧
      ENNReal.ofReal (piHatI errataChainPi3 0) = ENNReal.ofReal (1 / 2) ∧
      μ {x | x (twoSidedRenewalTimeX (-1) x) = .inl 0} ≠
        ENNReal.ofReal (piHatI errataChainPi3 0) ∧
      (∀ {n : ℤ}, 0 ≤ n →
        μ {x | x (twoSidedRenewalTimeX n x) = .inl 0} = ENNReal.ofReal (1 / 2)) := by
  intro μ μP
  have hexit : (∑ d : Fin 1, blockIE errataChainP3 (0 : Fin 2) d) = 1 / 4 := by
    rw [Fin.sum_univ_one]; simp only [blockIE_apply]; norm_num [errataChainP3]
  have hpi0 : errataChainPi3 (.inl 0) = 1 / 4 := by norm_num [errataChainPi3]
  have hhat0 : piHatI errataChainPi3 0 = 1 / 2 := by
    rw [piHatI_apply, errataChain3_piMassI, hpi0]; norm_num
  have hx := twoSidedChainLaw_eval_neg_one_renewalTime_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2 0
  have hw := palmStageMeasure_eval_neg_one_renewalTime_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2 0
  rw [hexit, hpi0, errataChain3_piMassI] at hx hw
  have h38 : (1 / 4 : ℝ) * (1 + (1 / 4 : ℝ) / (1 / 2 : ℝ)) = 3 / 8 := by norm_num
  rw [h38] at hx hw
  refine ⟨hx, hw, by rw [hhat0], ?_, fun {n} hn ↦ ?_⟩
  · exact twoSidedChainLaw_eval_neg_one_ne_piHatI errataChain3_isRowStochastic
      errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2
      (i := 0) (by rw [hexit, errataChain3_piMassE]; norm_num)
  · have hpos := twoSidedChainLaw_eval_pos_renewalTime_eq errataChain3_isRowStochastic
      errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2
      hn 0
    rwa [hhat0] at hpos

/-- Literal inter-renewal step `if G_n = 1 then 1 else τ^n` from `obsres6.7.tex` lines 1410,
1463 and Figure 2 (`fig6_04.pdf`), omitting the `+ 1` offset required after `W_{S_n+1} ∈ E`. -/
@[expose] noncomputable def literalStageGap (τ : RenewalStage I E) : ℕ :=
  if τ.2.2.1 then 1 else firstHitI τ.2.2.2

theorem literalStageGap_def (τ : RenewalStage I E) :
    literalStageGap τ = if τ.2.2.1 then 1 else firstHitI τ.2.2.2 := rfl

/-- On `{τ | τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = 1}`, `literalStageGap τ = 1` collides
`W_{S_{n+1}} = .inl Y_{n+1}` with `W_{S_n+1} = .inr (U_n(Y_n))`, and this collision event has
positive probability `π(E) π(I) > 0` under `initStageMeasure`. -/
theorem initStageMeasure_literal_collision_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    initStageMeasure hP pi {τ | τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = 1} =
      ENNReal.ofReal (piMassE pi * piMassI pi) := by
  have hset : {τ : RenewalStage I E | τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = 1} =
      {τ | stageGap τ = 2} := by
    ext τ; simp only [Set.mem_ofPred_eq, stageGap_def]
    cases hgf : τ.2.2.1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hset, initStageMeasure_stageGap_eq hP hstat hpi hH1 (m := 2) (by omega)]
  simp [mul_comm]

/-- Under the literal offset `literalStageGap`, `ℙ(literalStageGap = 1) = π(I) + π(E)π(I)`. -/
theorem initStageMeasure_literalStageGap_one_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    initStageMeasure hP pi {τ | literalStageGap τ = 1} =
      ENNReal.ofReal (piMassI pi + piMassE pi * piMassI pi) := by
  have h1 : {τ : RenewalStage I E | stageGap τ = 1} = {τ | τ.2.2.1 = true} := by
    ext τ; simp only [Set.mem_ofPred_eq, stageGap_def]
    cases hgf : τ.2.2.1 with
    | true => simp
    | false =>
      have := one_le_firstHitI τ.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
  have h2 : {τ : RenewalStage I E | stageGap τ = 2} =
      {τ | τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = 1} := by
    ext τ; simp only [Set.mem_ofPred_eq, stageGap_def]
    cases hgf : τ.2.2.1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hunion : {τ : RenewalStage I E | literalStageGap τ = 1} =
      {τ | stageGap τ = 1} ∪ {τ | stageGap τ = 2} := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_union, literalStageGap_def, h1, h2]
    cases hgf : τ.2.2.1 <;> simp
  have hdisj : Disjoint {τ : RenewalStage I E | stageGap τ = 1}
      {τ : RenewalStage I E | stageGap τ = 2} := by
    rw [Set.disjoint_left]; intro τ hτ1 hτ2
    simp only [Set.mem_ofPred_eq] at hτ1 hτ2; omega
  have hm2 : MeasurableSet {τ : RenewalStage I E | stageGap τ = 2} :=
    (measurableSet_singleton 2).preimage measurable_stageGap
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi.1
  rw [hunion, measure_union hdisj hm2,
    initStageMeasure_stageGap_eq hP hstat hpi hH1 (m := 1) le_rfl,
    initStageMeasure_stageGap_eq hP hstat hpi hH1 (m := 2) (by omega),
    ← ENNReal.ofReal_add (mul_nonneg hI_pos.le (pow_nonneg hE_pos.le _))
      (mul_nonneg hI_pos.le (pow_nonneg hE_pos.le _))]
  congr 1; ring

/-- General refutation of `Geometric(π(I))` for `literalStageGap`: `ℙ(literalStageGap = 1) ≠ π(I)`
whenever `I` and `E` are nonempty. -/
theorem initStageMeasure_literalStageGap_one_ne_geometric [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    initStageMeasure hP pi {τ | literalStageGap τ = 1} ≠ ENNReal.ofReal (piMassI pi) := by
  rw [initStageMeasure_literalStageGap_one_eq hP hstat hpi hH1]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi.1
  intro heq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg hI_pos.le (mul_nonneg hE_pos.le hI_pos.le)) hI_pos.le).mp heq
  nlinarith [mul_pos hE_pos hI_pos]

/-- Concrete witness refuting the literal offset `S_{n+1} = S_n + τ^n` (`obsres6.7.tex`, lines
1410, 1463, `fig6_04.pdf`): on `(errataChainP3, errataChainPi3)`, the index collision event
`{G = false ∧ τ = 1}` has probability `1/4 > 0`, and `ℙ(literalStageGap = 1) = 3/4 ≠ 1/2`. -/
theorem disproof_source_literalStageGap :
    let μ := initStageMeasure errataChain3_isRowStochastic errataChainPi3
    μ {τ | τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = 1} = ENNReal.ofReal (1 / 4) ∧
      μ {τ | literalStageGap τ = 1} = ENNReal.ofReal (3 / 4) ∧
      μ {τ | literalStageGap τ = 1} ≠ ENNReal.ofReal (piMassI errataChainPi3) := by
  intro μ
  have hcol := initStageMeasure_literal_collision_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1
  have hgap := initStageMeasure_literalStageGap_one_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1
  rw [errataChain3_piMassE, errataChain3_piMassI] at hcol hgap
  norm_num at hcol hgap
  exact ⟨hcol, hgap, initStageMeasure_literalStageGap_one_ne_geometric
    errataChain3_isRowStochastic errataChain3_isStationary
    errataChain3_isPositiveDist errataChain3_h1⟩

/-- Exact conditional excursion distribution across the straddling interval
`[S^X_{-1} + 1, S^X_0 - 1]` given `2 ≤ S^X_0 - S^X_{-1}`: differs from `initialExcursionLaw`
by the size-bias factor `(M + 2) π(I) / (1 + π(I))`. -/
theorem twoSidedChainLaw_neg_one_excursion_cond_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (M : ℕ) (d : Fin (M + 1) → E) :
    (twoSidedChainLaw hP hstat hpi.isProbDist)[
        {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} |
        {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}] =
      ENNReal.ofReal (((M + 2 : ℝ) * piMassI pi) / (1 + piMassI pi)) *
        initialExcursionLaw hP pi
          (goodExcursionSet I E ∩
            {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  let G : Set (ℤ → I ⊕ E) :=
    {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}
  let A : Set (ℤ → I ⊕ E) :=
    {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (M + 2 : ℤ) ∧
      ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)}
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2 : ℤ))).preimage
      ((measurable_twoSidedRenewalTimeX 0).sub (measurable_twoSidedRenewalTimeX (-1)))
  have hGA : G ∩ A = A := Set.inter_eq_right.mpr fun x ⟨hgap, _⟩ ↦ by dsimp [G]; omega
  have hG_compl : Gᶜ =
      {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (1 : ℤ)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G]
    have hlt : twoSidedRenewalTimeX (-1) x < twoSidedRenewalTimeX 0 x :=
      twoSidedRenewalTimeX_strictMono x (show (-1 : ℤ) < 0 by omega)
    omega
  have hG_val : twoSidedChainLaw hP hstat hpi.isProbDist G =
      ENNReal.ofReal (piMassE pi * (1 + piMassI pi)) := by
    have h1 := twoSidedChainLaw_renewalGap_neg_one_eq hP hstat hpi hH1 hH2 (m := 1) le_rfl
    have hsum := measure_add_measure_compl hG_meas
      (μ := twoSidedChainLaw hP hstat hpi.isProbDist)
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h1
    rw [measure_univ, hG_compl, h1] at hsum
    have hE_eq : piMassE pi = 1 - piMassI pi := by
      linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
    have h1sub : 1 - (piMassI pi) ^ 2 = piMassE pi * (1 + piMassI pi) := by
      rw [hE_eq]; ring
    calc
      twoSidedChainLaw hP hstat hpi.isProbDist G
        = twoSidedChainLaw hP hstat hpi.isProbDist G + ENNReal.ofReal ((piMassI pi) ^ 2) -
            ENNReal.ofReal ((piMassI pi) ^ 2) :=
          (ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top).symm
      _ = 1 - ENNReal.ofReal ((piMassI pi) ^ 2) := by rw [hsum]
      _ = ENNReal.ofReal (1 - (piMassI pi) ^ 2) := by
          rw [ENNReal.ofReal_sub 1 (sq_nonneg _), ENNReal.ofReal_one]
      _ = ENNReal.ofReal (piMassE pi * (1 + piMassI pi)) := by rw [h1sub]
  have hI_pos := piMassI_pos hpi.1
  have hE_pos := piMassE_pos hpi.1
  have hden_pos : 0 < piMassE pi * (1 + piMassI pi) := mul_pos hE_pos (by linarith)
  rw [ProbabilityTheory.cond_apply hG_meas, hGA, hG_val,
    twoSidedChainLaw_neg_one_excursion_eq hP hstat hpi hH1 hH2 M d, ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos hden_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
  congr 2
  field_simp [hden_pos.ne', hE_pos.ne']

/-- General refutation of literal `\label{eqa3}` (`obsres6.7.tex`, lines 1530–1532) at the
straddling interval `n = -1 ≠ 0` (`M = 0`): for any nonempty `I`, `E`, and `d : Fin 1 → E`,
the conditional law of `(W_{S_{-1}+1}, ..., W_{S_0-1})` given `2 ≤ S_0 - S_{-1}` is strictly
smaller than `initialExcursionLaw`. -/
theorem twoSidedChainLaw_neg_one_excursion_cond_ne_initial [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (d : Fin 1 → E) :
    (twoSidedChainLaw hP hstat hpi.isProbDist)[
        {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = ((0 : ℕ) + 2 : ℤ) ∧
          ∀ r : Fin (0 + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} |
        {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}] ≠
      initialExcursionLaw hP pi
        (goodExcursionSet I E ∩
          {z | firstHitI z = 0 + 1 ∧ ∀ r : Fin (0 + 1), z r.1 = .inr (d r)}) := by
  rw [twoSidedChainLaw_neg_one_excursion_cond_eq hP hstat hpi hH1 hH2 0 d]
  have hposE := piHatE_isPositiveDist hpi.1
  have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
  have hlaw :
      initialExcursionLaw hP pi
          (goodExcursionSet I E ∩
            {z | firstHitI z = 0 + 1 ∧ ∀ r : Fin (0 + 1), z r.1 = .inr (d r)}) =
        ENNReal.ofReal (piHatE pi (d 0) * piMassI pi) := by
    rw [initialExcursionLaw_def, h0,
      chainPathLaw_firstHitI_from_inr hP hpi hH1 (fun e ↦ (hposE.1 e).le) 0 d]
    simp
  rw [hlaw]
  have hI_pos := piMassI_pos hpi.1
  have hI_lt := piMassI_lt_one hpi
  have hprod_pos : 0 < piHatE pi (d 0) * piMassI pi := mul_pos (hposE.1 (d 0)) hI_pos
  have hfac_nn : 0 ≤ (((0 : ℕ) + 2 : ℝ) * piMassI pi) / (1 + piMassI pi) := by positivity
  rw [← ENNReal.ofReal_mul hfac_nn]
  intro heq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hfac_nn hprod_pos.le) hprod_pos.le).mp heq
  have h1 : (((0 : ℕ) + 2 : ℝ) * piMassI pi) / (1 + piMassI pi) = 1 := by
    conv_rhs at hreal => rw [← one_mul (piHatE pi (d 0) * piMassI pi)]
    exact mul_right_cancel₀ hprod_pos.ne' hreal
  have h2 : ((0 : ℕ) + 2 : ℝ) * piMassI pi = 1 + piMassI pi := by
    have hmul := congrArg (· * (1 + piMassI pi)) h1
    field_simp [(show (0 : ℝ) < 1 + piMassI pi by linarith).ne'] at hmul
    exact hmul
  simp only [Nat.cast_zero, zero_add] at h2
  linarith

/-- Concrete witness refuting literal `\label{eqa3}` (`obsres6.7.tex`, lines 1530–1532) at
`n = -1 ≠ 0`, `M = 0`, `d := fun _ ↦ 0`: conditional probability is `1/3 ≠ 1/2 =
initialExcursionLaw`. -/
theorem disproof_source_eqa3_at_neg_one :
    let μ := twoSidedChainLaw errataChain3_isRowStochastic errataChain3_isStationary
      errataChain3_isPositiveDist.isProbDist
    let d : Fin 1 → Fin 1 := fun _ ↦ 0
    μ[{x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = 2 ∧
          ∀ r : Fin 1, x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} |
        {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}] =
        ENNReal.ofReal (1 / 3) ∧
      initialExcursionLaw errataChain3_isRowStochastic errataChainPi3
        (goodExcursionSet (Fin 2) (Fin 1) ∩
          {z | firstHitI z = 1 ∧ ∀ r : Fin 1, z r.1 = .inr (d r)}) =
        ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (1 / 3) ≠ ENNReal.ofReal (1 / 2) := by
  intro μ d
  have hposE := piHatE_isPositiveDist errataChain3_isPositiveDist.1
  have h0 : (0 : Fin 2 → ℝ) = fun _ : Fin 2 ↦ (0 : ℝ) := rfl
  have hlaw :
      initialExcursionLaw errataChain3_isRowStochastic errataChainPi3
          (goodExcursionSet (Fin 2) (Fin 1) ∩
            {z | firstHitI z = 1 ∧ ∀ r : Fin 1, z r.1 = .inr (d r)}) =
        ENNReal.ofReal (1 / 2) := by
    rw [initialExcursionLaw_def, h0,
      chainPathLaw_firstHitI_from_inr errataChain3_isRowStochastic errataChain3_isPositiveDist
        errataChain3_h1 (fun e ↦ (hposE.1 e).le) 0 d]
    have hhatE0 : piHatE errataChainPi3 (d 0) = 1 := by
      rw [piHatE_apply, errataChain3_piMassE]; dsimp [d]; norm_num [errataChainPi3]
    rw [Fin.prod_univ_zero, mul_one, hhatE0, one_mul, errataChain3_piMassI]
  have hcond := twoSidedChainLaw_neg_one_excursion_cond_eq errataChain3_isRowStochastic
    errataChain3_isStationary errataChain3_isPositiveDist errataChain3_h1 errataChain3_h2 0 d
  have hcond_simp :
      μ[{x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = 2 ∧
            ∀ r : Fin 1, x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} |
          {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}] =
        ENNReal.ofReal (1 / 3) := by
    simp only [Nat.cast_zero, zero_add] at hcond
    rw [show μ[{x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = 2 ∧
            ∀ r : Fin 1, x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} |
          {x | (2 : ℤ) ≤ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x}] =
          ENNReal.ofReal ((2 : ℝ) * piMassI errataChainPi3 / (1 + piMassI errataChainPi3)) *
            initialExcursionLaw errataChain3_isRowStochastic errataChainPi3
              (goodExcursionSet (Fin 2) (Fin 1) ∩
                {z | firstHitI z = 1 ∧ ∀ r : Fin 1, z r.1 = .inr (d r)}) from hcond,
      hlaw, errataChain3_piMassI, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num
  refine ⟨hcond_simp, hlaw, ?_⟩
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at this

/-- Index count mismatch in literal `\label{eqa3}` (`obsres6.7.tex`, line 1531): when
`S_{n+1} - S_n = τ + 1` with `1 ≤ τ`, the excursion strictly between `S_n` and `S_{n+1}` has `τ`
coordinates (matching `Z_0, ..., Z_{τ-1}`), whereas `0 ≤ k ≤ τ - 2` has `τ - 1 ≠ τ` coordinates
(and is empty at `τ = 1`). -/
theorem excursion_index_card_ne (s : ℤ) {τ : ℕ} (hτ : 1 ≤ τ) :
    (Finset.Icc (s + 1) (s + τ)).card = τ ∧
      (Finset.filter (fun k : ℕ ↦ k + 2 ≤ τ) (Finset.range τ)).card = τ - 1 ∧
      (Finset.filter (fun k : ℕ ↦ k + 2 ≤ τ) (Finset.range τ)).card ≠
        (Finset.Icc (s + 1) (s + τ)).card := by
  have h1 : (Finset.Icc (s + 1) (s + τ)).card = τ := by
    rw [Int.card_Icc]; omega
  have h2 : Finset.filter (fun k : ℕ ↦ k + 2 ≤ τ) (Finset.range τ) = Finset.range (τ - 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h3 : (Finset.filter (fun k : ℕ ↦ k + 2 ≤ τ) (Finset.range τ)).card = τ - 1 := by
    rw [h2, Finset.card_range]
  exact ⟨h1, h3, by omega⟩

end Disproofs

end Papers.arxiv_2402_14019
