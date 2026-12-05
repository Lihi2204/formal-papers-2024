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

public import Papers.arxiv_2402_14019.TwoSidedSample

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Two-Sided Regeneration Theorem

Proof of the stationary two-sided version of Theorem 4.1 of Pierre Collet and
Servet Martínez, *"Maxentropy completion and properties of some partially defined Stationary Markov
chains"* (`arXiv:2402.14019`), showing that the Palm spliced renewal-excursion process
`twoSidedProcess` under `palmStageMeasure` has the stationary two-sided Markov chain law
`twoSidedChainLaw`.

## Main declarations

* `Papers.arxiv_2402_14019.twoSidedStageLaw_inter_neg_one_natProj`,
  `Papers.arxiv_2402_14019.markovChainLaw_stageStepMeasure_tail`: conditional factorization of
  `twoSidedStageLaw` at time `-1` and cylinder probability from `stageStepMeasure`.
* `Papers.arxiv_2402_14019.prependECat`,
  `Papers.arxiv_2402_14019.sum_prependECat_piE_mul_blockEE`: pre-labyrinth excursion
  concatenation and stationary sum identity under `(H2)`.
* `Papers.arxiv_2402_14019.twoSidedProcess_natProj_prefixLaw_singleton`,
  `Papers.arxiv_2402_14019.twoSidedProcess_natProj_eq`,
  `Papers.arxiv_2402_14019.twoSidedProcess_measurePreserving_shiftInt`,
  `twoSidedProcess_hasLaw_twoSidedChainLaw`: Theorem 4.1 for `twoSidedProcess` under
  `palmStageMeasure`.

## Source correspondence

* Section 4.2, two-sided Theorem 4.1 in Pierre Collet and Servet Martínez,
  `obsres6.7.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section StageConditionalAndMarginals

variable {I E : Type*}

private theorem measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S A : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ A) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc
    μ A ≤ μ ((S ∩ A) ∪ Sᶜ) := measure_mono fun x hx ↦ by by_cases hs : x ∈ S <;> simp [hs, hx]
    _ ≤ μ (S ∩ A) + μ Sᶜ := measure_union_le _ _
    _ = μ (S ∩ A) := by rw [hS, add_zero]

private theorem markovChainLaw_smul {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞)
    (ν₀ : Measure α) (κ : Kernel α α) [IsMarkovKernel κ] :
    TauCeti.Probability.markovChainLaw (c • ν₀) κ =
      c • TauCeti.Probability.markovChainLaw ν₀ κ := by
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), lintegral_smul_measure, smul_apply,
    smul_eq_mul, Measure.bind_apply hS (Kernel.aemeasurable _)]; rfl

private theorem stageStepMeasure_fst_ne_null [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) (j : I) :
    stageStepMeasure hP pi j {τ : RenewalStage I E | τ.1 ≠ j} = 0 := by
  have hset : {τ : RenewalStage I E | τ.1 ≠ j} =
      ({j} : Set I)ᶜ ×ˢ ((Set.univ : Set I) ×ˢ
        ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E)))) := by ext τ; simp
  rw [hset, stageStepMeasure_def, Measure.sum_apply _ ((measurableSet_singleton j).compl.prod
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod MeasurableSet.univ))), tsum_fintype]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := bernoulliMeasure_isProbability (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) j k)
    (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) j k)
  have := excursionLawFrom_isProbability hP j
  simp [Measure.prod_prod]

/-- Conditional independence of the future stage sequence `natProj τ` given the time `-1` stage
`τ (-1) ∈ H0` whenever all stages in `H0` enter `I` at `i0`. -/
theorem twoSidedStageLaw_inter_neg_one_natProj [Fintype I] [Fintype E] [DecidableEq I]
    [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (i0 : I) {H0 : Set (RenewalStage I E)} (hH0 : MeasurableSet H0)
    (hH0_snd : ∀ τ ∈ H0, τ.2.1 = i0) {B : Set (ℕ → RenewalStage I E)} (hB : MeasurableSet B) :
    have := stageKernel_isMarkov hP hpi.1
    twoSidedStageLaw hP hstat hpi hH1 {τ | τ (-1) ∈ H0 ∧ natProj τ ∈ B} =
      initStageMeasure hP pi H0 *
        TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0) (stageKernel hP pi) B := by
  have := stageKernel_isMarkov hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  let ν := initStageMeasure hP pi
  let κ := stageKernel hP pi
  have hE_meas : MeasurableSet {τ : ℤ → RenewalStage I E | τ (-1) ∈ H0 ∧ natProj τ ∈ B} :=
    (hH0.preimage (measurable_pi_apply (-1))).inter (hB.preimage measurable_natProj)
  have hS0_meas : MeasurableSet {σ : ℕ → RenewalStage I E | σ 0 ∈ H0} :=
    hH0.preimage (measurable_pi_apply 0)
  have hpre_shift : shiftInt ⁻¹' {τ : ℤ → RenewalStage I E | τ (-1) ∈ H0 ∧ natProj τ ∈ B} =
      natProj ⁻¹' ({σ : ℕ → RenewalStage I E | σ 0 ∈ H0} ∩
        TauCeti.Probability.shift (RenewalStage I E) ⁻¹' B) := by
    ext τ
    have hcomp : TauCeti.Probability.shift (RenewalStage I E) (natProj τ) = natProj (shiftInt τ) :=
      funext fun n ↦ by simp [TauCeti.Probability.shift_apply, natProj_apply, shiftInt_apply]
    simp [shiftInt_apply, natProj_apply, hcomp]
  have hlhs : twoSidedStageLaw hP hstat hpi hH1 {τ | τ (-1) ∈ H0 ∧ natProj τ ∈ B} =
      TauCeti.Probability.markovChainLaw ν κ
        ({σ | σ 0 ∈ H0} ∩ TauCeti.Probability.shift (RenewalStage I E) ⁻¹' B) := by
    conv_lhs => rw [← (twoSidedStageLaw_shift_invariant hP hstat hpi hH1).map_eq]
    rw [Measure.map_apply measurable_shiftInt hE_meas, hpre_shift,
      ← Measure.map_apply measurable_natProj
        (hS0_meas.inter (hB.preimage TauCeti.Probability.measurable_shift)),
      twoSidedStageLaw_map_natProj hP hstat hpi hH1]
  let A : Set (Fin 2 → RenewalStage I E) := {u | u 0 ∈ H0}
  have hpreA : (fun (σ : ℕ → RenewalStage I E) (i : Fin 2) ↦ σ i.1) ⁻¹' A =
      {σ : ℕ → RenewalStage I E | σ 0 ∈ H0} := rfl
  have hrestr_map : (((TauCeti.Probability.markovChainLaw ν κ).restrict {σ | σ 0 ∈ H0}).map
      fun σ ↦ σ 1) = (ν H0) • stageStepMeasure hP pi i0 := by
    refine Measure.ext fun C hC ↦ ?_
    have hpre_pair : (fun σ : ℕ → RenewalStage I E ↦ (σ 0, σ 1)) ⁻¹' (H0 ×ˢ C) =
        (fun σ ↦ σ 1) ⁻¹' C ∩ {σ | σ 0 ∈ H0} := by ext σ; simp [and_comm]
    have hcongr : Set.EqOn (fun τ ↦ κ τ C) (fun _ ↦ stageStepMeasure hP pi i0 C) H0 :=
      fun τ hτ ↦ by
        simp [κ, stageKernel_def, Kernel.comap_apply, Kernel.ofFunOfCountable, hH0_snd τ hτ]
    rw [Measure.map_apply (measurable_pi_apply 1) hC,
      Measure.restrict_apply ((measurable_pi_apply 1) hC), ← hpre_pair,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (hH0.prod hC),
      TauCeti.Probability.markovChainLaw_map_pair_succ ν κ 0,
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.compProd_apply_prod hH0 hC,
      setLIntegral_congr_fun hH0 hcongr, setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]
  have hA_meas : MeasurableSet A := hH0.preimage (measurable_pi_apply (0 : Fin 2))
  have hshift_eq := Measure.markovChainLaw_restrict_map_shift_iterate ν κ 1 hA_meas
  rw [hpreA, Function.iterate_one, hrestr_map] at hshift_eq
  rw [hlhs, Set.inter_comm,
    ← Measure.restrict_apply (hB.preimage TauCeti.Probability.measurable_shift),
    ← Measure.map_apply TauCeti.Probability.measurable_shift hB, hshift_eq,
    markovChainLaw_smul, smul_apply, smul_eq_mul]

private theorem measurable_stageEval [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    (i0 : I) (q : ℕ) : Measurable (stageEval (I := I) (E := E) i0 q) := by
  let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
  have hz0_hit : firstHitI z0 = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])
  have hcomp : stageEval (I := I) (E := E) i0 q = reconstructedProcess q ∘ Prod.mk z0 :=
    funext fun σ ↦ (reconstructedProcess_of_ge_renewalTime_zero (ω := (z0, σ))
      (by rw [renewalTime_zero, hz0_hit]; simp)).symm
  rw [hcomp]; exact (measurable_reconstructedProcess q).comp (measurable_const.prodMk measurable_id)

private theorem measurableSet_S_tail [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {R : ℕ} (w' : Fin (R + 1) → I ⊕ E) (i0 : I) :
    MeasurableSet {σ : ℕ → RenewalStage I E | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧
      (σ 0).1 = i0 ∧ ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q} := by
  have heq : {σ : ℕ → RenewalStage I E | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧
        (σ 0).1 = i0 ∧ ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q} =
      (⋂ n : ℕ, (fun σ : ℕ → RenewalStage I E ↦ σ n) ⁻¹' goodStageSet I E) ∩
        ((fun σ : ℕ → RenewalStage I E ↦ (σ 0).1) ⁻¹' {i0}) ∩
        ⋂ q : Fin (R + 1), stageEval i0 q.1 ⁻¹' {w' q} := by ext σ; simp [and_assoc]
  rw [heq]
  exact ((MeasurableSet.iInter fun n ↦ measurableSet_goodStageSet.preimage
      (measurable_pi_apply n)).inter
    ((measurableSet_singleton i0).preimage (measurable_fst.comp (measurable_pi_apply 0)))).inter
    (MeasurableSet.iInter fun q ↦
      (measurableSet_singleton (w' q)).preimage (measurable_stageEval i0 q.1))

/-- Tail cylinder probability of the renewal-stage Markov chain started from
`stageStepMeasure hP pi i0`. -/
theorem markovChainLaw_stageStepMeasure_tail [Fintype I] [Fintype E] [DecidableEq I]
    [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    {R : ℕ} (w' : Fin (R + 1) → I ⊕ E) (i0 : I) (hw'0 : w' 0 = .inl i0) :
    have := stageKernel_isMarkov hP hpi.1
    TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0) (stageKernel hP pi)
      {σ | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧ (σ 0).1 = i0 ∧
        ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q} =
      ENNReal.ofReal (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) := by
  have := stageKernel_isMarkov hP hpi.1
  let S_tail : Set (ℕ → RenewalStage I E) :=
    {σ | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧ (σ 0).1 = i0 ∧
      ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q}
  have hS_meas : MeasurableSet S_tail := measurableSet_S_tail w' i0
  have hdecomp :
      TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) S_tail =
        ∑ j : I, ENNReal.ofReal (piHatI pi j) *
          TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi j)
            (stageKernel hP pi) S_tail := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS_meas (Kernel.aemeasurable _),
      initStageMeasure_def, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul,
      Measure.markovChainLaw_eq_comp (stageStepMeasure hP pi j),
      Measure.bind_apply hS_meas (Kernel.aemeasurable _)]
  have hzero : ∀ j : I, j ≠ i0 →
      TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi j)
        (stageKernel hP pi) S_tail = 0 := fun j hj ↦ by
    have hsub : S_tail ⊆ (fun σ : ℕ → RenewalStage I E ↦ σ 0) ⁻¹' {τ | τ.1 ≠ j} :=
      fun σ hσ heq ↦ hj (heq.symm.trans hσ.2.1)
    have hm : MeasurableSet {τ : RenewalStage I E | τ.1 ≠ j} :=
      ((measurableSet_singleton j).preimage measurable_fst).compl
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) hm,
      TauCeti.Probability.markovChainLaw_map_eval_zero, stageStepMeasure_fst_ne_null hP hpi.1 j]
  rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by rw [hzero j hj, mul_zero])
    (fun hi0 ↦ absurd (Finset.mem_univ i0) hi0)] at hdecomp
  have hfull := stage_product_from_vis hP hpi hH1 w' i0 hw'0
  have hpiHat := piHatI_isPositiveDist hpi.1
  change TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) S_tail =
    _ at hfull
  rw [hdecomp, ENNReal.ofReal_mul (hpiHat.1 i0).le] at hfull
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (hpiHat.1 i0)).ne'
    ENNReal.ofReal_ne_top).mp hfull

end StageConditionalAndMarginals

section PreLabyrinthExcursions

variable {I E : Type*}

/-- Concatenates a length-`r` pre-labyrinth segment `c : Fin r → E` ahead of
`d : Fin (M + 1) → E`. -/
@[expose] def prependECat (r M : ℕ) (c : Fin r → E) (d : Fin (M + 1) → E) : Fin (r + M + 1) → E :=
  fun t ↦ if h : t.1 < r then c ⟨t.1, h⟩ else d ⟨t.1 - r, by omega⟩

theorem prependECat_def (r M : ℕ) (c : Fin r → E) (d : Fin (M + 1) → E) :
    prependECat r M c d = fun t ↦ if h : t.1 < r then c ⟨t.1, h⟩ else d ⟨t.1 - r, by omega⟩ := rfl

@[simp]
theorem prependECat_apply (r M : ℕ) (c : Fin r → E) (d : Fin (M + 1) → E)
    (t : Fin (r + M + 1)) :
    prependECat r M c d t = if h : t.1 < r then c ⟨t.1, h⟩ else d ⟨t.1 - r, by omega⟩ := rfl

private def finConsEquivE (E : Type*) (r : ℕ) : E × (Fin r → E) ≃ (Fin (r + 1) → E) where
  toFun p := Fin.cons p.1 p.2
  invFun c := (c 0, Fin.tail c)
  left_inv p := by ext <;> simp
  right_inv c := Fin.cons_self_tail c

private theorem prependECat_cons_succ (r M : ℕ) (e₀ : E) (c : Fin r → E) (d : Fin (M + 1) → E)
    (s : Fin (r + M + 1)) :
    prependECat (r + 1) M (Fin.cons e₀ c) d ⟨s.1 + 1, by omega⟩ = prependECat r M c d s := by
  simp only [prependECat_apply]
  by_cases hs : s.1 < r
  · rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true hs)]
    exact Fin.cons_succ (α := fun _ ↦ E) e₀ c ⟨s.1, hs⟩
  · rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false hs)]
    congr 1; ext; dsimp; omega

/-- Stationary sum identity over pre-labyrinth prefixes of length `r` under `(H2)`. -/
theorem sum_prependECat_piE_mul_blockEE [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ} (hH2 : SatisfiesH2 P pi)
    (r M : ℕ) (d : Fin (M + 1) → E) :
    ∑ c : Fin r → E,
      pi (.inr (prependECat r M c d 0)) *
        ∏ t : Fin (r + M),
          blockEE P (prependECat r M c d t.castSucc) (prependECat r M c d t.succ) =
      (piMassE pi) ^ r * pi (.inr (d 0)) *
        ∏ s : Fin M, blockEE P (d s.castSucc) (d s.succ) := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, one_mul]
    have h0 : prependECat 0 M default d 0 = d 0 := by
      simp only [prependECat_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.not_lt_zero,
        ↓reduceDIte, tsub_zero]; rfl
    rw [h0, ← Equiv.prod_comp (finCongr (Nat.zero_add M))]; congr 1
  | succ r ih =>
    rw [← Equiv.sum_comp (finConsEquivE E r), Fintype.sum_prod_type, Finset.sum_comm]
    let φ := finCongr (show r + M + 1 = r + 1 + M by omega)
    have hterm : ∀ c : Fin r → E,
        (∑ e₀ : E,
          pi (.inr (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d 0)) *
            ∏ t : Fin (r + 1 + M),
              blockEE P (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d t.castSucc)
                (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d t.succ)) =
          piMassE pi * (pi (.inr (prependECat r M c d 0)) *
            ∏ t : Fin (r + M),
              blockEE P (prependECat r M c d t.castSucc)
                (prependECat r M c d t.succ)) := fun c ↦ by
      have hprod : ∀ e₀ : E,
          pi (.inr (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d 0)) *
            ∏ t : Fin (r + 1 + M),
              blockEE P (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d t.castSucc)
                (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d t.succ) =
            (pi (.inr e₀) * P (.inr e₀) (.inr (prependECat r M c d 0))) *
              ∏ t : Fin (r + M),
                blockEE P (prependECat r M c d t.castSucc)
                  (prependECat r M c d t.succ) := fun e₀ ↦ by
        have hp0 : prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d 0 = e₀ := by
          simp [prependECat_apply, finConsEquivE]
        rw [hp0, ← Equiv.prod_comp φ, Fin.prod_univ_succ]
        have hb0 := prependECat_cons_succ r M e₀ c d 0
        change prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d ⟨1, _⟩ =
          prependECat r M c d 0 at hb0
        have hf0 : blockEE P
            (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d (φ 0).castSucc)
            (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d (φ 0).succ) =
            P (.inr e₀) (.inr (prependECat r M c d 0)) := by
          rw [show prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d (φ 0).castSucc = e₀
              from hp0, show (φ 0).succ = ⟨1, by omega⟩ from rfl, hb0, blockEE_apply]
        have hft : ∀ t : Fin (r + M),
            blockEE P
              (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d (φ t.succ).castSucc)
              (prependECat (r + 1) M (finConsEquivE E r (e₀, c)) d (φ t.succ).succ) =
              blockEE P (prependECat r M c d t.castSucc) (prependECat r M c d t.succ) := fun t ↦ by
          rw [← prependECat_cons_succ r M e₀ c d t.castSucc,
            ← prependECat_cons_succ r M e₀ c d t.succ]; rfl
        rw [hf0]; simp_rw [hft, mul_assoc]
      simp_rw [hprod, ← Finset.sum_mul, hH2 (prependECat r M c d 0), mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, ih]; rw [pow_succ']; ring

theorem sum_piHatI_blockIE_mul_entrance [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH2 : SatisfiesH2 P pi) (e₀ : E) :
    ∑ i : I, piHatI pi i * (∑ e : E, blockIE P i e) * entranceOrDefaultDist P i e₀ =
      pi (.inr e₀) := by
  simp_rw [mul_assoc, sum_blockIE_mul_entranceOrDefaultDist hP.1 _ e₀]
  have hcol : ∑ i : I, piHatI pi i * blockIE P i e₀ =
      (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockIE P i e₀ := by
    simp only [piHatI_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcol, ← piE_eq_inv_piMassI_mul hstat hpi.isProbDist hH2 (piMassI_pos hpi.1).ne' e₀]

theorem measurableSet_stage_snd_false [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] (i0 : I) {Z : Set (ℕ → I ⊕ E)} (hZ : MeasurableSet Z) :
    MeasurableSet {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} :=
  ((measurableSet_singleton i0).preimage (measurable_fst.comp measurable_snd)).inter
    (((measurableSet_singleton false).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      (hZ.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem initStageMeasure_snd_false_apply [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (i0 : I)
    {Z : Set (ℕ → I ⊕ E)} (hZ : MeasurableSet Z) :
    initStageMeasure hP pi {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} =
      ENNReal.ofReal (piHatI pi i0) *
        ∑ i : I, ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
          excursionLawFrom hP i Z := by
  have hmeas := measurableSet_stage_snd_false i0 hZ
  rw [initStageMeasure_def, Measure.sum_apply _ hmeas, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} =
      {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} := by
    ext τ; simp
  have hunion : {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧
        τ.2.2.2 ∈ Z} =
      {τ : RenewalStage I E | τ.1 = i ∧ τ.2.1 = i0 ∧
        τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} ∪
      {τ : RenewalStage I E | τ.1 ≠ i ∧ τ.2.1 = i0 ∧
        τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; tauto
  have hdisj : Disjoint
      {τ : RenewalStage I E | τ.1 = i ∧ τ.2.1 = i0 ∧
        τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z}
      {τ : RenewalStage I E | τ.1 ≠ i ∧ τ.2.1 = i0 ∧
        τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hsub_ne : {τ : RenewalStage I E | τ.1 ≠ i ∧ τ.2.1 = i0 ∧
        τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} ⊆ {τ | τ.1 ≠ i} := fun _ hτ ↦ hτ.1
  have hstep' : stageStepMeasure hP pi i
      {τ : RenewalStage I E | τ.2.1 = i0 ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧ τ.2.2.2 ∈ Z} =
      ENNReal.ofReal (inducedVisibleMatrix P pi i i0) *
        bernoulliMeasure (switchingProb P pi i i0) {false} * excursionLawFrom hP i Z := by
    rw [hunion, measure_union hdisj
        (((measurableSet_singleton i).preimage measurable_fst).compl.inter hmeas),
      measure_mono_null hsub_ne (stageStepMeasure_fst_ne_null hP hpi.1 i), add_zero,
      stageStepMeasure_apply_dirac hP hpi.1 i i0 (measurableSet_singleton false) hZ]
  rw [smul_apply, smul_eq_mul, hset, hstep', bernoulliMeasure_singleton_false]
  have hpiHat := piHatI_isPositiveDist hpi.1
  have hreal : ENNReal.ofReal (piHatI pi i) *
      (ENNReal.ofReal (inducedVisibleMatrix P pi i i0) *
        ENNReal.ofReal (1 - switchingProb P pi i i0)) =
      ENNReal.ofReal (piHatI pi i0) *
        ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) := by
    rw [← ENNReal.ofReal_mul (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i i0),
      inducedVisibleMatrix_mul_one_sub_switchingProb hP.1 (fun a ↦ (hpi.1 a).le) i i0,
      ← ENNReal.ofReal_mul (hpiHat.1 i).le, ← ENNReal.ofReal_mul (hpiHat.1 i0).le]
    congr 1; ring
  rw [show ENNReal.ofReal (piHatI pi i) * (ENNReal.ofReal (inducedVisibleMatrix P pi i i0) *
      ENNReal.ofReal (1 - switchingProb P pi i i0) * excursionLawFrom hP i Z) =
    (ENNReal.ofReal (piHatI pi i) * (ENNReal.ofReal (inducedVisibleMatrix P pi i i0) *
      ENNReal.ofReal (1 - switchingProb P pi i i0))) * excursionLawFrom hP i Z by ring,
    hreal, mul_assoc]

theorem initStageMeasure_false_apply [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) {Z : Set (ℕ → I ⊕ E)} (hZ : MeasurableSet Z) :
    initStageMeasure hP pi {τ : RenewalStage I E | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} =
      ∑ i : I, ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
        excursionLawFrom hP i Z := by
  have hunion : {τ : RenewalStage I E | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} =
      ⋃ j ∈ (Finset.univ : Finset I),
        {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} := by ext τ; simp
  have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint fun j ↦
      {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} :=
    fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hunion, measure_biUnion_finset hdisj fun j _ ↦ measurableSet_stage_snd_false j hZ]
  simp_rw [initStageMeasure_snd_false_apply hP hpi _ hZ, ← Finset.sum_mul]
  have hpiHat := piHatI_isPositiveDist hpi.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hpiHat.1 j).le), hpiHat.2, ENNReal.ofReal_one,
    one_mul]

theorem tsum_piMassI_mul_piMassE_pow [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) :
    ENNReal.ofReal (piMassI pi) * ∑' r : ℕ, ENNReal.ofReal ((piMassE pi) ^ r) = 1 := by
  have hr0 : 0 ≤ piMassE pi := (piMassE_pos hpi.1).le
  have hsum := hasSum_geometric_of_norm_lt_one
    (by rw [Real.norm_of_nonneg hr0]; exact piMassE_lt_one hpi)
  have h1r : 1 - piMassE pi = piMassI pi := by linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ pow_nonneg hr0 r) hsum.summable, hsum.tsum_eq,
    h1r, ← ENNReal.ofReal_mul (piMassI_pos hpi.1).le,
    mul_inv_cancel₀ (piMassI_pos hpi.1).ne', ENNReal.ofReal_one]

theorem tsum_piMassI_mul_pow_mul [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) {f : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ r : ℕ, ENNReal.ofReal (piMassI pi) * f r =
      ENNReal.ofReal (piMassI pi) * ENNReal.ofReal ((piMassE pi) ^ r) * C) :
    (∑' r : ℕ, ENNReal.ofReal (piMassI pi) * f r) = C := by
  simp_rw [h, ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_mul_left, tsum_piMassI_mul_piMassE_pow hpi, one_mul]

private theorem sum_prependECat_excursion_weight [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH2 : SatisfiesH2 P pi) (r M : ℕ) (d : Fin (M + 1) → E) {f : ℝ} (hf : 0 ≤ f) :
    ∑ i : I, ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
      ∑ c : Fin r → E, ENNReal.ofReal (entranceOrDefaultDist P i (prependECat r M c d 0) *
        (∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
          (prependECat r M c d t.succ)) * f) =
      ENNReal.ofReal ((piMassE pi) ^ r *
        (pi (.inr (d 0)) * (∏ s : Fin M, blockEE P (d s.castSucc) (d s.succ)) * f)) := by
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _]
  have hpiHat := piHatI_isPositiveDist hpi.1
  have hterm : ∀ (i : I) (c : Fin r → E),
      ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
        ENNReal.ofReal (entranceOrDefaultDist P i (prependECat r M c d 0) *
          (∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
            (prependECat r M c d t.succ)) * f) =
        ENNReal.ofReal ((piHatI pi i * (∑ e : E, blockIE P i e) *
          entranceOrDefaultDist P i (prependECat r M c d 0)) *
          (∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
            (prependECat r M c d t.succ)) * f) := fun i c ↦ by
    rw [← ENNReal.ofReal_mul (mul_nonneg (hpiHat.1 i).le
      (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))]
    congr 1; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hsum_c : ∀ c : Fin r → E,
      (∑ i : I, ENNReal.ofReal ((piHatI pi i * (∑ e : E, blockIE P i e) *
        entranceOrDefaultDist P i (prependECat r M c d 0)) *
        (∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
          (prependECat r M c d t.succ)) * f)) =
        ENNReal.ofReal ((pi (.inr (prependECat r M c d 0)) *
          ∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
            (prependECat r M c d t.succ)) * f) := fun c ↦ by
    have hnn : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ (piHatI pi i * (∑ e : E, blockIE P i e) *
          entranceOrDefaultDist P i (prependECat r M c d 0)) *
          (∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
            (prependECat r M c d t.succ)) * f := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpiHat.1 i).le
        (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))
        (entranceOrDefaultDist_nonneg hP.1 i _))
        (Finset.prod_nonneg fun t _ ↦ by rw [blockEE_apply]; exact hP.1 _ _)) hf
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_piHatI_blockIE_mul_entrance hP hstat hpi hH2]
  simp_rw [hsum_c]
  have hnn_c : ∀ c ∈ (Finset.univ : Finset (Fin r → E)),
      0 ≤ (pi (.inr (prependECat r M c d 0)) *
        ∏ t : Fin (r + M), blockEE P (prependECat r M c d t.castSucc)
          (prependECat r M c d t.succ)) * f := fun c _ ↦
    mul_nonneg (mul_nonneg (hpi.1 _).le
      (Finset.prod_nonneg fun t _ ↦ by rw [blockEE_apply]; exact hP.1 _ _)) hf
  rw [← ENNReal.ofReal_sum_of_nonneg hnn_c, ← Finset.sum_mul,
    sum_prependECat_piE_mul_blockEE hH2 r M d]
  congr 1; ring

end PreLabyrinthExcursions

section TwoSidedTheorem4_1

variable {I E : Type*}

private lemma inr_getRight_eq {α β : Type*} {x : α ⊕ β} (hx : x.isRight) :
    Sum.inr (x.getRight hx) = x := by cases x <;> [simp at hx; rfl]

private lemma not_isLeft_and_isRight {α β : Type*} {x : α ⊕ β} (hl : x.isLeft)
    (hr : x.isRight) : False := by cases x <;> simp at hl hr

private theorem twoSidedRenewalTime_nat_eq (τ : ℤ → RenewalStage I E) (k : ℕ) (i0 : I) (n : ℕ) :
    twoSidedRenewalTime (n : ℤ) τ k =
      twoSidedRenewalTime 0 τ k + (renewalTime n (fun _ ↦ .inl i0) (natProj τ) : ℤ) := by
  have hz0_hit : firstHitI (fun _ : ℕ ↦ (.inl i0 : I ⊕ E)) = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp)
  induction n with
  | zero => simp [renewalTime_zero, hz0_hit]
  | succ n ih =>
    have hsc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hsc, twoSidedRenewalTime_add_one, ih, renewalTime_succ, stageGap_def, natProj_apply]
    split_ifs <;> push_cast <;> ring

private theorem stageEval_eq_of_interval (i0 : I) {q m : ℕ} (σ : ℕ → RenewalStage I E)
    (hm1 : renewalTime m (fun _ ↦ .inl i0) σ ≤ q)
    (hm2 : q < renewalTime (m + 1) (fun _ ↦ .inl i0) σ) :
    stageEval i0 q σ =
      if q = renewalTime m (fun _ ↦ .inl i0) σ then .inl (σ m).1
      else (σ m).2.2.2 (q - renewalTime m (fun _ ↦ .inl i0) σ - 1) := by
  rw [stageEval_def]
  have hz0_hit : firstHitI (fun _ : ℕ ↦ (.inl i0 : I ⊕ E)) = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp)
  have hz0 : renewalTime 0 (fun _ ↦ .inl i0) σ ≤ q := by
    rw [renewalTime_zero, hz0_hit]; simp
  change (if q = renewalTime (Nat.find (exists_renewalTime_interval (t := q)
      (z' := fun _ ↦ .inl i0) (stages := σ) hz0)) (fun _ ↦ .inl i0) σ then
      .inl (σ (Nat.find (exists_renewalTime_interval (t := q)
        (z' := fun _ ↦ .inl i0) (stages := σ) hz0))).1
    else (σ (Nat.find (exists_renewalTime_interval (t := q)
      (z' := fun _ ↦ .inl i0) (stages := σ) hz0))).2.2.2
      (q - renewalTime (Nat.find (exists_renewalTime_interval (t := q)
        (z' := fun _ ↦ .inl i0) (stages := σ) hz0)) (fun _ ↦ .inl i0) σ - 1)) = _
  have hspec := Nat.find_spec (exists_renewalTime_interval (t := q) (z' := fun _ ↦ .inl i0)
    (stages := σ) hz0)
  rw [renewalTime_interval_unique hspec.1 hspec.2 hm1 hm2]

private theorem twoSidedProcess_of_ge_renewalTime_zero (ω : ℕ × (ℤ → RenewalStage I E))
    (i0 : I) (q : ℕ) :
    twoSidedProcess (twoSidedRenewalTime 0 ω.2 ω.1 + (q : ℤ)) ω =
      stageEval i0 q (natProj ω.2) := by
  have hz0_hit : firstHitI (fun _ : ℕ ↦ (.inl i0 : I ⊕ E)) = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp)
  have hge : renewalTime 0 (fun _ : ℕ ↦ (.inl i0 : I ⊕ E)) (natProj ω.2) ≤ q := by
    rw [renewalTime_zero, hz0_hit]; simp
  obtain ⟨m, hm1, hm2⟩ := exists_renewalTime_interval hge
  have hrt_m := twoSidedRenewalTime_nat_eq ω.2 ω.1 i0 m
  have hrt_m1 : twoSidedRenewalTime ((m : ℤ) + 1) ω.2 ω.1 =
      twoSidedRenewalTime 0 ω.2 ω.1 +
        (renewalTime (m + 1) (fun _ ↦ .inl i0) (natProj ω.2) : ℤ) := by
    simpa [Nat.cast_add] using twoSidedRenewalTime_nat_eq ω.2 ω.1 i0 (m + 1)
  rw [stageEval_eq_of_interval i0 (natProj ω.2) hm1 hm2]
  by_cases hq : q = renewalTime m (fun _ ↦ .inl i0) (natProj ω.2)
  · simp only [hq, ↓reduceIte]; rw [← hrt_m, twoSidedProcess_renewalTime, natProj_apply]
  · simp only [hq, ↓reduceIte]
    have ht1 : twoSidedRenewalTime (m : ℤ) ω.2 ω.1 < twoSidedRenewalTime 0 ω.2 ω.1 + (q : ℤ) := by
      rw [hrt_m]; omega
    have ht2 : twoSidedRenewalTime 0 ω.2 ω.1 + (q : ℤ) <
        twoSidedRenewalTime ((m : ℤ) + 1) ω.2 ω.1 := by rw [hrt_m1]; omega
    have hidx : (twoSidedRenewalTime 0 ω.2 ω.1 + (q : ℤ) -
        twoSidedRenewalTime (m : ℤ) ω.2 ω.1 - 1).toNat =
        q - renewalTime m (fun _ ↦ .inl i0) (natProj ω.2) - 1 := by rw [hrt_m]; omega
    rw [twoSidedProcess_between_renewalTime ht1 ht2, natProj_apply, hidx]

private theorem twoSidedProcess_before_zero (τ : ℤ → RenewalStage I E) (r t : ℕ)
    (ht : (t : ℤ) < twoSidedRenewalTime 0 τ (r + 1)) :
    twoSidedProcess (t : ℤ) (r + 1, τ) = (τ (-1)).2.2.2 (r + t) := by
  have h := twoSidedProcess_between_renewalTime (n := -1) (ω := (r + 1, τ))
    (by rw [twoSidedRenewalTime_neg_one]; omega) ht
  dsimp only at h; rw [twoSidedRenewalTime_neg_one] at h
  rwa [show ((t : ℤ) - -((r + 1 : ℕ) : ℤ) - 1).toNat = r + t by omega] at h

private theorem measurableSet_shift_inr_eq [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (r M : ℕ) (d : Fin (M + 1) → E) :
    MeasurableSet {z : ℕ → I ⊕ E | ∀ t : Fin (M + 1), z (r + t.1) = .inr (d t)} := by
  have heq : {z : ℕ → I ⊕ E | ∀ t : Fin (M + 1), z (r + t.1) = .inr (d t)} =
      ⋂ t : Fin (M + 1), (fun z : ℕ → I ⊕ E ↦ z (r + t.1)) ⁻¹' {.inr (d t)} := by ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun t ↦ (measurableSet_singleton _).preimage (measurable_pi_apply _)

private theorem measurableSet_prefix_inr_eq [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (M : ℕ) (d : Fin (M + 1) → E) :
    MeasurableSet {z : ℕ → I ⊕ E | ∀ t : Fin (M + 1), z t.1 = .inr (d t)} := by
  simpa only [Nat.zero_add] using measurableSet_shift_inr_eq (I := I) 0 M d

private theorem pairwise_disjoint_prependECat (r M : ℕ) (d : Fin (M + 1) → E)
    (Q : (ℕ → I ⊕ E) → Prop) :
    Pairwise (Function.onFun Disjoint fun c : Fin r → E ↦
      {z : ℕ → I ⊕ E | Q z ∧ ∀ t : Fin (r + M + 1), z t.1 = .inr (prependECat r M c d t)}) := by
  intro c₁ c₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  apply hne; funext j
  have h1 := hz₁.2 ⟨j.1, by omega⟩; have h2 := hz₂.2 ⟨j.1, by omega⟩
  simp only [prependECat_apply, dite_eq_left_of_eq_true (eq_true j.2)] at h1 h2
  exact Sum.inr.inj (h1.symm.trans h2)

private theorem goodExcursionSet_suffix_eq_iUnion (r M : ℕ) (d : Fin (M + 1) → E) :
    goodExcursionSet I E ∩
        {z : ℕ → I ⊕ E | r + M + 1 ≤ firstHitI z ∧
          ∀ t : Fin (M + 1), z (r + t.1) = .inr (d t)} =
      ⋃ c : Fin r → E, goodExcursionSet I E ∩
        {z : ℕ → I ⊕ E | ∀ t : Fin (r + M + 1), z t.1 = .inr (prependECat r M c d t)} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hg, hhit, hd⟩
    have hr_lt : ∀ j : Fin r, (z j.1).isRight := fun j ↦ by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0]; exact hg.2
      · exact isRight_of_lt_firstHitI hjpos (by have := j.2; omega)
    refine ⟨fun j ↦ (z j.1).getRight (hr_lt j), hg, fun t ↦ ?_⟩
    simp only [prependECat_apply]; split_ifs with htr
    · exact (inr_getRight_eq (hr_lt ⟨t.1, htr⟩)).symm
    · simpa [show r + (t.1 - r) = t.1 by omega] using hd ⟨t.1 - r, by omega⟩
  · rintro ⟨c, hg, hc⟩
    refine ⟨hg, lt_firstHitI_of_isRight_of_exists hg.1 fun j hj1 hjb ↦ ?_, fun t ↦ ?_⟩
    · rw [hc ⟨j, by omega⟩]; exact Sum.isRight_inr
    · simpa [prependECat_apply, show ¬ r + t.1 < r by omega] using hc ⟨r + t.1, by omega⟩

private theorem goodExcursionSet_firstHitI_suffix_eq_iUnion (r M : ℕ) (d : Fin (M + 1) → E) :
    goodExcursionSet I E ∩
        {z : ℕ → I ⊕ E | firstHitI z = r + M + 1 ∧
          ∀ t : Fin (M + 1), z (r + t.1) = .inr (d t)} =
      ⋃ c : Fin r → E,
        {z : ℕ → I ⊕ E | (z ∈ goodExcursionSet I E ∧ firstHitI z = (r + M) + 1) ∧
          ∀ t : Fin (r + M + 1), z t.1 = .inr (prependECat r M c d t)} := by
  have h := congrArg (· ∩ {z : ℕ → I ⊕ E | firstHitI z = r + M + 1})
    (goodExcursionSet_suffix_eq_iUnion (I := I) r M d)
  ext z; have hz := Set.ext_iff.mp h z
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨fun ⟨hg, hhit, hd⟩ ↦ let ⟨c, hg', hc⟩ := (hz.mp ⟨⟨hg, by omega, hd⟩, hhit⟩).1
      ⟨c, ⟨hg', hhit⟩, hc⟩,
    fun ⟨c, ⟨hg, hhit⟩, hc⟩ ↦
      have h1 := (hz.mpr ⟨⟨c, hg, hc⟩, hhit⟩).1
      ⟨h1.1, hhit, h1.2.2⟩⟩

private theorem twoSidedStageLaw_cyl_vis_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {N : ℕ} (w : Fin (N + 1) → I ⊕ E)
    {s0 : ℕ} (hs0_lt : s0 < N + 1) (hs0_min : ∀ t : ℕ, (ht : t < s0) → (w ⟨t, by omega⟩).isRight)
    (i0 : I) (hw_s0 : w ⟨s0, hs0_lt⟩ = .inl i0)
    (r : ℕ) (H0 : Set (RenewalStage I E))
    (hH0_iff : ∀ τ, τ ∈ H0 ↔
      τ ∈ goodStageSet I E ∧ τ.2.1 = i0 ∧ stageGap τ = r + 1 + s0 ∧
      (0 < s0 → ∀ t : ℕ, (ht : t < s0) → τ.2.2.2 (r + t) = w ⟨t, by omega⟩)) :
    let R := N - s0
    let w' : Fin (R + 1) → I ⊕ E := fun q ↦ w ⟨s0 + q.1, by omega⟩
    let cylSet : Set (ℕ × (ℤ → RenewalStage I E)) :=
      {ω | ∀ t : Fin (N + 1), twoSidedProcess (t.1 : ℤ) ω = w t}
    let S_tail : Set (ℕ → RenewalStage I E) :=
      {σ | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧ (σ 0).1 = i0 ∧
        ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q}
    twoSidedStageLaw hP hstat hpi hH1
        (Prod.mk (r + 1) ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
          {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))}) =
      twoSidedStageLaw hP hstat hpi hH1 {τ | τ (-1) ∈ H0 ∧ natProj τ ∈ S_tail} := by
  intro R w' cylSet S_tail
  have hgood_two_null := twoSidedStageLaw_goodTwoSidedStageSet_compl hP hstat hpi hH1
  conv_lhs => rw [← measure_inter_eq_of_compl_null hgood_two_null]
  conv_rhs => rw [← measure_inter_eq_of_compl_null hgood_two_null]
  congr 1; ext τ
  dsimp only [cylSet, S_tail]
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_goodPalmSet_iff]
  constructor
  · rintro ⟨hgood, ⟨⟨_, hk2, _⟩, hw_all⟩, _⟩
    have hrt0 : twoSidedRenewalTime 0 τ (r + 1) = (s0 : ℤ) := by
      have h0_nn : 0 ≤ twoSidedRenewalTime 0 τ (r + 1) := by rw [twoSidedRenewalTime_zero]; omega
      obtain ⟨n₀, hn₀⟩ :=
        (twoSidedProcess_isLeft_iff (ω := (r + 1, τ)) ⟨by omega, hk2, hgood⟩ (s0 : ℤ)).mp
          (by rw [hw_all ⟨s0, hs0_lt⟩, hw_s0]; simp)
      have hn0_ge : 0 ≤ n₀ := by
        dsimp only at hn₀
        by_contra hlt
        have h1 := (twoSidedRenewalTime_strictMono τ (r + 1)).monotone (show n₀ ≤ -1 by omega)
        rw [twoSidedRenewalTime_neg_one] at h1; omega
      have h0_le : twoSidedRenewalTime 0 τ (r + 1) ≤ (s0 : ℤ) :=
        hn₀ ▸ (twoSidedRenewalTime_strictMono τ (r + 1)).monotone hn0_ge
      by_contra hne
      let t0 : ℕ := (twoSidedRenewalTime 0 τ (r + 1)).toNat
      have ht0_eq : (t0 : ℤ) = twoSidedRenewalTime 0 τ (r + 1) := Int.toNat_of_nonneg h0_nn
      have h1 : (twoSidedProcess (t0 : ℤ) (r + 1, τ)).isLeft := by
        rw [ht0_eq, twoSidedProcess_renewalTime 0 (r + 1, τ)]; simp
      have h2 : (twoSidedProcess (t0 : ℤ) (r + 1, τ)).isRight := by
        rw [hw_all ⟨t0, by omega⟩]; exact hs0_min t0 (by omega)
      exact not_isLeft_and_isRight h1 h2
    have htau0 : (τ 0).1 = i0 := by
      have h : twoSidedProcess (twoSidedRenewalTime 0 τ (r + 1)) (r + 1, τ) = .inl i0 := by
        rw [hrt0, hw_all ⟨s0, hs0_lt⟩, hw_s0]
      rw [twoSidedProcess_renewalTime 0 (r + 1, τ)] at h; exact Sum.inl.inj h
    refine ⟨hgood, (hH0_iff (τ (-1))).mpr ⟨hgood.1 (-1), (hgood.2 (-1)).trans htau0,
        by rw [twoSidedRenewalTime_zero] at hrt0; omega, fun _ t ht ↦ ?_⟩,
      fun n ↦ hgood.1 (n : ℤ), htau0, fun q ↦ ?_⟩
    · rw [← twoSidedProcess_before_zero τ r t (by rw [hrt0]; omega), hw_all ⟨t, by omega⟩]
    · have hq := twoSidedProcess_of_ge_renewalTime_zero (r + 1, τ) i0 q.1
      dsimp only at hq
      rw [hrt0, show (s0 : ℤ) + (q.1 : ℤ) = ((s0 + q.1 : ℕ) : ℤ) by push_cast; ring] at hq
      exact hq ▸ hw_all ⟨s0 + q.1, by omega⟩
  · rintro ⟨hgood, hH0, _, _, htail⟩
    have hH0' := (hH0_iff (τ (-1))).mp hH0
    have hk2 : r + 1 ≤ stageGap (τ (-1)) := by omega
    have hrt0 : twoSidedRenewalTime 0 τ (r + 1) = (s0 : ℤ) := by
      rw [twoSidedRenewalTime_zero, hH0'.2.2.1]; push_cast; ring
    refine ⟨hgood, ⟨⟨by omega, hk2, hgood⟩, fun t ↦ ?_⟩, by omega, hk2⟩
    by_cases ht : t.1 < s0
    · rw [twoSidedProcess_before_zero τ r t.1 (by rw [hrt0]; omega)]
      exact hH0'.2.2.2 (by omega) t.1 ht
    · let q : Fin (R + 1) := ⟨t.1 - s0, by omega⟩
      have hq_eq : (t.1 : ℤ) = twoSidedRenewalTime 0 τ (r + 1) + (q.1 : ℤ) := by
        rw [hrt0]; dsimp [q]; omega
      rw [hq_eq, twoSidedProcess_of_ge_renewalTime_zero (r + 1, τ) i0 q.1]
      simpa [w', q, show s0 + (t.1 - s0) = t.1 by omega] using htail q

private theorem prefixLaw_all_inr [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) (hall_right : ∀ t : Fin (N + 1), (w t).isRight) :
    let cylSet : Set (ℕ × (ℤ → RenewalStage I E)) :=
      {ω | ∀ t : Fin (N + 1), twoSidedProcess (t.1 : ℤ) ω = w t}
    (∑' r : ℕ, ENNReal.ofReal (piMassI pi) * twoSidedStageLaw hP hstat hpi hH1
        (Prod.mk (r + 1) ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
          {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))})) =
      ENNReal.ofReal (pi (w 0) * ∏ t : Fin N, P (w t.castSucc) (w t.succ)) := by
  intro cylSet
  have hgood_two_null := twoSidedStageLaw_goodTwoSidedStageSet_compl hP hstat hpi hH1
  let d : Fin (N + 1) → E := fun t ↦ (w t).getRight (hall_right t)
  have hd_eq : ∀ t : Fin (N + 1), w t = .inr (d t) := fun t ↦ (inr_getRight_eq (hall_right t)).symm
  refine tsum_piMassI_mul_pow_mul hpi fun r ↦ ?_
  let Z_k : Set (ℕ → I ⊕ E) :=
    goodExcursionSet I E ∩
      {z | r + N + 1 ≤ firstHitI z ∧ ∀ t : Fin (N + 1), z (r + t.1) = .inr (d t)}
  let H0 : Set (RenewalStage I E) := {τ | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z_k}
  have hZ_meas : MeasurableSet Z_k :=
    measurableSet_goodExcursionSet.inter
      (((MeasurableSet.of_discrete : MeasurableSet (Set.Ici (r + N + 1))).preimage
        measurable_firstHitI).inter (measurableSet_shift_inr_eq r N d))
  have hH0_meas : MeasurableSet H0 :=
    ((measurableSet_singleton false).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      (hZ_meas.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfib : twoSidedStageLaw hP hstat hpi hH1
        (Prod.mk (r + 1) ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
          {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))}) = initStageMeasure hP pi H0 := by
    conv_lhs => rw [← measure_inter_eq_of_compl_null hgood_two_null]
    conv_rhs =>
      rw [← twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1),
        Measure.map_apply (measurable_pi_apply (-1)) hH0_meas,
        ← measure_inter_eq_of_compl_null hgood_two_null]
    congr 1; ext τ
    dsimp only [cylSet, H0, Z_k]
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_goodPalmSet_iff]
    constructor
    · rintro ⟨hgood, ⟨⟨_, hk2, _⟩, hw_all⟩, _⟩
      have hlt0 : (N : ℤ) < twoSidedRenewalTime 0 τ (r + 1) := by
        by_contra hle
        have h0_nn : 0 ≤ twoSidedRenewalTime 0 τ (r + 1) := by rw [twoSidedRenewalTime_zero]; omega
        let t0 : ℕ := (twoSidedRenewalTime 0 τ (r + 1)).toNat
        have ht0_eq : (t0 : ℤ) = twoSidedRenewalTime 0 τ (r + 1) := Int.toNat_of_nonneg h0_nn
        have h1 : (twoSidedProcess (t0 : ℤ) (r + 1, τ)).isLeft := by
          rw [ht0_eq, twoSidedProcess_renewalTime 0 (r + 1, τ)]; simp
        have h2 : (twoSidedProcess (t0 : ℤ) (r + 1, τ)).isRight := by
          rw [hw_all ⟨t0, by omega⟩]; exact hall_right ⟨t0, by omega⟩
        exact not_isLeft_and_isRight h1 h2
      have hgap_gt : r + 1 + N < stageGap (τ (-1)) := by
        rw [twoSidedRenewalTime_zero] at hlt0; omega
      have hf : (τ (-1)).2.2.1 = false := by
        cases hgf : (τ (-1)).2.2.1 with
        | false => rfl
        | true => simp [stageGap_def, hgf] at hgap_gt
      refine ⟨hgood, hf, hgood.1 (-1), by simp [stageGap_def, hf] at hgap_gt; omega, fun t ↦ ?_⟩
      rw [← twoSidedProcess_before_zero τ r t.1 (by omega), hw_all t, hd_eq t]
    · rintro ⟨hgood, hf, _, hhit, hd⟩
      have hgap_ge : r + 1 + N < stageGap (τ (-1)) := by simp [stageGap_def, hf]; omega
      have hrt0 : (N : ℤ) < twoSidedRenewalTime 0 τ (r + 1) := by
        rw [twoSidedRenewalTime_zero]; omega
      refine ⟨hgood, ⟨⟨by omega, by omega, hgood⟩, fun t ↦ ?_⟩, by omega, by omega⟩
      rw [twoSidedProcess_before_zero τ r t.1 (by omega), hd t, hd_eq t]
  have hZ_c_meas : ∀ c : Fin r → E, MeasurableSet
      (goodExcursionSet I E ∩
        {z : ℕ → I ⊕ E | ∀ t : Fin (r + N + 1), z t.1 = .inr (prependECat r N c d t)}) := fun c ↦
    measurableSet_goodExcursionSet.inter (measurableSet_prefix_inr_eq (r + N) (prependECat r N c d))
  have hdisj_c : Pairwise (Function.onFun Disjoint fun c : Fin r → E ↦
      goodExcursionSet I E ∩
        {z : ℕ → I ⊕ E | ∀ t : Fin (r + N + 1), z t.1 = .inr (prependECat r N c d t)}) := by
    intro c₁ c₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    apply hne; funext j
    have h1 := hz₁.2 ⟨j.1, by omega⟩; have h2 := hz₂.2 ⟨j.1, by omega⟩
    simp only [prependECat_apply, dite_eq_left_of_eq_true (eq_true j.2)] at h1 h2
    exact Sum.inr.inj (h1.symm.trans h2)
  have hH0_val : initStageMeasure hP pi H0 =
      ENNReal.ofReal ((piMassE pi) ^ r) *
        ENNReal.ofReal (pi (w 0) * ∏ t : Fin N, P (w t.castSucc) (w t.succ)) := by
    change initStageMeasure hP pi {τ | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z_k} = _
    rw [initStageMeasure_false_apply hP hpi hZ_meas]
    dsimp only [Z_k]
    rw [goodExcursionSet_suffix_eq_iUnion r N d]
    have hterm : ∀ i : I, excursionLawFrom hP i
        (⋃ c : Fin r → E, goodExcursionSet I E ∩
          {z : ℕ → I ⊕ E | ∀ t : Fin (r + N + 1), z t.1 = .inr (prependECat r N c d t)}) =
        ∑ c : Fin r → E, ENNReal.ofReal (entranceOrDefaultDist P i (prependECat r N c d 0) *
          ∏ t : Fin (r + N), blockEE P (prependECat r N c d t.castSucc)
            (prependECat r N c d t.succ)) := fun i ↦ by
      rw [measure_iUnion hdisj_c hZ_c_meas, tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
      rw [excursionLawFrom_def, h0, chainPathLaw_inr_prefix_eq hP hpi hH1
        (entranceOrDefaultDist_nonneg hP.1 i) (entranceOrDefaultDist_sum_eq_one P i) (r + N)
        (prependECat r N c d)]
    simp_rw [hterm]
    have hsum := sum_prependECat_excursion_weight hP hstat hpi hH2 r N d (f := 1) zero_le_one
    simp_rw [mul_one] at hsum
    rw [hsum, ENNReal.ofReal_mul (pow_nonneg (piMassE_pos hpi.1).le r), ← hd_eq 0]
    refine congrArg (ENNReal.ofReal ((piMassE pi) ^ r) * ENNReal.ofReal ·) ?_
    refine congrArg (pi (w 0) * ·) (Finset.prod_congr rfl fun t _ ↦ ?_)
    rw [hd_eq t.castSucc, hd_eq t.succ, blockEE_apply]
  rw [hfib, hH0_val, ← mul_assoc]

/-- Finite nonnegative-time cylinder probability formula for the two-sided spliced process under
`palmStageMeasure`. -/
theorem twoSidedProcess_natProj_prefixLaw_singleton [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    (N : ℕ) (w : Fin (N + 1) → I ⊕ E) :
    palmStageMeasure hP hstat hpi hH1
      {ω | ∀ t : Fin (N + 1), twoSidedProcess t.1 ω = w t} =
      ENNReal.ofReal (pi (w 0) * ∏ t : Fin N, P (w t.castSucc) (w t.succ)) := by
  have := stageKernel_isMarkov hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  let cylSet : Set (ℕ × (ℤ → RenewalStage I E)) :=
    {ω | ∀ t : Fin (N + 1), twoSidedProcess (t.1 : ℤ) ω = w t}
  have hcyl_meas : MeasurableSet cylSet := by
    have heq : cylSet = ⋂ t : Fin (N + 1), (twoSidedProcess (t.1 : ℤ)) ⁻¹' {w t} := by
      ext ω; simp [cylSet]
    rw [heq]; exact MeasurableSet.iInter fun t ↦
      (measurableSet_singleton (w t)).preimage (measurable_twoSidedProcess (t.1 : ℤ))
  change palmStageMeasure hP hstat hpi hH1 cylSet = _
  rw [← measure_inter_eq_of_compl_null (palmStageMeasure_good_compl hP hstat hpi hH1),
    palmStageMeasure_apply hP hstat hpi hH1 (measurableSet_goodPalmSet.inter hcyl_meas),
    tsum_eq_zero_add' CompleteLattice.summable]
  have hzero0 : ENNReal.ofReal (piMassI pi) *
      twoSidedStageLaw hP hstat hpi hH1
        (Prod.mk 0 ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
          {τ | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = 0 := by
    have hemp : Prod.mk 0 ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
        {τ : ℤ → RenewalStage I E | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))} = ∅ := by ext τ; simp
    rw [hemp, measure_empty, mul_zero]
  rw [hzero0, zero_add]
  have hgood_init_null : initStageMeasure hP pi (goodStageSet I E)ᶜ = 0 := by
    rw [initStageMeasure_def, Measure.sum_apply _ measurableSet_goodStageSet.compl, tsum_fintype]
    simp [stageStepMeasure_goodStageSet_compl hP hpi hH1]
  by_cases hex_vis : ∃ t : Fin (N + 1), (w t).isLeft
  · classical
    have hex_nat : ∃ t : ℕ, ∃ ht : t < N + 1, (w ⟨t, ht⟩).isLeft :=
      let ⟨t, ht⟩ := hex_vis; ⟨t.1, t.2, ht⟩
    let s0 : ℕ := Nat.find hex_nat
    have hs0_spec := Nat.find_spec hex_nat
    have hs0_lt : s0 < N + 1 := hs0_spec.1
    have hs0_left : (w ⟨s0, hs0_lt⟩).isLeft := hs0_spec.2
    have hs0_min : ∀ t : ℕ, (ht : t < s0) → (w ⟨t, by omega⟩).isRight := fun t ht ↦ by
      have hnot := Nat.find_min hex_nat ht
      cases hwt : w ⟨t, by omega⟩ with
      | inr _ => simp
      | inl _ => exfalso; exact hnot ⟨by omega, by simp [hwt]⟩
    let i0 : I := (w ⟨s0, hs0_lt⟩).getLeft hs0_left
    have hw_s0 : w ⟨s0, hs0_lt⟩ = .inl i0 := by
      cases hw : w ⟨s0, hs0_lt⟩ with | inl _ => simp [i0, hw] | inr _ => simp [hw] at hs0_left
    let R : ℕ := N - s0
    let w' : Fin (R + 1) → I ⊕ E := fun q ↦ w ⟨s0 + q.1, by omega⟩
    have hw'0 : w' 0 = .inl i0 := by
      have hidx : (⟨s0 + (0 : Fin (R + 1)).1, by omega⟩ : Fin (N + 1)) = ⟨s0, hs0_lt⟩ :=
        Fin.ext (Nat.add_zero s0)
      simp only [w', hidx, hw_s0]
    let S_tail : Set (ℕ → RenewalStage I E) :=
      {σ | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧ (σ 0).1 = i0 ∧
        ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q}
    have hS_tail_meas : MeasurableSet S_tail := measurableSet_S_tail w' i0
    have htail_val := markovChainLaw_stageStepMeasure_tail hP hpi hH1 w' i0 hw'0
    change TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0)
      (stageKernel hP pi) S_tail = _ at htail_val
    have hpi_i0 : piHatI pi i0 * piMassI pi = pi (.inl i0) := by
      simp only [piHatI_apply]; rw [mul_comm, mul_inv_cancel_left₀ (piMassI_pos hpi.1).ne']
    rcases Nat.eq_zero_or_pos s0 with hs0_zero | hs0_pos
    · have hsum : (∑' r : ℕ, ENNReal.ofReal (piMassI pi) * twoSidedStageLaw hP hstat hpi hH1
            (Prod.mk (r + 1) ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
              {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))})) =
          ENNReal.ofReal (piHatI pi i0 * piMassI pi) *
            ENNReal.ofReal (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) := by
        refine tsum_piMassI_mul_pow_mul hpi fun r ↦ ?_
        let H0 : Set (RenewalStage I E) :=
          {τ | τ ∈ goodStageSet I E ∧ τ.2.1 = i0 ∧ stageGap τ = r + 1}
        have hH0_meas : MeasurableSet H0 :=
          measurableSet_goodStageSet.inter
            (((measurableSet_singleton i0).preimage (measurable_fst.comp measurable_snd)).inter
              ((measurableSet_singleton (r + 1)).preimage measurable_stageGap))
        rw [twoSidedStageLaw_cyl_vis_eq hP hstat hpi hH1 w hs0_lt hs0_min i0 hw_s0 r H0
            (fun τ ↦ by simp only [H0, hs0_zero, add_zero, Nat.not_lt_zero, false_implies,
              and_true, Set.mem_ofPred_eq]),
          twoSidedStageLaw_inter_neg_one_natProj hP hstat hpi hH1 i0 hH0_meas
            (fun _ hτ ↦ hτ.2.1) hS_tail_meas, htail_val]
        have hH0_eq : initStageMeasure hP pi H0 =
            ENNReal.ofReal (piHatI pi i0 * (piMassI pi * (piMassE pi) ^ r)) := by
          have heq : H0 = goodStageSet I E ∩ {τ | stageGap τ = r + 1 ∧ τ.2.1 = i0} := by
            ext τ; simp only [H0, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
          rw [heq, measure_inter_eq_of_compl_null hgood_init_null,
            initStageMeasure_stageGap_inter_snd hP hstat hpi hH1 (m := r + 1) (by omega) i0]; simp
        rw [hH0_eq, show piHatI pi i0 * (piMassI pi * (piMassE pi) ^ r) =
            (piMassE pi) ^ r * (piHatI pi i0 * piMassI pi) by ring,
          ENNReal.ofReal_mul (pow_nonneg (piMassE_pos hpi.1).le r), mul_assoc, mul_assoc]
      have hw0_eq : w 0 = .inl i0 := (Fin.ext hs0_zero.symm : (0 : Fin (N + 1)) = ⟨s0, hs0_lt⟩) ▸
        hw_s0
      have hR_eq : R = N := by dsimp [R]; omega
      have hprod_w : (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) =
          ∏ t : Fin N, P (w t.castSucc) (w t.succ) := by
        rw [← Equiv.prod_comp (finCongr hR_eq.symm)]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        congr 1 <;> [ (dsimp [w']; congr 1; ext; dsimp; omega);
          (dsimp [w']; congr 1; ext; dsimp; omega) ]
      rw [hsum, hpi_i0, ← hw0_eq, hprod_w, ← ENNReal.ofReal_mul (hpi.1 _).le]
    · set M0 := s0 - 1
      set d0 : Fin (M0 + 1) → E := fun t ↦
        (w ⟨t.1, by have := t.2; omega⟩).getRight (hs0_min t.1 (by have := t.2; omega))
      have hd0_eq : ∀ t : Fin (M0 + 1), w ⟨t.1, by have := t.2; omega⟩ = .inr (d0 t) := fun t ↦
        (inr_getRight_eq (hs0_min t.1 (by have := t.2; omega))).symm
      have hsum : (∑' r : ℕ, ENNReal.ofReal (piMassI pi) * twoSidedStageLaw hP hstat hpi hH1
            (Prod.mk (r + 1) ⁻¹' (goodPalmSet I E ∩ cylSet) ∩
              {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))})) =
          ENNReal.ofReal ((pi (.inl i0) * pi (.inr (d0 0)) *
            ∏ s : Fin M0, blockEE P (d0 s.castSucc) (d0 s.succ)) *
            ∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) := by
        refine tsum_piMassI_mul_pow_mul hpi fun r ↦ ?_
        let Z_k : Set (ℕ → I ⊕ E) :=
          goodExcursionSet I E ∩
            {z | firstHitI z = r + M0 + 1 ∧ ∀ t : Fin (M0 + 1), z (r + t.1) = .inr (d0 t)}
        let H0 : Set (RenewalStage I E) := {τ | τ.2.1 = i0 ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z_k}
        have hZ_meas : MeasurableSet Z_k :=
          measurableSet_goodExcursionSet.inter
            (((measurableSet_singleton _).preimage measurable_firstHitI).inter
              (measurableSet_shift_inr_eq r M0 d0))
        have hH0_meas : MeasurableSet H0 := measurableSet_stage_snd_false i0 hZ_meas
        have hH0_iff : ∀ τ : RenewalStage I E, τ ∈ H0 ↔
            τ ∈ goodStageSet I E ∧ τ.2.1 = i0 ∧ stageGap τ = r + 1 + s0 ∧
            (0 < s0 → ∀ t : ℕ, (ht : t < s0) → τ.2.2.2 (r + t) = w ⟨t, by omega⟩) := by
          intro τ; simp only [H0, Z_k, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_goodStageSet_iff]
          constructor
          · rintro ⟨hi0, hf, hg, hhit, hd⟩
            refine ⟨hg, hi0, by simp [stageGap_def, hf, hhit]; omega, fun _ t ht ↦ ?_⟩
            rw [hd ⟨t, by omega⟩, hd0_eq ⟨t, by omega⟩]
          · rintro ⟨hg, hi0, hgap, hpre⟩
            have hf : τ.2.2.1 = false := by
              cases hgf : τ.2.2.1 with
              | false => rfl
              | true => simp [stageGap_def, hgf] at hgap; omega
            refine ⟨hi0, hf, hg, by simp [stageGap_def, hf] at hgap; omega, fun t ↦ ?_⟩
            rw [hpre hs0_pos t.1 (by have := t.2; omega), hd0_eq t]
        rw [twoSidedStageLaw_cyl_vis_eq hP hstat hpi hH1 w hs0_lt hs0_min i0 hw_s0 r H0 hH0_iff,
          twoSidedStageLaw_inter_neg_one_natProj hP hstat hpi hH1 i0 hH0_meas
            (fun _ hτ ↦ hτ.1) hS_tail_meas, htail_val]
        have hZ_c_meas : ∀ c : Fin r → E, MeasurableSet
            {z : ℕ → I ⊕ E | (z ∈ goodExcursionSet I E ∧ firstHitI z = (r + M0) + 1) ∧
              ∀ t : Fin (r + M0 + 1), z t.1 = .inr (prependECat r M0 c d0 t)} := fun c ↦
          (measurableSet_goodExcursionSet.inter
            ((measurableSet_singleton ((r + M0) + 1)).preimage measurable_firstHitI)).inter
            (measurableSet_prefix_inr_eq (r + M0) (prependECat r M0 c d0))
        have hchain : ∀ (i : I) (c : Fin r → E),
            chainPathLaw hP (Sum.elim 0 (entranceOrDefaultDist P i))
              {z | (z ∈ goodExcursionSet I E ∧ firstHitI z = (r + M0) + 1) ∧
                ∀ t : Fin (r + M0 + 1), z t.1 = .inr (prependECat r M0 c d0 t)} =
              ENNReal.ofReal (entranceOrDefaultDist P i (prependECat r M0 c d0 0) *
                (∏ t : Fin (r + M0), blockEE P (prependECat r M0 c d0 t.castSucc)
                  (prependECat r M0 c d0 t.succ)) * piMassI pi) := fun i c ↦ by
          rw [show {z : ℕ → I ⊕ E | (z ∈ goodExcursionSet I E ∧ firstHitI z = (r + M0) + 1) ∧
              ∀ t : Fin (r + M0 + 1), z t.1 = .inr (prependECat r M0 c d0 t)} =
            goodExcursionSet I E ∩ {z | firstHitI z = (r + M0) + 1 ∧
              ∀ t : Fin (r + M0 + 1), z t.1 = .inr (prependECat r M0 c d0 t)} by
            ext z; simp [and_assoc]]
          exact chainPathLaw_firstHitI_from_inr hP hpi hH1
            (entranceOrDefaultDist_nonneg hP.1 i) (r + M0) _
        have hH0_val : initStageMeasure hP pi H0 =
            ENNReal.ofReal ((piMassE pi) ^ r * (pi (.inl i0) * pi (.inr (d0 0)) *
              ∏ s : Fin M0, blockEE P (d0 s.castSucc) (d0 s.succ))) := by
          change initStageMeasure hP pi {τ | τ.2.1 = i0 ∧ τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z_k} = _
          rw [initStageMeasure_snd_false_apply hP hpi i0 hZ_meas]
          dsimp only [Z_k]
          rw [goodExcursionSet_firstHitI_suffix_eq_iUnion r M0 d0]
          simp_rw [measure_iUnion (pairwise_disjoint_prependECat r M0 d0 _) hZ_c_meas, tsum_fintype,
            excursionLawFrom_def, hchain]
          rw [sum_prependECat_excursion_weight hP hstat hpi hH2 r M0 d0 (piMassI_pos hpi.1).le,
            ← ENNReal.ofReal_mul ((piHatI_isPositiveDist hpi.1).1 i0).le]
          congr 1; rw [← hpi_i0]; ring
        have hnn_m : 0 ≤ pi (.inl i0) * pi (.inr (d0 0)) *
            ∏ s : Fin M0, blockEE P (d0 s.castSucc) (d0 s.succ) :=
          mul_nonneg (mul_nonneg (hpi.1 _).le (hpi.1 _).le)
            (Finset.prod_nonneg fun s _ ↦ by rw [blockEE_apply]; exact hP.1 _ _)
        rw [hH0_val, ENNReal.ofReal_mul (pow_nonneg (piMassE_pos hpi.1).le r), mul_assoc,
          ← ENNReal.ofReal_mul hnn_m, ← mul_assoc]
      rw [hsum]; congr 1
      have hw0_eq : w 0 = .inr (d0 0) := hd0_eq 0
      have hseg_init := pathProd_segment_init P w d0 (by omega) hs0_lt hd0_eq
      rw [hw_s0, hH1 (d0 (Fin.last M0)) i0] at hseg_init
      have hseg_tail : (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) = pathProd P w s0 N := by
        rw [pathProd_def]
        have hshift : Finset.Ico s0 N =
            Finset.image (fun j : ℕ ↦ j + s0) (Finset.range R) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun hx ↦ ⟨x - s0, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
        rw [hshift, Finset.prod_image (fun x _ y _ hxy ↦ by omega), ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        congr 1 <;> [ (dsimp [w']; congr 1; ext; dsimp; omega);
          (dsimp [w']; congr 1; ext; dsimp; omega) ]
      rw [← hw0_eq, hseg_tail]
      calc
        (pi (.inl i0) * pi (w 0) * ∏ s : Fin M0, blockEE P (d0 s.castSucc) (d0 s.succ)) *
            pathProd P w s0 N
          = pi (w 0) * ((∏ s : Fin M0, blockEE P (d0 s.castSucc) (d0 s.succ)) * pi (.inl i0) *
              pathProd P w s0 N) := by ring
        _ = pi (w 0) * (pathProd P w 0 s0 * pathProd P w s0 N) := by rw [hseg_init]
        _ = pi (w 0) * ∏ t : Fin N, P (w t.castSucc) (w t.succ) := by
            rw [pathProd_mul_consecutive P w (Nat.zero_le s0) (Nat.le_of_lt_succ hs0_lt),
              pathProd_zero_eq_finProd]
  · push Not at hex_vis
    exact prefixLaw_all_inr hP hstat hpi hH1 hH2 w fun t ↦ by
      cases hwt : w t with | inl _ => exact absurd (by simp [hwt]) (hex_vis t) | inr _ => simp

/-- The nonnegative-time pushforward of `twoSidedProcess` under `palmStageMeasure` equals
`chainPathLaw hP pi`. -/
theorem twoSidedProcess_natProj_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    (palmStageMeasure hP hstat hpi hH1).map (fun ω (t : ℕ) ↦ twoSidedProcess (t : ℤ) ω) =
      chainPathLaw hP pi := by
  classical
  have hmeas_proc : Measurable fun ω (t : ℕ) ↦ twoSidedProcess (I := I) (E := E) (t : ℤ) ω :=
    measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess (t : ℤ)
  refine TauCeti.Probability.measure_eq_of_fin_marginals_eq fun n S _ ↦ ?_
  rcases n with _ | N
  · have h_sub : Subsingleton (Fin 0 → I ⊕ E) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨w₀, hw₀⟩
    · simp
    · have hS_univ : S = Set.univ := Set.eq_univ_of_forall fun w ↦ Subsingleton.elim w w₀ ▸ hw₀
      have := chainPathLaw_isProbability_of_sum_eq_one hP (fun a ↦ (hpi.1 a).le) hpi.2
      rw [hS_univ, Measure.map_map (TauCeti.Probability.measurable_prefixProj 0) hmeas_proc,
        Measure.map_apply ((TauCeti.Probability.measurable_prefixProj 0).comp hmeas_proc)
          MeasurableSet.univ,
        Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ]; simp
  · have hS_eq : S = ⋃ w ∈ S.toFinset, ({w} : Set (Fin (N + 1) → I ⊕ E)) := by ext w; simp
    have hdisj : (S.toFinset : Set (Fin (N + 1) → I ⊕ E)).PairwiseDisjoint
        fun w ↦ ({w} : Set (Fin (N + 1) → I ⊕ E)) := fun _ _ _ _ hne ↦
      Set.disjoint_singleton.mpr hne
    rw [hS_eq, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w),
      measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpre1 : ((TauCeti.Probability.prefixProj (I ⊕ E) (N + 1) ∘
        fun ω (t : ℕ) ↦ twoSidedProcess (t : ℤ) ω) ⁻¹' {w}) =
        {ω | ∀ t : Fin (N + 1), twoSidedProcess (t.1 : ℤ) ω = w t} := by
      ext ω; simp [TauCeti.Probability.prefixProj_apply, funext_iff]
    have hpre2 : (TauCeti.Probability.prefixProj (I ⊕ E) (N + 1) ⁻¹' {w}) =
        {z : ℕ → I ⊕ E | ∀ t : Fin (N + 1), z t.1 = w t} := by
      ext z; simp [TauCeti.Probability.prefixProj_apply, funext_iff]
    rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj (N + 1)) hmeas_proc,
      Measure.map_apply ((TauCeti.Probability.measurable_prefixProj (N + 1)).comp hmeas_proc)
        (measurableSet_singleton w), hpre1,
      Measure.map_apply (TauCeti.Probability.measurable_prefixProj (N + 1))
        (measurableSet_singleton w), hpre2,
      twoSidedProcess_natProj_prefixLaw_singleton hP hstat hpi hH1 hH2 N w,
      chainPathLaw_prefix_singleton hP (fun a ↦ (hpi.1 a).le) N w]

/-- Shift invariance of the law of `twoSidedProcess` under `shiftInt`. -/
theorem twoSidedProcess_measurePreserving_shiftInt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    MeasurePreserving shiftInt
      ((palmStageMeasure hP hstat hpi hH1).map (fun ω t ↦ twoSidedProcess t ω))
      ((palmStageMeasure hP hstat hpi hH1).map (fun ω t ↦ twoSidedProcess t ω)) := by
  let μ_palm := palmStageMeasure hP hstat hpi hH1
  let Φ : ℕ × (ℤ → RenewalStage I E) → (ℤ → I ⊕ E) := fun ω t ↦ twoSidedProcess t ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess t
  refine ⟨measurable_shiftInt, ?_⟩
  rw [Measure.map_map measurable_shiftInt hΦ]
  have hae : (shiftInt ∘ Φ) =ᵐ[μ_palm] (Φ ∘ palmShift) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (palmStageMeasure_good_compl hP hstat hpi hH1)
    intro ω hne hgood; apply hne; exact funext fun t ↦ (twoSidedProcess_palmShift hgood.2.1 t).symm
  rw [Measure.map_congr hae, ← Measure.map_map hΦ measurable_palmShift,
    (measurePreserving_palmShift hP hstat hpi hH1).map_eq]

/-- **Two-Sided Theorem 4.1**: under `palmStageMeasure`, the two-sided spliced
process `twoSidedProcess` has the stationary two-sided Markov chain law `twoSidedChainLaw`. -/
theorem twoSidedProcess_hasLaw_twoSidedChainLaw [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    HasLaw (fun ω (t : ℤ) ↦ twoSidedProcess t ω)
      (twoSidedChainLaw hP hstat hpi.isProbDist) (palmStageMeasure hP hstat hpi hH1) where
  aemeasurable := (measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess t).aemeasurable
  map_eq := by
    let Φ : ℕ × (ℤ → RenewalStage I E) → (ℤ → I ⊕ E) := fun ω t ↦ twoSidedProcess t ω
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess t
    have hnat : ((palmStageMeasure hP hstat hpi hH1).map Φ).map natProj = chainPathLaw hP pi := by
      rw [Measure.map_map measurable_natProj hΦ]
      exact twoSidedProcess_natProj_eq hP hstat hpi hH1 hH2
    exact twoSidedChainLaw_eq_of_shift_invariant_nat_eq hP hstat hpi.isProbDist
      (twoSidedProcess_measurePreserving_shiftInt hP hstat hpi hH1) hnat

end TwoSidedTheorem4_1

end Papers.arxiv_2402_14019
