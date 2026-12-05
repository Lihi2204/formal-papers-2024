module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_16524.Basic
public import Papers.arxiv_2401_16524.TwoGroupModel

/-!
# Counterexamples for Source Discrepancies in `arXiv:2401.16524v1`

This module constructs concrete, fully verified counterexamples on `Fin 2` under all standing
hypotheses of `arXiv:2401.16524v1` ($0 < p < 1$, $p_a > 0$, $q_a > 0$,
$\sum_a p_a = \sum_a q_a = 1$) for two mathematical discrepancies in the compiled source:

1. **Asymptotic variance $\sigma^2$ in Theorem 2 and Lemma 3**:
   the printed variance omits the factors $1/p$ and $1/q$ on the group-centering terms
   $-p_j(\mathbf{I}(Y_i=1)-p)$ and $-q_j(\mathbf{I}(Y_i=0)-q)$, and retains an unnormalized sum
   $\sum_{i=1}^n$ inside the expectation. Even at $n = 1$, `literalPrintedVarOne` strictly
   exceeds `trueAsympVar` for $p = 1/3$, $\mathbf{p} = (1/4, 3/4)$, $\mathbf{q} = (3/4, 1/4)$.
2. **Indicator event in Lemma 1 (, equation `\ref{26.11.7}`)**:
   the printed tail bound writes $\mathbf{I}(X_i = a_j, Y_i = 1) - q q_j$ instead of
   $\mathbf{I}(X_i = a_j, Y_i = 0) - q q_j$. For $p = 3/4$, $\mathbf{p} = (3/4, 1/4)$,
   $\mathbf{q} = (1/4, 3/4)$, $g = 1/16$, $a = 0$, and $n = 1600$, the left-hand probability
   exceeds the right-hand bound.

All results are proved under standard Lean axioms.

## Main declarations

- **Asymptotic variance definitions and counterexamples**:
  `Papers.arxiv_2401_16524.cltCoeffB`, `Papers.arxiv_2401_16524.cltCoeffB_def`,
  `Papers.arxiv_2401_16524.cltCoeffC`, `Papers.arxiv_2401_16524.cltCoeffC_def`,
  `Papers.arxiv_2401_16524.trueAsympScore`, `Papers.arxiv_2401_16524.trueAsympScore_def`,
  `Papers.arxiv_2401_16524.trueAsympVar`, `Papers.arxiv_2401_16524.trueAsympVar_def`,
  `Papers.arxiv_2401_16524.literalPrintedVar`, `Papers.arxiv_2401_16524.literalPrintedVar_def`,
  `Papers.arxiv_2401_16524.literalPrintedVarOne`,
  `Papers.arxiv_2401_16524.literalPrintedVarOne_def`,
  `Papers.arxiv_2401_16524.errata_asympVar_lt`, `Papers.arxiv_2401_16524.errata_asympVar_ne`.
- **Lemma 1 (`\ref{26.11.7}`) bound definition and counterexample**:
  `Papers.arxiv_2401_16524.lemmaOnePrintedBound`,
  `Papers.arxiv_2401_16524.lemmaOnePrintedBound_def`,
  `Papers.arxiv_2401_16524.errata_lemmaOne_tail_gt_bound`,
  `Papers.arxiv_2401_16524.errata_lemmaOne_not_le`.

## Source correspondence

- Theorem 2 and Lemma 3 of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.trueAsympVar`, `Papers.arxiv_2401_16524.literalPrintedVar`,
  `Papers.arxiv_2401_16524.literalPrintedVarOne`, `Papers.arxiv_2401_16524.errata_asympVar_lt`.
- Lemma 1, equation (`\ref{26.11.7}`) of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.lemmaOnePrintedBound`,
  `Papers.arxiv_2401_16524.errata_lemmaOne_tail_gt_bound`.

## Formalization Notes

- In Theorem 2 and Lemma 3, the asymptotic variance formula omits
  $1/p$ and $1/q$ on the group-centering sums and leaves an unnormalized $\sum_{i=1}^n$ inside
  the expectation; `Papers.arxiv_2401_16524.errata_asympVar_lt` exhibits a `Fin 2` instance
  where `trueAsympVar < literalPrintedVarOne`.
- In Lemma 1, equation (`\ref{26.11.7}`) prints $\mathbf{I}(X_i = a_j, Y_i = 1)$
  instead of $\mathbf{I}(X_i = a_j, Y_i = 0)$;
  `Papers.arxiv_2401_16524.errata_lemmaOne_tail_gt_bound` exhibits a `Fin 2` instance violating
  the printed inequality.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Discrepancy 1: Asymptotic variance in Theorem 2 and Lemma 3 -/

section AsympVarDefs

variable {Ω α : Type*}

/-- Asymptotic linearization coefficient $b_a = 1 + \ln(p_a / q_a) - q_a / p_a$ for group `1`. -/
noncomputable def cltCoeffB (pVec qVec : α → ℝ) (a : α) : ℝ :=
  1 + Real.log (pVec a / qVec a) - qVec a / pVec a

/-- Definitional unfolding of `cltCoeffB`. -/
theorem cltCoeffB_def (pVec qVec : α → ℝ) (a : α) :
    cltCoeffB pVec qVec a = 1 + Real.log (pVec a / qVec a) - qVec a / pVec a := by rfl

/-- Asymptotic linearization coefficient $c_a = 1 + \ln(q_a / p_a) - p_a / q_a$ for group `0`. -/
noncomputable def cltCoeffC (pVec qVec : α → ℝ) (a : α) : ℝ :=
  1 + Real.log (qVec a / pVec a) - pVec a / qVec a

/-- Definitional unfolding of `cltCoeffC`. -/
theorem cltCoeffC_def (pVec qVec : α → ℝ) (a : α) :
    cltCoeffC pVec qVec a = 1 + Real.log (qVec a / pVec a) - pVec a / qVec a := by rfl

/-- Single-observation influence score $W_0(\omega)$ for the plug-in symmetric KL estimator. -/
noncomputable def trueAsympScore [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (p : ℝ) (pVec qVec : α → ℝ) (ω : Ω) : ℝ :=
  ∑ a : α,
    ((1 / p) * ((({ω' | X 0 ω' = a ∧ Y 0 ω' = 1} : Set Ω).indicator 1 ω - p * pVec a) -
      pVec a * (({ω' | Y 0 ω' = 1} : Set Ω).indicator 1 ω - p)) * cltCoeffB pVec qVec a +
    (1 / (1 - p)) * ((({ω' | X 0 ω' = a ∧ Y 0 ω' = 0} : Set Ω).indicator 1 ω - (1 - p) * qVec a) -
      qVec a * (({ω' | Y 0 ω' = 0} : Set Ω).indicator 1 ω - (1 - p))) * cltCoeffC pVec qVec a)

/-- Definitional unfolding of `trueAsympScore`. -/
theorem trueAsympScore_def [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (p : ℝ) (pVec qVec : α → ℝ) (ω : Ω) :
    trueAsympScore X Y p pVec qVec ω =
      ∑ a : α,
        ((1 / p) * ((({ω' | X 0 ω' = a ∧ Y 0 ω' = 1} : Set Ω).indicator 1 ω - p * pVec a) -
          pVec a * (({ω' | Y 0 ω' = 1} : Set Ω).indicator 1 ω - p)) * cltCoeffB pVec qVec a +
        (1 / (1 - p)) *
          ((({ω' | X 0 ω' = a ∧ Y 0 ω' = 0} : Set Ω).indicator 1 ω - (1 - p) * qVec a) -
            qVec a * (({ω' | Y 0 ω' = 0} : Set Ω).indicator 1 ω - (1 - p))) *
          cltCoeffC pVec qVec a) := by rfl

variable [MeasurableSpace Ω] [Fintype α]

/-- True asymptotic variance $\sigma^2 = \mathbf{E}[W_0^2]$ in the central limit theorem for
$\sqrt{n}\eta_n$. -/
noncomputable def trueAsympVar (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) : ℝ :=
  ∫ ω, (trueAsympScore X Y p pVec qVec ω) ^ 2 ∂P

/-- Definitional unfolding of `trueAsympVar`. -/
theorem trueAsympVar_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) :
    trueAsympVar X Y P p pVec qVec = ∫ ω, (trueAsympScore X Y p pVec qVec ω) ^ 2 ∂P := by rfl

/-- Literal printed $n$-dependent variance formula from Theorem 2 and Lemma 3, omitting the
$1/p$ and $1/q$ factors on the group-centering sums and retaining
an unnormalized sum over $i < n$ inside the expectation. -/
noncomputable def literalPrintedVar (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (∑ a : α,
    (((1 / p) * ∑ i ∈ Finset.range n,
        (({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω - p * pVec a) -
      pVec a * ∑ i ∈ Finset.range n,
        (({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω - p)) * cltCoeffB pVec qVec a +
    ((1 / (1 - p)) * ∑ i ∈ Finset.range n,
        (({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω - (1 - p) * qVec a) -
      qVec a * ∑ i ∈ Finset.range n,
        (({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω - (1 - p))) * cltCoeffC pVec qVec a)) ^ 2 ∂P

/-- Definitional unfolding of `literalPrintedVar`. -/
theorem literalPrintedVar_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) (n : ℕ) :
    literalPrintedVar X Y P p pVec qVec n =
      ∫ ω, (∑ a : α,
        (((1 / p) * ∑ i ∈ Finset.range n,
            (({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω - p * pVec a) -
          pVec a * ∑ i ∈ Finset.range n,
            (({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω - p)) * cltCoeffB pVec qVec a +
        ((1 / (1 - p)) * ∑ i ∈ Finset.range n,
            (({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω - (1 - p) * qVec a) -
          qVec a * ∑ i ∈ Finset.range n,
            (({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω - (1 - p))) *
          cltCoeffC pVec qVec a)) ^ 2 ∂P := by rfl

/-- Single-observation (`n = 1`) specialization of `literalPrintedVar`. -/
noncomputable def literalPrintedVarOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) : ℝ :=
  literalPrintedVar X Y P p pVec qVec 1

/-- Definitional unfolding of `literalPrintedVarOne`. -/
theorem literalPrintedVarOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω)
    (p : ℝ) (pVec qVec : α → ℝ) :
    literalPrintedVarOne X Y P p pVec qVec = literalPrintedVar X Y P p pVec qVec 1 := by rfl

end AsympVarDefs

section AsympVarCounterexample

private lemma integral_twoGroup_eval {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1)
    (f : α × Fin 2 → ℝ) :
    ∫ ω, f (ω 0) ∂(twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) =
      ∑ z : α × Fin 2, (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 z).toReal * f z := by
  have hmap :
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).map (fun ω : ℕ → α × Fin 2 ↦ ω 0) =
        (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure := by
    rw [twoGroupMeasure_def, Measure.infinitePi_map_eval]
  have hint : Integrable f ((twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure) :=
    Integrable.of_finite
  rw [← integral_map (measurable_pi_apply 0).aemeasurable (hmap ▸ hint.aestronglyMeasurable),
    hmap, integral_fintype hint]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]

private lemma ce1_ind_eq (P : (ℕ → Fin 2 × Fin 2) → Prop) [DecidablePred P]
    (ω : ℕ → Fin 2 × Fin 2) :
    ({ω' | P ω'} : Set (ℕ → Fin 2 × Fin 2)).indicator (1 : (ℕ → Fin 2 × Fin 2) → ℝ) ω =
      if P ω then 1 else 0 := by
  rw [Set.indicator_apply]; simp

private lemma ce1_var_diff
    (hp0 : (0 : ℝ) < 1 / 3) (hp1 : (1 / 3 : ℝ) < 1)
    (hpVec0 : ∀ a : Fin 2, 0 ≤ (![1 / 4, 3 / 4] : Fin 2 → ℝ) a)
    (hpVec1 : ∑ a : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) a = 1)
    (hqVec0 : ∀ a : Fin 2, 0 ≤ (![3 / 4, 1 / 4] : Fin 2 → ℝ) a)
    (hqVec1 : ∑ a : Fin 2, (![3 / 4, 1 / 4] : Fin 2 → ℝ) a = 1) :
    literalPrintedVarOne twoGroupX twoGroupY
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      (1 / 3) ![1 / 4, 3 / 4] ![3 / 4, 1 / 4] -
    trueAsympVar twoGroupX twoGroupY
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      (1 / 3) ![1 / 4, 3 / 4] ![3 / 4, 1 / 4] =
      (1 / 8) * (Real.log 3) ^ 2 := by
  classical
  let fLit : Fin 2 × Fin 2 → ℝ := fun z ↦
    (∑ a : Fin 2,
      (((1 / (1 / 3 : ℝ)) * ((if z.1 = a ∧ z.2 = 1 then (1 : ℝ) else 0) -
          (1 / 3) * (![1 / 4, 3 / 4] : Fin 2 → ℝ) a) -
        (![1 / 4, 3 / 4] : Fin 2 → ℝ) a * ((if z.2 = 1 then (1 : ℝ) else 0) - 1 / 3)) *
        cltCoeffB (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a +
      ((1 / (1 - (1 / 3 : ℝ))) * ((if z.1 = a ∧ z.2 = 0 then (1 : ℝ) else 0) -
          (1 - 1 / 3) * (![3 / 4, 1 / 4] : Fin 2 → ℝ) a) -
        (![3 / 4, 1 / 4] : Fin 2 → ℝ) a * ((if z.2 = 0 then (1 : ℝ) else 0) - (1 - 1 / 3))) *
        cltCoeffC (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a)) ^ 2
  let fTrue : Fin 2 × Fin 2 → ℝ := fun z ↦
    (∑ a : Fin 2,
      ((1 / (1 / 3 : ℝ)) * (((if z.1 = a ∧ z.2 = 1 then (1 : ℝ) else 0) -
          (1 / 3) * (![1 / 4, 3 / 4] : Fin 2 → ℝ) a) -
        (![1 / 4, 3 / 4] : Fin 2 → ℝ) a * ((if z.2 = 1 then (1 : ℝ) else 0) - 1 / 3)) *
        cltCoeffB (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a +
      (1 / (1 - (1 / 3 : ℝ))) * (((if z.1 = a ∧ z.2 = 0 then (1 : ℝ) else 0) -
          (1 - 1 / 3) * (![3 / 4, 1 / 4] : Fin 2 → ℝ) a) -
        (![3 / 4, 1 / 4] : Fin 2 → ℝ) a * ((if z.2 = 0 then (1 : ℝ) else 0) - (1 - 1 / 3))) *
        cltCoeffC (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a)) ^ 2
  rw [literalPrintedVarOne_def, literalPrintedVar_def, trueAsympVar_def]
  simp_rw [trueAsympScore_def]
  simp only [Finset.range_one, Finset.sum_singleton, ce1_ind_eq, twoGroupX_apply, twoGroupY_apply]
  change ∫ ω, fLit (ω 0) ∂(twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) -
    ∫ ω, fTrue (ω 0) ∂(twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) = _
  rw [integral_twoGroup_eval _ _ _ _ _ _ fLit, integral_twoGroup_eval _ _ _ _ _ _ fTrue,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  simp only [twoGroupPMF_apply, fLit, fTrue, Fin.sum_univ_two, cltCoeffB_def, cltCoeffC_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hlog13 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  norm_num [ENNReal.toReal_ofReal]
  rw [hlog13]
  ring

/-- **Counterexample to the variance formula in Theorem 2 and Lemma 3**: on `Fin 2` with `p = 1
/ 3`, `pVec = ![1 / 4, 3 / 4]`, and
`qVec = ![3 / 4, 1 / 4]`, all standing assumptions hold (`0 < p < 1`, `0 < pVec a`,
`∑ a, pVec a = 1`, `0 < qVec a`, `∑ a, qVec a = 1`), yet `trueAsympVar < literalPrintedVarOne`. -/
theorem errata_asympVar_lt :
    let p : ℝ := 1 / 3
    let pVec : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let qVec : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (0 < p ∧ p < 1) ∧ (∀ a, 0 < pVec a) ∧ ∑ a, pVec a = 1 ∧
      (∀ a, 0 < qVec a) ∧ ∑ a, qVec a = 1 ∧
      trueAsympVar twoGroupX twoGroupY
        (twoGroupMeasure (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
          (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num)) p pVec qVec <
      literalPrintedVarOne twoGroupX twoGroupY
        (twoGroupMeasure (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
          (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num)) p pVec qVec := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    fun a ↦ by fin_cases a <;> simp, by simp [Fin.sum_univ_two]; norm_num,
    fun a ↦ by fin_cases a <;> simp, by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  have hdiff := ce1_var_diff (by norm_num) (by norm_num)
    (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos : 0 < (1 / 8 : ℝ) * (Real.log 3) ^ 2 := by positivity
  linarith

/-- Non-equality form of `errata_asympVar_lt`: `literalPrintedVarOne ≠ trueAsympVar`. -/
theorem errata_asympVar_ne :
    let p : ℝ := 1 / 3
    let pVec : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let qVec : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    literalPrintedVarOne twoGroupX twoGroupY
      (twoGroupMeasure (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
        (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)) p pVec qVec ≠
    trueAsympVar twoGroupX twoGroupY
      (twoGroupMeasure (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
        (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)) p pVec qVec :=
  ne_of_gt errata_asympVar_lt.2.2.2.2.2

end AsympVarCounterexample

/-! ### 2. Discrepancy 2: Indicator event in Lemma 1, equation (`\ref{26.11.7}`) -/

section LemmaOneBoundDef

/-- Literal upper-bound expression printed on the right-hand side of equation (`\ref{26.11.7}`)
in Lemma 1, with `q = 1 - p`. -/
noncomputable def lemmaOnePrintedBound {α : Type*} (p : ℝ) (qVec : α → ℝ)
    (n : ℕ) (g : ℝ) : ℝ :=
  2 * Real.exp
    (-(n : ℝ) * g ^ 2 /
      (2 * (max ((1 - p) * probMax qVec) (1 - (1 - p) * probMin qVec)) ^ 2))

/-- Definitional unfolding of `lemmaOnePrintedBound`. -/
theorem lemmaOnePrintedBound_def {α : Type*} (p : ℝ) (qVec : α → ℝ)
    (n : ℕ) (g : ℝ) :
    lemmaOnePrintedBound p qVec n g =
      2 * Real.exp
        (-(n : ℝ) * g ^ 2 /
          (2 * (max ((1 - p) * probMax qVec) (1 - (1 - p) * probMin qVec)) ^ 2)) := by rfl

end LemmaOneBoundDef

section LemmaOneCounterexample

private noncomputable def ce2Step (z : Fin 2 × Fin 2) : ℝ :=
  (if z.1 = 0 ∧ z.2 = 1 then (1 : ℝ) else 0) - 9 / 16

private noncomputable def ce2CenteredInd (i : ℕ) (ω : ℕ → Fin 2 × Fin 2) : ℝ :=
  ({ω' | twoGroupX i ω' = 0 ∧ twoGroupY i ω' = 1} : Set (ℕ → Fin 2 × Fin 2)).indicator 1 ω -
    9 / 16

private lemma ce2_centeredInd_eq (i : ℕ) :
    ce2CenteredInd i = fun ω ↦ ce2Step (twoGroupX i ω, twoGroupY i ω) := by
  ext ω; simp only [ce2CenteredInd, ce2Step, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

private lemma ce2_measurable_centeredInd (i : ℕ) : Measurable (ce2CenteredInd i) := by
  unfold ce2CenteredInd
  have hset : {ω' : ℕ → Fin 2 × Fin 2 | twoGroupX i ω' = 0 ∧ twoGroupY i ω' = 1} =
      {ω' | twoGroupX i ω' = 0} ∩ {ω' | twoGroupY i ω' = 1} := rfl
  rw [hset]
  exact (measurable_const.indicator
    ((measurable_twoGroupX i (measurableSet_singleton 0)).inter
      (measurable_twoGroupY i (measurableSet_singleton 1)))).sub measurable_const

private lemma ce2_iIndepFun_centeredInd
    {hp0 : (0 : ℝ) < 3 / 4} {hp1 : (3 / 4 : ℝ) < 1}
    {hpVec0 : ∀ a : Fin 2, 0 ≤ (![3 / 4, 1 / 4] : Fin 2 → ℝ) a}
    {hpVec1 : ∑ a : Fin 2, (![3 / 4, 1 / 4] : Fin 2 → ℝ) a = 1}
    {hqVec0 : ∀ a : Fin 2, 0 ≤ (![1 / 4, 3 / 4] : Fin 2 → ℝ) a}
    {hqVec1 : ∑ a : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) a = 1} :
    iIndepFun ce2CenteredInd (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) := by
  rw [show ce2CenteredInd = fun i ω ↦ ce2Step (twoGroupX i ω, twoGroupY i ω) from
    funext ce2_centeredInd_eq]
  exact (iIndepFun_twoGroup hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).comp (fun _ ↦ ce2Step)
    (fun _ ↦ measurable_of_finite _)

private lemma ce2_integral_centeredInd
    {hp0 : (0 : ℝ) < 3 / 4} {hp1 : (3 / 4 : ℝ) < 1}
    {hpVec0 : ∀ a : Fin 2, 0 ≤ (![3 / 4, 1 / 4] : Fin 2 → ℝ) a}
    {hpVec1 : ∑ a : Fin 2, (![3 / 4, 1 / 4] : Fin 2 → ℝ) a = 1}
    {hqVec0 : ∀ a : Fin 2, 0 ≤ (![1 / 4, 3 / 4] : Fin 2 → ℝ) a}
    {hqVec1 : ∑ a : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) a = 1} (i : ℕ) :
    ∫ ω, ce2CenteredInd i ω ∂(twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) = 0 := by
  let P := twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1
  have hident : IdentDistrib (ce2CenteredInd i) (ce2CenteredInd 0) P P := by
    rw [ce2_centeredInd_eq i, ce2_centeredInd_eq 0]
    exact (identDistrib_twoGroup hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 i).comp
      (measurable_of_finite ce2Step)
  rw [hident.integral_eq]
  have hm : MeasurableSet ({ω' : ℕ → Fin 2 × Fin 2 | twoGroupX 0 ω' = 0 ∧ twoGroupY 0 ω' = 1}) :=
    (measurable_twoGroupX 0 (measurableSet_singleton 0)).inter
      (measurable_twoGroupY 0 (measurableSet_singleton 1))
  have hint : Integrable (fun ω : ℕ → Fin 2 × Fin 2 ↦
      ({ω' | twoGroupX 0 ω' = 0 ∧ twoGroupY 0 ω' = 1} : Set (ℕ → Fin 2 × Fin 2)).indicator 1 ω)
      P := (integrable_const (1 : ℝ)).indicator hm
  change ∫ ω, (({ω' | twoGroupX 0 ω' = 0 ∧ twoGroupY 0 ω' = 1} :
    Set (ℕ → Fin 2 × Fin 2)).indicator 1 ω - 9 / 16) ∂P = 0
  rw [integral_sub hint (integrable_const _), integral_indicator hm]
  simp only [Pi.one_apply, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
    integral_const, measure_univ, ENNReal.toReal_one]
  have hj := jointProbOne_twoGroup hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 (0 : Fin 2)
  change (P {ω' | twoGroupX 0 ω' = 0 ∧ twoGroupY 0 ω' = 1}).toReal =
    (3 / 4 : ℝ) * (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 at hj
  rw [hj]; simp; norm_num

private lemma ce2_abs_centeredInd_le_one (i : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    |ce2CenteredInd i ω| ≤ 1 := by
  rw [ce2CenteredInd, Set.indicator_apply]; split_ifs <;> norm_num

private lemma ce2_bound_le :
    lemmaOnePrintedBound (3 / 4) (![1 / 4, 3 / 4] : Fin 2 → ℝ) 1600 (1 / 16) ≤
      2 * Real.exp (-25 / 8) := by
  rw [lemmaOnePrintedBound_def]
  let m := max ((1 - 3 / 4) * probMax (![1 / 4, 3 / 4] : Fin 2 → ℝ))
    (1 - (1 - 3 / 4) * probMin (![1 / 4, 3 / 4] : Fin 2 → ℝ))
  have hp1 : probMax (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≤ 1 :=
    probMax_le_one (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  have hp0 : 0 ≤ probMin (![1 / 4, 3 / 4] : Fin 2 → ℝ) :=
    probMin_nonneg (fun a ↦ by fin_cases a <;> norm_num)
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (by norm_num) (half_le_max_mul_probMax_sub_probMin _ (by norm_num))
  have hm_le : m ≤ 1 := max_le (by linarith) (by linarith)
  have hsq_pos : 0 < 2 * m ^ 2 := by positivity
  have hdiv : -(1600 : ℝ) * (1 / 16) ^ 2 / (2 * m ^ 2) ≤ -25 / 8 := by
    rw [div_le_iff₀ hsq_pos]; nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hdiv) (by norm_num)

private lemma ce2_exp_sum_lt_one : 2 * Real.exp (-25 / 8) + 2 * Real.exp (-50) < 1 := by
  have hneg : (-25 / 8 : ℝ) = -(25 / 8) := by norm_num
  have hexp2 : Real.exp (-25 / 8) ≤ 8 / 33 := by
    rw [hneg, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 25 / 8 + 1) (Real.add_one_le_exp (25 / 8))
    linarith
  have hexp3 : Real.exp (-50) ≤ Real.exp (-25 / 8) := Real.exp_le_exp.2 (by norm_num)
  linarith

/-- **Counterexample to equation (`\ref{26.11.7}`) in Lemma 1**: on `Fin 2` with
`p = 3 / 4`, `pVec = ![3 / 4, 1 / 4]`, `qVec = ![1 / 4, 3 / 4]`, `g = 1 / 16`, `a = 0`, and
`n = 1600`, all standing assumptions hold, yet the left-hand probability strictly exceeds the
printed right-hand bound `lemmaOnePrintedBound`. -/
theorem errata_lemmaOne_tail_gt_bound :
    let p : ℝ := 3 / 4
    let pVec : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let qVec : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let g : ℝ := 1 / 16
    let n : ℕ := 1600
    let a : Fin 2 := 0
    (0 < p ∧ p < 1) ∧ (∀ x, 0 < pVec x) ∧ ∑ x, pVec x = 1 ∧
      (∀ x, 0 < qVec x) ∧ ∑ x, qVec x = 1 ∧
      lemmaOnePrintedBound p qVec n g <
        (twoGroupMeasure (p := 3 / 4) (pVec := ![3 / 4, 1 / 4]) (qVec := ![1 / 4, 3 / 4])
          (by norm_num) (by norm_num) (fun x ↦ by fin_cases x <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num) (fun x ↦ by fin_cases x <;> norm_num)
          (by simp [Fin.sum_univ_two]; norm_num)).real
          {ω | g < empJointOne twoGroupX twoGroupY n ω a - (1 - p) * qVec a} := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    fun x ↦ by fin_cases x <;> simp, by simp [Fin.sum_univ_two]; norm_num,
    fun x ↦ by fin_cases x <;> simp, by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  let P := twoGroupMeasure (p := 3 / 4) (pVec := ![3 / 4, 1 / 4]) (qVec := ![1 / 4, 3 / 4])
    (by norm_num) (by norm_num) (fun x ↦ by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (fun x ↦ by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
  let E : Set (ℕ → Fin 2 × Fin 2) :=
    {ω | (1 / 16 : ℝ) < empJointOne twoGroupX twoGroupY 1600 ω (0 : Fin 2) -
      (1 - 3 / 4) * (![1 / 4, 3 / 4] : Fin 2 → ℝ) 0}
  have hmeasE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_empJointOne measurable_twoGroupX measurable_twoGroupY 1600 0).sub measurable_const)
  have hcompl_sub :
      Eᶜ ⊆ {ω | (1 / 4 : ℝ) ≤ |(1600 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1600, ce2CenteredInd i ω|} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    have hq0 : (1 - (3 / 4 : ℝ)) * (![1 / 4, 3 / 4] : Fin 2 → ℝ) 0 = 1 / 16 := by simp; norm_num
    rw [hq0] at hω
    have hmean : (1600 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1600, ce2CenteredInd i ω =
        empJointOne twoGroupX twoGroupY 1600 ω 0 - 9 / 16 := by
      simp only [ce2CenteredInd, empJointOne_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_sub]; norm_num
    simp only [Set.mem_ofPred_eq, hmean]; rw [abs_of_nonpos (by linarith)]; linarith
  have hhoeff :
      P.real {ω | (1 / 4 : ℝ) ≤ |(1600 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1600, ce2CenteredInd i ω|} ≤
        2 * Real.exp (-50) := by
    refine (measureReal_abs_mean_range_ge_le_two_mul_exp ce2_iIndepFun_centeredInd
      (fun i _ ↦ (ce2_measurable_centeredInd i).aemeasurable) (fun i _ ↦ ce2_integral_centeredInd i)
      (fun i _ ↦ Filter.Eventually.of_forall (ce2_abs_centeredInd_le_one i))
      zero_lt_one (by norm_num)).trans_eq ?_
    congr 1; norm_num
  have hcompl_le : P.real Eᶜ ≤ 2 * Real.exp (-50) :=
    (measureReal_mono hcompl_sub (measure_ne_top P _)).trans hhoeff
  have hprob_add : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hmeasE, probReal_univ]
  have hbound_le := ce2_bound_le
  have hexp_lt := ce2_exp_sum_lt_one
  change lemmaOnePrintedBound (3 / 4) (![1 / 4, 3 / 4] : Fin 2 → ℝ) 1600 (1 / 16) < P.real E
  linarith

/-- Negated inequality form of `errata_lemmaOne_tail_gt_bound`: the inequality printed in
equation (`\ref{26.11.7}`) fails on this `Fin 2` instance. -/
theorem errata_lemmaOne_not_le :
    let p : ℝ := 3 / 4
    let qVec : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let g : ℝ := 1 / 16
    let n : ℕ := 1600
    let a : Fin 2 := 0
    ¬ ((twoGroupMeasure (p := 3 / 4) (pVec := ![3 / 4, 1 / 4]) (qVec := ![1 / 4, 3 / 4])
        (by norm_num) (by norm_num) (fun x ↦ by fin_cases x <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num) (fun x ↦ by fin_cases x <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)).real
        {ω | g < empJointOne twoGroupX twoGroupY n ω a - (1 - p) * qVec a} ≤
      lemmaOnePrintedBound p qVec n g) :=
  not_le_of_gt errata_lemmaOne_tail_gt_bound.2.2.2.2.2

end LemmaOneCounterexample

end Papers.arxiv_2401_16524
