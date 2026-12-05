module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities, Second Tertile Selection, and Robust Gradient Estimation

This module formalizes Appendices A, B, and C of Jiaming Liang, *Variance Reduction and Low
Sample Complexity in Stochastic Optimization via Proximal Point Method* (`arXiv:2402.08992v3`),
together with an independence-Fubini expectation lemma used throughout the stochastic analysis.

## Main declarations

- `Papers.arxiv_2402_08992.hoeffding_bernoulli_two_thirds`: Two-thirds majority concentration
  for independent Bernoulli events with probability at least `3/4`.
- `Papers.arxiv_2402_08992.stsRadius`, `Papers.arxiv_2402_08992.stsSecondTertile`,
  `Papers.arxiv_2402_08992.stsOutput`: Second Tertile Selection.
- `Papers.arxiv_2402_08992.sts_two_thirds_gt`, `Papers.arxiv_2402_08992.sts_ball_three_eps`:
  Cardinality lower bound and `3\epsilon`-proximity guarantee.
- `Papers.arxiv_2402_08992.rgeBlockAvg`, `Papers.arxiv_2402_08992.rgeEstimate`,
  `Papers.arxiv_2402_08992.rge_concentration`: Robust Gradient Estimation algorithm and
  exponential concentration bound.
- `Papers.arxiv_2402_08992.indepFun_integral_comp_eq`: Fubini expectation formula for a
  measurable function of two independent random elements.

## Source correspondence

- `paper_ver3.tex`:
  - `\label{lem:Hoeffding}`, `\label{ineq:prob1}`:
    `Papers.arxiv_2402_08992.hoeffding_bernoulli_two_thirds`.
  - `\label{alg:STS}`: `Papers.arxiv_2402_08992.stsRadius`,
    `Papers.arxiv_2402_08992.stsSecondTertile`, `Papers.arxiv_2402_08992.stsOutput`.
  - `\label{lem:3eps}`, `\label{ineq:3eps}`:
    `Papers.arxiv_2402_08992.sts_ball_three_eps`.
  - `\label{alg:RGE}`: `Papers.arxiv_2402_08992.rgeBlockAvg`,
    `Papers.arxiv_2402_08992.rgeEstimate`.
  - `\label{lem:RGE}`, `\label{ineq:RGE}`: `Papers.arxiv_2402_08992.rge_concentration`.

## Formalization notes

- **Lemma C.1 (`\label{lem:RGE}`, `paper_ver3.tex:1186, 1191` in
  `arXiv:2402.08992v3`)**: The source writes
  `\Prob(\|\bar s_{j^*}(x) - \E[\bar s_{j^*}(x)]\| \le 3\delta)` and claims
  `\nabla f(x) = \E[\bar s_{j^*}(x)]` at line 1191, which fails for data-dependent
  `j^* ∈ stsOutput` (counterexample in `Errata.lean`); `rge_concentration` proves the sharp
  bound centered directly at `prob.gradF x` (used in Proposition 5.1 `\label{prop:boost}`).
- **Lemma B.1 (`\label{lem:3eps}`, `paper_ver3.tex:1137-1163`)**: `sts_ball_three_eps` is
  generalized from metrics to symmetric functions satisfying the triangle inequality so that it
  applies directly to the surrogate pseudometric `d_h`.
- **Lemma A.4 (`\label{lem:Hoeffding}`, `paper_ver3.tex:1110`)**: In the source proof at line
  1110, the intermediate exponent is printed as `-n/12`, whereas `2(n/12)^2 / n = n/72`, matching
  the lemma statement `\label{ineq:prob1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P

private lemma probReal_compl' {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {s : Set Ω₀} (hs : MeasurableSet s) :
    P₀.real sᶜ = 1 - P₀.real s := by
  simp only [Measure.real, measure_compl hs (measure_ne_top P₀ s), measure_univ]
  rw [ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private def coordCLM {d : ℕ} (m : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ where
  toFun v := v m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m

private lemma integrable_finset_sum' {Ω₀ ι E : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω₀ ι E : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P₀ = ∑ i ∈ s, ∫ ω, f i ω ∂P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Independence expectation identity -/

/-- Expectation of `G (X ω) (Y ω)` when `X` and `Y` are independent and `Y` has law `P`. -/
theorem indepFun_integral_comp_eq {Ω₀ α β E : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure β} [IsProbabilityMeasure P]
    {X : Ω₀ → α} {Y : Ω₀ → β} {G : α → β → E}
    (hX : Measurable X) (hY : Measurable Y) (hindep : IndepFun X Y P₀)
    (hmapY : P₀.map Y = P) (hG : Measurable (Function.uncurry G))
    (hint : Integrable (fun p : α × β ↦ G p.1 p.2) ((P₀.map X).prod P)) :
    ∫ ω, G (X ω) (Y ω) ∂P₀ = ∫ ω, (∫ y, G (X ω) y ∂P) ∂P₀ := by
  have hprod : P₀.map (fun ω ↦ (X ω, Y ω)) = (P₀.map X).prod P := by
    rw [← hmapY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have h1 : ∫ ω, G (X ω) (Y ω) ∂P₀ = ∫ p : α × β, G p.1 p.2 ∂(P₀.map (fun ω ↦ (X ω, Y ω))) := by
    symm
    exact integral_map (hX.prodMk hY).aemeasurable hG.aestronglyMeasurable
  have h2 : ∫ p : α × β, G p.1 p.2 ∂((P₀.map X).prod P) =
      ∫ x, (∫ y, G x y ∂P) ∂(P₀.map X) :=
    integral_prod (fun p : α × β ↦ G p.1 p.2) hint
  have h3 : ∫ x, (∫ y, G x y ∂P) ∂(P₀.map X) = ∫ ω, (∫ y, G (X ω) y ∂P) ∂P₀ := by
    refine integral_map hX.aemeasurable ?_
    exact (hG.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  rw [h1, hprod, h2, h3]

/-! ### Hoeffding concentration for independent Bernoulli events -/

/-- If `n \ge 1` independent events `A_1, \dots, A_n` each occur with probability at least `3/4`,
then strictly more than `2n/3` of them occur simultaneously with probability at least
`1 - \exp(-n/72)`. -/
theorem hoeffding_bernoulli_two_thirds {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → Set Ω₀} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_indep : iIndepFun (fun j ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω) P₀)
    (hA_prob : ∀ j, (3 / 4 : ℝ) ≤ P₀.real (A j)) :
    1 - Real.exp (-(n : ℝ) / 72) ≤
      P₀.real
        {ω | by classical exact 2 * n < 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card} := by
  classical
  let X : Fin n → Ω₀ → ℝ := fun j ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω
  let Y : Fin n → Ω₀ → ℝ := fun j ω ↦ (3 / 4 : ℝ) - X j ω
  let Z : Fin n → Ω₀ → ℝ := fun j ω ↦ Y j ω - P₀[Y j]
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ measurable_const.indicator (hA_meas j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_const.sub (hX_meas j)
  have hZ_indep : iIndepFun Z P₀ := by
    refine hA_indep.comp (fun j x ↦ ((3 / 4 : ℝ) - x) - P₀[Y j]) ?_
    intro j
    exact (measurable_const.sub measurable_id).sub measurable_const
  have hZ_subG : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Z j) (1 / 4 : ℝ≥0) P₀ := by
    intro j _
    have hb : ∀ᵐ ω ∂P₀, Y j ω ∈ Set.Icc (-1 / 4 : ℝ) (3 / 4 : ℝ) := by
      refine ae_of_all _ fun ω ↦ ?_
      by_cases hω : ω ∈ A j <;> simp [Y, X, hω] <;> norm_num
    have hsub := hasSubgaussianMGF_of_mem_Icc (hY_meas j).aemeasurable hb
    have hc : (‖(3 / 4 : ℝ) - (-1 / 4 : ℝ)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      ext
      norm_num
    rwa [hc] at hsub
  have hY_int_nonpos : ∀ j, P₀[Y j] ≤ 0 := by
    intro j
    have hintX : Integrable (X j) P₀ := (integrable_const (1 : ℝ)).indicator (hA_meas j)
    have hEY : P₀[Y j] = 3 / 4 - P₀.real (A j) := by
      rw [integral_sub (integrable_const (3 / 4 : ℝ)) hintX, integral_const]
      have hX_int : ∫ ω, X j ω ∂P₀ = P₀.real (A j) := by
        simp only [X, integral_indicator_const (1 : ℝ) (hA_meas j), smul_eq_mul, mul_one]
      rw [hX_int]
      simp [Measure.real]
    linarith [hA_prob j]
  have hsum_X : ∀ ω, (∑ j : Fin n, X j ω) =
      ((Finset.univ.filter fun j ↦ ω ∈ A j).card : ℝ) := by
    intro ω
    have hterm : ∀ j : Fin n, X j ω = if ω ∈ A j then (1 : ℝ) else 0 := fun j ↦ by
      simp [X, Set.indicator]
    simp_rw [hterm]
    rw [← Finset.sum_boole]
  have hbad_sub :
      {ω | 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card ≤ 2 * n} ⊆
        {ω | (n : ℝ) / 12 ≤ ∑ j : Fin n, Z j ω} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : 3 * ((Finset.univ.filter fun j ↦ ω ∈ A j).card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hω
    have hsumZ : ∑ j : Fin n, Z j ω =
        (3 / 4 : ℝ) * (n : ℝ) - (∑ j : Fin n, X j ω) - ∑ j : Fin n, P₀[Y j] := by
      simp [Z, Y, Finset.sum_sub_distrib, Finset.sum_const]
      ring
    have hEY_sum : ∑ j : Fin n, P₀[Y j] ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hY_int_nonpos j
    rw [hsumZ, hsum_X]
    linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
    (ε := (n : ℝ) / 12) (by positivity)
  have hsum_c : (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
    simp
    ring
  have hexp_eq : -((n : ℝ) / 12) ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0)) =
      -(n : ℝ) / 72 := by
    rw [hsum_c]
    field_simp
    ring
  rw [hexp_eq] at hhoeff
  have hbad_le : P₀.real {ω | 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card ≤ 2 * n} ≤
      Real.exp (-(n : ℝ) / 72) :=
    (measureReal_mono hbad_sub).trans hhoeff
  have hmeas_bad : MeasurableSet {ω | 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card ≤ 2 * n} := by
    have hcnt_meas : Measurable (fun ω ↦ ∑ j : Fin n, X j ω) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hX_meas j
    have heq : {ω | 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card ≤ 2 * n} =
        {ω | 3 * (∑ j : Fin n, X j ω) ≤ 2 * (n : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsum_X]
      exact_mod_cast Iff.rfl
    rw [heq]
    exact measurableSet_le (measurable_const.mul hcnt_meas) measurable_const
  have hcompl : {ω | 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card ≤ 2 * n}ᶜ =
      {ω | 2 * n < 3 * (Finset.univ.filter fun j ↦ ω ∈ A j).card} := by
    ext ω
    simp [not_le]
  rw [← hcompl, probReal_compl' hmeas_bad]
  linarith

/-! ### Second Tertile Selection -/

section STS

variable {E : Type*}

/-- Number of points in `z : Fin n → E` within `d`-distance `r` of `x`. -/
noncomputable def stsBallCount (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (x : E) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ d x (z i) ≤ r).card

theorem stsBallCount_def (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (x : E) (r : ℝ) :
    stsBallCount d z x r = (Finset.univ.filter fun i ↦ d x (z i) ≤ r).card := by
  unfold stsBallCount; rfl

/-- Minimum positive radius `\rho_j` capturing strictly more than `2n/3` points around `z^j`
(Step 1 of `\label{alg:STS}`). -/
noncomputable def stsRadius (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (j : Fin n) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ 2 * n < 3 * stsBallCount d z (z j) r}

private lemma stsRadius_set_nonempty (d : E → E → ℝ) {n : ℕ} (hn : 1 ≤ n) (z : Fin n → E)
    (j : Fin n) :
    {r : ℝ | 0 < r ∧ 2 * n < 3 * stsBallCount d z (z j) r}.Nonempty := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let M : ℝ := max 1 ((Finset.univ.sup' huniv fun i ↦ d (z j) (z i)) + 1)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hfilter : (Finset.univ.filter fun i ↦ d (z j) (z i) ≤ M) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle : d (z j) (z i) ≤ Finset.univ.sup' huniv fun k ↦ d (z j) (z k) :=
      Finset.le_sup' (fun k ↦ d (z j) (z k)) (Finset.mem_univ i)
    exact le_trans (by linarith) (le_max_right _ _)
  simp only [stsBallCount, hfilter, Finset.card_univ, Fintype.card_fin]
  omega

private lemma stsRadius_set_bddBelow (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (j : Fin n) :
    BddBelow {r : ℝ | 0 < r ∧ 2 * n < 3 * stsBallCount d z (z j) r} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- If `0 < r` and strictly more than `2n/3` points lie within `d`-distance `r` of `z^j`, then
`\rho_j \le r`. -/
theorem stsRadius_le_of_two_thirds (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (j : Fin n)
    {r : ℝ} (hr : 0 < r) (hcnt : 2 * n < 3 * stsBallCount d z (z j) r) :
    stsRadius d z j ≤ r :=
  csInf_le (stsRadius_set_bddBelow d z j) ⟨hr, hcnt⟩

/-- The minimum radius `\rho_j` itself captures strictly more than `2n/3` points of `Z`. -/
theorem stsBallCount_stsRadius (d : E → E → ℝ) {n : ℕ} (hn : 1 ≤ n) (z : Fin n → E)
    (j : Fin n) :
    2 * n < 3 * stsBallCount d z (z j) (stsRadius d z j) := by
  set ρ := stsRadius d z j
  let above : Finset (Fin n) := Finset.univ.filter fun i ↦ ρ < d (z j) (z i)
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ above, ρ + δ ≤ d (z j) (z i) := by
    by_cases hab : above.Nonempty
    · let m := above.inf' hab fun i ↦ d (z j) (z i)
      have hm_gt : ρ < m := (Finset.lt_inf'_iff hab).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      refine ⟨m - ρ, sub_pos.mpr hm_gt, fun i hi ↦ ?_⟩
      have hle : m ≤ d (z j) (z i) := Finset.inf'_le _ hi
      linarith
    · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (hab ⟨i, hi⟩)⟩
  obtain ⟨r, ⟨_, hr_cnt⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt (stsRadius_set_nonempty d hn z j) (lt_add_of_pos_right ρ hδ_pos)
  have hsub : (Finset.univ.filter fun i ↦ d (z j) (z i) ≤ r) ⊆
      (Finset.univ.filter fun i ↦ d (z j) (z i) ≤ ρ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hgt
    push Not at hgt
    have hi_above : i ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
    have := hδ_le i hi_above
    linarith
  have hcard_le : stsBallCount d z (z j) r ≤ stsBallCount d z (z j) ρ :=
    Finset.card_le_card hsub
  omega

/-- Second tertile `\bar{\rho}` of `(\rho_1, \dots, \rho_n)` (Step 2 of `\label{alg:STS}`). -/
noncomputable def stsSecondTertile (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n) : ℝ :=
  stsRadius d z (Tuple.sort (stsRadius d z) ⟨2 * n / 3, by omega⟩)

/-- Output index set `\mathcal{J} = \{j \in \{1,\dots,n\} : \rho_j \le \bar{\rho}\}` of
Second Tertile Selection. -/
noncomputable def stsOutput (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ stsRadius d z j ≤ stsSecondTertile d z hn

theorem stsOutput_def (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n) :
    stsOutput d z hn = Finset.univ.filter fun j ↦ stsRadius d z j ≤ stsSecondTertile d z hn := by
  unfold stsOutput; rfl

@[simp]
theorem mem_stsOutput_iff (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n) (j : Fin n) :
    j ∈ stsOutput d z hn ↔ stsRadius d z j ≤ stsSecondTertile d z hn := by
  rw [stsOutput_def]
  simp

/-- The output index set of `STS` always has cardinality strictly greater than `2n/3`. -/
theorem sts_two_thirds_gt (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n) :
    2 * n < 3 * (stsOutput d z hn).card := by
  let σ := Tuple.sort (stsRadius d z)
  let topSet : Finset (Fin n) :=
    (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ 2 * n / 3).image σ
  have hsub : topSet ⊆ stsOutput d z hn := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Tuple.monotone_sort (stsRadius d z) (Fin.le_def.mpr hk)⟩
  have hcard_top : topSet.card = 2 * n / 3 + 1 := by
    rw [Finset.card_image_of_injective _ σ.injective]
    have hfin : (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ 2 * n / 3) =
        (Finset.range (2 * n / 3 + 1)).attachFin (fun m hm ↦ by
          simp only [Finset.mem_range] at hm; omega) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
      omega
    rw [hfin, Finset.card_attachFin, Finset.card_range]
  have hcard_le : topSet.card ≤ (stsOutput d z hn).card := Finset.card_le_card hsub
  omega

/-- If strictly more than `2n/3` indices satisfy `\rho_j \le r`, then `\bar{\rho} \le r`. -/
theorem sts_secondTertile_le_of_two_thirds (d : E → E → ℝ) {n : ℕ} (z : Fin n → E) (hn : 1 ≤ n)
    {r : ℝ} (hcnt : 2 * n < 3 * (Finset.univ.filter fun j ↦ stsRadius d z j ≤ r).card) :
    stsSecondTertile d z hn ≤ r := by
  by_contra hgt
  push Not at hgt
  let σ := Tuple.sort (stsRadius d z)
  have hsub : (Finset.univ.filter fun j ↦ stsRadius d z j ≤ r) ⊆
      (Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * n / 3).image σ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_image.mpr ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push Not at hge
    have hmono : stsSecondTertile d z hn ≤ stsRadius d z (σ (σ.symm j)) :=
      Tuple.monotone_sort (stsRadius d z) (Fin.le_def.mpr hge)
    rw [Equiv.apply_symm_apply] at hmono
    linarith
  have hcard_le : (Finset.univ.filter fun j ↦ stsRadius d z j ≤ r).card ≤ 2 * n / 3 := by
    calc
      (Finset.univ.filter fun j ↦ stsRadius d z j ≤ r).card
        ≤ ((Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * n / 3).image σ).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * n / 3).card :=
          Finset.card_image_of_injective _ σ.injective
      _ = 2 * n / 3 := by
          have hfin : (Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * n / 3) =
              (Finset.range (2 * n / 3)).attachFin (fun m hm ↦ by
                simp only [Finset.mem_range] at hm; omega) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
          rw [hfin, Finset.card_attachFin, Finset.card_range]
  omega

/-- Key proximity guarantee of Second Tertile Selection: for any symmetric function `d`
satisfying the triangle inequality, if
`|B_{\epsilon, d}(\tilde{z}) \cap Z| > 2n/3`, then `d(z^j, \tilde{z}) \le 3\epsilon` for all
`j \in \mathcal{J}`. -/
theorem sts_ball_three_eps {d : E → E → ℝ} (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y w, d x w ≤ d x y + d y w) {n : ℕ} (hn : 1 ≤ n) (z : Fin n → E)
    (zTilde : E) {ε : ℝ} (hε : 0 < ε) (hcard : 2 * n < 3 * stsBallCount d z zTilde ε) :
    ∀ j ∈ stsOutput d z hn, d (z j) zTilde ≤ 3 * ε := by
  let B₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ d zTilde (z i) ≤ ε
  have hB₀_card : 2 * n < 3 * B₀.card := hcard
  have hρ_le_two_eps : ∀ i ∈ B₀, stsRadius d z i ≤ 2 * ε := by
    intro i hi
    have hi_dist : d zTilde (z i) ≤ ε := (Finset.mem_filter.mp hi).2
    have hsub : B₀ ⊆ Finset.univ.filter fun k ↦ d (z i) (z k) ≤ 2 * ε := by
      intro k hk
      have hk_dist : d zTilde (z k) ≤ ε := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc
        d (z i) (z k) ≤ d (z i) zTilde + d zTilde (z k) := hd_tri _ _ _
        _ = d zTilde (z i) + d zTilde (z k) := by rw [hd_symm]
        _ ≤ ε + ε := add_le_add hi_dist hk_dist
        _ = 2 * ε := by ring
    have hcnt : 2 * n < 3 * stsBallCount d z (z i) (2 * ε) := by
      have := Finset.card_le_card hsub
      simp only [stsBallCount]
      omega
    exact stsRadius_le_of_two_thirds d z i (by positivity) hcnt
  have hbarRho : stsSecondTertile d z hn ≤ 2 * ε := by
    refine sts_secondTertile_le_of_two_thirds d z hn ?_
    have hsub : B₀ ⊆ Finset.univ.filter fun i ↦ stsRadius d z i ≤ 2 * ε := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρ_le_two_eps i hi⟩
    have := Finset.card_le_card hsub
    omega
  intro j hj
  have hρj : stsRadius d z j ≤ 2 * ε := (Finset.mem_filter.mp hj).2.trans hbarRho
  let Bj : Finset (Fin n) := Finset.univ.filter fun k ↦ d (z j) (z k) ≤ stsRadius d z j
  have hBj_card : 2 * n < 3 * Bj.card := stsBallCount_stsRadius d hn z j
  have hinter : (B₀ ∩ Bj).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hdisj : Disjoint B₀ Bj := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion_le : (B₀ ∪ Bj).card ≤ n := by
      calc
        (B₀ ∪ Bj).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    omega
  obtain ⟨k, hk⟩ := hinter
  obtain ⟨hk₀, hkj⟩ := Finset.mem_inter.mp hk
  have hk_tilde : d zTilde (z k) ≤ ε := (Finset.mem_filter.mp hk₀).2
  have hk_j : d (z j) (z k) ≤ stsRadius d z j := (Finset.mem_filter.mp hkj).2
  calc
    d (z j) zTilde ≤ d (z j) (z k) + d (z k) zTilde := hd_tri _ _ _
    _ = d (z j) (z k) + d zTilde (z k) := by rw [hd_symm (z k) zTilde]
    _ ≤ stsRadius d z j + ε := add_le_add hk_j hk_tilde
    _ ≤ 2 * ε + ε := add_le_add_left hρj ε
    _ = 3 * ε := by ring

private lemma measurable_finset_sup' {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s _ ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun ω ↦ (Finset.cons a s ‹_›).sup' hs fun i ↦ f i ω) =
          fun ω ↦ max (f a ω) (s.sup' hs' fun i ↦ f i ω) := by
        ext ω; exact Finset.sup'_cons hs' (f := fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hempty
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma measurable_finset_inf' {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s _ ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun ω ↦ (Finset.cons a s ‹_›).inf' hs fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (s.inf' hs' fun i ↦ f i ω) := by
        ext ω; exact Finset.inf'_cons hs' (f := fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hempty
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma orderStat_eq_inf_sup {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    let sub := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k.1 + 1
    have hne : sub.Nonempty := by
      refine ⟨(Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩
      have hfin : (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1) =
          (Finset.range (k.1 + 1)).attachFin (fun m hm ↦ by
            simp only [Finset.mem_range] at hm; omega) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]
        omega
      rw [hfin, Finset.card_attachFin, Finset.card_range]
    have hSne : ∀ S ∈ sub, S.Nonempty := fun S hS ↦ by
      rw [Finset.card_pos.symm]
      have := (Finset.mem_filter.mp hS).2
      omega
    v (Tuple.sort v k) = sub.attach.inf' (Finset.attach_nonempty_iff.mpr hne)
      fun S ↦ S.1.sup' (hSne S.1 S.2) v := by
  intro sub hne hSne
  let σ := Tuple.sort v
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun S _ ↦ ?_
    have hcard_S : S.1.card = k.1 + 1 := (Finset.mem_filter.mp S.2).2
    let pre := Finset.univ.filter fun r : Fin n ↦ r.1 < k.1
    have hpre_card : pre.card = k.1 := by
      have hfin : pre = (Finset.range k.1).attachFin (fun m hm ↦ by
          simp only [Finset.mem_range] at hm; omega) := by
        ext r
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]
      rw [hfin, Finset.card_attachFin, Finset.card_range]
    have hnot : ∃ i ∈ S.1, k.1 ≤ (σ.symm i).1 := by
      by_contra hall
      push Not at hall
      have hsub : S.1.image σ.symm ⊆ pre := fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.symm.injective, hcard_S, hpre_card] at hle
      omega
    obtain ⟨i, hiS, hik⟩ := hnot
    have hmono : v (σ k) ≤ v (σ (σ.symm i)) := Tuple.monotone_sort v (Fin.le_def.mpr hik)
    rw [Equiv.apply_symm_apply] at hmono
    exact hmono.trans (Finset.le_sup' v hiS)
  · let S₀ : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1).image σ
    have hS₀_card : S₀.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hfin : (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1) =
          (Finset.range (k.1 + 1)).attachFin (fun m hm ↦ by
            simp only [Finset.mem_range] at hm; omega) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]
        omega
      rw [hfin, Finset.card_attachFin, Finset.card_range]
    have hS₀_mem : S₀ ∈ sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_card⟩
    have hsup_le : S₀.sup' (hSne S₀ hS₀_mem) v ≤ v (σ k) := by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hr_le : r ≤ k := Fin.le_def.mpr (Finset.mem_filter.mp hr).2
      exact Tuple.monotone_sort v hr_le
    exact (Finset.inf'_le (fun S : {S // S ∈ sub} ↦ S.1.sup' (hSne S.1 S.2) v)
      (Finset.mem_attach sub ⟨S₀, hS₀_mem⟩)).trans hsup_le

private lemma measurable_sort_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {n : ℕ} (k : Fin n)
    {f : Fin n → Ω₀ → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ f (Tuple.sort (fun i ↦ f i ω) k) ω) := by
  let sub := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k.1 + 1
  have hne : sub.Nonempty := by
    refine ⟨(Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩
    have hfin : (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1) =
        (Finset.range (k.1 + 1)).attachFin (fun m hm ↦ by
          simp only [Finset.mem_range] at hm; omega) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
      omega
    rw [hfin, Finset.card_attachFin, Finset.card_range]
  have hSne : ∀ S ∈ sub, S.Nonempty := fun S hS ↦ by
    rw [Finset.card_pos.symm]
    have := (Finset.mem_filter.mp hS).2
    omega
  have heq : (fun ω ↦ f (Tuple.sort (fun i ↦ f i ω) k) ω) =
      fun ω ↦ sub.attach.inf' (Finset.attach_nonempty_iff.mpr hne)
        fun S ↦ S.1.sup' (hSne S.1 S.2) (fun i ↦ f i ω) := by
    ext ω
    exact orderStat_eq_inf_sup k (fun i ↦ f i ω)
  rw [heq]
  refine measurable_finset_inf' (Finset.attach_nonempty_iff.mpr hne) fun S _ ↦ ?_
  exact measurable_finset_sup' (hSne S.1 S.2) fun i _ ↦ hf i

/-- Characterization of `stsRadius` as the `(2n/3)`-th order statistic of nonnegative distances. -/
theorem stsRadius_eq_sort (d : E → E → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → E) (j : Fin n) :
    stsRadius d z j =
      d (z j) (z (Tuple.sort (fun i ↦ d (z j) (z i)) ⟨2 * n / 3, by omega⟩)) := by
  let v : Fin n → ℝ := fun i ↦ d (z j) (z i)
  let σ := Tuple.sort v
  let k : Fin n := ⟨2 * n / 3, by omega⟩
  let c : ℝ := v (σ k)
  have hc_nn : 0 ≤ c := hd_nn (z j) (z (σ k))
  have hcnt_c : 2 * n < 3 * stsBallCount d z (z j) c := by
    let topSet : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1).image σ
    have hsub : topSet ⊆ Finset.univ.filter fun i ↦ v i ≤ c := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Tuple.monotone_sort v (Fin.le_def.mpr (Finset.mem_filter.mp hr).2)⟩
    have hcard_top : topSet.card = 2 * n / 3 + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hfin : (Finset.univ.filter fun r : Fin n ↦ r.1 ≤ k.1) =
          (Finset.range (2 * n / 3 + 1)).attachFin (fun m hm ↦ by
            simp only [Finset.mem_range] at hm; omega) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range, k]
        omega
      rw [hfin, Finset.card_attachFin, Finset.card_range]
    have hle := Finset.card_le_card hsub
    simp only [stsBallCount, v] at hle ⊢
    omega
  refine le_antisymm ?_ ?_
  · by_cases hc0 : 0 < c
    · exact stsRadius_le_of_two_thirds d z j hc0 hcnt_c
    · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) hc_nn
      change stsRadius d z j ≤ c
      rw [hc_eq]
      by_contra hgt
      push Not at hgt
      have hhalf_pos : 0 < stsRadius d z j / 2 := half_pos hgt
      have hcnt_half : 2 * n < 3 * stsBallCount d z (z j) (stsRadius d z j / 2) := by
        have hsub : (Finset.univ.filter fun i ↦ d (z j) (z i) ≤ c) ⊆
            Finset.univ.filter fun i ↦ d (z j) (z i) ≤ stsRadius d z j / 2 := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith [hc_eq]
        have := Finset.card_le_card hsub
        simp only [stsBallCount] at hcnt_c ⊢
        omega
      have hle := stsRadius_le_of_two_thirds d z j hhalf_pos hcnt_half
      linarith
  · refine le_csInf (stsRadius_set_nonempty d hn z j) fun r hr ↦ ?_
    have hsub : ∃ i ∈ Finset.univ.filter fun i ↦ d (z j) (z i) ≤ r, k.1 ≤ (σ.symm i).1 := by
      by_contra hall
      push Not at hall
      let pre := Finset.univ.filter fun m : Fin n ↦ m.1 < k.1
      have hpre_sub : (Finset.univ.filter fun i ↦ d (z j) (z i) ≤ r).image σ.symm ⊆ pre := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
      have hpre_card : pre.card = 2 * n / 3 := by
        have hfin : pre = (Finset.range (2 * n / 3)).attachFin (fun m hm ↦ by
            simp only [Finset.mem_range] at hm; omega) := by
          ext m
          simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range, k]
        rw [hfin, Finset.card_attachFin, Finset.card_range]
      have hle := Finset.card_le_card hpre_sub
      rw [Finset.card_image_of_injective _ σ.symm.injective] at hle
      have hr_cnt := hr.2
      simp only [stsBallCount] at hr_cnt
      omega
    obtain ⟨i, hi, hik⟩ := hsub
    have hi_le : v i ≤ r := (Finset.mem_filter.mp hi).2
    have hmono : v (σ k) ≤ v (σ (σ.symm i)) := Tuple.monotone_sort v (Fin.le_def.mpr hik)
    rw [Equiv.apply_symm_apply] at hmono
    exact hmono.trans hi_le

/-- Measurability of `stsRadius` when the pairwise nonnegative distance matrix is measurable. -/
theorem measurable_stsRadius {Ω₀ : Type*} [MeasurableSpace Ω₀] {E₀ : Type*}
    {d : Ω₀ → E₀ → E₀ → ℝ} (hd_nn : ∀ ω x y, 0 ≤ d ω x y)
    {n : ℕ} (hn : 1 ≤ n) (z : Ω₀ → Fin n → E₀)
    (hd_meas : ∀ i j, Measurable (fun ω ↦ d ω (z ω j) (z ω i))) (j : Fin n) :
    Measurable (fun ω ↦ stsRadius (d ω) (z ω) j) := by
  have heq : (fun ω ↦ stsRadius (d ω) (z ω) j) =
      fun ω ↦ d ω (z ω j)
        (z ω (Tuple.sort (fun i ↦ d ω (z ω j) (z ω i)) ⟨2 * n / 3, by omega⟩)) := by
    ext ω; exact stsRadius_eq_sort (d ω) (hd_nn ω) hn (z ω) j
  rw [heq]
  exact measurable_sort_apply ⟨2 * n / 3, by omega⟩ (fun i ↦ hd_meas i j)

/-- Measurability of `stsSecondTertile` when the pairwise nonnegative distance matrix is
measurable. -/
theorem measurable_stsSecondTertile {Ω₀ : Type*} [MeasurableSpace Ω₀] {E₀ : Type*}
    {d : Ω₀ → E₀ → E₀ → ℝ} (hd_nn : ∀ ω x y, 0 ≤ d ω x y)
    {n : ℕ} (hn : 1 ≤ n) (z : Ω₀ → Fin n → E₀)
    (hd_meas : ∀ i j, Measurable (fun ω ↦ d ω (z ω j) (z ω i))) :
    Measurable (fun ω ↦ stsSecondTertile (d ω) (z ω) hn) := by
  have heq : (fun ω ↦ stsSecondTertile (d ω) (z ω) hn) =
      fun ω ↦ stsRadius (d ω) (z ω)
        (Tuple.sort (fun j ↦ stsRadius (d ω) (z ω) j) ⟨2 * n / 3, by omega⟩) := rfl
  rw [heq]
  exact measurable_sort_apply ⟨2 * n / 3, by omega⟩
    (fun j ↦ measurable_stsRadius hd_nn hn z hd_meas j)

/-- Measurability of membership `{ω | j ∈ stsOutput (d ω) (z ω) hn}`. -/
theorem measurableSet_mem_stsOutput {Ω₀ : Type*} [MeasurableSpace Ω₀] {E₀ : Type*}
    {d : Ω₀ → E₀ → E₀ → ℝ} (hd_nn : ∀ ω x y, 0 ≤ d ω x y)
    {n : ℕ} (hn : 1 ≤ n) (z : Ω₀ → Fin n → E₀)
    (hd_meas : ∀ i j, Measurable (fun ω ↦ d ω (z ω j) (z ω i))) (j : Fin n) :
    MeasurableSet {ω | j ∈ stsOutput (d ω) (z ω) hn} := by
  have heq : {ω | j ∈ stsOutput (d ω) (z ω) hn} =
      {ω | stsRadius (d ω) (z ω) j ≤ stsSecondTertile (d ω) (z ω) hn} := by
    ext ω
    simp [stsOutput]
  rw [heq]
  exact measurableSet_le (measurable_stsRadius hd_nn hn z hd_meas j)
    (measurable_stsSecondTertile hd_nn hn z hd_meas)

/-- Measurability of selecting an entry from a measurable indexed family `f` at a witness chosen
from a `Finset (Fin n)`-valued map with measurable membership predicates. -/
theorem measurable_finset_choose {Ω₀ α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    {n : ℕ} {J : Ω₀ → Finset (Fin n)} (hJ_ne : ∀ ω, (J ω).Nonempty)
    (hJ_meas : ∀ j : Fin n, MeasurableSet {ω | j ∈ J ω})
    {f : Fin n → Ω₀ → α} (hf_meas : ∀ j, Measurable (f j)) :
    Measurable (fun ω ↦ f (hJ_ne ω).choose ω) := by
  intro s hs
  have hS_meas : ∀ S : Finset (Fin n), MeasurableSet {ω | J ω = S} := by
    intro S
    have heq : {ω | J ω = S} =
        (⋂ j ∈ S, {ω | j ∈ J ω}) ∩ (⋂ j ∈ Finset.univ \ S, {ω | j ∈ J ω}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Set.mem_compl_iff]
      constructor
      · intro h
        subst h
        exact ⟨fun _ hj ↦ hj, fun _ hj ↦ hj⟩
      · rintro ⟨h1, h2⟩
        ext j
        exact ⟨fun hj ↦ by_contra fun hjS ↦ h2 j hjS hj, h1 j⟩
    rw [heq]
    exact (Finset.measurableSet_biInter S fun j _ ↦ hJ_meas j).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (hJ_meas j).compl)
  have hchoose_eq : ∀ {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → h₁.choose = h₂.choose := by
    rintro S₁ S₂ h₁ h₂ rfl
    rfl
  have hpre : (fun ω ↦ f (hJ_ne ω).choose ω) ⁻¹' s =
      ⋃ (S : Finset (Fin n)) (hS : S.Nonempty), ({ω | J ω = S} ∩ (f hS.choose ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨J ω, hJ_ne ω, rfl, hω⟩
    · rintro ⟨S, hS, hJS, hω⟩
      rwa [hchoose_eq (hJ_ne ω) hS hJS]
  rw [hpre]
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun hS ↦
    (hS_meas S).inter ((hf_meas hS.choose) hs)

end STS

/-! ### Robust Gradient Estimation -/

section RGE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Block-averaged stochastic gradient `\bar{s}_j(x) = \frac{1}{q} \sum_{i=1}^q s(x, \xi_j^i)`
(Step 1 of `\label{alg:RGE}`). -/
noncomputable def rgeBlockAvg (s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {n q : ℕ} (ξ : Fin n → Fin q → Ω) (j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (q : ℝ)) • ∑ i : Fin q, s x (ξ j i)

/-- Selected index set `\mathcal{J} = \mathrm{STS}(\{\bar{s}_1(x),\dots,\bar{s}_n(x)\}, d_2)`
(Step 2 of `\label{alg:RGE}`). -/
noncomputable def rgeIndexSet (s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {n q : ℕ} (ξ : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    Finset (Fin n) :=
  stsOutput (fun u v ↦ ‖u - v‖) (rgeBlockAvg s x ξ) hn

omit [MeasurableSpace Ω] in
theorem rgeIndexSet_nonempty (s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {n q : ℕ} (ξ : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    (rgeIndexSet s x ξ hn).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hgt := sts_two_thirds_gt (fun u v ↦ ‖u - v‖) (rgeBlockAvg s x ξ) hn
  rw [rgeIndexSet] at hempty
  rw [hempty, Finset.card_empty] at hgt
  omega

/-- Output gradient estimate `\bar{s}_{j^*}(x)` of Robust Gradient Estimation. -/
noncomputable def rgeEstimate (s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {n q : ℕ} (ξ : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin d) :=
  rgeBlockAvg s x ξ (rgeIndexSet_nonempty s x ξ hn).choose

omit [MeasurableSpace Ω] in
theorem rgeEstimate_mem_rgeIndexSet (s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {n q : ℕ} (ξ : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    (rgeIndexSet_nonempty s x ξ hn).choose ∈ rgeIndexSet s x ξ hn :=
  (rgeIndexSet_nonempty s x ξ hn).choose_spec

/-- Joint measurability of `rgeEstimate prob.s x ξ hn` as a function of `(x, ξ)`. -/
theorem measurable_rgeEstimate_pair (prob : CompositeObjective d Ω) {n q : ℕ} (hn : 1 ≤ n) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Fin q → Ω) ↦
      rgeEstimate prob.s p.1 p.2 hn) := by
  let f : Fin n → EuclideanSpace ℝ (Fin d) × (Fin n → Fin q → Ω) → EuclideanSpace ℝ (Fin d) :=
    fun j p ↦ rgeBlockAvg prob.s p.1 p.2 j
  have havg_meas : ∀ j : Fin n, Measurable (f j) := by
    intro j
    have hsum : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Fin q → Ω) ↦
        ∑ i : Fin q, prob.s p.1 (p.2 j i)) := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact prob.oracleS_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp
          ((measurable_pi_apply j).comp measurable_snd)))
    exact hsum.const_smul (1 / (q : ℝ))
  let J : EuclideanSpace ℝ (Fin d) × (Fin n → Fin q → Ω) → Finset (Fin n) :=
    fun p ↦ rgeIndexSet prob.s p.1 p.2 hn
  have hJ_meas : ∀ j : Fin n, MeasurableSet {p | j ∈ J p} := by
    intro j
    have heqJ : {p | j ∈ J p} =
        {p | j ∈ stsOutput (fun u v ↦ ‖u - v‖) (fun i ↦ f i p) hn} := rfl
    rw [heqJ]
    exact measurableSet_mem_stsOutput (d := fun _ u v ↦ ‖u - v‖)
      (fun _ u v ↦ norm_nonneg (u - v)) hn (fun p i ↦ f i p)
      (fun i j' ↦ ((havg_meas j').sub (havg_meas i)).norm) j
  have hJ_ne : ∀ p, (J p).Nonempty := fun p ↦ rgeIndexSet_nonempty prob.s p.1 p.2 hn
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Fin q → Ω) ↦
      rgeEstimate prob.s p.1 p.2 hn) = fun p ↦ f (hJ_ne p).choose p := rfl
  rw [heq]
  exact measurable_finset_choose hJ_ne hJ_meas havg_meas

/-- Unbiasedness and variance bound `\mathbb{E}[\|\bar{s}_j(x) - \nabla f(x)\|^2] \le \sigma^2/q`
for each block average in `RGE`. -/
theorem rgeBlockAvg_unbiased_and_variance (prob : CompositeObjective d Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) {n q : ℕ} (hq : 1 ≤ q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : Fin n → Fin q → Ω₀ → Ω}
    (hξ_meas : ∀ j i, Measurable (ξ j i))
    (hξ_law : ∀ j i, P₀.map (ξ j i) = prob.P)
    (hξ_indep : iIndepFun (Function.uncurry ξ) P₀) (j : Fin n) :
    (∫ ω, rgeBlockAvg prob.s x (fun j' i' ↦ ξ j' i' ω) j ∂P₀ = prob.gradF x) ∧
      (∫ ω, ‖rgeBlockAvg prob.s x (fun j' i' ↦ ξ j' i' ω) j - prob.gradF x‖ ^ 2 ∂P₀ ≤
        prob.σ ^ 2 / (q : ℝ)) := by
  let S : Fin q → Ω₀ → EuclideanSpace ℝ (Fin d) := fun i ω ↦ prob.s x (ξ j i ω)
  let Z : Fin q → Ω₀ → EuclideanSpace ℝ (Fin d) := fun i ω ↦ S i ω - prob.gradF x
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦
    (prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).comp (hξ_meas j i)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hS_meas i).sub measurable_const
  have hS_int : ∀ i, Integrable (S i) P₀ := by
    intro i
    have hintP : Integrable (prob.s x) (P₀.map (ξ j i)) := by
      rw [hξ_law j i]; exact prob.oracleS_integrable x hx
    exact (integrable_map_measure hintP.aestronglyMeasurable (hξ_meas j i).aemeasurable).mp hintP
  have hZ_int : ∀ i, Integrable (Z i) P₀ := fun i ↦ (hS_int i).sub (integrable_const _)
  have hS_exp : ∀ i, ∫ ω, S i ω ∂P₀ = prob.gradF x := by
    intro i
    have hmap : ∫ ω, S i ω ∂P₀ = ∫ y, prob.s x y ∂(P₀.map (ξ j i)) :=
      (integral_map (hξ_meas j i).aemeasurable
        (prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
    rw [hmap, hξ_law j i, prob.oracleS_unbiased x hx]
  have hZ_exp : ∀ i, ∫ ω, Z i ω ∂P₀ = 0 := by
    intro i
    simp [Z, integral_sub (hS_int i) (integrable_const _), hS_exp i]
  have hZ_sq_int : ∀ i, Integrable (fun ω ↦ ‖Z i ω‖ ^ 2) P₀ := by
    intro i
    have hintP : Integrable (fun y ↦ ‖prob.s x y - prob.gradF x‖ ^ 2) (P₀.map (ξ j i)) := by
      rw [hξ_law j i]; exact prob.oracleS_sq_integrable x hx
    exact (integrable_map_measure hintP.aestronglyMeasurable (hξ_meas j i).aemeasurable).mp hintP
  have hZ_var : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P₀ ≤ prob.σ ^ 2 := by
    intro i
    have hmeas_sq : Measurable (fun y ↦ ‖prob.s x y - prob.gradF x‖ ^ 2) :=
      ((prob.oracleS_meas.comp
        (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2
    have hmap : ∫ ω, ‖Z i ω‖ ^ 2 ∂P₀ = ∫ y, ‖prob.s x y - prob.gradF x‖ ^ 2 ∂(P₀.map (ξ j i)) :=
      (integral_map (hξ_meas j i).aemeasurable hmeas_sq.aestronglyMeasurable).symm
    rw [hmap, hξ_law j i]
    exact prob.oracleS_variance x hx
  have hZ_indep : iIndepFun Z P₀ := by
    have hpre : iIndepFun (fun i : Fin q ↦ ξ j i) P₀ :=
      hξ_indep.precomp (g := fun i : Fin q ↦ (j, i)) (fun i₁ i₂ h ↦ (Prod.mk.inj h).2)
    refine hpre.comp (fun _ y ↦ prob.s x y - prob.gradF x) fun _ ↦ ?_
    exact (prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  constructor
  · have havg : (fun ω ↦ rgeBlockAvg prob.s x (fun j' i' ↦ ξ j' i' ω) j) =
        fun ω ↦ (1 / (q : ℝ)) • ∑ i : Fin q, S i ω := rfl
    rw [havg, integral_smul, integral_finset_sum' _ (fun i _ ↦ hS_int i)]
    simp only [hS_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hq_pos.ne', one_smul]
  · have hdiff : ∀ ω, rgeBlockAvg prob.s x (fun j' i' ↦ ξ j' i' ω) j - prob.gradF x =
        (1 / (q : ℝ)) • ∑ i : Fin q, Z i ω := by
      intro ω
      simp only [rgeBlockAvg, S, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hq_pos.ne', one_smul]
    have hcross : ∀ i₁ i₂ : Fin q, i₁ ≠ i₂ →
        ∫ ω, ⟪Z i₁ ω, Z i₂ ω⟫_ℝ ∂P₀ = 0 := by
      intro i₁ i₂ hne
      have hind : IndepFun (Z i₁) (Z i₂) P₀ := hZ_indep.indepFun hne
      have hcoord : ∀ m : Fin d,
          ∫ ω, (Z i₁ ω m) * (Z i₂ ω m) ∂P₀ =
            (∫ ω, Z i₁ ω m ∂P₀) * (∫ ω, Z i₂ ω m ∂P₀) := by
        intro m
        have hcomp : IndepFun (fun ω ↦ Z i₁ ω m) (fun ω ↦ Z i₂ ω m) P₀ :=
          hind.comp (coordCLM m).measurable (coordCLM m).measurable
        have hm1 : Integrable (fun ω ↦ Z i₁ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₁)
        have hm2 : Integrable (fun ω ↦ Z i₂ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₂)
        exact IndepFun.integral_mul_eq_mul_integral hcomp hm1.aestronglyMeasurable
          hm2.aestronglyMeasurable
      have hm1_zero : ∀ m : Fin d, ∫ ω, Z i₁ ω m ∂P₀ = 0 := by
        intro m
        have hproj := (coordCLM m).integral_comp_comm (hZ_int i₁)
        change ∫ ω, coordCLM m (Z i₁ ω) ∂P₀ = 0
        rw [hproj, hZ_exp i₁]
        rfl
      have hinner_eq : (fun ω ↦ ⟪Z i₁ ω, Z i₂ ω⟫_ℝ) =
          fun ω ↦ ∑ m : Fin d, (Z i₁ ω m) * (Z i₂ ω m) := by
        ext ω
        simp [PiLp.inner_apply, mul_comm]
      have hterm_int : ∀ m : Fin d, Integrable (fun ω ↦ (Z i₁ ω m) * (Z i₂ ω m)) P₀ := by
        intro m
        have hindm : IndepFun (fun ω ↦ Z i₁ ω m) (fun ω ↦ Z i₂ ω m) P₀ :=
          hind.comp (coordCLM m).measurable (coordCLM m).measurable
        have hm1 : Integrable (fun ω ↦ Z i₁ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₁)
        have hm2 : Integrable (fun ω ↦ Z i₂ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₂)
        exact IndepFun.integrable_mul hindm hm1 hm2
      rw [hinner_eq, integral_finset_sum' _ (fun m _ ↦ hterm_int m)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hcoord m, hm1_zero m, zero_mul]
    have hnorm_expand : ∀ ω, ‖(1 / (q : ℝ)) • ∑ i : Fin q, Z i ω‖ ^ 2 =
        (1 / (q : ℝ)) ^ 2 * ((∑ i : Fin q, ‖Z i ω‖ ^ 2) +
          ∑ i₁ : Fin q, ∑ i₂ ∈ Finset.univ.erase i₁, ⟪Z i₁ ω, Z i₂ ω⟫_ℝ) := by
      intro ω
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      have hsplit : ∀ i₁ : Fin q, ⟪Z i₁ ω, ∑ i₂ : Fin q, Z i₂ ω⟫_ℝ =
          ‖Z i₁ ω‖ ^ 2 + ∑ i₂ ∈ Finset.univ.erase i₁, ⟪Z i₁ ω, Z i₂ ω⟫_ℝ := by
        intro i₁
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          real_inner_self_eq_norm_sq]
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross_int : ∀ i₁ : Fin q, ∀ i₂ ∈ Finset.univ.erase i₁,
        Integrable (fun ω ↦ ⟪Z i₁ ω, Z i₂ ω⟫_ℝ) P₀ := by
      intro i₁ i₂ hi₂
      have hne : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
      have hind : IndepFun (Z i₁) (Z i₂) P₀ := hZ_indep.indepFun hne
      have hinner_eq : (fun ω ↦ ⟪Z i₁ ω, Z i₂ ω⟫_ℝ) =
          fun ω ↦ ∑ m : Fin d, (Z i₁ ω m) * (Z i₂ ω m) := by
        ext ω; simp [PiLp.inner_apply, mul_comm]
      rw [hinner_eq]
      refine integrable_finset_sum' Finset.univ fun m _ ↦ ?_
      have hindm : IndepFun (fun ω ↦ Z i₁ ω m) (fun ω ↦ Z i₂ ω m) P₀ :=
        hind.comp (coordCLM m).measurable (coordCLM m).measurable
      have hm1 : Integrable (fun ω ↦ Z i₁ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₁)
      have hm2 : Integrable (fun ω ↦ Z i₂ ω m) P₀ := (coordCLM m).integrable_comp (hZ_int i₂)
      exact IndepFun.integrable_mul hindm hm1 hm2
    simp_rw [hdiff, hnorm_expand]
    rw [integral_const_mul,
      integral_add (integrable_finset_sum' Finset.univ fun i _ ↦ hZ_sq_int i)
        (integrable_finset_sum' Finset.univ fun i₁ _ ↦
          integrable_finset_sum' _ fun i₂ hi₂ ↦ hcross_int i₁ i₂ hi₂),
      integral_finset_sum' _ fun i _ ↦ hZ_sq_int i,
      integral_finset_sum' _ fun i₁ _ ↦
        integrable_finset_sum' _ fun i₂ hi₂ ↦ hcross_int i₁ i₂ hi₂]
    have hcross_zero :
        (∑ i₁ : Fin q, ∫ ω, ∑ i₂ ∈ Finset.univ.erase i₁, ⟪Z i₁ ω, Z i₂ ω⟫_ℝ ∂P₀) = 0 := by
      refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      rw [integral_finset_sum' _ fun i₂ hi₂ ↦ hcross_int i₁ i₂ hi₂]
      refine Finset.sum_eq_zero fun i₂ hi₂ ↦ ?_
      exact hcross i₁ i₂ (Finset.ne_of_mem_erase hi₂).symm
    rw [hcross_zero, add_zero]
    have hsum_le : (∑ i : Fin q, ∫ ω, ‖Z i ω‖ ^ 2 ∂P₀) ≤ (q : ℝ) * prob.σ ^ 2 := by
      calc
        (∑ i : Fin q, ∫ ω, ‖Z i ω‖ ^ 2 ∂P₀) ≤ ∑ _i : Fin q, prob.σ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hZ_var i
        _ = (q : ℝ) * prob.σ ^ 2 := by simp
    calc
      (1 / (q : ℝ)) ^ 2 * ∑ i : Fin q, ∫ ω, ‖Z i ω‖ ^ 2 ∂P₀
        ≤ (1 / (q : ℝ)) ^ 2 * ((q : ℝ) * prob.σ ^ 2) := by gcongr
      _ = prob.σ ^ 2 / (q : ℝ) := by field_simp

/-- Concentration of Robust Gradient Estimation:
if `q \ge 4\sigma^2 / \delta^2` with `\delta > 0`, then
`\mathbb{P}(\|\bar{s}_{j^*}(x) - \nabla f(x)\| \le 3\delta) \ge 1 - \exp(-n/72)`.

Note on `paper_ver3.tex:1186, 1191` (`arXiv:2402.08992v3`): the source writes
`\Prob(\|\bar s_{j^*}(x) - \E[\bar s_{j^*}(x)]\| \le 3\delta)` and claims
`\nabla f(x) = \E[\bar s_{j^*}(x)]`, which fails for data-dependent `j^* ∈ stsOutput`
(counterexample in `Errata.lean`); `rge_concentration` proves the sharp bound centered directly
at `prob.gradF x` (used in Proposition 5.1 `\label{prop:boost}`). -/
theorem rge_concentration (prob : CompositeObjective d Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {δ : ℝ} (hδ : 0 < δ) (hq_bound : 4 * prob.σ ^ 2 / δ ^ 2 ≤ (q : ℝ))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : Fin n → Fin q → Ω₀ → Ω}
    (hξ_meas : ∀ j i, Measurable (ξ j i))
    (hξ_law : ∀ j i, P₀.map (ξ j i) = prob.P)
    (hξ_indep : iIndepFun (Function.uncurry ξ) P₀) :
    1 - Real.exp (-(n : ℝ) / 72) ≤
      P₀.real {ω | ‖rgeEstimate prob.s x (fun j i ↦ ξ j i ω) hn - prob.gradF x‖ ≤ 3 * δ} := by
  let Sbar : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun j ω ↦ rgeBlockAvg prob.s x (fun j' i' ↦ ξ j' i' ω) j
  let A : Fin n → Set Ω₀ := fun j ↦ {ω | ‖Sbar j ω - prob.gradF x‖ ≤ δ}
  have hSbar_meas : ∀ j, Measurable (Sbar j) := by
    intro j
    refine Measurable.const_smul (g := fun ω ↦ ∑ i : Fin q, prob.s x (ξ j i ω))
      (c := (1 / (q : ℝ))) ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).comp (hξ_meas j i)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦
    measurableSet_le ((hSbar_meas j).sub measurable_const).norm measurable_const
  have hA_prob : ∀ j, (3 / 4 : ℝ) ≤ P₀.real (A j) := by
    intro j
    obtain ⟨_, hvar⟩ := rgeBlockAvg_unbiased_and_variance prob hx hq hξ_meas hξ_law hξ_indep j
    have hint_sq : Integrable (fun ω ↦ ‖Sbar j ω - prob.gradF x‖ ^ 2) P₀ := by
      have hsub_meas : Measurable (fun ω ↦ Sbar j ω - prob.gradF x) :=
        (hSbar_meas j).sub measurable_const
      have hcs : ∀ ω, ‖Sbar j ω - prob.gradF x‖ ^ 2 ≤
          (1 / (q : ℝ)) * ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2 := by
        intro ω
        have hdiff : Sbar j ω - prob.gradF x =
            (1 / (q : ℝ)) • ∑ i : Fin q, (prob.s x (ξ j i ω) - prob.gradF x) := by
          simp only [Sbar, rgeBlockAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_sub]
          have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hq_pos.ne', one_smul]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have hsum_sq : ‖∑ i : Fin q, (prob.s x (ξ j i ω) - prob.gradF x)‖ ^ 2 ≤
            (q : ℝ) * ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2 := by
          calc
            ‖∑ i : Fin q, (prob.s x (ξ j i ω) - prob.gradF x)‖ ^ 2
              ≤ (∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖) ^ 2 := by
                gcongr
                exact norm_sum_le _ _
            _ ≤ (Finset.univ : Finset (Fin q)).card *
                  ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2 :=
                sq_sum_le_card_mul_sum_sq
            _ = (q : ℝ) * ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2 := by simp
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        calc
          (1 / (q : ℝ)) ^ 2 * ‖∑ i : Fin q, (prob.s x (ξ j i ω) - prob.gradF x)‖ ^ 2
            ≤ (1 / (q : ℝ)) ^ 2 *
                ((q : ℝ) * ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2) := by
              gcongr
          _ = (1 / (q : ℝ)) * ∑ i : Fin q, ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2 := by
              field_simp
      have hterm_sq : ∀ i : Fin q,
          Integrable (fun ω ↦ ‖prob.s x (ξ j i ω) - prob.gradF x‖ ^ 2) P₀ := by
        intro i
        have hintP : Integrable (fun y ↦ ‖prob.s x y - prob.gradF x‖ ^ 2) (P₀.map (ξ j i)) := by
          rw [hξ_law j i]; exact prob.oracleS_sq_integrable x hx
        exact
          (integrable_map_measure hintP.aestronglyMeasurable (hξ_meas j i).aemeasurable).mp hintP
      exact Integrable.mono'
        ((integrable_finset_sum' Finset.univ fun i _ ↦ hterm_sq i).const_mul (1 / (q : ℝ)))
        (hsub_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hcs ω)
    have hmarkov :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (δ ^ 2)
    have hvar' : ∫ ω, ‖Sbar j ω - prob.gradF x‖ ^ 2 ∂P₀ ≤ prob.σ ^ 2 / (q : ℝ) := hvar
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hprob_ge : P₀.real {ω | δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2} ≤ 1 / 4 := by
      have h1 : δ ^ 2 * P₀.real {ω | δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2} ≤
          prob.σ ^ 2 / (q : ℝ) :=
        hmarkov.trans hvar'
      have h2 : prob.σ ^ 2 / (q : ℝ) ≤ δ ^ 2 / 4 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 4)]
        have h3 : 4 * prob.σ ^ 2 ≤ (q : ℝ) * δ ^ 2 := (div_le_iff₀ hδ2_pos).mp hq_bound
        linarith
      have h4 : δ ^ 2 * P₀.real {ω | δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2} ≤ δ ^ 2 * (1 / 4) := by
        linarith
      exact le_of_mul_le_mul_left h4 hδ2_pos
    have hcompl_eq : {ω | δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2}ᶜ =
        {ω | ‖Sbar j ω - prob.gradF x‖ < δ} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have : δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2 := by
          nlinarith [norm_nonneg (Sbar j ω - prob.gradF x)]
        linarith
      · intro hlt
        nlinarith [norm_nonneg (Sbar j ω - prob.gradF x)]
    have hmeas_ge : MeasurableSet {ω | δ ^ 2 ≤ ‖Sbar j ω - prob.gradF x‖ ^ 2} :=
      measurableSet_le measurable_const (((hSbar_meas j).sub measurable_const).norm.pow_const 2)
    have hlt_prob : 3 / 4 ≤ P₀.real {ω | ‖Sbar j ω - prob.gradF x‖ < δ} := by
      rw [← hcompl_eq, probReal_compl' hmeas_ge]
      linarith
    exact hlt_prob.trans
      (measureReal_mono fun _ (hω : ‖Sbar _ _ - prob.gradF x‖ < δ) ↦ le_of_lt hω)
  have hA_indep : iIndepFun (fun j ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω) P₀ := by
    let π : Fin n → Set (Set Ω₀) := fun j ↦
      {s : Set Ω₀ | ∃ T : Fin q → Set Ω, (∀ i, MeasurableSet (T i)) ∧
        s = ⋂ i : Fin q, (ξ j i) ⁻¹' (T i)}
    have hπ_pi : ∀ j, IsPiSystem (π j) := by
      intro j s₁ hs₁ s₂ hs₂ _
      rcases hs₁ with ⟨T₁, hT₁, rfl⟩
      rcases hs₂ with ⟨T₂, hT₂, rfl⟩
      refine ⟨fun i ↦ T₁ i ∩ T₂ i, fun i ↦ (hT₁ i).inter (hT₂ i), ?_⟩
      ext ω
      simp [forall_and]
    have hπ_gen : ∀ j,
        MeasurableSpace.comap (fun ω (i : Fin q) ↦ ξ j i ω) MeasurableSpace.pi =
          MeasurableSpace.generateFrom (π j) := by
      intro j
      have hset_eq :
          (Set.univ.pi '' Set.univ.pi fun _ : Fin q ↦ {s : Set Ω | MeasurableSet s}) =
            {E : Set (Fin q → Ω) | ∃ T : Fin q → Set Ω, (∀ i, MeasurableSet (T i)) ∧
              E = Set.univ.pi T} := by
        ext E
        simp [Set.mem_pi, and_comm, eq_comm]
      have hpi_eq : (MeasurableSpace.pi : MeasurableSpace (Fin q → Ω)) =
          MeasurableSpace.generateFrom
            {E : Set (Fin q → Ω) | ∃ T : Fin q → Set Ω, (∀ i, MeasurableSet (T i)) ∧
              E = Set.univ.pi T} := by
        rw [← hset_eq]
        exact generateFrom_pi.symm
      rw [hpi_eq, MeasurableSpace.comap_generateFrom]
      congr 1
      ext s
      simp only [Set.mem_image, Set.mem_ofPred_eq, π]
      constructor
      · rintro ⟨E, ⟨T, hT, rfl⟩, rfl⟩
        refine ⟨T, hT, ?_⟩
        ext ω
        simp
      · rintro ⟨T, hT, rfl⟩
        refine ⟨Set.univ.pi T, ⟨T, hT, rfl⟩, ?_⟩
        ext ω
        simp
    have hπ_indep : iIndepSets π P₀ := by
      rw [iIndepSets_iff]
      intro s f hf
      choose T hT hf_eq using fun j (hj : j ∈ s) ↦ hf j hj
      let S_prod : Finset (Fin n × Fin q) := s ×ˢ Finset.univ
      let F_prod : Fin n × Fin q → Set Ω₀ := fun p ↦
        if hp : p.1 ∈ s then (ξ p.1 p.2) ⁻¹' (T p.1 hp p.2) else Set.univ
      have hF_meas : ∀ p ∈ S_prod,
          MeasurableSet[(inferInstance : MeasurableSpace Ω).comap (Function.uncurry ξ p)]
            (F_prod p) := by
        intro p hp
        have hp1 : p.1 ∈ s := (Finset.mem_product.mp hp).1
        simp only [F_prod, hp1, ↓reduceDIte]
        exact ⟨T p.1 hp1 p.2, hT p.1 hp1 p.2, rfl⟩
      have hinter_eq : (⋂ j ∈ s, f j) = ⋂ p ∈ S_prod, F_prod p := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, S_prod, F_prod]
        constructor
        · intro h p hp1
          simp only [hp1, ↓reduceDIte]
          have hj := h p.1 hp1
          rw [hf_eq p.1 hp1] at hj
          exact Set.mem_iInter.mp hj p.2
        · intro h j hj
          rw [hf_eq j hj]
          refine Set.mem_iInter.mpr fun i ↦ ?_
          have hji := h (j, i) hj
          simpa [hj] using hji
      have hblock_meas : ∀ j (hj : j ∈ s),
          P₀ (f j) = ∏ i : Fin q, P₀ ((ξ j i) ⁻¹' (T j hj i)) := by
        intro j hj
        rw [hf_eq j hj]
        let S_j : Finset (Fin n × Fin q) := Finset.univ.map
          ⟨fun i ↦ (j, i), fun i₁ i₂ h ↦ (Prod.mk.inj h).2⟩
        have hSj_eq : (⋂ i : Fin q, (ξ j i) ⁻¹' (T j hj i)) =
            ⋂ p ∈ S_j, (Function.uncurry ξ p) ⁻¹' (T j hj p.2) := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_preimage, S_j, Finset.mem_map, Finset.mem_univ,
            true_and, forall_exists_index, forall_apply_eq_imp_iff]
          rfl
        rw [hSj_eq, hξ_indep.meas_biInter fun p _ ↦ ⟨T j hj p.2, hT j hj p.2, rfl⟩]
        simp only [S_j, Finset.prod_map]
        rfl
      rw [hinter_eq, hξ_indep.meas_biInter hF_meas]
      calc
        ∏ p ∈ S_prod, P₀ (F_prod p)
          = ∏ j ∈ s, ∏ i : Fin q, P₀ (F_prod (j, i)) := by
              rw [Finset.prod_product]
        _ = ∏ j ∈ s, P₀ (f j) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              rw [hblock_meas j hj]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [F_prod, hj]
    have hblock_indep : iIndepFun (fun j ω (i : Fin q) ↦ ξ j i ω) P₀ := by
      rw [iIndepFun_iff_iIndep]
      refine iIndepSets.iIndep (fun j ↦ ?_) π hπ_pi hπ_gen hπ_indep
      exact (Measurable.of_eval fun i ↦ hξ_meas j i).comap_le
    refine hblock_indep.comp (fun j (v : Fin q → Ω) ↦
      ({u : Fin q → Ω | ‖rgeBlockAvg prob.s x (fun _ i ↦ u i) j - prob.gradF x‖ ≤ δ}).indicator
        (fun _ ↦ (1 : ℝ)) v) fun j ↦ ?_
    have hmeas_v : Measurable (fun v : Fin q → Ω ↦
        ‖rgeBlockAvg prob.s x (fun _ i ↦ v i) j - prob.gradF x‖) := by
      refine (Measurable.sub ?_ measurable_const).norm
      refine Measurable.const_smul (g := fun v : Fin q → Ω ↦ ∑ i : Fin q, prob.s x (v i))
        (c := (1 / (q : ℝ))) ?_
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (prob.oracleS_meas.comp
        (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply i)
    exact measurable_const.indicator (measurableSet_le hmeas_v measurable_const)
  have hhoeff := hoeffding_bernoulli_two_thirds hn hA_meas hA_indep hA_prob
  refine hhoeff.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  have hcard :
      2 * n < 3 * stsBallCount (fun u v ↦ ‖u - v‖) (fun j ↦ Sbar j ω) (prob.gradF x) δ := by
    convert hω using 3
    simp only [stsBallCount, A, Set.mem_ofPred_eq, norm_sub_rev]
  exact sts_ball_three_eps (fun u v ↦ norm_sub_rev u v)
    (fun u v w ↦ norm_sub_le_norm_sub_add_norm_sub u v w)
    hn (fun j ↦ Sbar j ω) (prob.gradF x) hδ hcard _
    (rgeEstimate_mem_rgeIndexSet prob.s x (fun j i ↦ ξ j i ω) hn)

end RGE

end Papers.arxiv_2402_08992
