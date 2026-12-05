module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15603.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Algorithm 1, Algorithm 2 Decision Rules, and Empirical-Rate Helpers

Formalizes the empirical positive-prediction rates (`\label{appendix_experiments}` and Algorithm 2
Line 1), unit-interval projection $[\cdot]_0^1$, randomized post-processing rules of Algorithm 1
and Algorithm 2, optimal utility benchmark
$\mathrm{err}^*$ (Equation (1) `\label{Def:err}`), and Laplace noise parameters of Hrad Ghoukasian
and Shahab Asoodeh, *Differentially Private Fair Binary Classifications* (`arXiv:2402.15603v2`,
`second_version_arXiv_new_template.tex`).

## Main declarations

- `Papers.arxiv_2402_15603.empiricalPosRate`,
  `Papers.arxiv_2402_15603.empiricalStatParityGap`,
  `Papers.arxiv_2402_15603.subPosProb_empiricalMeasureOfFintype`,
  `Papers.arxiv_2402_15603.statParityGap_empiricalMeasureOfFintype`: empirical rates and
  empirical statistical parity gap $\widehat{\Delta_{SP}}$.
- `Papers.arxiv_2402_15603.projUnit`, `Papers.arxiv_2402_15603.abs_projUnit_add_sub_le`:
  unit-interval projection and projection contraction $|[a + l]_0^1 - a| \le |l|$.
- `Papers.arxiv_2402_15603.postProcessFair`,
  `Papers.arxiv_2402_15603.optimalFairClassifier`,
  `Papers.arxiv_2402_15603.noisyPosRate`,
  `Papers.arxiv_2402_15603.privateFairClassifier`: Algorithms 1 and 2 post-processing rules.
- `Papers.arxiv_2402_15603.laplacePairMeasure`, `Papers.arxiv_2402_15603.errStar`,
  `Papers.arxiv_2402_15603.alg2ErrStar`, `Papers.arxiv_2402_15603.laplaceNoiseQuantile`,
  `Papers.arxiv_2402_15603.laplaceNoiseMean`: Laplace noise pair, utility benchmark
  $\mathrm{err}^*$, and quantile/moment formulas.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-A, Algorithm 1 (`\label{algorithm1}`, lines 307–328): `postProcessFair`,
    `optimalFairClassifier`.
  - Section III-B, Algorithm 2 (`\label{algorithm2}`, lines 378–440), Equation (1)
    (`\label{Def:err}`, lines 454–461), Theorem 3 (`\label{alg2WHP}`, lines 442–472), and
    Proposition 4 (`\label{alg2Exp}`, lines 486–504): `empiricalPosRate`, `projUnit`,
    `noisyPosRate`, `privateFairClassifier`, `laplacePairMeasure`, `errStar`, `alg2ErrStar`,
    `laplaceNoiseQuantile`, `laplaceNoiseMean`.
  - Appendix A (lines 1094, 1096–1104, 1114–1115, 1210–1212): `abs_projUnit_add_sub_le`,
    `laplaceNoiseQuantile` (feeding Equation (7) `\label{eq:laplace_upper_bound}`),
    `laplaceNoiseMean` (Equation (10) `\label{eq: Expected Laplace}`).
  - Appendix B (`\label{appendix_experiments}`, lines 1254–1275, equation at lines 1272–1275):
    `empiricalStatParityGap`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

/-! ### Empirical positive rates and empirical statistical parity gap (Algorithm 2 & Appendix B) -/

section EmpiricalMetrics

variable {X : Type*}

/-- Empirical proportion $\bar{\alpha} = \frac{1}{n} \sum_{i=1}^n h(X_i)$ of records in an
$n$-sample subgroup dataset $D : \mathrm{Fin}\,n \to \mathcal{X}$ classified as label $1$ (`true`)
by $h : \mathcal{X} \to \mathrm{Bool}$ (Algorithm 2, Line 1, and Appendix B). -/
noncomputable def empiricalPosRate {n : ℕ} (D : Fin n → X) (h : X → Bool) : ℝ :=
  (∑ i : Fin n, if h (D i) then (1 : ℝ) else 0) / (n : ℝ)

/-- Unfolding formula for `empiricalPosRate`. -/
lemma empiricalPosRate_def {n : ℕ} (D : Fin n → X) (h : X → Bool) :
    empiricalPosRate D h = (∑ i : Fin n, if h (D i) then (1 : ℝ) else 0) / (n : ℝ) := by
  rfl

/-- `empiricalPosRate` is always nonnegative. -/
lemma empiricalPosRate_nonneg {n : ℕ} (D : Fin n → X) (h : X → Bool) :
    0 ≤ empiricalPosRate D h := by
  rw [empiricalPosRate_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n)
  split_ifs <;> norm_num

/-- `empiricalPosRate` is always bounded above by $1$. -/
lemma empiricalPosRate_le_one {n : ℕ} (D : Fin n → X) (h : X → Bool) :
    empiricalPosRate D h ≤ 1 := by
  rw [empiricalPosRate_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    calc
      (∑ i : Fin n, if h (D i) then (1 : ℝ) else 0) ≤ ∑ _ : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-- `empiricalPosRate` belongs to the unit interval $[0, 1]$. -/
lemma empiricalPosRate_mem_Icc {n : ℕ} (D : Fin n → X) (h : X → Bool) :
    empiricalPosRate D h ∈ Set.Icc 0 1 :=
  ⟨empiricalPosRate_nonneg D h, empiricalPosRate_le_one D h⟩

/-- Parameter measurability of `θ ↦ empiricalPosRate D (eval θ)` when each coordinate evaluation
`θ ↦ eval θ (D i)` is measurable. -/
lemma measurable_empiricalPosRate {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (D : Fin n → X) {eval : Θ → X → Bool}
    (heval : ∀ i : Fin n, Measurable (fun θ ↦ eval θ (D i))) :
    Measurable (fun θ ↦ empiricalPosRate D (eval θ)) := by
  simp_rw [empiricalPosRate_def]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  exact Measurable.ite ((heval i) (MeasurableSet.singleton true))
    measurable_const measurable_const

/-- Empirical statistical parity gap $\widehat{\Delta_{SP}}(\hat{h}) := |\hat{\mathbb{P}}[\hat{Y} =
1 \mid A = 0] - \hat{\mathbb{P}}[\hat{Y} = 1 \mid A = 1]|$ evaluated on finite subgroup test splits
$D_0 : \mathrm{Fin}\,n_0 \to \mathcal{X}$ and $D_1 : \mathrm{Fin}\,n_1 \to \mathcal{X}$
(Appendix B, lines 1272–1275). -/
noncomputable def empiricalStatParityGap {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h : X × Bool → Bool) : ℝ :=
  |empiricalPosRate D₀ (restrictGroup h false) - empiricalPosRate D₁ (restrictGroup h true)|

/-- Unfolding formula for `empiricalStatParityGap`. -/
lemma empiricalStatParityGap_def {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h : X × Bool → Bool) :
    empiricalStatParityGap D₀ D₁ h =
      |empiricalPosRate D₀ (restrictGroup h false) -
        empiricalPosRate D₁ (restrictGroup h true)| := by
  rfl

/-- On a nonempty dataset $D : \mathrm{Fin}\,n \to \mathcal{X}$, `empiricalPosRate D h` coincides
with `subPosProb` under `TauCeti.Probability.empiricalMeasureOfFintype D`. -/
lemma subPosProb_empiricalMeasureOfFintype [MeasurableSpace X] {n : ℕ} [NeZero n]
    (D : Fin n → X) (h : X → Bool) (hh : MeasurableSet {x : X | h x = true}) :
    subPosProb (TauCeti.Probability.empiricalMeasureOfFintype D) h = empiricalPosRate D h := by
  rw [subPosProb_def, MeasureTheory.measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hh, empiricalPosRate_def]
  simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp), div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : h (D i) = true <;> simp [hi]

/-- On nonempty subgroup datasets $D_0, D_1$, the empirical statistical parity gap
$\widehat{\Delta_{SP}}(\hat{h})$ equals `statParityGap` with respect to the empirical subgroup
measures. -/
lemma statParityGap_empiricalMeasureOfFintype [MeasurableSpace X] {n₀ n₁ : ℕ}
    [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h : X × Bool → Bool)
    (hh₀ : MeasurableSet {x : X | h (x, false) = true})
    (hh₁ : MeasurableSet {x : X | h (x, true) = true}) :
    statParityGap (TauCeti.Probability.empiricalMeasureOfFintype D₀)
      (TauCeti.Probability.empiricalMeasureOfFintype D₁) h =
      empiricalStatParityGap D₀ D₁ h := by
  have hh₀' : MeasurableSet {x : X | restrictGroup h false x = true} := by simpa using hh₀
  have hh₁' : MeasurableSet {x : X | restrictGroup h true x = true} := by simpa using hh₁
  rw [statParityGap_def, groupPosProb_def, groupPosProb_def,
    subPosProb_empiricalMeasureOfFintype D₀ (restrictGroup h false) hh₀',
    subPosProb_empiricalMeasureOfFintype D₁ (restrictGroup h true) hh₁',
    empiricalStatParityGap_def]

end EmpiricalMetrics

/-! ### Unit-interval projection and fair post-processing rules (Algorithms 1 and 2) -/

section PostProcessingAlgorithms

/-- Projection $[t]_0^1 := \max(0, \min(1, t))$ of a real number $t \in \mathbb{R}$ onto the unit
interval $[0, 1]$ (Algorithm 2, Line 2). -/
def projUnit (t : ℝ) : ℝ :=
  max 0 (min 1 t)

/-- Unfolding formula for `projUnit`. -/
lemma projUnit_def (t : ℝ) : projUnit t = max 0 (min 1 t) := by
  rfl

/-- `projUnit t` is always nonnegative. -/
lemma projUnit_nonneg (t : ℝ) : 0 ≤ projUnit t := by
  rw [projUnit_def]
  exact le_max_left 0 (min 1 t)

/-- `projUnit t` is always at most $1$. -/
lemma projUnit_le_one (t : ℝ) : projUnit t ≤ 1 := by
  rw [projUnit_def]
  exact max_le zero_le_one (min_le_left 1 t)

/-- `projUnit t` always lies in $[0, 1]$. -/
lemma projUnit_mem_Icc (t : ℝ) : projUnit t ∈ Set.Icc 0 1 :=
  ⟨projUnit_nonneg t, projUnit_le_one t⟩

/-- `projUnit` is the identity on $[0, 1]$. -/
@[simp]
lemma projUnit_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) : projUnit t = t := by
  rw [projUnit_def, min_eq_right ht.2, max_eq_right ht.1]

/-- `projUnit` clamps nonpositive inputs to $0$. -/
@[simp]
lemma projUnit_of_nonpos {t : ℝ} (ht : t ≤ 0) : projUnit t = 0 := by
  rw [projUnit_def, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

/-- `projUnit` clamps inputs $\ge 1$ to $1$. -/
@[simp]
lemma projUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : projUnit t = 1 := by
  rw [projUnit_def, min_eq_left ht, max_eq_right zero_le_one]

/-- `projUnit` is continuous on $\mathbb{R}$. -/
@[fun_prop]
lemma continuous_projUnit : Continuous projUnit := by
  change Continuous fun t : ℝ ↦ max 0 (min 1 t)
  exact continuous_const.max (continuous_const.min continuous_id)

/-- `projUnit` is measurable on $\mathbb{R}$. -/
@[fun_prop]
lemma measurable_projUnit : Measurable projUnit :=
  continuous_projUnit.measurable

/-- Projection contraction bound (Appendix A, line 1094): for any $a \in [0, 1]$ and perturbation
$l \in \mathbb{R}$, the projected shift $d = [a + l]_0^1 - a$ satisfies $|d| \le |l|$. -/
theorem abs_projUnit_add_sub_le {a : ℝ} (ha : a ∈ Set.Icc 0 1) (l : ℝ) :
    |projUnit (a + l) - a| ≤ |l| := by
  rcases ha with ⟨ha0, ha1⟩
  rw [projUnit_def]
  rcases le_total 1 (a + l) with h1 | h1
  · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h1]
    rcases le_total 0 (a + l) with h0 | h0
    · rw [max_eq_right h0, add_sub_cancel_left]
    · rw [max_eq_left h0, zero_sub, abs_neg, abs_of_nonneg ha0, abs_of_nonpos (by linarith)]
      linarith

variable {X : Type*}

/-- Core randomized post-processing decision rule shared by Algorithm 1 (`\label{algorithm1}`,
lines 319–324) and Algorithm 2 (`\label{algorithm2}`, lines 396–435).

Given decoupled subgroup classifiers $h_0, h_1 : \mathcal{X} \to \mathrm{Bool}$, subgroup
positive-rate parameters $\tilde{\alpha}, \tilde{\beta} \in [0, 1]$, uniform random seed
$s \in (0, 1)$, and input $(x, a) \in \mathcal{X} \times \mathrm{Bool}$:
- When $\tilde{\alpha} \ge \tilde{\beta}$:
  - for $a = 0$ (`false`): predicts $1$ (`true`) iff $h_0(x) = 1$ and
    $s \le \frac{\tilde{\alpha} + \tilde{\beta}}{2 \tilde{\alpha}}$;
  - for $a = 1$ (`true`): predicts $1$ (`true`) iff $h_1(x) = 1$, or $h_1(x) = 0$ and
    $s \le \frac{\tilde{\alpha} - \tilde{\beta}}{2 (1 - \tilde{\beta})}$.
- When $\tilde{\alpha} < \tilde{\beta}$ (symmetric branch):
  - for $a = 1$ (`true`): predicts $1$ (`true`) iff $h_1(x) = 1$ and
    $s \le \frac{\tilde{\alpha} + \tilde{\beta}}{2 \tilde{\beta}}$;
  - for $a = 0$ (`false`): predicts $1$ (`true`) iff $h_0(x) = 1$, or $h_0(x) = 0$ and
    $s \le \frac{\tilde{\beta} - \tilde{\alpha}}{2 (1 - \tilde{\alpha})}$. -/
noncomputable def postProcessFair (h₀ h₁ : X → Bool) (αTilde βTilde : ℝ) :
    ℝ → X × Bool → Bool :=
  fun s xa ↦
    if βTilde ≤ αTilde then
      if xa.2 then
        h₁ xa.1 || (!h₁ xa.1 && decide (s ≤ (αTilde - βTilde) / (2 * (1 - βTilde))))
      else
        h₀ xa.1 && decide (s ≤ (αTilde + βTilde) / (2 * αTilde))
    else
      if xa.2 then
        h₁ xa.1 && decide (s ≤ (αTilde + βTilde) / (2 * βTilde))
      else
        h₀ xa.1 || (!h₀ xa.1 && decide (s ≤ (βTilde - αTilde) / (2 * (1 - αTilde))))

/-- Unfolding formula for `postProcessFair`. -/
lemma postProcessFair_def (h₀ h₁ : X → Bool) (αTilde βTilde : ℝ) (s : ℝ) (xa : X × Bool) :
    postProcessFair h₀ h₁ αTilde βTilde s xa =
      if βTilde ≤ αTilde then
        if xa.2 then
          h₁ xa.1 || (!h₁ xa.1 && decide (s ≤ (αTilde - βTilde) / (2 * (1 - βTilde))))
        else
          h₀ xa.1 && decide (s ≤ (αTilde + βTilde) / (2 * αTilde))
      else
        if xa.2 then
          h₁ xa.1 && decide (s ≤ (αTilde + βTilde) / (2 * βTilde))
        else
          h₀ xa.1 || (!h₀ xa.1 && decide (s ≤ (βTilde - αTilde) / (2 * (1 - αTilde)))) := by
  rfl

/-- Evaluation of `postProcessFair` on subgroup $a = 0$ (`false`) when $\tilde{\beta} \le
\tilde{\alpha}$. -/
@[simp]
lemma postProcessFair_false_of_le (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ}
    (hβα : βTilde ≤ αTilde) (s : ℝ) (x : X) :
    postProcessFair h₀ h₁ αTilde βTilde s (x, false) =
      (h₀ x && decide (s ≤ (αTilde + βTilde) / (2 * αTilde))) := by
  simp [postProcessFair_def, hβα]

/-- Evaluation of `postProcessFair` on subgroup $a = 1$ (`true`) when $\tilde{\beta} \le
\tilde{\alpha}$. -/
@[simp]
lemma postProcessFair_true_of_le (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ}
    (hβα : βTilde ≤ αTilde) (s : ℝ) (x : X) :
    postProcessFair h₀ h₁ αTilde βTilde s (x, true) =
      (h₁ x || (!h₁ x && decide (s ≤ (αTilde - βTilde) / (2 * (1 - βTilde))))) := by
  simp [postProcessFair_def, hβα]

/-- Evaluation of `postProcessFair` on subgroup $a = 0$ (`false`) when $\tilde{\alpha} <
\tilde{\beta}$. -/
@[simp]
lemma postProcessFair_false_of_lt (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ}
    (hαβ : αTilde < βTilde) (s : ℝ) (x : X) :
    postProcessFair h₀ h₁ αTilde βTilde s (x, false) =
      (h₀ x || (!h₀ x && decide (s ≤ (βTilde - αTilde) / (2 * (1 - αTilde))))) := by
  simp [postProcessFair_def, not_le.mpr hαβ]

/-- Evaluation of `postProcessFair` on subgroup $a = 1$ (`true`) when $\tilde{\alpha} <
\tilde{\beta}$. -/
@[simp]
lemma postProcessFair_true_of_lt (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ}
    (hαβ : αTilde < βTilde) (s : ℝ) (x : X) :
    postProcessFair h₀ h₁ αTilde βTilde s (x, true) =
      (h₁ x && decide (s ≤ (αTilde + βTilde) / (2 * βTilde))) := by
  simp [postProcessFair_def, not_le.mpr hαβ]

/-- Subgroup swap symmetry of `postProcessFair`: negating the sensitive attribute bit swaps
$(h_0, \tilde{\alpha})$ and $(h_1, \tilde{\beta})$ when $\tilde{\alpha} \neq \tilde{\beta}$. -/
lemma postProcessFair_swap (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ} (hne : αTilde ≠ βTilde)
    (s : ℝ) (x : X) (a : Bool) :
    postProcessFair h₀ h₁ αTilde βTilde s (x, a) =
      postProcessFair h₁ h₀ βTilde αTilde s (x, !a) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · cases a <;> simp [postProcessFair_def, not_le.mpr hlt, hlt.le, add_comm]
  · cases a <;> simp [postProcessFair_def, not_le.mpr hgt, hgt.le, add_comm]

private lemma measurable_bool_and {α : Type*} [MeasurableSpace α] {f g : α → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x && g x) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x ↦ f x && g x) ⁻¹' {false} =
        f ⁻¹' {false} ∪ g ⁻¹' {false} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton false)).union (hg (MeasurableSet.singleton false))
  · have hset : (fun x ↦ f x && g x) ⁻¹' {true} =
        f ⁻¹' {true} ∩ g ⁻¹' {true} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton true)).inter (hg (MeasurableSet.singleton true))

private lemma measurable_bool_or {α : Type*} [MeasurableSpace α] {f g : α → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x || g x) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x ↦ f x || g x) ⁻¹' {false} =
        f ⁻¹' {false} ∩ g ⁻¹' {false} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton false)).inter (hg (MeasurableSet.singleton false))
  · have hset : (fun x ↦ f x || g x) ⁻¹' {true} =
        f ⁻¹' {true} ∪ g ⁻¹' {true} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton true)).union (hg (MeasurableSet.singleton true))

private lemma measurable_bool_not {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : Measurable f) : Measurable (fun x ↦ !f x) :=
  measurable_from_top.comp hf

private lemma measurable_decide_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ decide (f x ≤ g x)) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x ↦ decide (f x ≤ g x)) ⁻¹' {false} = {x | f x ≤ g x}ᶜ := by
      ext x; simp
    rw [hset]
    exact (measurableSet_le hf hg).compl
  · have hset : (fun x ↦ decide (f x ≤ g x)) ⁻¹' {true} = {x | f x ≤ g x} := by
      ext x; simp
    rw [hset]
    exact measurableSet_le hf hg

/-- Joint measurability of `postProcessFair` at a fixed input `(x, a)` in `(θ₀, θ₁, α̃, β̃, s)`. -/
lemma measurable_postProcessFair_joint {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (eval₀ : Θ₀ → X → Bool) (eval₁ : Θ₁ → X → Bool)
    (heval₀ : ∀ x : X, Measurable (fun θ₀ ↦ eval₀ θ₀ x))
    (heval₁ : ∀ x : X, Measurable (fun θ₁ ↦ eval₁ θ₁ x))
    (x : X) (a : Bool) :
    Measurable (fun q : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ ↦
      postProcessFair (eval₀ q.1.1.1) (eval₁ q.1.1.2) q.1.2.1 q.1.2.2 q.2 (x, a)) := by
  let αT : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ → ℝ := fun q ↦ q.1.2.1
  let βT : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ → ℝ := fun q ↦ q.1.2.2
  let s : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ → ℝ := fun q ↦ q.2
  let h₀q : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ → Bool := fun q ↦ eval₀ q.1.1.1 x
  let h₁q : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ → Bool := fun q ↦ eval₁ q.1.1.2 x
  have hαT : Measurable αT := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hβT : Measurable βT := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hs : Measurable s := measurable_snd
  have hh₀q : Measurable h₀q :=
    (heval₀ x).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hh₁q : Measurable h₁q :=
    (heval₁ x).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hS : MeasurableSet {q : ((Θ₀ × Θ₁) × (ℝ × ℝ)) × ℝ | βT q ≤ αT q} :=
    measurableSet_le hβT hαT
  have ht₁ : Measurable (fun q ↦ (αT q - βT q) / (2 * (1 - βT q))) :=
    (hαT.sub hβT).div (measurable_const.mul (measurable_const.sub hβT))
  have ht₂ : Measurable (fun q ↦ (αT q + βT q) / (2 * αT q)) :=
    (hαT.add hβT).div (measurable_const.mul hαT)
  have ht₃ : Measurable (fun q ↦ (αT q + βT q) / (2 * βT q)) :=
    (hαT.add hβT).div (measurable_const.mul hβT)
  have ht₄ : Measurable (fun q ↦ (βT q - αT q) / (2 * (1 - αT q))) :=
    (hβT.sub hαT).div (measurable_const.mul (measurable_const.sub hαT))
  simp_rw [postProcessFair_def]
  refine Measurable.ite hS ?_ ?_
  · cases a
    · exact measurable_bool_and hh₀q (measurable_decide_le hs ht₂)
    · exact measurable_bool_or hh₁q
        (measurable_bool_and (measurable_bool_not hh₁q) (measurable_decide_le hs ht₁))
  · cases a
    · exact measurable_bool_or hh₀q
        (measurable_bool_and (measurable_bool_not hh₀q) (measurable_decide_le hs ht₄))
    · exact measurable_bool_and hh₁q (measurable_decide_le hs ht₃)

/-- Measurability of the classifier-valued post-processing map from `((Θ₀ × Θ₁) × (ℝ × ℝ))` into
`ℝ → X × Bool → Bool` equipped with the product σ-algebra. -/
lemma measurable_postProcessFair_pi {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (eval₀ : Θ₀ → X → Bool) (eval₁ : Θ₁ → X → Bool)
    (heval₀ : ∀ x : X, Measurable (fun θ₀ ↦ eval₀ θ₀ x))
    (heval₁ : ∀ x : X, Measurable (fun θ₁ ↦ eval₁ θ₁ x)) :
    Measurable (fun p : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
      postProcessFair (eval₀ p.1.1) (eval₁ p.1.2) p.2.1 p.2.2) := by
  rw [measurable_pi_iff]
  intro s
  rw [measurable_pi_iff]
  intro ⟨x, a⟩
  exact (measurable_postProcessFair_joint eval₀ eval₁ heval₀ heval₁ x a).comp
    (measurable_id.prodMk measurable_const)

/-- Algorithm 1 (`\label{algorithm1}`, Optimal Fair Binary Classifier): constructs the randomized
fair classifier $h^*_{\mathrm{Fair}} : \mathbb{R} \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ from decoupled subgroup classifiers $h_0^*, h_1^* : \mathcal{X} \to \mathrm{Bool}$
using their true subgroup positive-prediction probabilities $\alpha = \mathbb{P}_{\mu^X_0}(h_0^*(X)
= 1)$ and $\beta = \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)$. -/
noncomputable def optimalFairClassifier [MeasurableSpace X] (μ₀ μ₁ : Measure X)
    (h₀ h₁ : X → Bool) : ℝ → X × Bool → Bool :=
  postProcessFair h₀ h₁ (subPosProb μ₀ h₀) (subPosProb μ₁ h₁)

/-- Unfolding formula for `optimalFairClassifier`. -/
lemma optimalFairClassifier_def [MeasurableSpace X] (μ₀ μ₁ : Measure X) (h₀ h₁ : X → Bool) :
    optimalFairClassifier μ₀ μ₁ h₀ h₁ =
      postProcessFair h₀ h₁ (subPosProb μ₀ h₀) (subPosProb μ₁ h₁) := by
  rfl

/-- Laplace-perturbed and $[0, 1]$-projected empirical positive-prediction rate
$\tilde{\alpha} = [\bar{\alpha} + l]_0^1$ (Algorithm 2, Line 2). -/
noncomputable def noisyPosRate {n : ℕ} (D : Fin n → X) (h : X → Bool) (l : ℝ) : ℝ :=
  projUnit (empiricalPosRate D h + l)

/-- Unfolding formula for `noisyPosRate`. -/
lemma noisyPosRate_def {n : ℕ} (D : Fin n → X) (h : X → Bool) (l : ℝ) :
    noisyPosRate D h l = projUnit (empiricalPosRate D h + l) := by
  rfl

/-- `noisyPosRate` always lies in $[0, 1]$. -/
lemma noisyPosRate_mem_Icc {n : ℕ} (D : Fin n → X) (h : X → Bool) (l : ℝ) :
    noisyPosRate D h l ∈ Set.Icc 0 1 :=
  projUnit_mem_Icc _

/-- Parameter-and-noise measurability of `(θ, l) ↦ noisyPosRate D (eval θ) l`. -/
lemma measurable_noisyPosRate {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (D : Fin n → X) {eval : Θ → X → Bool}
    (heval : ∀ i : Fin n, Measurable (fun θ ↦ eval θ (D i))) :
    Measurable (fun q : Θ × ℝ ↦ noisyPosRate D (eval q.1) q.2) := by
  simp_rw [noisyPosRate_def]
  exact measurable_projUnit.comp
    (((measurable_empiricalPosRate D heval).comp measurable_fst).add measurable_snd)

/-- Algorithm 2 (`\label{algorithm2}`, Private and Fair Binary Classifier with Utility Gap
Guarantee): constructs the randomized fair classifier $h^*_{\varepsilon', \delta', \mathrm{Fair}}$
at Laplace noise realization $l = (l_0, l_1) \in \mathbb{R} \times \mathbb{R}$ from decoupled
classifiers $h_0^*, h_1^*$ and subgroup datasets $D_0, D_1$ (lines 384, 396–438). -/
noncomputable def privateFairClassifier {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (l : ℝ × ℝ) : ℝ → X × Bool → Bool :=
  postProcessFair h₀ h₁ (noisyPosRate D₀ h₀ l.1) (noisyPosRate D₁ h₁ l.2)

/-- Unfolding formula for `privateFairClassifier`. -/
lemma privateFairClassifier_def {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (l : ℝ × ℝ) :
    privateFairClassifier D₀ D₁ h₀ h₁ l =
      postProcessFair h₀ h₁ (noisyPosRate D₀ h₀ l.1) (noisyPosRate D₁ h₁ l.2) := by
  rfl

/-- Joint distribution $\mathrm{Lap}\bigl(\frac{1}{n_0 \varepsilon_2}\bigr) \otimes
\mathrm{Lap}\bigl(\frac{1}{n_1 \varepsilon_3}\bigr)$ of the independent Laplace noise pair
$(L_0, L_1)$ in Line 2 of Algorithm 2 (lines 391–392, with subgroup sizes $n_0 = n\theta$,
$n_1 = n\bar{\theta}$ and privacy parameters $\varepsilon_0, \varepsilon_1$ generalized as
`ε₂`, `ε₃`). -/
noncomputable def laplacePairMeasure (n₀ n₁ : ℕ) (ε₂ ε₃ : ℝ) : Measure (ℝ × ℝ) :=
  (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))).prod
    (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃)))

/-- Unfolding formula for `laplacePairMeasure`. -/
lemma laplacePairMeasure_def (n₀ n₁ : ℕ) (ε₂ ε₃ : ℝ) :
    laplacePairMeasure n₀ n₁ ε₂ ε₃ =
      (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))).prod
        (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))) := by
  rfl

/-- For positive sample sizes $n_0, n_1 > 0$ and privacy parameters $\varepsilon_2, \varepsilon_3 >
0$, `laplacePairMeasure n₀ n₁ ε₂ ε₃` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_laplacePairMeasure {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {ε₂ ε₃ : ℝ} (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₂ ε₃) := by
  have hn₀ : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (NeZero.pos n₀)
  have hn₁ : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (NeZero.pos n₁)
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr (mul_pos hn₀ hε₂)) 0
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr (mul_pos hn₁ hε₃)) 0
  rw [laplacePairMeasure_def]
  infer_instance

/-- Minimum total prediction-change utility benchmark
$$\mathrm{err}^*(h_0^*, h_1^*, \gamma) := \inf_{\Delta_{SP}(\hat{h}) \le \gamma}
\bigl[\mathbb{P}_{\mu^X_0}(\hat{h}_0(X) \neq h_0^*(X)) +
\mathbb{P}_{\mu^X_1}(\hat{h}_1(X) \neq h_1^*(X))\bigr]$$
over randomized binary classifiers $\hat{h}$ satisfying $\gamma$-statistical parity
(Equation (1), lines 454–461). -/
noncomputable def errStar [MeasurableSpace X] (μ₀ μ₁ : Measure X)
    (h₀ h₁ : X → Bool) (γ : ℝ) : ℝ :=
  sInf ((fun h : ℝ → X × Bool → Bool ↦ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁) ''
    {h | IsRandStatParity μ₀ μ₁ h γ})

/-- Unfolding formula for `errStar`. -/
lemma errStar_def [MeasurableSpace X] (μ₀ μ₁ : Measure X) (h₀ h₁ : X → Bool) (γ : ℝ) :
    errStar μ₀ μ₁ h₀ h₁ γ =
      sInf ((fun h : ℝ → X × Bool → Bool ↦ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁) ''
        {h | IsRandStatParity μ₀ μ₁ h γ}) := by
  rfl

/-- Minimum total prediction-change benchmark $\mathrm{err}^*(h^*_{\varepsilon, \delta, 0},
h^*_{\varepsilon, \delta, 1})$ (for subgroup restrictions of $h^*_{\varepsilon, \delta}$)
evaluated at the statistical parity gap $\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}})$
of Algorithm 2 at noise realization $l = (l_0, l_1)$ (Theorem 3, Equation (1) `\label{Def:err}`,
lines 454–461). -/
noncomputable def alg2ErrStar [MeasurableSpace X] {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X)
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool) (l : ℝ × ℝ) : ℝ :=
  errStar μ₀ μ₁ h₀ h₁ (randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l))

/-- Unfolding formula for `alg2ErrStar`. -/
lemma alg2ErrStar_def [MeasurableSpace X] {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X)
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool) (l : ℝ × ℝ) :
    alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l =
      errStar μ₀ μ₁ h₀ h₁ (randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)) := by
  rfl

/-- Two-parameter Laplace concentration component
$$\frac{\log(1 / \eta_0)}{n_0 \varepsilon_2} + \frac{\log(1 / \eta_1)}{n_1 \varepsilon_3}$$
from `second_version_arXiv_new_template.tex` (Appendix A, lines 1096–1104, with $n_0 = n\theta$,
$n_1 = n\bar{\theta}$, and $\varepsilon_0, \varepsilon_1$ generalized as `ε₂, ε₃`), feeding
`v2FairnessQuantile`, Equation (7) (`\label{eq:laplace_upper_bound}`, lines 1114–1115), and
Theorem 3 (`\label{alg2WHP}`, lines 451 and 468). -/
noncomputable def laplaceNoiseQuantile (n₀ n₁ : ℕ) (ε₂ ε₃ η₀ η₁ : ℝ) : ℝ :=
  Real.log (1 / η₀) / ((n₀ : ℝ) * ε₂) + Real.log (1 / η₁) / ((n₁ : ℝ) * ε₃)

/-- Unfolding formula for `laplaceNoiseQuantile`. -/
lemma laplaceNoiseQuantile_def (n₀ n₁ : ℕ) (ε₂ ε₃ η₀ η₁ : ℝ) :
    laplaceNoiseQuantile n₀ n₁ ε₂ ε₃ η₀ η₁ =
      Real.log (1 / η₀) / ((n₀ : ℝ) * ε₂) + Real.log (1 / η₁) / ((n₁ : ℝ) * ε₃) := by
  rfl

/-- Expected Laplace noise component
$$\frac{1}{n_0 \varepsilon_2} + \frac{1}{n_1 \varepsilon_3}$$
capturing Equation (10) (`\label{eq: Expected Laplace}`, lines 1210–1212, with $n_0 = n\theta$,
$n_1 = n\bar{\theta}$, and $\varepsilon_0, \varepsilon_1$ generalized as `ε₂, ε₃`), feeding
`v2FairnessMean` and Proposition 4 (`\label{alg2Exp}`, lines 490 and 496). -/
noncomputable def laplaceNoiseMean (n₀ n₁ : ℕ) (ε₂ ε₃ : ℝ) : ℝ :=
  1 / ((n₀ : ℝ) * ε₂) + 1 / ((n₁ : ℝ) * ε₃)

/-- Unfolding formula for `laplaceNoiseMean`. -/
lemma laplaceNoiseMean_def (n₀ n₁ : ℕ) (ε₂ ε₃ : ℝ) :
    laplaceNoiseMean n₀ n₁ ε₂ ε₃ =
      1 / ((n₀ : ℝ) * ε₂) + 1 / ((n₁ : ℝ) * ε₃) := by
  rfl

end PostProcessingAlgorithms

end Papers.arxiv_2402_15603
