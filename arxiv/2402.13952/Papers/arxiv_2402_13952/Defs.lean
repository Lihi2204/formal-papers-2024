module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for arXiv:2402.13952

Core definitions and basic API lemmas for formalizing *Aaronson-Ambainis Conjecture Is True For
Random Restrictions* (`arXiv:2402.13952`), built on `CslibFrontier.Foundations.BooleanAnalysis`.

The Boolean hypercube `{-1, 1}^n` is represented canonically by `ι → Bool` (with `Fin n → Bool`
for `n`-coordinate functions), where `false` corresponds to `+1` and `true` to `-1` via
`Cslib.BitString.signVal`.

## Main definitions

* `Papers.arxiv_2402_13952.indicatorReal`: real-valued `0`/`1` indicator of a proposition.
* `Papers.arxiv_2402_13952.variance`: variance of a real-valued function on the Boolean cube.
* `Papers.arxiv_2402_13952.restrict`: restriction of `f` to alive coordinates `S` with fixed
  outside bits `y`.
* `Papers.arxiv_2402_13952.randomRestrictionExpect`,
  `Papers.arxiv_2402_13952.randomRestrictionProb`: expectation and probability over a random
  restriction with survival probability `p`.
* `Papers.arxiv_2402_13952.subcubeNoiseExpect`, `Papers.arxiv_2402_13952.subcubeNoiseProb`:
  expectation and probability over the `ρ`-correlated noise distribution `N_{ρ, S}(x)` acting
  only on coordinates in `S`.
* `Papers.arxiv_2402_13952.IsJunta`, `Papers.arxiv_2402_13952.IsApproxJunta`: `l`-juntas and
  `(ε, l)`-juntas in `L²` distance.
* `Papers.arxiv_2402_13952.blockSensitivityAt`, `Papers.arxiv_2402_13952.blockSensitivity`:
  real-valued block sensitivity on the Boolean cube.
* `Papers.arxiv_2402_13952.IsSensitiveAt`: `(r, ε)`-sensitivity at an input `x`.
* `Papers.arxiv_2402_13952.AaronsonAmbainisConjecture`,
  `Papers.arxiv_2402_13952.ApproxPolyDecisionTreeConjecture`: motivating conjectures from
  Section 1 (`main.tex:88-99`).
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Classical real-valued indicator -/

/-- Real-valued `0`/`1` indicator of a proposition `P`. -/
@[nolint defsWithUnderscore]
noncomputable def indicatorReal (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- `indicatorReal P = 1` when `P` holds. -/
@[simp] theorem indicatorReal_of_true {P : Prop} (h : P) : indicatorReal P = 1 := by
  classical
  simp [indicatorReal, h]

/-- `indicatorReal P = 0` when `P` fails. -/
@[simp] theorem indicatorReal_of_false {P : Prop} (h : ¬ P) : indicatorReal P = 0 := by
  classical
  simp [indicatorReal, h]

/-- `indicatorReal P` is nonnegative. -/
theorem indicatorReal_nonneg (P : Prop) : 0 ≤ indicatorReal P := by
  by_cases h : P <;> simp [h]

/-- `indicatorReal P` is at most `1`. -/
theorem indicatorReal_le_one (P : Prop) : indicatorReal P ≤ 1 := by
  by_cases h : P <;> simp [h]

/-- `indicatorReal` is monotone under implication. -/
theorem indicatorReal_mono {P Q : Prop} (h : P → Q) : indicatorReal P ≤ indicatorReal Q := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp, indicatorReal_nonneg]

/-- `indicatorReal P + indicatorReal (¬ P) = 1`. -/
theorem indicatorReal_add_not (P : Prop) : indicatorReal P + indicatorReal (¬ P) = 1 := by
  by_cases h : P <;> simp [h]

/-- Inclusion-exclusion lower bound for conjunction indicators. -/
theorem indicatorReal_add_sub_one_le_and (P Q : Prop) :
    indicatorReal P + indicatorReal Q - 1 ≤ indicatorReal (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-- `indicatorReal` agrees with `if P then 1 else 0` for any decidable instance. -/
theorem indicatorReal_eq_ite (P : Prop) [Decidable P] :
    indicatorReal P = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

/-! ### Variance and basic Fourier identities -/

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variance of a real-valued function on the Boolean cube (`main.tex:147-148`). -/
@[nolint defsWithUnderscore]
noncomputable def variance (f : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, (f x - 𝔼 y, f y) ^ 2

/-- Spectral formula for variance: sum of squared Fourier coefficients on nonempty sets. -/
theorem variance_eq_sum_fourierCoeff_sq (f : (ι → Bool) → ℝ) :
    variance f = ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 :=
  expect_sub_expect_sq_eq_sum_fourierCoeff_sq f

/-- Centered second-moment characterization of variance. -/
theorem variance_eq_expect_sub_sq (f : (ι → Bool) → ℝ) :
    variance f = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rfl

/-- Variance is nonnegative. -/
theorem variance_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ variance f :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Variance is at most the second moment. -/
theorem variance_le_expect_sq (f : (ι → Bool) → ℝ) : variance f ≤ 𝔼 x, f x ^ 2 := by
  rw [variance_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- A `[0, 1]`-valued function has second moment at most `1`. -/
theorem expect_sq_le_one_of_mem_Icc {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    𝔼 x, f x ^ 2 ≤ 1 := by
  calc 𝔼 x, f x ^ 2 ≤ 𝔼 _ : ι → Bool, (1 : ℝ) := by
        refine expect_le_expect fun x _ ↦ ?_
        have h := hf x
        nlinarith [h.1, h.2]
    _ = 1 := expect_const univ_nonempty 1

/-- A `[0, 1]`-valued function has variance at most `1`. -/
theorem variance_le_one_of_mem_Icc {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    variance f ≤ 1 :=
  (variance_le_expect_sq f).trans (expect_sq_le_one_of_mem_Icc hf)

/-- Total influence of a degree-`≤ d` function is at most `d * variance f` (`main.tex:156`). -/
theorem totalInfluence_le_mul_variance_of_degree {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) : totalInfluence f ≤ d * variance f := by
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, variance_eq_sum_fourierCoeff_sq, mul_sum,
    sum_filter]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [ite_eq_left hS]
    rcases le_or_gt #S d with hle | hgt
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
    · simp [hdeg S hgt]

/-- Variance of a constant function is zero. -/
@[simp] theorem variance_const (c : ℝ) : variance (fun _ : ι → Bool ↦ c) = 0 := by
  simp [variance]

/-- Variance is zero iff the function is constant. -/
theorem variance_eq_zero_iff (f : (ι → Bool) → ℝ) :
    variance f = 0 ↔ ∀ x, f x = 𝔼 y, f y := by
  rw [variance, Fintype.expect_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)]
  constructor
  · intro h x
    have hx := congrFun h x
    simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hx
    exact hx
  · intro h
    funext x
    simp [h x]

/-- Density (uniform probability) of a proposition on the Boolean cube. -/
@[nolint defsWithUnderscore]
noncomputable def uniformProb (P : (ι → Bool) → Prop) : ℝ :=
  𝔼 x : ι → Bool, indicatorReal (P x)

/-- Uniform probability is nonnegative. -/
theorem uniformProb_nonneg (P : (ι → Bool) → Prop) : 0 ≤ uniformProb P :=
  expect_nonneg fun _ _ ↦ indicatorReal_nonneg _

/-- Uniform probability is at most `1`. -/
theorem uniformProb_le_one (P : (ι → Bool) → Prop) : uniformProb P ≤ 1 := by
  calc uniformProb P ≤ 𝔼 _ : ι → Bool, (1 : ℝ) := expect_le_expect fun _ _ ↦ indicatorReal_le_one _
    _ = 1 := expect_const univ_nonempty 1

/-- Uniform probability is monotone under pointwise implication. -/
theorem uniformProb_mono {P Q : (ι → Bool) → Prop} (h : ∀ x, P x → Q x) :
    uniformProb P ≤ uniformProb Q :=
  expect_le_expect fun x _ ↦ indicatorReal_mono (h x)

/-- Uniform probability equals `Finset.dens` of the corresponding filter. -/
theorem uniformProb_eq_dens (P : (ι → Bool) → Prop) [DecidablePred P] :
    uniformProb P = (Finset.dens ({x : ι → Bool | P x} : Finset (ι → Bool)) : ℝ) := by
  rw [uniformProb, ← Fintype.expect_boole]
  exact expect_congr rfl fun x _ ↦ indicatorReal_eq_ite (P x)

/-- Uniform probability is invariant under any bijection of the Boolean cube. -/
theorem uniformProb_comp_bijective {P : (ι → Bool) → Prop} {e : (ι → Bool) → (ι → Bool)}
    (he : Function.Bijective e) :
    uniformProb (fun x ↦ P (e x)) = uniformProb P :=
  Fintype.expect_bijective e he _ _ fun _ ↦ rfl

/-- Uniform probability is additive on pointwise disjoint predicates. -/
theorem uniformProb_or_of_disjoint {P Q : (ι → Bool) → Prop} (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    uniformProb (fun x ↦ P x ∨ Q x) = uniformProb P + uniformProb Q := by
  rw [uniformProb, uniformProb, uniformProb, ← expect_add_distrib]
  refine expect_congr rfl fun x _ ↦ ?_
  by_cases hp : P x
  · have hq : ¬ Q x := fun h ↦ hdisj x ⟨hp, h⟩
    simp [hp, hq]
  · by_cases hq : Q x <;> simp [hp, hq]

/-- Uniform probability of a universally true predicate is `1`. -/
theorem uniformProb_of_forall {P : (ι → Bool) → Prop} (h : ∀ x, P x) : uniformProb P = 1 := by
  rw [uniformProb, expect_congr rfl fun x _ ↦ indicatorReal_of_true (h x),
    expect_const univ_nonempty]

/-- Uniform probability is preserved by pointwise logical equivalence. -/
theorem uniformProb_congr {P Q : (ι → Bool) → Prop} (h : ∀ x, P x ↔ Q x) :
    uniformProb P = uniformProb Q :=
  expect_congr rfl fun x _ ↦ by simp only [h x]

/-- Complement probability identity `uniformProb P + uniformProb (¬ P) = 1`. -/
theorem uniformProb_add_not (P : (ι → Bool) → Prop) :
    uniformProb P + uniformProb (fun x ↦ ¬ P x) = 1 := by
  rw [uniformProb, uniformProb, ← expect_add_distrib]
  exact (expect_congr rfl fun x _ ↦ indicatorReal_add_not (P x)).trans
    (expect_const univ_nonempty 1)

/-- Uniform probability equals the expectation of the `0`/`1` indicator. -/
theorem expect_indicatorReal_eq_uniformProb (P : (ι → Bool) → Prop) :
    𝔼 x : ι → Bool, indicatorReal (P x) = uniformProb P := by
  rfl

/-- Lower bound on expectation from an event `P` on which a nonnegative observable is `≥ c`. -/
theorem uniformProb_mul_le_expect {P : (ι → Bool) → Prop} {F : (ι → Bool) → ℝ} {c : ℝ}
    (hF : ∀ x, 0 ≤ F x) (hc : ∀ x, P x → c ≤ F x) :
    uniformProb P * c ≤ 𝔼 x, F x := by
  rw [uniformProb, expect_mul]
  refine expect_le_expect fun x _ ↦ ?_
  by_cases hp : P x
  · rw [indicatorReal_of_true hp, one_mul]
    exact hc x hp
  · rw [indicatorReal_of_false hp, zero_mul]
    exact hF x

/-! ### Restrictions and random restrictions -/

/-- Restriction of `f` to alive coordinates `S` with coordinates outside `S` fixed to `y`
(`main.tex:179`). -/
@[nolint defsWithUnderscore]
def restrict (S : Finset ι) (y : ι → Bool) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x ↦ f (S.piecewise x y)

omit [Fintype ι] in
/-- Pointwise evaluation of a restriction. -/
theorem restrict_apply (S : Finset ι) (y : ι → Bool) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : restrict S y f x = f (S.piecewise x y) := by
  rfl

/-- Fourier coefficients of a restriction. -/
theorem fourierCoeff_restrict (f : (ι → Bool) → ℝ) (S : Finset ι) (y : ι → Bool)
    (T : Finset ι) :
    fourierCoeff (restrict S y f) T =
      ∑ U with U ∩ S = T, fourierCoeff f U * chi ℝ (U \ S) y :=
  fourierCoeff_piecewise f S y T

/-- Fourier coefficients of `restrict S y f` vanish outside subsets of `S`. -/
theorem fourierCoeff_restrict_eq_zero_of_not_subset (f : (ι → Bool) → ℝ) (S : Finset ι)
    (y : ι → Bool) {T : Finset ι} (hT : ¬ T ⊆ S) :
    fourierCoeff (restrict S y f) T = 0 := by
  rw [fourierCoeff_restrict]
  refine sum_eq_zero fun U hU ↦ ?_
  have hUS : U ∩ S = T := (mem_filter.1 hU).2
  exact absurd (hUS ▸ inter_subset_right) hT

omit [Fintype ι] in
/-- Restriction preserves degree at most `d`. -/
theorem restrict_mem_lowDegree [Finite ι] {d : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d)
    (S : Finset ι) (y : ι → Bool) : restrict S y f ∈ lowDegree ℝ ι d := by
  have := Fintype.ofFinite ι
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero] at hf ⊢
  intro T hT
  rw [fourierCoeff_restrict]
  refine sum_eq_zero fun U hU ↦ ?_
  have hUS : U ∩ S = T := (mem_filter.1 hU).2
  have hUcard : d < #U := hT.trans_le (hUS ▸ card_le_card inter_subset_left)
  simp [hf U hUcard]

omit [Fintype ι] in
/-- Restriction preserves pointwise bounds in `[0, 1]`. -/
theorem restrict_mem_Icc {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (S : Finset ι) (y : ι → Bool) (x : ι → Bool) :
    restrict S y f x ∈ Set.Icc 0 1 :=
  hf (S.piecewise x y)

/-- Coordinates outside `S` have zero influence on `restrict S y f`. -/
theorem influence_restrict_eq_zero_of_notMem (f : (ι → Bool) → ℝ) (S : Finset ι)
    (y : ι → Bool) {i : ι} (hi : i ∉ S) :
    influence i (restrict S y f) = 0 := by
  rw [influence_eq_sum_fourierCoeff_sq]
  refine sum_eq_zero fun T hT ↦ ?_
  have hiT : i ∈ T := (mem_filter.1 hT).2
  have hnot : ¬ T ⊆ S := fun h ↦ hi (h hiT)
  simp [fourierCoeff_restrict_eq_zero_of_not_subset f S y hnot]

/-- Expected squared Fourier coefficient of `restrict S y f` over uniform `y`. -/
theorem expect_fourierCoeff_restrict_sq (f : (ι → Bool) → ℝ) (S T : Finset ι) :
    𝔼 y, fourierCoeff (restrict S y f) T ^ 2 =
      ∑ U with U ∩ S = T, fourierCoeff f U ^ 2 :=
  expect_fourierCoeff_piecewise_sq f S T

/-- Expected variance of `restrict S y f` over uniform `y`. -/
theorem expect_variance_restrict (f : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 y, variance (restrict S y f) = ∑ U with (U ∩ S).Nonempty, fourierCoeff f U ^ 2 := by
  have h1 := expect_sum_fourierCoeff_piecewise_sq f S 1
  have hEq : (fun y ↦ variance (restrict S y f)) =
      fun y ↦ ∑ T with 1 ≤ #T, fourierCoeff (fun x ↦ f (S.piecewise x y)) T ^ 2 := by
    funext y
    rw [variance_eq_sum_fourierCoeff_sq]
    refine sum_congr (Finset.ext fun T ↦ ?_) fun _ _ ↦ rfl
    simp [Finset.one_le_card, Finset.nonempty_iff_ne_empty]
  rw [hEq, h1]
  refine sum_congr (Finset.ext fun U ↦ ?_) fun _ _ ↦ rfl
  simp [Finset.one_le_card]

/-- Expected Fourier tail above degree `k` of `restrict S y f` over uniform `y`. -/
theorem expect_sum_tail_restrict (f : (ι → Bool) → ℝ) (S : Finset ι) (k : ℕ) :
    𝔼 y, ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 =
      ∑ U with k < #(U ∩ S), fourierCoeff f U ^ 2 := by
  have h := expect_sum_fourierCoeff_piecewise_sq f S (k + 1)
  have hL : (fun y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) =
      fun y ↦ ∑ T with k + 1 ≤ #T, fourierCoeff (fun x ↦ f (S.piecewise x y)) T ^ 2 := by
    funext y
    exact sum_congr (Finset.ext fun T ↦ by simp) fun _ _ ↦ rfl
  rw [hL, h]
  exact sum_congr (Finset.ext fun U ↦ by simp) fun _ _ ↦ rfl

/-- Averaging `𝔼 x, (restrict S y f x - restrict S y g x) ^ 2` over uniform `y` recovers
`𝔼 x, (f x - g x) ^ 2`. -/
theorem expect_expect_restrict_sub_sq (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 y, 𝔼 x, (restrict S y f x - restrict S y g x) ^ 2 = 𝔼 x, (f x - g x) ^ 2 :=
  expect_expect_piecewise_sq (fun x ↦ f x - g x) S

/-- The alive coordinate set selected by a Boolean mask `s : ι → Bool`. -/
@[nolint defsWithUnderscore]
def aliveSet (s : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ s i = true

omit [DecidableEq ι] in
/-- Membership in `aliveSet s`. -/
@[simp] theorem mem_aliveSet (s : ι → Bool) (i : ι) : i ∈ aliveSet s ↔ s i = true := by
  simp [aliveSet]

omit [DecidableEq ι] in
/-- The cardinality of `aliveSet s` equals `BitString.weight s`. -/
theorem card_aliveSet_eq_weight (s : ι → Bool) : #(aliveSet s) = BitString.weight s := by
  rfl

/-- Expectation of `F S y` over a random restriction `(S, y)` with survival probability `p`
(`main.tex:181`). -/
@[nolint defsWithUnderscore]
noncomputable def randomRestrictionExpect (p : ℝ) (F : Finset ι → (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p fun s ↦ 𝔼 y, F (aliveSet s) y

/-- Probability of an event `P S y` over a random restriction `(S, y)` with survival
probability `p`. -/
@[nolint defsWithUnderscore]
noncomputable def randomRestrictionProb (p : ℝ) (P : Finset ι → (ι → Bool) → Prop) : ℝ :=
  randomRestrictionExpect p fun S y ↦ indicatorReal (P S y)

/-- Computing a random restriction expectation after integrating out the fixed coordinates `y`. -/
theorem randomRestrictionExpect_eq_bernoulliAverage_of_expect_eq (p : ℝ)
    {F : Finset ι → (ι → Bool) → ℝ} {G : Finset ι → ℝ} (hG : ∀ S, 𝔼 y, F S y = G S) :
    randomRestrictionExpect p F = bernoulliAverage p fun s ↦ G (aliveSet s) := by
  rw [randomRestrictionExpect]
  congr 1; funext s; exact hG (aliveSet s)

/-- Representation of `randomRestrictionExpect` as a weighted sum over `(s, y)` pairs. -/
theorem randomRestrictionExpect_eq_sum_prod (p : ℝ) (F : Finset ι → (ι → Bool) → ℝ) :
    randomRestrictionExpect p F =
      ∑ q : (ι → Bool) × (ι → Bool),
        (bernoulliWeight p q.1 * (Fintype.card (ι → Bool) : ℝ)⁻¹) * F (aliveSet q.1) q.2 := by
  rw [randomRestrictionExpect, bernoulliAverage, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ by ring

/-- Lower bound on `randomRestrictionExpect` by a single survival mask `s` when inner expectations
are nonnegative. -/
theorem bernoulliWeight_mul_expect_le_randomRestrictionExpect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F : Finset ι → (ι → Bool) → ℝ} (hF : ∀ S, 0 ≤ 𝔼 y, F S y) (s : ι → Bool) :
    bernoulliWeight p s * 𝔼 y, F (aliveSet s) y ≤ randomRestrictionExpect p F := by
  rw [randomRestrictionExpect, bernoulliAverage]
  refine single_le_sum (fun t _ ↦ mul_nonneg ?_ (hF (aliveSet t))) (mem_univ s)
  exact prod_nonneg fun i _ ↦ by split_ifs <;> linarith

/-- Expressing `randomRestrictionProb` as the expectation of its `0`/`1` indicator. -/
theorem randomRestrictionProb_eq_expect_indicator (p : ℝ) (P : Finset ι → (ι → Bool) → Prop) :
    randomRestrictionProb p P = randomRestrictionExpect p fun S y ↦ indicatorReal (P S y) := by
  rfl

/-- Random restriction expectation of a constant is that constant. -/
@[simp] theorem randomRestrictionExpect_const (p c : ℝ) :
    randomRestrictionExpect (ι := ι) p (fun _ _ ↦ c) = c := by
  simp [randomRestrictionExpect, bernoulliAverage_const]

/-- Random restriction expectation is additive. -/
theorem randomRestrictionExpect_add (p : ℝ) (F G : Finset ι → (ι → Bool) → ℝ) :
    randomRestrictionExpect p (fun S y ↦ F S y + G S y) =
      randomRestrictionExpect p F + randomRestrictionExpect p G := by
  simp only [randomRestrictionExpect, expect_add_distrib, bernoulliAverage_add]

/-- Random restriction expectation commutes with subtraction. -/
theorem randomRestrictionExpect_sub (p : ℝ) (F G : Finset ι → (ι → Bool) → ℝ) :
    randomRestrictionExpect p (fun S y ↦ F S y - G S y) =
      randomRestrictionExpect p F - randomRestrictionExpect p G := by
  simp only [randomRestrictionExpect, expect_sub_distrib, bernoulliAverage_sub]

/-- Random restriction expectation commutes with scalar multiplication. -/
theorem randomRestrictionExpect_const_mul (p c : ℝ) (F : Finset ι → (ι → Bool) → ℝ) :
    randomRestrictionExpect p (fun S y ↦ c * F S y) = c * randomRestrictionExpect p F := by
  simp only [randomRestrictionExpect, ← mul_expect, bernoulliAverage_const_mul]

/-- Monotonicity of random restriction expectation when `0 ≤ p ≤ 1`. -/
theorem randomRestrictionExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset ι → (ι → Bool) → ℝ} (hFG : ∀ S y, F S y ≤ G S y) :
    randomRestrictionExpect p F ≤ randomRestrictionExpect p G :=
  bernoulliAverage_mono hp0 hp1 fun s ↦ expect_le_expect fun y _ ↦ hFG (aliveSet s) y

/-- Monotonicity of random restriction probability under implication when `0 ≤ p ≤ 1`. -/
theorem randomRestrictionProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Finset ι → (ι → Bool) → Prop} (hPQ : ∀ S y, P S y → Q S y) :
    randomRestrictionProb p P ≤ randomRestrictionProb p Q :=
  randomRestrictionExpect_mono hp0 hp1 fun S y ↦ indicatorReal_mono (hPQ S y)

/-- Complement probability identity `Pr[P] + Pr[¬ P] = 1`. -/
theorem randomRestrictionProb_add_not (p : ℝ) (P : Finset ι → (ι → Bool) → Prop) :
    randomRestrictionProb p P + randomRestrictionProb p (fun S y ↦ ¬ P S y) = 1 := by
  rw [randomRestrictionProb, randomRestrictionProb, ← randomRestrictionExpect_add]
  have h : (fun S y ↦ indicatorReal (P S y) + indicatorReal (¬ P S y)) = fun _ _ ↦ (1 : ℝ) := by
    funext S y
    exact indicatorReal_add_not (P S y)
  rw [h, randomRestrictionExpect_const]

/-- Union-bound style lower bound for conjunctions under random restrictions. -/
theorem randomRestrictionProb_and_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : Finset ι → (ι → Bool) → Prop) :
    randomRestrictionProb p P - randomRestrictionProb p (fun S y ↦ ¬ Q S y) ≤
      randomRestrictionProb p (fun S y ↦ P S y ∧ Q S y) := by
  have hQ := randomRestrictionProb_add_not p Q
  have hle : randomRestrictionProb p P + randomRestrictionProb p Q - 1 ≤
      randomRestrictionProb p (fun S y ↦ P S y ∧ Q S y) := by
    rw [randomRestrictionProb, randomRestrictionProb, randomRestrictionProb,
      ← randomRestrictionExpect_add, ← randomRestrictionExpect_const (ι := ι) p 1,
      ← randomRestrictionExpect_sub]
    exact randomRestrictionExpect_mono hp0 hp1 fun S y ↦
      indicatorReal_add_sub_one_le_and (P S y) (Q S y)
  linarith

/-- Markov's inequality for nonnegative random restriction observables. -/
theorem randomRestrictionProb_ge_le_div {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    {F : Finset ι → (ι → Bool) → ℝ} (hF : ∀ S y, 0 ≤ F S y) :
    randomRestrictionProb p (fun S y ↦ t ≤ F S y) ≤ randomRestrictionExpect p F / t := by
  rw [le_div_iff₀ ht, mul_comm, randomRestrictionProb, ← randomRestrictionExpect_const_mul]
  refine randomRestrictionExpect_mono hp0 hp1 fun S y ↦ ?_
  by_cases h : t ≤ F S y
  · simp [h]
  · simp [h, hF S y]

/-- Probability that an event `P` holds when `F` is strictly below `t` is at least
`1 - E[F] / t`. -/
theorem one_sub_div_le_randomRestrictionProb_lt {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    {F : Finset ι → (ι → Bool) → ℝ} (hF : ∀ S y, 0 ≤ F S y) :
    1 - randomRestrictionExpect p F / t ≤ randomRestrictionProb p (fun S y ↦ F S y < t) := by
  have h1 := randomRestrictionProb_add_not p (fun S y ↦ t ≤ F S y)
  have h2 := randomRestrictionProb_ge_le_div hp0 hp1 ht hF
  have h3 : randomRestrictionProb p (fun S y ↦ ¬ t ≤ F S y) =
      randomRestrictionProb p (fun S y ↦ F S y < t) := by
    simp only [not_le]
  linarith

/-! ### Subcube noise distribution `N_{ρ, S}(x)` -/

/-- Expectation of `f(z)` where `z ← N_{ρ, S}(x)` agrees with `x` outside `S` and flips each bit
in `S` independently with probability `(1 - ρ) / 2` (`main.tex:161-170`). -/
@[nolint defsWithUnderscore]
noncomputable def subcubeNoiseExpect (ρ : ℝ) (S : Finset ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  bernoulliAverage ((1 - ρ) / 2) fun P ↦ f (S.piecewise (x + P) x)

/-- Probability of `P(z)` for `z ← N_{ρ, S}(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def subcubeNoiseProb (ρ : ℝ) (S : Finset ι) (P : (ι → Bool) → Prop)
    (x : ι → Bool) : ℝ :=
  subcubeNoiseExpect ρ S (fun z ↦ indicatorReal (P z)) x

/-- When `S = univ`, `subcubeNoiseExpect` reduces to `Cslib.BitString.noiseOp`. -/
theorem subcubeNoiseExpect_univ (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    subcubeNoiseExpect ρ univ f x = noiseOp ρ f x := by
  simp [subcubeNoiseExpect, noiseOp]

/-- `subcubeNoiseExpect` of a function equals `noiseOp` of its restriction to `S`. -/
theorem subcubeNoiseExpect_eq_noiseOp_restrict (ρ : ℝ) (S : Finset ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    subcubeNoiseExpect ρ S f x = noiseOp ρ (restrict S x f) x := by
  rfl

/-- `subcubeNoiseProb` on `S` equals full-cube noise probability composed with `S.piecewise · x`. -/
theorem subcubeNoiseProb_eq_univ_piecewise (ρ : ℝ) (S : Finset ι) (P : (ι → Bool) → Prop)
    (x : ι → Bool) :
    subcubeNoiseProb ρ S P x = subcubeNoiseProb ρ univ (fun z ↦ P (S.piecewise z x)) x := by
  simp only [subcubeNoiseProb, subcubeNoiseExpect, piecewise_univ]

/-- Full-cube noise probability expressed as a `bernoulliAverage` over noise flips. -/
theorem subcubeNoiseProb_univ_eq_bernoulliAverage (ρ : ℝ) (P : (ι → Bool) → Prop) (x : ι → Bool) :
    subcubeNoiseProb ρ univ P x =
      bernoulliAverage ((1 - ρ) / 2) fun Q ↦ indicatorReal (P (x + Q)) := by
  simp only [subcubeNoiseProb, subcubeNoiseExpect, piecewise_univ]

/-- Subcube noise probability is nonnegative for `ρ ∈ [-1, 1]`. -/
theorem subcubeNoiseProb_nonneg {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    (S : Finset ι) (P : (ι → Bool) → Prop) (x : ι → Bool) :
    0 ≤ subcubeNoiseProb ρ S P x := by
  rw [subcubeNoiseProb, subcubeNoiseExpect]
  simpa only [bernoulliAverage_const] using
    bernoulliAverage_mono (by linarith) (by linarith) (f := fun _ ↦ 0)
      fun _ ↦ indicatorReal_nonneg _

/-- Subcube noise probability is monotone in the event for `ρ ∈ [-1, 1]`. -/
theorem subcubeNoiseProb_mono {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    (S : Finset ι) {P Q : (ι → Bool) → Prop} (x : ι → Bool) (hPQ : ∀ z, P z → Q z) :
    subcubeNoiseProb ρ S P x ≤ subcubeNoiseProb ρ S Q x :=
  bernoulliAverage_mono (by linarith) (by linarith) fun _ ↦ indicatorReal_mono (hPQ _)

/-- Subcube noise probability is zero if the event fails on every point agreeing with `x` outside
`S`. -/
theorem subcubeNoiseProb_eq_zero_of_forall_not (ρ : ℝ) (S : Finset ι) {P : (ι → Bool) → Prop}
    (x : ι → Bool) (h : ∀ Q : ι → Bool, ¬ P (S.piecewise (x + Q) x)) :
    subcubeNoiseProb ρ S P x = 0 := by
  rw [subcubeNoiseProb, subcubeNoiseExpect]
  have h0 : (fun Q : ι → Bool ↦ indicatorReal (P (S.piecewise (x + Q) x))) = fun _ ↦ 0 :=
    funext fun Q ↦ indicatorReal_of_false (h Q)
  rw [h0, bernoulliAverage_const]

/-! ### Juntas and `(ε, l)`-junta approximation -/

/-- A function `f` is an `l`-junta if it depends only on a coordinate set `J` of size `≤ l`
(`main.tex:177`). -/
@[nolint defsWithUnderscore]
def IsJunta (l : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∃ J : Finset ι, (#J : ℝ) ≤ l ∧ DependsOn f (J : Set ι)

/-- A function `f` is an `(ε, l)`-junta if there is a subset `J` of size `≤ l` and a `J`-junta
`u` with `𝔼[(f - u)²] ≤ ε` (`main.tex:177`). -/
@[nolint defsWithUnderscore]
def IsApproxJunta (ε l : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∃ J : Finset ι, (#J : ℝ) ≤ l ∧ ∃ u : (ι → Bool) → ℝ,
    DependsOn u (J : Set ι) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε

/-- Characterization of `(ε, l)`-junta approximation. -/
theorem isApproxJunta_iff (ε l : ℝ) (f : (ι → Bool) → ℝ) :
    IsApproxJunta ε l f ↔
      ∃ J : Finset ι, (#J : ℝ) ≤ l ∧ ∃ u : (ι → Bool) → ℝ,
        DependsOn u (J : Set ι) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε :=
  Iff.rfl

/-- `IsApproxJunta` is monotone in `ε` and `l`. -/
theorem IsApproxJunta.mono {ε₁ ε₂ l₁ l₂ : ℝ} {f : (ι → Bool) → ℝ}
    (h : IsApproxJunta ε₁ l₁ f) (hε : ε₁ ≤ ε₂) (hl : l₁ ≤ l₂) :
    IsApproxJunta ε₂ l₂ f := by
  obtain ⟨J, hJ, u, hu, hdist⟩ := h
  exact ⟨J, hJ.trans hl, u, hu, hdist.trans hε⟩

/-! ### Real-valued block sensitivity -/

/-- The finite set of sums `∑ B ∈ F, |f x - f (flipOn B x)|` over all pairwise disjoint families
of blocks `F : Finset (Finset ι)`. -/
@[nolint defsWithUnderscore]
def blockSensitivityAtValues (f : (ι → Bool) → ℝ) (x : ι → Bool) : Set ℝ :=
  {v : ℝ | ∃ F : Finset (Finset ι), (F : Set (Finset ι)).PairwiseDisjoint id ∧
    v = ∑ B ∈ F, |f x - f (flipOn B x)|}

/-- Real-valued block sensitivity of `f` at `x` (`main.tex:234`). -/
@[nolint defsWithUnderscore]
noncomputable def blockSensitivityAt (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  sSup (blockSensitivityAtValues f x)

/-- Real-valued block sensitivity of `f` (`main.tex:235`). -/
@[nolint defsWithUnderscore]
noncomputable def blockSensitivity (f : (ι → Bool) → ℝ) : ℝ :=
  sSup (Set.range (blockSensitivityAt f))

omit [Fintype ι] in
/-- `blockSensitivityAtValues f x` is finite. -/
theorem blockSensitivityAtValues_finite [Finite ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    (blockSensitivityAtValues f x).Finite := by
  have := Fintype.ofFinite ι
  refine (Set.toFinite (Set.univ : Set (Finset (Finset ι)))).image
    (fun F ↦ ∑ B ∈ F, |f x - f (flipOn B x)|) |>.subset ?_
  rintro v ⟨F, _, rfl⟩
  exact ⟨F, Set.mem_univ _, rfl⟩

omit [Fintype ι] in
/-- `blockSensitivityAtValues f x` is nonempty (witnessed by `∅`). -/
theorem blockSensitivityAtValues_nonempty (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    (blockSensitivityAtValues f x).Nonempty :=
  ⟨0, ∅, by simp, by simp⟩

omit [Fintype ι] in
/-- Any pairwise disjoint family `F` of blocks gives a lower bound on `blockSensitivityAt f x`. -/
theorem sum_abs_sub_flipOn_le_blockSensitivityAt [Finite ι] (f : (ι → Bool) → ℝ) (x : ι → Bool)
    {F : Finset (Finset ι)} (hF : (F : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ B ∈ F, |f x - f (flipOn B x)| ≤ blockSensitivityAt f x :=
  le_csSup (blockSensitivityAtValues_finite f x).bddAbove ⟨F, hF, rfl⟩

omit [Fintype ι] in
/-- `blockSensitivityAt f x` is bounded above by any uniform upper bound over pairwise disjoint
families of blocks. -/
theorem blockSensitivityAt_le_iff [Finite ι] {f : (ι → Bool) → ℝ} {x : ι → Bool} {M : ℝ} :
    blockSensitivityAt f x ≤ M ↔
      ∀ F : Finset (Finset ι), (F : Set (Finset ι)).PairwiseDisjoint id →
        ∑ B ∈ F, |f x - f (flipOn B x)| ≤ M := by
  rw [blockSensitivityAt, csSup_le_iff (blockSensitivityAtValues_finite f x).bddAbove
    (blockSensitivityAtValues_nonempty f x)]
  constructor
  · intro h F hF
    exact h _ ⟨F, hF, rfl⟩
  · rintro h _ ⟨F, hF, rfl⟩
    exact h F hF

omit [Fintype ι] in
/-- `blockSensitivityAt f x` is bounded above by `blockSensitivity f`. -/
theorem blockSensitivityAt_le_blockSensitivity [Finite ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    blockSensitivityAt f x ≤ blockSensitivity f :=
  le_csSup (Set.finite_range (blockSensitivityAt f)).bddAbove ⟨x, rfl⟩

omit [Fintype ι] in
/-- `blockSensitivity f` is bounded above by `M` iff every `blockSensitivityAt f x ≤ M`. -/
theorem blockSensitivity_le_iff [Finite ι] {f : (ι → Bool) → ℝ} {M : ℝ} :
    blockSensitivity f ≤ M ↔ ∀ x, blockSensitivityAt f x ≤ M := by
  rw [blockSensitivity, csSup_le_iff (Set.finite_range (blockSensitivityAt f)).bddAbove
    (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-! ### `(r, ε)`-sensitivity -/

/-- An input `x` is `(r, ε)`-sensitive for `f` if some `y` within Hamming distance `r` has
`|f x - f y| ≥ ε` (`main.tex:629`). -/
@[nolint defsWithUnderscore]
def IsSensitiveAt (r : ℕ) (ε : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : Prop :=
  ∃ y : ι → Bool, hammingDist x y ≤ r ∧ ε ≤ |f x - f y|

omit [DecidableEq ι] in
/-- Characterization of `(r, ε)`-sensitivity at an input `x`. -/
theorem isSensitiveAt_iff (r : ℕ) (ε : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    IsSensitiveAt r ε f x ↔ ∃ y : ι → Bool, hammingDist x y ≤ r ∧ ε ≤ |f x - f y| :=
  Iff.rfl

end Basic

/-! ### Open conjectures from Section 1 -/

/-- **Aaronson–Ambainis conjecture** (Conjecture 1.3, `main.tex:96-99`): every degree-`d`
polynomial `f : {-1, 1}^n → [0, 1]` has a coordinate with influence `≥ poly(1 / d, Var[f])`. -/
@[nolint defsWithUnderscore]
def AaronsonAmbainisConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ}, 1 ≤ d → ∀ f : (Fin n → Bool) → ℝ,
    f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) →
    0 < variance f → ∃ i : Fin n, (variance f / d) ^ C / C ≤ influence i f

/-- **Decision-tree approximation conjecture for bounded low-degree polynomials**
(Conjecture 1.2, `main.tex:88-91`): every degree-`d` polynomial `P : {-1, 1}^n → [0, 1]` can be
`ε`-approximated in `L²` by a real-valued decision tree of depth `≤ poly(d, 1 / ε)`. -/
@[nolint defsWithUnderscore]
def ApproxPolyDecisionTreeConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ}, 1 ≤ d → ∀ (P : (Fin n → Bool) → ℝ) (ε : ℝ),
    P ∈ lowDegree ℝ (Fin n) d → (∀ x, P x ∈ Set.Icc 0 1) → 0 < ε →
    ∃ T : DecisionTree (Fin n) ℝ, (T.depth : ℝ) ≤ C * (d / ε) ^ C ∧
      𝔼 x, (P x - T.eval x) ^ 2 ≤ ε

end Papers.arxiv_2402_13952
