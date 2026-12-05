module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Baron, Hrushikesh Pramod Patil,
   Huiyang Zhou, "Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single
   Correct Output", arXiv:2402.11830 (v1), https://arxiv.org/abs/2402.11830, DOI:
   https://doi.org/10.1109/QCE60285.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11830.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Likelihood Quantum Error Mitigation: Worked Examples

Formalization of all five worked examples from Baron, Patil, and Zhou,
*Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output*
(`arXiv:2402.11830v1`), proved under standard Lean axioms on the canonical channel and estimator
carriers of `Papers.«arxiv-2402.11830».Defs`:

- **Example 1** (`example1_prior_overrides_ml`, `example1_concrete_witness`): a strong prior
  advantage (`10^6`) overrides a mild maximum likelihood advantage (`1.01`).
- **Example 2** (`example2BinomialTail`, `qmvBit_errorProb_eq_binomial_sum`,
  `example2_qmv_error_eq_binomialTail`, `example2_fiveQubit_error_eq_binomialTail`,
  `example2_exact_error_prob`, `example2_approx_error_prob`): exact single-qubit QMV error
  probability `320249 / 9765625 ≈ 0.0328` (correct with probability `≈ 96.72%`) for
  `n = 5`, `x₀ = 00000`, `p = 0.2`, `S = 10`.
- **Example 3** (`example3Prior`, `example3_qubit_marginal_half`,
  `example3_expected_ones_eq_half_shots`): two antipodal outputs `00000` and `11111` each with
  probability `0.5` yield marginal `1 / 2` on every qubit and expected `S / 2` ones across `S`
  independent shots.
- **Example 4** (`example4_hard_prior_forces_zero`, `example4_concrete_witness`): a hard prior
  forbidding `1` on a designated qubit forces every MAP estimator to output `0` on that qubit
  even when all observed shots measure `1`.
- **Example 5** (`example5_asym_likelihood_values`, `example5_ml_iff_all_ones`,
  `example5_qmv_suboptimal`): under asymmetric noise `p_{01} = 0.5`, `p_{10} = 0`, any shot
  pattern with at least one `0` makes `0` strictly more likely than `1`, showing that QMV is
  strictly suboptimal on `[0, 1, 1]`.
-/

public section

namespace Papers.arxiv_2402_11830

open scoped ENNReal NNReal BigOperators
open InformationTheory

/-! ### Private Probability Marginal Helpers -/

/-- Pushing a product PMF forward along coordinate evaluation recovers the corresponding factor. -/
private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (i₀ : ι) :
    (PMF.pi p).map (fun f ↦ f i₀) = p i₀ := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext a
  rw [PMF.map_apply, tsum_fintype]
  let e : (∀ i, α i) ≃ α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j) :=
    Equiv.piSplitAt i₀ α
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (b : α i₀) (g : ∀ j : {j : ι // j ≠ i₀}, α j),
      (if a = e.symm (b, g) i₀ then PMF.pi p (e.symm (b, g)) else 0) =
        if a = b then p i₀ b * ∏ j : {j : ι // j ≠ i₀}, p j.1 (g j) else 0 := by
    intro b g
    have h0 : e.symm (b, g) i₀ = b := by simp [e]
    rw [h0]
    split_ifs
    · rw [PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ p i (e.symm (b, g) i)) i₀,
        h0]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [e, j.2]
    · rfl
  simp_rw [hterm]
  have hsum : ∀ b : α i₀,
      (∑ g : ∀ j : {j : ι // j ≠ i₀}, α j,
        if a = b then p i₀ b * ∏ j : {j : ι // j ≠ i₀}, p j.1 (g j) else 0) =
        if a = b then p i₀ b else 0 := by
    intro b
    split_ifs
    · rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have hone : ∀ j : {j : ι // j ≠ i₀}, (∑ x : α j.1, p j.1 x) = 1 := fun j ↦ by
        simpa [tsum_fintype] using (p j.1).tsum_coe
      simp [hone]
    · simp
  simp_rw [hsum]
  simp

/-- Pushing a product PMF forward coordinatewise commutes with `PMF.pi`. -/
private lemma pmf_pi_map_comp {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun x i ↦ f i (x i)) = PMF.pi (fun i ↦ (p i).map (f i)) := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  trans (∑ x : ∀ i, α i, ∏ i : ι, if y i = f i (x i) then p i (x i) else 0)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : y = fun i ↦ f i (x i)
    · subst h
      simp [PMF.pi_apply]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i, y i ≠ f i (x i) := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [hi, ↓reduceIte])).symm
  · rw [← Fintype.prod_sum (fun i a ↦ if y i = f i a then p i a else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]

/-- Pushing a convex mixture of PMFs forward along `f` commutes with `PMF.mix`. -/
private lemma pmf_mix_map {X Y : Type*} [Finite X]
    {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) (f : X → Y) :
    (p.mix hab q).map f = (p.map f).mix hab (q.map f) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  ext y
  simp only [PMF.map_apply, PMF.mix_apply, tsum_fintype]
  have hsplit : ∀ x : X,
      (if y = f x then (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x else 0) =
        (a : ℝ≥0∞) * (if y = f x then p x else 0) +
          (b : ℝ≥0∞) * (if y = f x then q x else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Summing a real-valued function against a pushed-forward PMF equals the expectation of the
composed function under the original PMF. -/
private lemma sum_toReal_map_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (f : X → Y) (g : Y → ℝ) :
    ∑ y : Y, ((p.map f) y).toReal * g y = ∑ x : X, (p x).toReal * g (f x) := by
  classical
  have htoReal : ∀ y : Y, ((p.map f) y).toReal =
      ∑ x : X, if y = f x then (p x).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · intro x _
      split_ifs
      · exact p.apply_ne_top x
      · exact ENNReal.zero_ne_top
  simp_rw [htoReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : ∀ y : Y, (if y = f x then (p x).toReal else 0) * g y =
      if y = f x then (p x).toReal * g (f x) else 0 := by
    intro y
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h1]
  simp

/-! ### Example 1: Strong Prior Overrides Mild ML Advantage -/

/-- If `x_a` has `1.01` times the maximum likelihood of `x_b` while `x_b` has `10^6` times the
prior probability of `x_a`, then `x_b` strictly beats `x_a` in MAP posterior probability, with
exact posterior ratio `10^6 / (101 / 100)`. -/
theorem example1_prior_overrides_ml {X Y : Type*} [Fintype X] {S : ℕ}
    (prior : PMF X) (W : DiscreteChannel X Y) (ys : Fin S → Y) (x_a x_b : X)
    (hml_pos : 0 < mlLikelihood W ys x_b)
    (hpr_pos : 0 < (prior x_a).toReal)
    (hml_ratio : mlLikelihood W ys x_a = (101 / 100 : ℝ) * mlLikelihood W ys x_b)
    (hpr_ratio : (prior x_b).toReal = (10 ^ 6 : ℝ) * (prior x_a).toReal) :
    mapPosterior prior W ys x_a < mapPosterior prior W ys x_b ∧
      mapPosterior prior W ys x_b / mapPosterior prior W ys x_a =
        (10 ^ 6 : ℝ) / (101 / 100 : ℝ) := by
  have hprb_pos : 0 < (prior x_b).toReal := by
    rw [hpr_ratio]
    positivity
  have hden_pos : 0 < ∑ x' : X, (prior x').toReal * mlLikelihood W ys x' := by
    refine lt_of_lt_of_le (mul_pos hprb_pos hml_pos) ?_
    exact Finset.single_le_sum
      (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (mlLikelihood_nonneg W ys x'))
      (Finset.mem_univ x_b)
  have hbase_pos : 0 < (prior x_a).toReal * mlLikelihood W ys x_b := mul_pos hpr_pos hml_pos
  have ha : mapPosterior prior W ys x_a =
      ((101 / 100 : ℝ) * ((prior x_a).toReal * mlLikelihood W ys x_b)) /
        ∑ x' : X, (prior x').toReal * mlLikelihood W ys x' := by
    rw [mapPosterior_def, hml_ratio]
    ring
  have hb : mapPosterior prior W ys x_b =
      ((10 ^ 6 : ℝ) * ((prior x_a).toReal * mlLikelihood W ys x_b)) /
        ∑ x' : X, (prior x').toReal * mlLikelihood W ys x' := by
    rw [mapPosterior_def, hpr_ratio]
    ring
  constructor
  · rw [ha, hb, div_lt_div_iff_of_pos_right hden_pos]
    nlinarith
  · rw [ha, hb]
    have hbase_ne : (prior x_a).toReal * mlLikelihood W ys x_b ≠ 0 := ne_of_gt hbase_pos
    have hden_ne : (∑ x' : X, (prior x').toReal * mlLikelihood W ys x') ≠ 0 := ne_of_gt hden_pos
    field_simp [hbase_ne, hden_ne]

/-- Concrete 1-qubit channel and prior realizing the exact hypotheses of
`example1_prior_overrides_ml`: `binarySymmetricChannel (100 / 201)` with one `false` shot gives
likelihood ratio `101 / 100` favoring `false`, while the skewed prior favors `true` by `10^6`,
so `false` is ML optimal whereas `true` is strictly MAP optimal. -/
theorem example1_concrete_witness :
    ∃ (prior : PMF Bool) (W : DiscreteChannel Bool Bool) (ys : Fin 1 → Bool),
      0 < mlLikelihood W ys true ∧
      0 < (prior false).toReal ∧
      mlLikelihood W ys false = (101 / 100 : ℝ) * mlLikelihood W ys true ∧
      (prior true).toReal = (10 ^ 6 : ℝ) * (prior false).toReal ∧
      IsMLEstimator W ys false ∧
      IsMAPEstimator prior W ys true ∧
      mapPosterior prior W ys false < mapPosterior prior W ys true := by
  let p : ℝ := 100 / 201
  have hp0 : 0 ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  let W : DiscreteChannel Bool Bool := binarySymmetricChannel p hp0 hp1
  let ys : Fin 1 → Bool := fun _ ↦ false
  let prior : PMF Bool :=
    PMF.ofFintype
      (fun b : Bool ↦ ENNReal.ofReal (if b then (10 ^ 6 : ℝ) / (10 ^ 6 + 1)
        else (1 : ℝ) / (10 ^ 6 + 1)))
      (by
        simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        have h1 : (10 ^ 6 : ℝ) / (10 ^ 6 + 1) + 1 / (10 ^ 6 + 1) = 1 := by norm_num
        rw [h1, ENNReal.ofReal_one])
  have hml_false : mlLikelihood W ys false = 101 / 201 := by
    rw [mlLikelihood_eq_prod, Fin.prod_univ_one]
    dsimp only [W, ys]
    rw [toReal_binarySymmetricChannel_apply]
    simp only [ite_true, p]
    norm_num
  have hml_true : mlLikelihood W ys true = 100 / 201 := by
    rw [mlLikelihood_eq_prod, Fin.prod_univ_one]
    dsimp only [W, ys]
    rw [toReal_binarySymmetricChannel_apply]
    simp only [Bool.false_eq_true, ite_false, p]
  have hpr_false : (prior false).toReal = 1 / (10 ^ 6 + 1) := by
    dsimp only [prior]
    rw [PMF.ofFintype_apply]
    simp only [Bool.false_eq_true, ite_false]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hpr_true : (prior true).toReal = (10 ^ 6 : ℝ) / (10 ^ 6 + 1) := by
    dsimp only [prior]
    rw [PMF.ofFintype_apply]
    simp only [ite_true]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hml_pos : 0 < mlLikelihood W ys true := by rw [hml_true]; norm_num
  have hpr_pos : 0 < (prior false).toReal := by rw [hpr_false]; norm_num
  have hml_ratio : mlLikelihood W ys false = (101 / 100 : ℝ) * mlLikelihood W ys true := by
    rw [hml_false, hml_true]; norm_num
  have hpr_ratio : (prior true).toReal = (10 ^ 6 : ℝ) * (prior false).toReal := by
    rw [hpr_true, hpr_false]; ring
  have hmap_lt : mapPosterior prior W ys false < mapPosterior prior W ys true :=
    (example1_prior_overrides_ml prior W ys false true hml_pos hpr_pos hml_ratio hpr_ratio).1
  refine ⟨prior, W, ys, hml_pos, hpr_pos, hml_ratio, hpr_ratio, ?_, ?_, hmap_lt⟩
  · rw [isMLEstimator_iff]
    intro x
    cases x
    · exact le_rfl
    · rw [hml_true, hml_false]; norm_num
  · rw [isMAPEstimator_iff]
    intro x
    cases x
    · exact le_of_lt hmap_lt
    · exact le_rfl

/-! ### Example 2: Low QMV Error Probability for `n = 5`, `x₀ = 00000`, `p = 0.2`, `S = 10` -/

/-- Exact binomial tail sum `∑_{f=5}^{10} C(10, f) (1/5)^f (4/5)^{10-f}` giving the single-qubit
QMV error probability for `S = 10` shots and bit-flip probability `p = 1/5`. -/
noncomputable def example2BinomialTail : ℝ :=
  ∑ f ∈ Finset.Icc 5 10, (Nat.choose 10 f : ℝ) * (1 / 5 : ℝ) ^ f * (4 / 5 : ℝ) ^ (10 - f)

/-- Unfolding lemma for `example2BinomialTail`. -/
lemma example2BinomialTail_def :
    example2BinomialTail =
      ∑ f ∈ Finset.Icc 5 10, (Nat.choose 10 f : ℝ) * (1 / 5 : ℝ) ^ f * (4 / 5 : ℝ) ^ (10 - f) := by
  rfl

/-- Exact binomial-tail formula for the single-qubit QMV error probability when the ground-truth
bit is `false` (`0`) under `S` independent draws from `binarySymmetricChannel p`. -/
theorem qmvBit_errorProb_eq_binomial_sum (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ v : Fin S → Bool,
      if qmvBit v ≠ false then
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) false v).toReal
      else 0) =
      ∑ f ∈ Finset.Icc ((S + 1) / 2) S,
        (Nat.choose S f : ℝ) * p ^ f * (1 - p) ^ (S - f) := by
  let e : (Fin S → Bool) ≃ Finset (Fin S) :=
    { toFun := fun v ↦ Finset.univ.filter fun s : Fin S ↦ v s = true
      invFun := fun A s ↦ decide (s ∈ A)
      left_inv := fun v ↦ by
        funext s
        cases h : v s <;> simp [h]
      right_inv := fun A ↦ by
        ext s
        simp }
  have hterm : ∀ A : Finset (Fin S),
      (if qmvBit (e.symm A) ≠ false then
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) false (e.symm A)).toReal
      else 0) =
        if (S + 1) / 2 ≤ A.card then p ^ A.card * (1 - p) ^ (S - A.card) else 0 := by
    intro A
    have hcard1 : (Finset.univ.filter fun s : Fin S ↦ e.symm A s = true).card = A.card := by
      congr 1
      ext s
      simp [e]
    have hcard0 : (Finset.univ.filter fun s : Fin S ↦ e.symm A s = false).card = S - A.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S)))
        (p := fun s ↦ e.symm A s = true)
      have hnot : (Finset.univ.filter fun s : Fin S ↦ ¬ e.symm A s = true) =
          (Finset.univ.filter fun s : Fin S ↦ e.symm A s = false) := by
        ext s
        cases e.symm A s <;> simp
      rw [hnot, hcard1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hcond : qmvBit (e.symm A) ≠ false ↔ (S + 1) / 2 ≤ A.card := by
      rw [ne_eq, qmvBit_eq_false_iff, not_lt, hcard1, hcard0]
      have hle : A.card ≤ S := by
        calc A.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ A
          _ = S := Fintype.card_fin S
      omega
    by_cases hA : (S + 1) / 2 ≤ A.card
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hA) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      rw [toReal_iidShotsChannel_apply]
      have hprod : (∏ s : Fin S,
          (binarySymmetricChannel p hp0 hp1 false (e.symm A s)).toReal) =
          ∏ s : Fin S, if e.symm A s = false then 1 - p else p := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [toReal_binarySymmetricChannel_apply]
      rw [hprod, Finset.prod_ite]
      have hnot : (Finset.univ.filter fun s : Fin S ↦ ¬ e.symm A s = false).card = A.card := by
        have hEq : (Finset.univ.filter fun s : Fin S ↦ ¬ e.symm A s = false) =
            (Finset.univ.filter fun s : Fin S ↦ e.symm A s = true) := by
          ext s
          cases e.symm A s <;> simp
        rw [hEq, hcard1]
      rw [Finset.prod_const, Finset.prod_const, hcard0, hnot, mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [hterm, ← Finset.sum_filter]
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin S))).filter
      (fun A ↦ (S + 1) / 2 ≤ A.card), A.card ∈ Finset.Icc ((S + 1) / 2) S := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_Icc]
    refine ⟨hA.2, ?_⟩
    calc A.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ A
      _ = S := Fintype.card_fin S
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Finset.mem_Icc] at hf
  have hfiber : ((Finset.univ : Finset (Finset (Fin S))).filter
      (fun A ↦ (S + 1) / 2 ≤ A.card)).filter (fun A ↦ A.card = f) =
      Finset.powersetCard f (Finset.univ : Finset (Fin S)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨_, hcard⟩
      exact hcard
    · intro hcard
      exact ⟨hcard ▸ hf.1, hcard⟩
  rw [hfiber]
  have hconst : ∑ A ∈ Finset.powersetCard f (Finset.univ : Finset (Fin S)),
      p ^ A.card * (1 - p) ^ (S - A.card) =
      ∑ _A ∈ Finset.powersetCard f (Finset.univ : Finset (Fin S)),
        p ^ f * (1 - p) ^ (S - f) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- For `S = 10` shots and `p = 1/5`, the exact single-qubit QMV error probability equals
`example2BinomialTail`. -/
theorem example2_qmv_error_eq_binomialTail :
    (∑ v : Fin 10 → Bool,
      if qmvBit v ≠ false then
        (iidShotsChannel 10
          (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)) false v).toReal
      else 0) = example2BinomialTail := by
  rw [qmvBit_errorProb_eq_binomial_sum, example2BinomialTail_def]
  have hsub : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
  have hdiv : (10 + 1) / 2 = 5 := by norm_num
  rw [hdiv]
  simp_rw [hsub]

/-- For the 5-qubit all-zero state `x₀ = 00000` under `symQubitChannel 5 (1/5)` with `S = 10`
shots, the QMV error probability on any qubit `i : Fin 5` equals `example2BinomialTail`. -/
theorem example2_fiveQubit_error_eq_binomialTail (i : Fin 5) :
    (∑ Y : Fin 10 → Fin 5 → Bool,
      if qmv Y i ≠ false then
        (iidShotsChannel 10
          (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num))
          (fun _ ↦ false) Y).toReal
      else 0) = example2BinomialTail := by
  have hmarg :
      (iidShotsChannel 10
        (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num))
        (fun _ ↦ false)).map (fun Y s ↦ Y s i) =
      iidShotsChannel 10
        (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)) false := by
    rw [iidShotsChannel_def, iidShotsChannel_def]
    dsimp only
    rw [pmf_pi_map_comp
      (p := fun _ : Fin 10 ↦
        symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num) (fun _ ↦ false))
      (f := fun _ (y : Fin 5 → Bool) ↦ y i)]
    congr 1
    funext _
    rw [symQubitChannel_def, dmcExtend_apply]
    exact pmf_pi_map_eval _ i
  have hsum :
      (∑ Y : Fin 10 → Fin 5 → Bool,
        if qmv Y i ≠ false then
          (iidShotsChannel 10
            (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num))
            (fun _ ↦ false) Y).toReal
        else 0) =
      ∑ v : Fin 10 → Bool,
        if qmvBit v ≠ false then
          (iidShotsChannel 10
            (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)) false v).toReal
        else 0 := by
    have h1 := sum_toReal_map_mul
      (iidShotsChannel 10
        (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num)) (fun _ ↦ false))
      (fun Y s ↦ Y s i)
      (fun v ↦ if qmvBit v ≠ false then (1 : ℝ) else 0)
    rw [hmarg] at h1
    have hlhs : (∑ Y : Fin 10 → Fin 5 → Bool,
        if qmv Y i ≠ false then
          (iidShotsChannel 10
            (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num))
            (fun _ ↦ false) Y).toReal
        else 0) =
      ∑ Y : Fin 10 → Fin 5 → Bool,
        (iidShotsChannel 10
          (symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num))
          (fun _ ↦ false) Y).toReal *
          (if qmvBit (fun s ↦ Y s i) ≠ false then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [qmv_apply]
      split_ifs <;> ring
    have hrhs : (∑ v : Fin 10 → Bool,
        if qmvBit v ≠ false then
          (iidShotsChannel 10
            (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)) false v).toReal
        else 0) =
      ∑ v : Fin 10 → Bool,
        (iidShotsChannel 10
          (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)) false v).toReal *
          (if qmvBit v ≠ false then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [hlhs, hrhs, ← h1]
  rw [hsum, example2_qmv_error_eq_binomialTail]

/-- Exact rational value of the `S = 10`, `p = 1/5` single-qubit QMV error probability:
`320249 / 9765625`. -/
theorem example2_exact_error_prob :
    example2BinomialTail = (320249 : ℝ) / 9765625 := by
  rw [example2BinomialTail_def]
  have hIcc : Finset.Icc 5 10 = {5, 6, 7, 8, 9, 10} := by decide
  rw [hIcc]
  norm_num [Nat.choose]

/-- Four-decimal-place accuracy of `0.0328` (and success probability `96.72%`) for the exact
single-qubit QMV error probability `320249 / 9765625`. -/
theorem example2_approx_error_prob :
    |(320249 : ℝ) / 9765625 - 328 / 10000| < 1 / 10000 ∧
      |(1 - (320249 : ℝ) / 9765625) - 9672 / 10000| < 1 / 10000 := by
  constructor <;> norm_num

/-! ### Example 3: Antipodal Two-Output Distribution `00000` and `11111` -/

/-- Equal-weight mixture prior on `Fin 5 → Bool` placing probability `1 / 2` on `00000`
(`fun _ ↦ false`) and `1 / 2` on `11111` (`fun _ ↦ true`). -/
noncomputable def example3Prior : PMF (Fin 5 → Bool) :=
  (PMF.pure (fun _ : Fin 5 ↦ false)).mix
    (show (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 by ext; norm_num)
    (PMF.pure (fun _ : Fin 5 ↦ true))

/-- Unfolding lemma for `example3Prior`. -/
lemma example3Prior_def :
    example3Prior =
      (PMF.pure (fun _ : Fin 5 ↦ false)).mix
        (show (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 by ext; norm_num)
        (PMF.pure (fun _ : Fin 5 ↦ true)) := by
  rfl

/-- Under `example3Prior` and `symQubitChannel 5 p` (for any `p ∈ [0, 1]`), every qubit `i` has
marginal probability `1 / 2` of being measured as `true` (`1`). -/
theorem example3_qubit_marginal_half (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 5) :
    ((channelOutputPMF example3Prior (symQubitChannel 5 p hp0 hp1)).map (fun y ↦ y i) true).toReal
      = 1 / 2 := by
  rw [example3Prior_def, channelOutputPMF_mix_left, channelOutputPMF_pure, channelOutputPMF_pure,
    pmf_mix_map]
  have hf : (symQubitChannel 5 p hp0 hp1 (fun _ ↦ false)).map (fun y ↦ y i) =
      binarySymmetricChannel p hp0 hp1 false := by
    rw [symQubitChannel_def, dmcExtend_apply]
    exact pmf_pi_map_eval _ i
  have ht : (symQubitChannel 5 p hp0 hp1 (fun _ ↦ true)).map (fun y ↦ y i) =
      binarySymmetricChannel p hp0 hp1 true := by
    rw [symQubitChannel_def, dmcExtend_apply]
    exact pmf_pi_map_eval _ i
  rw [hf, ht, PMF.mix_apply, binarySymmetricChannel_apply, binarySymmetricChannel_apply]
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith)]
  push_cast
  ring

/-- Across `S` independent draws from the output distribution of `example3Prior` through
`symQubitChannel 5 p`, the expected number of `1`s measured on any qubit `i` equals `S / 2`. -/
theorem example3_expected_ones_eq_half_shots (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin 5) :
    let μ := channelOutputPMF example3Prior (symQubitChannel 5 p hp0 hp1)
    (∑ Y : Fin S → Fin 5 → Bool,
      (PMF.pi (fun _ : Fin S ↦ μ) Y).toReal * (oneCount Y i : ℝ)) = (S : ℝ) / 2 := by
  intro μ
  have hcount : ∀ Y : Fin S → Fin 5 → Bool,
      (oneCount Y i : ℝ) = ∑ s : Fin S, if Y s i = true then (1 : ℝ) else 0 := by
    intro Y
    rw [oneCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshot : ∀ s : Fin S,
      (∑ Y : Fin S → Fin 5 → Bool,
        (PMF.pi (fun _ : Fin S ↦ μ) Y).toReal * (if Y s i = true then (1 : ℝ) else 0)) =
        1 / 2 := by
    intro s
    have h1 := sum_toReal_map_mul (PMF.pi (fun _ : Fin S ↦ μ)) (fun Y ↦ Y s)
      (fun y : Fin 5 → Bool ↦ if y i = true then (1 : ℝ) else 0)
    rw [pmf_pi_map_eval] at h1
    rw [← h1]
    have h2 := sum_toReal_map_mul μ (fun y : Fin 5 → Bool ↦ y i)
      (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
    rw [← h2, Fintype.sum_bool]
    simp only [ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero]
    exact example3_qubit_marginal_half p hp0 hp1 i
  simp_rw [hshot]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Example 4: Hard Prior Forcing a Qubit to Zero -/

/-- If a prior assigns zero probability to every bitstring with `x i₀ = true` and the observed
shots `Y` have strictly positive marginal probability, then every MAP estimator satisfies
`xHat i₀ = false`. -/
theorem example4_hard_prior_forces_zero {n S : ℕ} {Y_out : Type*} (i₀ : Fin n)
    (prior : PMF (Fin n → Bool)) (W : DiscreteChannel (Fin n → Bool) Y_out)
    (Y : Fin S → Y_out) (xHat : Fin n → Bool)
    (hsupp : ∀ x : Fin n → Bool, x i₀ = true → prior x = 0)
    (hpos : 0 < ∑ x' : Fin n → Bool, (prior x').toReal * mlLikelihood W Y x')
    (hmap : IsMAPEstimator prior W Y xHat) :
    xHat i₀ = false := by
  cases hx : xHat i₀
  · rfl
  · exfalso
    have hzero : prior xHat = 0 := hsupp xHat hx
    have hle := (isMAPEstimator_iff_mul_le prior W Y xHat hpos).mp hmap
    have hsum_le :
        ∑ x' : Fin n → Bool, (prior x').toReal * mlLikelihood W Y x' ≤ 0 := by
      calc ∑ x' : Fin n → Bool, (prior x').toReal * mlLikelihood W Y x'
          ≤ ∑ _x' : Fin n → Bool, (prior xHat).toReal * mlLikelihood W Y xHat :=
            Finset.sum_le_sum fun x' _ ↦ hle x'
        _ = 0 := by simp [hzero]
    linarith

/-- Concrete 5-qubit, 3-shot, `p = 1/5` instance under the uniform prior on `{x | x 0 = false}`
where all three shots measure `1` on qubit `0` (so `qmv Y 0 = true`), yet a MAP estimator exists
and every MAP estimator satisfies `xHat 0 = false`. -/
theorem example4_concrete_witness :
    let W := symQubitChannel 5 (1 / 5) (by norm_num) (by norm_num)
    let Y : Fin 3 → Fin 5 → Bool := fun _ _ ↦ true
    let S₀ : Finset (Fin 5 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
    ∃ (prior : PMF (Fin 5 → Bool)),
      (∀ x : Fin 5 → Bool, x 0 = true → prior x = 0) ∧
      (∀ x ∈ S₀, prior x = (S₀.card : ℝ≥0∞)⁻¹) ∧
      qmv Y 0 = true ∧
      (∃ xHat : Fin 5 → Bool, IsMAPEstimator prior W Y xHat) ∧
      (∀ xHat : Fin 5 → Bool, IsMAPEstimator prior W Y xHat → xHat 0 = false) := by
  intro W Y S₀
  have hne : S₀.Nonempty := ⟨fun _ ↦ false, by simp [S₀]⟩
  have hcard_pos : 0 < S₀.card := Finset.card_pos.mpr hne
  have hcard_ne_zero : (S₀.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hcard_pos
  have hcard_ne_top : (S₀.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top S₀.card
  let prior : PMF (Fin 5 → Bool) :=
    PMF.ofFintype (fun x ↦ if x ∈ S₀ then (S₀.card : ℝ≥0∞)⁻¹ else 0) (by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin 5 → Bool)).filter (fun x ↦ x ∈ S₀) = S₀ := by
        ext x; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hcard_ne_zero hcard_ne_top)
  have hsupp : ∀ x : Fin 5 → Bool, x 0 = true → prior x = 0 := by
    intro x hx
    have hnot : x ∉ S₀ := by simp [S₀, hx]
    simp [prior, hnot]
  have hunif : ∀ x ∈ S₀, prior x = (S₀.card : ℝ≥0∞)⁻¹ := by
    intro x hx
    simp [prior, hx]
  have hqmv : qmv Y 0 = true := by
    rw [qmv_eq_true_iff, zeroCount_def, oneCount_def]
    simp [Y]
  have hpos : 0 < ∑ x' : Fin 5 → Bool, (prior x').toReal * mlLikelihood W Y x' := by
    let x₀ : Fin 5 → Bool := fun _ ↦ false
    have hx₀_mem : x₀ ∈ S₀ := by simp [S₀, x₀]
    have hpr_pos : 0 < (prior x₀).toReal := by
      rw [hunif x₀ hx₀_mem, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr hcard_pos)
    have hml_pos : 0 < mlLikelihood W Y x₀ := by
      rw [mlLikelihood_eq_prod]
      refine Finset.prod_pos fun s _ ↦ ?_
      rw [toReal_symQubitChannel_apply]
      refine Finset.prod_pos fun i _ ↦ ?_
      split_ifs <;> norm_num
    refine lt_of_lt_of_le (mul_pos hpr_pos hml_pos) ?_
    exact Finset.single_le_sum
      (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (mlLikelihood_nonneg W Y x'))
      (Finset.mem_univ x₀)
  have hex : ∃ xHat : Fin 5 → Bool, IsMAPEstimator prior W Y xHat := by
    obtain ⟨xHat, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5 → Bool))
      (fun x ↦ mapPosterior prior W Y x) Finset.univ_nonempty
    exact ⟨xHat, (isMAPEstimator_iff prior W Y xHat).mpr fun x ↦ hmax x (Finset.mem_univ x)⟩
  refine ⟨prior, hsupp, hunif, hqmv, hex, ?_⟩
  intro xHat hmap
  exact example4_hard_prior_forces_zero 0 prior W Y xHat hsupp hpos hmap

/-! ### Example 5: Asymmetric Noise `p_{01} = 0.5`, `p_{10} = 0` Where QMV Is Suboptimal -/

/-- Under the asymmetric channel with `p_{01} = 1 / 2` and `p_{10} = 0`, the single-qubit
likelihood of `false` (`0`) is always `(1 / 2)^S`, while the single-qubit likelihood of
`true` (`1`) is `1` when all `S` shots are `1` (`zeroCount Y i = 0`) and `0` otherwise. -/
theorem example5_asym_likelihood_values {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    singleQubitLikelihood
      (binaryAsymmetricChannel (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun s ↦ Y s i) false = (1 / 2 : ℝ) ^ S ∧
    singleQubitLikelihood
      (binaryAsymmetricChannel (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun s ↦ Y s i) true = if zeroCount Y i = 0 then 1 else 0 := by
  constructor
  · rw [singleQubitLikelihood_eq_prod]
    have hfac : ∀ s : Fin S,
        (binaryAsymmetricChannel (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) false (Y s i)).toReal = (1 / 2 : ℝ) := by
      intro s
      rw [toReal_binaryAsymmetricChannel_apply]
      cases Y s i <;> norm_num
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [singleQubitLikelihood_eq_prod]
    have hfac : ∀ s : Fin S,
        (binaryAsymmetricChannel (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) true (Y s i)).toReal = if Y s i then (1 : ℝ) else 0 := by
      intro s
      rw [toReal_binaryAsymmetricChannel_apply]
      cases Y s i <;> norm_num
    simp_rw [hfac]
    by_cases hz : zeroCount Y i = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
      rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      refine Finset.prod_eq_one fun s _ ↦ ?_
      have hs : Y s i ≠ false := hz (Finset.mem_univ s)
      cases h : Y s i
      · exact absurd h hs
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      rw [zeroCount_def, Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty] at hz
      rcases hz with ⟨s, hs⟩
      rw [Finset.mem_filter] at hs
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs.2])

/-- For `S ≥ 1` shots under asymmetric noise `p_{01} = 1 / 2`, `p_{10} = 0`, `1` has strictly
larger single-qubit likelihood than `0` iff all shots are `1` (`zeroCount Y i = 0`), and `0` has
strictly larger likelihood than `1` iff at least one `0` is observed (`1 ≤ zeroCount Y i`). -/
theorem example5_ml_iff_all_ones {n S : ℕ} (hS : 1 ≤ S) (Y : Fin S → Fin n → Bool) (i : Fin n) :
    let W := binaryAsymmetricChannel (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (singleQubitLikelihood W (fun s ↦ Y s i) false <
        singleQubitLikelihood W (fun s ↦ Y s i) true ↔ zeroCount Y i = 0) ∧
    (singleQubitLikelihood W (fun s ↦ Y s i) true <
        singleQubitLikelihood W (fun s ↦ Y s i) false ↔ 1 ≤ zeroCount Y i) := by
  intro W
  obtain ⟨h0, h1⟩ := example5_asym_likelihood_values Y i
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ S := by positivity
  have hpow_lt : (1 / 2 : ℝ) ^ S < 1 := by
    calc (1 / 2 : ℝ) ^ S ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
      _ < 1 := by norm_num
  rw [h0, h1]
  constructor
  · by_cases hz : zeroCount Y i = 0
    · simp only [hz, ↓reduceIte, iff_true]
      exact hpow_lt
    · simp only [hz, ↓reduceIte, iff_false]
      exact not_lt.mpr (le_of_lt hpow_pos)
  · by_cases hz : zeroCount Y i = 0
    · simp only [hz, ↓reduceIte]
      constructor
      · intro h; linarith
      · omega
    · have hge : 1 ≤ zeroCount Y i := Nat.pos_of_ne_zero hz
      simp only [hz, ↓reduceIte, hge, iff_true]
      exact hpow_pos

/-- Concrete 1-qubit, 3-shot witness `[0, 1, 1]` under asymmetric noise `p_{01} = 1 / 2`,
`p_{10} = 0`: QMV declares `1` with zero likelihood, whereas the asymmetric weighted vote declares
`0` with likelihood `1 / 8`, proving that QMV is not an ML estimator. -/
theorem example5_qmv_suboptimal :
    let W := asymQubitChannel 1 (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let Y : Fin 3 → Fin 1 → Bool := fun s _ ↦ decide (s ≠ 0)
    qmv Y 0 = true ∧
      asymWeightedVote (1 / 2) 0 Y 0 = false ∧
      mlLikelihood W Y (qmv Y) = 0 ∧
      mlLikelihood W Y (asymWeightedVote (1 / 2) 0 Y) = 1 / 8 ∧
      mlLikelihood W Y (qmv Y) < mlLikelihood W Y (asymWeightedVote (1 / 2) 0 Y) ∧
      ¬ IsMLEstimator W Y (qmv Y) ∧
      IsMLEstimator W Y (asymWeightedVote (1 / 2) 0 Y) := by
  intro W Y
  have hzero : zeroCount Y 0 = 1 := by
    rw [zeroCount_def]
    have hfilt : (Finset.univ.filter fun s : Fin 3 ↦ Y s 0 = false) = {0} := by
      ext s
      fin_cases s <;> simp [Y]
    rw [hfilt, Finset.card_singleton]
  have hone : oneCount Y 0 = 2 := by
    have htot := zeroCount_add_oneCount Y 0
    omega
  have hqmv : qmv Y 0 = true := by
    rw [qmv_eq_true_iff, hzero, hone]
    norm_num
  have hwav : asymWeightedVote (1 / 2) 0 Y 0 = false := by
    rw [asymWeightedVote_eq_false_iff, hzero, hone]
    norm_num
  have hml_eq : ∀ x : Fin 1 → Bool,
      mlLikelihood W Y x =
        singleQubitLikelihood
          (binaryAsymmetricChannel (1 / 2) 0
            (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (fun s ↦ Y s 0) (x 0) := by
    intro x
    rw [mlLikelihood_eq_prod, singleQubitLikelihood_eq_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [W]
    rw [asymQubitChannel_def, dmcExtend_apply, PMF.pi_apply, Fin.prod_univ_one]
  obtain ⟨hlik0, hlik1⟩ := example5_asym_likelihood_values Y 0
  have hml_qmv : mlLikelihood W Y (qmv Y) = 0 := by
    rw [hml_eq, hqmv, hlik1, hzero]
    simp
  have hml_wav : mlLikelihood W Y (asymWeightedVote (1 / 2) 0 Y) = 1 / 8 := by
    rw [hml_eq, hwav, hlik0]
    norm_num
  have hlt : mlLikelihood W Y (qmv Y) < mlLikelihood W Y (asymWeightedVote (1 / 2) 0 Y) := by
    rw [hml_qmv, hml_wav]
    norm_num
  have hnot_ml : ¬ IsMLEstimator W Y (qmv Y) := by
    rw [isMLEstimator_iff]
    intro h
    linarith [h (asymWeightedVote (1 / 2) 0 Y)]
  have his_ml : IsMLEstimator W Y (asymWeightedVote (1 / 2) 0 Y) := by
    rw [isMLEstimator_iff]
    intro x
    rw [hml_wav, hml_eq]
    cases hx : x 0
    · rw [hlik0]; norm_num
    · rw [hlik1, hzero]; norm_num
  exact ⟨hqmv, hwav, hml_qmv, hml_wav, hlt, hnot_ml, his_ml⟩

end Papers.arxiv_2402_11830
