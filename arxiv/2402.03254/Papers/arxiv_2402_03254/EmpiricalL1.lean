module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Transforms

/-!
# Empirical Label $L^1$ Concentration, Coupling Permutations, and Rademacher MGF Bounds

This module formalizes under standard Lean axioms the combinatorial, calculus, and probabilistic
concentration tools underlying the generalization bounds for $K$-class classification and
representation learning:

1. **Empirical label distributions and $L^1$ distance**: the empirical class-frequency vector
   $\hat{p}_y(k) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}_{\{y_i = k\}}$ on `Fin n → Fin K`, its $L^1$
   distance $\|\hat{p}_y - \hat{p}_{y'}\|_1$, and the maximal-coupling permutation pair $(f, g)$
   matching $T = n - \frac{n}{2} \|\hat{p}_y - \hat{p}_{y'}\|_1$ coordinates while keeping all
   remaining $n - T$ coordinates strictly mismatched.
2. **Devroye Poissonization bound on the empirical $L^1$ moment generating function**: the two
   Taylor-remainder inequalities $e^x - 1 - x \le x^2 / 1.2$ (for $x \le 1.36$) and
   $\frac{1}{2}(e^x + e^{-x}) - 1 \le \frac{7}{12} x^2$ (for $|x| \le 1.36$), followed by the
   coupled multinomial-Poisson proof that two independent i.i.d. samples from $p$ on `Fin K` satisfy
   $\log \mathbb{E}[\exp(\lambda \|\hat{p}_{Y^n} - \hat{p}_{Y'^n}\|_1)] \le \frac{K+2}{2} +
   \frac{6\lambda^2}{n}$ whenever $\lambda / n < 0.68$.
3. **Finite Rademacher linear and quadratic sub-Gaussian MGF bounds**: the exact $2^n$-sign average
   bounds $\mathbb{E}_\sigma[\exp(\frac{\lambda}{n} \sum_i \sigma_i d_i)] \le
   \exp(\frac{\lambda^2}{2n})$ and
   $\mathbb{E}_\sigma[\exp(\frac{2n-1}{4}(\frac{1}{n} \sum_i \sigma_i d_i)^2)] \le \sqrt{2n}$ for
   $|d_i| \le 1$, proved via hyperbolic-cosine factorization and Gaussian Hubbard–Stratonovich
   linearization.

## Main declarations

* `Papers.arxiv_2402_03254.empiricalLabelDist`: empirical class distribution of
  `y : Fin n → Fin K`.
* `Papers.arxiv_2402_03254.empiricalLabelL1`: $L^1$ distance between two empirical label vectors.
* `Papers.arxiv_2402_03254.exists_label_matching_perms`: existence of permutations `f, g` of
  `Fin n` with `i < T ↔ y (f i) = y' (g i)` and `T = n - (n / 2) * empiricalLabelL1 y y'`.
* `Papers.arxiv_2402_03254.exp_sub_one_sub_le` and
  `Papers.arxiv_2402_03254.avg_exp_sub_one_le`: numerical exponential and hyperbolic-cosine bounds
  on `(-∞, 1.36)` and `(-1.36, 1.36)`.
* `Papers.arxiv_2402_03254.integral_exp_empiricalLabelL1_le` and
  `Papers.arxiv_2402_03254.log_integral_exp_empiricalLabelL1_le`: Devroye Poissonization MGF and
  cumulant-generating bounds for empirical $L^1$ distance.
* `Papers.arxiv_2402_03254.rademacher_exp_sum_le` and
  `Papers.arxiv_2402_03254.rademacher_exp_sq_sum_le_sqrt_two_mul`: linear and quadratic MGF bounds
  for bounded Rademacher averages.

## Source correspondence

* Label-matching permutations and representation-learning coupling: `\label{pr:RepresentationExp}`
  (`main.tex`, lines 1109–1126).
* Empirical $L^1$ exponential moment lemma and Devroye Poissonization proof:
  `\label{lem:L1Empiric}` (`main.tex`, lines 1139–1143) and `\label{pr:L1Empiric}` (`main.tex`,
  lines 1277–1307).
* Symmetrized Rademacher linear and quadratic MGF bounds: `\label{pr:labelExpI}` (`main.tex`,
  lines 907–916) and `\label{pr:labelTailLossy}` (`main.tex`, lines 1189–1200).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Papers.arxiv_2402_03254

/-! ### Empirical label distributions and $L^1$ distance -/

/-- Empirical probability mass of class `k` in a finite label sample `y : Fin n → Fin K`. -/
def empiricalLabelDist {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if y i = k then (1 : ℝ) else 0

/-- Defining formula for `empiricalLabelDist`. -/
theorem empiricalLabelDist_def {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) :
    empiricalLabelDist y k = (n : ℝ)⁻¹ * ∑ i : Fin n, if y i = k then (1 : ℝ) else 0 := by rfl

/-- Expresses `empiricalLabelDist y k` as `(n : ℝ)⁻¹` times the class-`k` fiber count. -/
theorem empiricalLabelDist_eq_inv_mul_card {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) :
    empiricalLabelDist y k = (n : ℝ)⁻¹ * (#{i : Fin n | y i = k} : ℝ) := by
  simp [empiricalLabelDist]

/-- Multiplying `empiricalLabelDist y k` by `n` recovers the exact class-`k` count for every `n`. -/
theorem mul_empiricalLabelDist_eq_card {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) :
    (n : ℝ) * empiricalLabelDist y k = (#{i : Fin n | y i = k} : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalLabelDist]
  · rw [empiricalLabelDist_eq_inv_mul_card, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- Every coordinate of `empiricalLabelDist` is nonnegative. -/
theorem empiricalLabelDist_nonneg {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) :
    0 ≤ empiricalLabelDist y k := by
  rw [empiricalLabelDist_eq_inv_mul_card]; positivity

/-- Every coordinate of `empiricalLabelDist` is at most `1`. -/
theorem empiricalLabelDist_le_one {n K : ℕ} (y : Fin n → Fin K) (k : Fin K) :
    empiricalLabelDist y k ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalLabelDist]
  · rw [empiricalLabelDist_eq_inv_mul_card]
    have hcard : (#{i : Fin n | y i = k} : ℝ) ≤ (n : ℝ) :=
      mod_cast (card_le_univ ({i : Fin n | y i = k})).trans_eq (Fintype.card_fin n)
    exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn))

private theorem sum_card_fiber_eq {n K : ℕ} (y : Fin n → Fin K) :
    (∑ k : Fin K, #{i : Fin n | y i = k}) = n := by
  simpa using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin K)))
    (f := y) (fun i _ ↦ Finset.mem_univ (y i))).symm

/-- For `0 < n`, the empirical class masses sum to `1` across `Fin K`. -/
theorem sum_empiricalLabelDist {n K : ℕ} (hn : 0 < n) (y : Fin n → Fin K) :
    ∑ k : Fin K, empiricalLabelDist y k = 1 := by
  simp_rw [empiricalLabelDist_eq_inv_mul_card, ← Finset.mul_sum, ← Nat.cast_sum, sum_card_fiber_eq]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- Reindexing a sample by a permutation of `Fin n` preserves `empiricalLabelDist`. -/
@[simp]
theorem empiricalLabelDist_comp_perm {n K : ℕ} (y : Fin n → Fin K) (σ : Equiv.Perm (Fin n))
    (k : Fin K) : empiricalLabelDist (y ∘ σ) k = empiricalLabelDist y k :=
  congrArg ((n : ℝ)⁻¹ * ·) (Equiv.sum_comp σ fun i ↦ if y i = k then (1 : ℝ) else 0)

/-- Coordinate evaluation of `empiricalLabelDist` is measurable. -/
@[fun_prop]
theorem measurable_empiricalLabelDist {n K : ℕ} (k : Fin K) :
    Measurable fun y : Fin n → Fin K ↦ empiricalLabelDist y k := measurable_of_finite _

/-- The $L^1$ distance $\sum_{k=1}^K |\hat{p}_y(k) - \hat{p}_{y'}(k)|$ between two empirical label
distributions. -/
def empiricalLabelL1 {n K : ℕ} (y y' : Fin n → Fin K) : ℝ :=
  ∑ k : Fin K, |empiricalLabelDist y k - empiricalLabelDist y' k|

/-- Defining formula for `empiricalLabelL1`. -/
theorem empiricalLabelL1_def {n K : ℕ} (y y' : Fin n → Fin K) :
    empiricalLabelL1 y y' = ∑ k : Fin K, |empiricalLabelDist y k - empiricalLabelDist y' k| := by
  rfl

/-- The empirical $L^1$ distance from a label vector to itself vanishes. -/
@[simp]
theorem empiricalLabelL1_self {n K : ℕ} (y : Fin n → Fin K) : empiricalLabelL1 y y = 0 := by
  simp [empiricalLabelL1]

/-- Symmetry of `empiricalLabelL1`. -/
theorem empiricalLabelL1_comm {n K : ℕ} (y y' : Fin n → Fin K) :
    empiricalLabelL1 y y' = empiricalLabelL1 y' y :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Nonnegativity of `empiricalLabelL1`. -/
theorem empiricalLabelL1_nonneg {n K : ℕ} (y y' : Fin n → Fin K) : 0 ≤ empiricalLabelL1 y y' :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `empiricalLabelL1`. -/
theorem empiricalLabelL1_triangle {n K : ℕ} (y y' y'' : Fin n → Fin K) :
    empiricalLabelL1 y y'' ≤ empiricalLabelL1 y y' + empiricalLabelL1 y' y'' := by
  unfold empiricalLabelL1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _

/-- Scaling `empiricalLabelL1 y y'` by `n` gives the $L^1$ difference of class-count vectors. -/
theorem mul_empiricalLabelL1_eq_sum_abs_count {n K : ℕ} (y y' : Fin n → Fin K) :
    (n : ℝ) * empiricalLabelL1 y y' =
      ∑ k : Fin K, |(#{i : Fin n | y i = k} : ℝ) - (#{i : Fin n | y' i = k} : ℝ)| := by
  unfold empiricalLabelL1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← abs_of_nonneg hn, ← abs_mul, mul_sub, mul_empiricalLabelDist_eq_card,
    mul_empiricalLabelDist_eq_card]

/-- The empirical $L^1$ distance between any two label vectors is at most `2`. -/
theorem empiricalLabelL1_le_two {n K : ℕ} (y y' : Fin n → Fin K) :
    empiricalLabelL1 y y' ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalLabelL1, empiricalLabelDist]
  · calc
      empiricalLabelL1 y y'
        ≤ ∑ k : Fin K, (empiricalLabelDist y k + empiricalLabelDist y' k) :=
          Finset.sum_le_sum fun k _ ↦ (abs_sub _ _).trans (by
            rw [abs_of_nonneg (empiricalLabelDist_nonneg y k),
              abs_of_nonneg (empiricalLabelDist_nonneg y' k)])
      _ = (∑ k : Fin K, empiricalLabelDist y k) + ∑ k : Fin K, empiricalLabelDist y' k :=
          Finset.sum_add_distrib
      _ = 2 := by rw [sum_empiricalLabelDist hn, sum_empiricalLabelDist hn]; norm_num

/-- Independent index permutations on the two samples leave `empiricalLabelL1` invariant. -/
@[simp]
theorem empiricalLabelL1_comp_perm {n K : ℕ} (y y' : Fin n → Fin K) (f g : Equiv.Perm (Fin n)) :
    empiricalLabelL1 (y ∘ f) (y' ∘ g) = empiricalLabelL1 y y' := by simp [empiricalLabelL1]

/-- Joint measurability of `empiricalLabelL1` on product sample space. -/
@[fun_prop]
theorem measurable_empiricalLabelL1 {n K : ℕ} :
    Measurable fun yy' : (Fin n → Fin K) × (Fin n → Fin K) ↦ empiricalLabelL1 yy'.1 yy'.2 :=
  measurable_of_finite _

/-- Every exponential moment of `empiricalLabelL1` is integrable under any finite measure on pairs
of finite label vectors. -/
theorem integrable_exp_mul_empiricalLabelL1 {n K : ℕ} (lam : ℝ)
    (μ : Measure ((Fin n → Fin K) × (Fin n → Fin K))) [IsFiniteMeasure μ] :
    Integrable (fun yy' ↦ Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2)) μ := Integrable.of_finite

/-! ### Label-matching coupling permutations -/

private theorem two_mul_min_eq_add_sub_abs (a b : ℝ) : 2 * min a b = a + b - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem pairwiseDisjoint_subfiber {n K : ℕ} (y : Fin n → Fin K)
    (S : Fin K → Finset (Fin n)) (hS : ∀ k, S k ⊆ Finset.univ.filter (fun i ↦ y i = k)) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) S := by
  intro k₁ _ k₂ _ hk
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hk ?_
  exact (Finset.mem_filter.mp (hS k₁ hi₁)).2.symm.trans (Finset.mem_filter.mp (hS k₂ hi₂)).2

private def biUnionFiberEquiv {n K : ℕ} (y : Fin n → Fin K) (S : Fin K → Finset (Fin n))
    (hS : ∀ k, S k ⊆ Finset.univ.filter (fun i ↦ y i = k)) (k : Fin K) :
    {u : Finset.univ.biUnion S // y u.1 = k} ≃ S k where
  toFun u := ⟨u.1.1, by
    rcases Finset.mem_biUnion.mp u.1.2 with ⟨k', _, hk'⟩
    exact ((Finset.mem_filter.mp (hS k' hk')).2.symm.trans u.2) ▸ hk'⟩
  invFun a := ⟨⟨a.1, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, a.2⟩⟩,
    (Finset.mem_filter.mp (hS k a.2)).2⟩
  left_inv u := by ext; rfl
  right_inv a := by ext; rfl

/-- Maximal label-matching coupling of two finite label sequences: there exist permutations
`f g : Equiv.Perm (Fin n)` and a threshold `T ≤ n` with
`T = n - (n / 2) * empiricalLabelL1 y y'` such that `y (f i)` and `y' (g i)` agree on the first `T`
indices and disagree on all remaining `n - T` indices. -/
theorem exists_label_matching_perms {n K : ℕ} (y y' : Fin n → Fin K) :
    ∃ (f g : Equiv.Perm (Fin n)) (T : ℕ),
      T ≤ n ∧
      (T : ℝ) = (n : ℝ) - ((n : ℝ) / 2) * empiricalLabelL1 y y' ∧
      ((n - T : ℕ) : ℝ) = ((n : ℝ) / 2) * empiricalLabelL1 y y' ∧
      ∀ i : Fin n, i.1 < T ↔ y (f i) = y' (g i) := by
  classical
  let A : Fin K → Finset (Fin n) := fun k ↦ {i : Fin n | y i = k}
  let B : Fin K → Finset (Fin n) := fun k ↦ {i : Fin n | y' i = k}
  let m : Fin K → ℕ := fun k ↦ min #(A k) #(B k)
  choose A₀ hA₀_sub hA₀_card using fun k ↦
    Finset.exists_subset_card_eq (Nat.min_le_left #(A k) #(B k))
  choose B₀ hB₀_sub hB₀_card using fun k ↦
    Finset.exists_subset_card_eq (Nat.min_le_right #(A k) #(B k))
  let U : Finset (Fin n) := Finset.univ.biUnion A₀
  let V : Finset (Fin n) := Finset.univ.biUnion B₀
  let T : ℕ := ∑ k : Fin K, m k
  have hU_card : #U = T := (Finset.card_biUnion (pairwiseDisjoint_subfiber y A₀ hA₀_sub)).trans
    (Finset.sum_congr rfl fun k _ ↦ hA₀_card k)
  have hV_card : #V = T := (Finset.card_biUnion (pairwiseDisjoint_subfiber y' B₀ hB₀_sub)).trans
    (Finset.sum_congr rfl fun k _ ↦ hB₀_card k)
  have hTn : T ≤ n := hU_card ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  have hfiber_card : ∀ k : Fin K,
      Fintype.card {u : U // y u.1 = k} = Fintype.card {v : V // y' v.1 = k} := fun k ↦ by
    rw [Fintype.card_congr (biUnionFiberEquiv y A₀ hA₀_sub k),
      Fintype.card_congr (biUnionFiberEquiv y' B₀ hB₀_sub k),
      Fintype.card_coe, Fintype.card_coe, hA₀_card, hB₀_card]
  let ek : ∀ k : Fin K, {u : U // y u.1 = k} ≃ {v : V // y' v.1 = k} :=
    fun k ↦ Fintype.equivOfCardEq (hfiber_card k)
  let e₁ : U ≃ V := (Equiv.sigmaFiberEquiv fun u : U ↦ y u.1).symm.trans
    ((Equiv.sigmaCongrRight ek).trans (Equiv.sigmaFiberEquiv fun v : V ↦ y' v.1))
  have he₁ : ∀ u : U, y u.1 = y' (e₁ u).1 := fun u ↦ ((ek (y u.1)) ⟨u, rfl⟩).2.symm
  let e₂ : {i : Fin n // i ∉ U} ≃ {i : Fin n // i ∉ V} := Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hU_card, hV_card]
  have he₂ : ∀ u : {i : Fin n // i ∉ U}, y u.1 ≠ y' (e₂ u).1 := by
    intro u heq
    let k := y u.1
    have hgt₁ : #(B k) < #(A k) := by
      by_contra hle; push Not at hle
      have hA_eq := Finset.eq_of_subset_of_card_le (hA₀_sub k)
        ((hA₀_card k).trans (Nat.min_eq_left hle)).ge
      exact u.2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        hA_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    have hgt₂ : #(A k) < #(B k) := by
      by_contra hle; push Not at hle
      have hB_eq := Finset.eq_of_subset_of_card_le (hB₀_sub k)
        ((hB₀_card k).trans (Nat.min_eq_right hle)).ge
      exact (e₂ u).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        hB_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩)
    omega
  have hprefix_card : Fintype.card {i : Fin n // i.1 < T} = T :=
    (Fintype.card_congr
      { toFun := fun i ↦ (⟨i.1.1, i.2⟩ : Fin T)
        invFun := fun j ↦ ⟨⟨j.1, j.2.trans_le hTn⟩, j.2⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun j ↦ by ext; rfl }).trans (Fintype.card_fin T)
  let α₁ : {i : Fin n // i.1 < T} ≃ U :=
    Fintype.equivOfCardEq (by rw [hprefix_card, Fintype.card_coe, hU_card])
  let α₂ : {i : Fin n // ¬i.1 < T} ≃ {i : Fin n // i ∉ U} := Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
      hprefix_card, Fintype.card_coe, hU_card]
  let f : Equiv.Perm (Fin n) := (Equiv.sumCompl fun i : Fin n ↦ i.1 < T).symm.trans
    ((α₁.sumCongr α₂).trans (Equiv.sumCompl (· ∈ U)))
  let g : Equiv.Perm (Fin n) := (Equiv.sumCompl fun i : Fin n ↦ i.1 < T).symm.trans
    (((α₁.trans e₁).sumCongr (α₂.trans e₂)).trans (Equiv.sumCompl (· ∈ V)))
  have htwo_T : 2 * (T : ℝ) = 2 * (n : ℝ) - (n : ℝ) * empiricalLabelL1 y y' := by
    calc
      2 * (T : ℝ) = ∑ k : Fin K, 2 * min (#(A k) : ℝ) (#(B k) : ℝ) := by
        simp [T, m, Finset.mul_sum]
      _ = ∑ k : Fin K, ((#(A k) : ℝ) + (#(B k) : ℝ) - |(#(A k) : ℝ) - (#(B k) : ℝ)|) :=
        Finset.sum_congr rfl fun _ _ ↦ two_mul_min_eq_add_sub_abs _ _
      _ = (∑ k : Fin K, (#(A k) : ℝ)) + (∑ k : Fin K, (#(B k) : ℝ)) -
            ∑ k : Fin K, |(#(A k) : ℝ) - (#(B k) : ℝ)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * (n : ℝ) - (n : ℝ) * empiricalLabelL1 y y' := by
        have hsumA : (∑ k : Fin K, (#(A k) : ℝ)) = (n : ℝ) := mod_cast sum_card_fiber_eq y
        have hsumB : (∑ k : Fin K, (#(B k) : ℝ)) = (n : ℝ) := mod_cast sum_card_fiber_eq y'
        rw [hsumA, hsumB, mul_empiricalLabelL1_eq_sum_abs_count]; ring
  refine ⟨f, g, T, hTn, by linarith, by rw [Nat.cast_sub hTn]; linarith, fun i ↦ ?_⟩
  by_cases hi : i.1 < T
  · simp [hi, f, g, he₁ (α₁ ⟨i, hi⟩)]
  · simp [hi, f, g, he₂ (α₂ ⟨i, hi⟩)]

/-! ### Numerical exponential and hyperbolic-cosine bounds -/

private theorem real_exp_upper_taylor {x : ℝ} {n : ℕ} (hx : |x| / (n + 1 : ℝ) ≤ 1 / 2) :
    Real.exp x ≤
      (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) + |x| ^ n / (n.factorial : ℝ) * 2 := by
  have hxc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by simpa [Complex.norm_real] using hx
  have h := Complex.exp_bound' hxc
  have hcast : ((Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) =
      Complex.exp x - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp]; push_cast; rfl
  have habs : |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ n / (n.factorial : ℝ) * 2 := by
    simpa only [← hcast, Complex.norm_real, Real.norm_eq_abs] using h
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp habs).1

/-- Quadratic upper bound `exp x - 1 - x ≤ x ^ 2 / (6 / 5)` valid for all `x ≤ 136 / 100`. -/
theorem exp_sub_one_sub_le_of_le {x : ℝ} (hx : x ≤ 136 / 100) :
    Real.exp x - 1 - x ≤ x ^ 2 / (6 / 5) := by
  rcases le_or_gt x (-1) with hx_neg1 | hx_gt_neg1
  · have hexp_le : Real.exp x ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr hx_neg1).trans <| (Real.exp_neg 1).trans_le <| by
        rw [one_div]; exact inv_anti₀ zero_lt_two Real.exp_one_gt_two.le
    nlinarith [sq_nonneg (x + 3 / 5)]
  · rcases le_or_gt x 0 with hx_nonpos | hx_pos
    · have habs : |x| = -x := abs_of_nonpos hx_nonpos
      have hupper := real_exp_upper_taylor (x := x) (n := 3) (by rw [habs]; norm_num; linarith)
      rw [habs] at hupper
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at hupper
      norm_num at hupper
      nlinarith [sq_nonneg x]
    · have hx0 : 0 ≤ x := hx_pos.le
      have habs : |x| = x := abs_of_nonneg hx0
      have hupper := real_exp_upper_taylor (x := x) (n := 7) (by rw [habs]; norm_num; linarith)
      rw [habs] at hupper
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at hupper
      norm_num at hupper
      have hpoly :
          1 / 2 + x / 6 + x ^ 2 / 24 + x ^ 3 / 120 + x ^ 4 / 720 + x ^ 5 / 2520 ≤ 5 / 6 := by
        calc 1 / 2 + x / 6 + x ^ 2 / 24 + x ^ 3 / 120 + x ^ 4 / 720 + x ^ 5 / 2520
          _ ≤ (1 : ℝ) / 2 + ((136 : ℝ) / 100) / 6 + ((136 : ℝ) / 100) ^ 2 / 24 +
                ((136 : ℝ) / 100) ^ 3 / 120 + ((136 : ℝ) / 100) ^ 4 / 720 +
                ((136 : ℝ) / 100) ^ 5 / 2520 := by gcongr
          _ ≤ 5 / 6 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg x)]

/-- Quadratic upper bound `exp x - 1 - x ≤ x ^ 2 / (6 / 5)` for `x < 136 / 100`. -/
theorem exp_sub_one_sub_le {x : ℝ} (hx : x < 136 / 100) :
    Real.exp x - 1 - x ≤ x ^ 2 / (6 / 5) := exp_sub_one_sub_le_of_le hx.le

/-- Symmetric hyperbolic-cosine upper bound `(exp x + exp (-x)) / 2 - 1 ≤ (7 / 12) * x ^ 2` valid
for all `|x| ≤ 136 / 100`. -/
theorem avg_exp_sub_one_le_of_abs_le {x : ℝ} (hx : |x| ≤ 136 / 100) :
    (Real.exp x + Real.exp (-x)) / 2 - 1 ≤ (7 / 12 : ℝ) * x ^ 2 := by
  have hu₁ := real_exp_upper_taylor (x := x) (n := 8) (by norm_num; linarith)
  have hu₂ := real_exp_upper_taylor (x := -x) (n := 8) (by rw [abs_neg]; norm_num; linarith)
  have habs8 : |x| ^ 8 = x ^ 8 := by
    calc |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
      _ = x ^ 8 := by rw [sq_abs]; ring
  rw [abs_neg, habs8] at hu₂
  rw [habs8] at hu₁
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at hu₁ hu₂
  norm_num at hu₁ hu₂
  have hx2 : x ^ 2 ≤ (136 / 100) ^ 2 := sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hpoly : 1 / 2 + x ^ 2 / 24 + (x ^ 2) ^ 2 / 720 + (x ^ 2) ^ 3 / 20160 ≤ 7 / 12 := by
    calc 1 / 2 + x ^ 2 / 24 + (x ^ 2) ^ 2 / 720 + (x ^ 2) ^ 3 / 20160
      _ ≤ (1 : ℝ) / 2 + ((136 : ℝ) / 100) ^ 2 / 24 + (((136 : ℝ) / 100) ^ 2) ^ 2 / 720 +
            (((136 : ℝ) / 100) ^ 2) ^ 3 / 20160 := by gcongr
      _ ≤ 7 / 12 := by norm_num
  linarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg x)]

/-- Symmetric hyperbolic-cosine upper bound `(exp x + exp (-x)) / 2 - 1 ≤ (7 / 12) * x ^ 2` for
`|x| < 136 / 100`. -/
theorem avg_exp_sub_one_le {x : ℝ} (hx : |x| < 136 / 100) :
    (Real.exp x + Real.exp (-x)) / 2 - 1 ≤ (7 / 12 : ℝ) * x ^ 2 :=
  avg_exp_sub_one_le_of_abs_le hx.le

/-! ### Boolean-cube product expansion and Devroye Poissonization -/

private theorem sum_bool_fun_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    (∑ j : ι → Bool, ∏ i : ι, if j i then a i else b i) = ∏ i : ι, (a i + b i) := by
  rw [← Fintype.prod_sum (fun (i : ι) (x : Bool) ↦ if x then a i else b i)]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.sum_bool _

private theorem sum_prefix_filter_card {K : ℕ} (m : ℕ) (y : ℕ → Fin K) :
    (∑ k : Fin K, ((Finset.range m).filter fun j ↦ y j = k).card) = m := by
  simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.range m)
    (t := (Finset.univ : Finset (Fin K))) (f := y) (fun j _ ↦ Finset.mem_univ (y j))).symm

private theorem sum_abs_prefix_count_sub_of_le {K : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (y : ℕ → Fin K) :
    (∑ k : Fin K, |(((Finset.range m₂).filter fun j ↦ y j = k).card : ℝ) -
      (((Finset.range m₁).filter fun j ↦ y j = k).card : ℝ)|) = (m₂ : ℝ) - (m₁ : ℝ) := by
  have hterm : ∀ k : Fin K,
      |(((Finset.range m₂).filter fun j ↦ y j = k).card : ℝ) -
        (((Finset.range m₁).filter fun j ↦ y j = k).card : ℝ)| =
        (((Finset.range m₂).filter fun j ↦ y j = k).card : ℝ) -
          (((Finset.range m₁).filter fun j ↦ y j = k).card : ℝ) := fun k ↦
    abs_of_nonneg <| sub_nonneg.mpr <| mod_cast
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_prefix_filter_card,
    sum_prefix_filter_card]

private theorem sum_abs_prefix_count_sub_eq_abs {K : ℕ} (n N : ℕ) (y : ℕ → Fin K) :
    (∑ k : Fin K, |(((Finset.range n).filter fun j ↦ y j = k).card : ℝ) -
      (((Finset.range N).filter fun j ↦ y j = k).card : ℝ)|) = |(N : ℝ) - (n : ℝ)| := by
  rcases le_total n N with h | h
  · simp_rw [abs_sub_comm (((Finset.range n).filter _).card : ℝ)]
    rw [sum_abs_prefix_count_sub_of_le h y, abs_of_nonneg (sub_nonneg.mpr (mod_cast h))]
  · rw [sum_abs_prefix_count_sub_of_le h y, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (mod_cast h))]

private theorem integrable_exp_centered_poissonMeasure (n : ℕ) (s : ℝ) :
    Integrable (fun m : ℕ ↦ Real.exp (s * ((m : ℝ) - (n : ℝ)))) (poissonMeasure (n : ℝ≥0)) := by
  have h := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure (n : ℝ≥0) s
  have hnat : Integrable (fun m : ℕ ↦ Real.exp (s * (m : ℝ))) (poissonMeasure (n : ℝ≥0)) := by
    simpa only [Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).mp h
  convert hnat.const_mul (Real.exp (-(s * (n : ℝ)))) using 1
  ext m; rw [← Real.exp_add]; ring_nf

private theorem integral_exp_centered_poissonMeasure (n : ℕ) (s : ℝ) :
    (∫ m : ℕ, Real.exp (s * ((m : ℝ) - (n : ℝ))) ∂poissonMeasure (n : ℝ≥0)) =
      Real.exp ((n : ℝ) * (Real.exp s - 1 - s)) := by
  have heq : (fun m : ℕ ↦ Real.exp (s * ((m : ℝ) - (n : ℝ)))) =
      fun m : ℕ ↦ Real.exp (-(s * (n : ℝ))) * Real.exp (s * (m : ℝ)) := by
    ext m; rw [← Real.exp_add]; ring_nf
  rw [heq, integral_const_mul]
  have hmgf : (∫ m : ℕ, Real.exp (s * (m : ℝ)) ∂poissonMeasure (n : ℝ≥0)) =
      Real.exp ((n : ℝ) * (Real.exp s - 1)) := by
    simpa [mgf] using (TauCeti.Probability.pgf_exp id (poissonMeasure (n : ℝ≥0)) s).symm.trans
      (TauCeti.Probability.pgf_poissonMeasure (n : ℝ≥0) (Real.exp s))
  rw [hmgf, ← Real.exp_add]; ring_nf

private theorem integral_sum_exp_centered_poissonMeasure_le (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 136 / 100) :
    (∫ m : ℕ, (Real.exp (t * ((m : ℝ) - (n : ℝ))) + Real.exp (-t * ((m : ℝ) - (n : ℝ))))
      ∂poissonMeasure (n : ℝ≥0)) ≤ 2 * Real.exp ((n : ℝ) * (t ^ 2 / (6 / 5))) := by
  rw [integral_add (integrable_exp_centered_poissonMeasure n t)
    (integrable_exp_centered_poissonMeasure n (-t)),
    integral_exp_centered_poissonMeasure, integral_exp_centered_poissonMeasure]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₂ : Real.exp (-t) - 1 - (-t) ≤ t ^ 2 / (6 / 5) := by
    simpa only [neg_sq] using exp_sub_one_sub_le_of_le (x := -t) (by linarith)
  have he₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_of_le ht) hn)
  have he₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ hn)
  linarith

private theorem prod_add_exp_sub_eq_sum_bool {K : ℕ} (t : ℝ) (u v : Fin K → ℕ) :
    (∏ k : Fin K,
        (Real.exp (t * ((u k : ℝ) - (v k : ℝ))) + Real.exp (-t * ((u k : ℝ) - (v k : ℝ))))) =
      ∑ σ : Fin K → Bool,
        Real.exp (1 * ∑ k : Fin K, (if σ k then t else -t) * (u k : ℝ)) *
          Real.exp ((-1 : ℝ) * ∑ k : Fin K, (if σ k then t else -t) * (v k : ℝ)) := by
  rw [← sum_bool_fun_prod]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases σ k <;> simp <;> ring_nf

private theorem integrable_prod_add_exp_sub_pi_poissonMeasure {K : ℕ} (r : Fin K → ℝ≥0) (t : ℝ) :
    Integrable (fun uv : (Fin K → ℕ) × (Fin K → ℕ) ↦ ∏ k : Fin K,
      (Real.exp (t * ((uv.1 k : ℝ) - (uv.2 k : ℝ))) +
        Real.exp (-t * ((uv.1 k : ℝ) - (uv.2 k : ℝ)))))
      ((Measure.pi fun k ↦ poissonMeasure (r k)).prod
        (Measure.pi fun k ↦ poissonMeasure (r k))) := by
  simp_rw [prod_add_exp_sub_eq_sum_bool]
  exact integrable_finsetSum _ fun σ _ ↦
    (TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure r
      (fun k ↦ if σ k then t else -t) 1).mul_prod
    (TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure r
      (fun k ↦ if σ k then t else -t) (-1))

private theorem integral_prod_add_exp_sub_pi_poissonMeasure {K : ℕ} (n : ℕ)
    (q : Convexity.StdSimplex ℝ≥0 (Fin K)) (t : ℝ) :
    (∫ uv : (Fin K → ℕ) × (Fin K → ℕ), (∏ k : Fin K,
      (Real.exp (t * ((uv.1 k : ℝ) - (uv.2 k : ℝ))) +
        Real.exp (-t * ((uv.1 k : ℝ) - (uv.2 k : ℝ)))))
      ∂((Measure.pi fun k ↦ poissonMeasure ((n : ℝ≥0) * q.weights k)).prod
        (Measure.pi fun k ↦ poissonMeasure ((n : ℝ≥0) * q.weights k)))) =
      (2 : ℝ) ^ K * Real.exp (2 * (n : ℝ) * ((Real.exp t + Real.exp (-t)) / 2 - 1)) := by
  let r : Fin K → ℝ≥0 := fun k ↦ (n : ℝ≥0) * q.weights k
  let ν : Measure (Fin K → ℕ) := Measure.pi fun k ↦ poissonMeasure (r k)
  change (∫ uv, _ ∂(ν.prod ν)) = _
  simp_rw [prod_add_exp_sub_eq_sum_bool]
  rw [integral_finsetSum _ fun σ _ ↦
    (TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure r
      (fun k ↦ if σ k then t else -t) 1).mul_prod
    (TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure r
      (fun k ↦ if σ k then t else -t) (-1))]
  have hterm : ∀ σ : Fin K → Bool,
      (∫ uv : (Fin K → ℕ) × (Fin K → ℕ),
          Real.exp (1 * ∑ k : Fin K, (if σ k then t else -t) * (uv.1 k : ℝ)) *
            Real.exp ((-1 : ℝ) * ∑ k : Fin K, (if σ k then t else -t) * (uv.2 k : ℝ))
          ∂(ν.prod ν)) =
        Real.exp (2 * (n : ℝ) * ((Real.exp t + Real.exp (-t)) / 2 - 1)) := by
    intro σ
    rw [integral_prod_mul (μ := ν) (ν := ν)
      (fun u : Fin K → ℕ ↦ Real.exp (1 * ∑ k : Fin K, (if σ k then t else -t) * (u k : ℝ)))
      (fun v : Fin K → ℕ ↦ Real.exp ((-1 : ℝ) * ∑ k : Fin K, (if σ k then t else -t) * (v k : ℝ)))]
    change mgf (fun u : Fin K → ℕ ↦ ∑ k, (if σ k then t else -t) * (u k : ℝ)) ν 1 *
        mgf (fun v : Fin K → ℕ ↦ ∑ k, (if σ k then t else -t) * (v k : ℝ)) ν (-1) = _
    rw [TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure,
      TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure, ← Real.exp_add,
      ← Finset.sum_add_distrib]
    congr 1
    have hcoord : ∀ k : Fin K,
        (r k : ℝ) * (Real.exp (1 * if σ k then t else -t) - 1) +
            (r k : ℝ) * (Real.exp (-1 * if σ k then t else -t) - 1) =
          (r k : ℝ) * (Real.exp t + Real.exp (-t) - 2) := fun k ↦ by cases σ k <;> simp <;> ring
    simp_rw [hcoord, ← Finset.sum_mul]
    have hsum_r : ∑ k : Fin K, (r k : ℝ) = (n : ℝ) := by
      simpa [r, NNReal.coe_mul] using q.sum_mul_coe_weights (n : ℝ≥0)
    rw [hsum_r]; ring
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; rfl

private theorem mul_le_am_gm_scaled {f g u v A B : ℝ}
    (hfu : f ^ 2 ≤ u) (hgv : g ^ 2 ≤ v) (hA : 0 < A) (hB : 0 < B) :
    f * g ≤ (A * B) * (u / (2 * A ^ 2) + v / (2 * B ^ 2)) := by
  have hsq : 2 * (f / A) * (g / B) ≤ (f / A) ^ 2 + (g / B) ^ 2 := by
    nlinarith [sq_nonneg (f / A - g / B)]
  have h₁ : (f / A) ^ 2 ≤ u / A ^ 2 := div_pow f A 2 ▸ div_le_div_of_nonneg_right hfu (sq_nonneg A)
  have h₂ : (g / B) ^ 2 ≤ v / B ^ 2 := div_pow g B 2 ▸ div_le_div_of_nonneg_right hgv (sq_nonneg B)
  have h3 : (f / A) * (g / B) ≤ u / (2 * A ^ 2) + v / (2 * B ^ 2) := by
    have : (u / A ^ 2 + v / B ^ 2) / 2 = u / (2 * A ^ 2) + v / (2 * B ^ 2) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left h3 (mul_pos hA hB).le
  have hAB : (A * B) * ((f / A) * (g / B)) = f * g := by field_simp
  linarith

/-- Devroye Poissonization exponential moment bound for the empirical $L^1$ distance between two
independent i.i.d. samples of size `n` from any probability distribution `p` on `Fin K`: for
`lam / n < 68 / 100`, the moment generating function at `lam` is at most
`exp (((K : ℝ) + 2) / 2 + 6 * lam ^ 2 / n)`. -/
theorem integral_exp_empiricalLabelL1_le {n K : ℕ} (hn : 0 < n)
    (p : Measure (Fin K)) [IsProbabilityMeasure p] {lam : ℝ}
    (hlam : lam / (n : ℝ) < 68 / 100) :
    (∫ yy' : (Fin n → Fin K) × (Fin n → Fin K),
        Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2)
        ∂((Measure.pi fun _ : Fin n ↦ p).prod (Measure.pi fun _ : Fin n ↦ p))) ≤
      Real.exp (((K : ℝ) + 2) / 2 + 6 * lam ^ 2 / (n : ℝ)) := by
  let μn : Measure (Fin n → Fin K) := Measure.pi fun _ : Fin n ↦ p
  rcases le_or_gt lam 0 with hlam0 | hlam_pos
  · calc
      (∫ yy', Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2) ∂(μn.prod μn))
        ≤ ∫ _, (1 : ℝ) ∂(μn.prod μn) := integral_mono Integrable.of_finite (integrable_const 1)
          fun _ ↦ Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hlam0 (empiricalLabelL1_nonneg _ _))
      _ = Real.exp 0 := by simp [μn]
      _ ≤ Real.exp (((K : ℝ) + 2) / 2 + 6 * lam ^ 2 / (n : ℝ)) :=
          Real.exp_le_exp.mpr (by positivity)
  · obtain ⟨q, hq⟩ := Measure.exists_categoricalMeasure_eq p
    let r0 : ℝ≥0 := (n : ℝ≥0)
    let μInf : Measure (ℕ → Fin K) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
    let ΩZ := ℕ × (ℕ → Fin K)
    let μZ : Measure ΩZ := (poissonMeasure r0).prod μInf
    let P : Measure (ΩZ × ΩZ) := μZ.prod μZ
    let pref : ΩZ → (Fin n → Fin K) := fun z i ↦ z.2 i.1
    let U : ΩZ → Fin K → ℕ := fun z k ↦ ((Finset.range n).filter fun j ↦ z.2 j = k).card
    let V : ΩZ → Fin K → ℕ := fun z k ↦ ((Finset.range z.1).filter fun j ↦ z.2 j = k).card
    have hpref_meas : Measurable pref :=
      Measurable.of_eval fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_snd
    have hV_meas : Measurable V :=
      Measurable.of_eval fun k : Fin K ↦ measurable_from_prod_countable_right fun m : ℕ ↦ by
        change Measurable fun y : ℕ → Fin K ↦ ((Finset.range m).filter fun j ↦ y j = k).card
        simp_rw [Finset.card_filter]
        exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
          ((measurableSet_singleton k).preimage (measurable_pi_apply j))
          measurable_const measurable_const
    have hmap_pref_prod : P.map (Prod.map pref pref) = μn.prod μn := by
      have hmap_pref : μZ.map pref = μn := by
        have hsnd : μZ.map Prod.snd = μInf := Measure.snd_prod
        have hcomp : pref = (fun y : ℕ → Fin K ↦ fun i : Fin n ↦ y i.1) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1)
          measurable_snd, hsnd]
        simp only [μInf, μn, ← hq]
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
      rw [← Measure.map_prod_map μZ μZ hpref_meas hpref_meas, hmap_pref]
    let ν : Measure (Fin K → ℕ) := Measure.pi fun k ↦ poissonMeasure (r0 * q.weights k)
    have hmap_V_prod : P.map (Prod.map V V) = ν.prod ν := by
      rw [← Measure.map_prod_map μZ μZ hV_meas hV_meas,
        TauCeti.Probability.map_card_filter_prod_poissonMeasure r0 q]
    have hint_eq : (∫ yy', Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2) ∂(μn.prod μn)) =
        ∫ ω, Real.exp (lam * empiricalLabelL1 (pref ω.1) (pref ω.2)) ∂P := by
      rw [← hmap_pref_prod, integral_map (hpref_meas.prodMap hpref_meas).aemeasurable
        (Integrable.of_finite (f := fun yy' : (Fin n → Fin K) × (Fin n → Fin K) ↦
          Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2))).aestronglyMeasurable]
      rfl
    rw [hint_eq]
    have hU_eq : ∀ (z : ΩZ) (k : Fin K), U z k = #{i : Fin n | pref z i = k} := fun z k ↦ by
      simp only [U, pref, Finset.card_filter]
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ if z.2 j = k then 1 else 0) n).symm
    let t : ℝ := 2 * lam / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 136 / 100 := by
      have : t = 2 * (lam / (n : ℝ)) := by ring
      linarith
    let f₁ : ℕ → ℝ := fun m ↦
      Real.exp (t * ((m : ℝ) - (n : ℝ))) + Real.exp (-t * ((m : ℝ) - (n : ℝ)))
    let g₂ : (Fin K → ℕ) × (Fin K → ℕ) → ℝ := fun uv ↦
      ∏ k : Fin K, (Real.exp (t * ((uv.1 k : ℝ) - (uv.2 k : ℝ))) +
        Real.exp (-t * ((uv.1 k : ℝ) - (uv.2 k : ℝ))))
    let A : ℝ := 2 * Real.exp ((n : ℝ) * (t ^ 2 / (6 / 5)))
    let B : ℝ := (√2) ^ K * Real.exp ((n : ℝ) * ((7 / 12 : ℝ) * t ^ 2))
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hpoint : ∀ ω : ΩZ × ΩZ,
        Real.exp (lam * empiricalLabelL1 (pref ω.1) (pref ω.2)) ≤
          (A * B) * ((f₁ ω.1.1 * f₁ ω.2.1) / (2 * A ^ 2) + g₂ (V ω.1, V ω.2) / (2 * B ^ 2)) := by
      intro ω
      let Fω : ℝ := Real.exp ((lam / (n : ℝ)) *
        (|(ω.1.1 : ℝ) - (n : ℝ)| + |(ω.2.1 : ℝ) - (n : ℝ)|))
      let Gω : ℝ := Real.exp ((lam / (n : ℝ)) * ∑ k : Fin K, |(V ω.1 k : ℝ) - (V ω.2 k : ℝ)|)
      have htri : lam * empiricalLabelL1 (pref ω.1) (pref ω.2) ≤
          (lam / (n : ℝ)) * (|(ω.1.1 : ℝ) - (n : ℝ)| + |(ω.2.1 : ℝ) - (n : ℝ)|) +
            (lam / (n : ℝ)) * ∑ k : Fin K, |(V ω.1 k : ℝ) - (V ω.2 k : ℝ)| := by
        have hcount := mul_empiricalLabelL1_eq_sum_abs_count (pref ω.1) (pref ω.2)
        simp_rw [← hU_eq] at hcount
        have hmul_eq : lam * empiricalLabelL1 (pref ω.1) (pref ω.2) =
            (lam / (n : ℝ)) * ∑ k : Fin K, |(U ω.1 k : ℝ) - (U ω.2 k : ℝ)| := by
          rw [← hcount]; field_simp
        rw [hmul_eq, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sum_abs_prefix_count_sub_eq_abs n ω.1.1 ω.1.2,
          ← sum_abs_prefix_count_sub_eq_abs n ω.2.1 ω.2.2,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdecomp : (U ω.1 k : ℝ) - (U ω.2 k : ℝ) =
            ((U ω.1 k : ℝ) - (V ω.1 k : ℝ)) - ((U ω.2 k : ℝ) - (V ω.2 k : ℝ)) +
              ((V ω.1 k : ℝ) - (V ω.2 k : ℝ)) := by ring
        rw [hdecomp]
        have h₁ := abs_add_le (((U ω.1 k : ℝ) - (V ω.1 k : ℝ)) - ((U ω.2 k : ℝ) - (V ω.2 k : ℝ)))
          ((V ω.1 k : ℝ) - (V ω.2 k : ℝ))
        have h₂ := abs_sub ((U ω.1 k : ℝ) - (V ω.1 k : ℝ)) ((U ω.2 k : ℝ) - (V ω.2 k : ℝ))
        change _ ≤ |(U ω.1 k : ℝ) - (V ω.1 k : ℝ)| + |(U ω.2 k : ℝ) - (V ω.2 k : ℝ)| +
          |(V ω.1 k : ℝ) - (V ω.2 k : ℝ)|
        linarith
      have hF_sq : Fω ^ 2 ≤ f₁ ω.1.1 * f₁ ω.2.1 := by
        have hF2 : Fω ^ 2 = Real.exp (|t * ((ω.1.1 : ℝ) - (n : ℝ))|) *
            Real.exp (|t * ((ω.2.1 : ℝ) - (n : ℝ))|) := by
          simp only [Fω, sq, ← Real.exp_add, abs_mul, abs_of_pos ht_pos]; congr 1; ring
        rw [hF2]
        have he1 : Real.exp (|t * ((ω.1.1 : ℝ) - (n : ℝ))|) ≤ f₁ ω.1.1 := by
          simpa [f₁, neg_mul] using Real.exp_abs_le (t * ((ω.1.1 : ℝ) - (n : ℝ)))
        have he2 : Real.exp (|t * ((ω.2.1 : ℝ) - (n : ℝ))|) ≤ f₁ ω.2.1 := by
          simpa [f₁, neg_mul] using Real.exp_abs_le (t * ((ω.2.1 : ℝ) - (n : ℝ)))
        exact mul_le_mul he1 he2 (Real.exp_nonneg _) (by positivity)
      have hG_sq : Gω ^ 2 ≤ g₂ (V ω.1, V ω.2) := by
        have hG2 : Gω ^ 2 = ∏ k : Fin K, Real.exp (|t * ((V ω.1 k : ℝ) - (V ω.2 k : ℝ))|) := by
          rw [← Real.exp_sum]
          simp only [Gω, sq, ← Real.exp_add, abs_mul, abs_of_pos ht_pos, ← Finset.mul_sum]
          congr 1; ring
        rw [hG2]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun k _ ↦ by
          simpa [neg_mul] using Real.exp_abs_le (t * ((V ω.1 k : ℝ) - (V ω.2 k : ℝ)))
      exact (Real.exp_add _ _ ▸ Real.exp_le_exp.mpr htri).trans
        (mul_le_am_gm_scaled hF_sq hG_sq hA_pos hB_pos)
    have hint_lhs : Integrable (fun ω : ΩZ × ΩZ ↦
        Real.exp (lam * empiricalLabelL1 (pref ω.1) (pref ω.2))) P := by
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_empiricalLabelL1.comp
          (hpref_meas.prodMap hpref_meas)))).aestronglyMeasurable)
        (Real.exp (2 * lam)) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr
        (by nlinarith [empiricalLabelL1_le_two (pref ω.1) (pref ω.2), hlam_pos])
    have hf₁_int_po : Integrable f₁ (poissonMeasure r0) :=
      (integrable_exp_centered_poissonMeasure n t).add
        (integrable_exp_centered_poissonMeasure n (-t))
    have hfst_prod : P.map (Prod.map Prod.fst Prod.fst) =
        (poissonMeasure r0).prod (poissonMeasure r0) := by
      have hfst : μZ.map Prod.fst = poissonMeasure r0 := Measure.fst_prod
      rw [← Measure.map_prod_map μZ μZ measurable_fst measurable_fst, hfst]
    have hprod_f₁ : Integrable (fun mm' : ℕ × ℕ ↦ f₁ mm'.1 * f₁ mm'.2)
        ((poissonMeasure r0).prod (poissonMeasure r0)) := hf₁_int_po.mul_prod hf₁_int_po
    have hprod_g₂ : Integrable g₂ (ν.prod ν) :=
      integrable_prod_add_exp_sub_pi_poissonMeasure (fun k ↦ r0 * q.weights k) t
    have hint_f₁ : Integrable (fun ω : ΩZ × ΩZ ↦ f₁ ω.1.1 * f₁ ω.2.1) P :=
      (integrable_map_measure (hfst_prod.symm ▸ hprod_f₁.aestronglyMeasurable)
        (measurable_fst.prodMap measurable_fst).aemeasurable).mp (hfst_prod.symm ▸ hprod_f₁)
    have hint_g₂ : Integrable (fun ω : ΩZ × ΩZ ↦ g₂ (V ω.1, V ω.2)) P := by
      have hprod := hprod_g₂
      rw [← hmap_V_prod] at hprod
      exact (integrable_map_measure hprod.aestronglyMeasurable
        (hV_meas.prodMap hV_meas).aemeasurable).mp hprod
    have hI₁ : (∫ ω, f₁ ω.1.1 * f₁ ω.2.1 ∂P) ≤ A ^ 2 := by
      have heq : (∫ ω, f₁ ω.1.1 * f₁ ω.2.1 ∂P) =
          ∫ mm' : ℕ × ℕ, f₁ mm'.1 * f₁ mm'.2 ∂((poissonMeasure r0).prod (poissonMeasure r0)) := by
        symm
        rw [← hfst_prod, integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
          (hfst_prod.symm ▸ hprod_f₁.aestronglyMeasurable)]
        rfl
      rw [heq, integral_prod_mul, ← sq]
      exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity)
        (integral_sum_exp_centered_poissonMeasure_le n ht_pos.le ht_le) 2
    have hI₂ : (∫ ω, g₂ (V ω.1, V ω.2) ∂P) ≤ B ^ 2 := by
      have heq : (∫ ω, g₂ (V ω.1, V ω.2) ∂P) = ∫ uv, g₂ uv ∂(ν.prod ν) := by
        symm
        rw [← hmap_V_prod, integral_map (hV_meas.prodMap hV_meas).aemeasurable
          (hmap_V_prod.symm ▸ hprod_g₂.aestronglyMeasurable)]
        rfl
      rw [heq, integral_prod_add_exp_sub_pi_poissonMeasure n q t]
      have hB2 : B ^ 2 = (2 : ℝ) ^ K * Real.exp (2 * (n : ℝ) * ((7 / 12 : ℝ) * t ^ 2)) := by
        dsimp only [B]
        rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by positivity),
          sq (Real.exp _), ← Real.exp_add]
        congr 2; ring
      rw [hB2]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
      exact avg_exp_sub_one_le_of_abs_le (by rwa [abs_of_pos ht_pos])
    have hint_bound :
        (∫ ω, Real.exp (lam * empiricalLabelL1 (pref ω.1) (pref ω.2)) ∂P) ≤ A * B := by
      calc
        (∫ ω, Real.exp (lam * empiricalLabelL1 (pref ω.1) (pref ω.2)) ∂P)
          ≤ ∫ ω, (A * B) * ((f₁ ω.1.1 * f₁ ω.2.1) / (2 * A ^ 2) +
              g₂ (V ω.1, V ω.2) / (2 * B ^ 2)) ∂P :=
            integral_mono hint_lhs
              (((hint_f₁.div_const _).add (hint_g₂.div_const _)).const_mul _) hpoint
        _ = (A * B) * ((∫ ω, f₁ ω.1.1 * f₁ ω.2.1 ∂P) / (2 * A ^ 2) +
              (∫ ω, g₂ (V ω.1, V ω.2) ∂P) / (2 * B ^ 2)) := by
            rw [integral_const_mul, integral_add (hint_f₁.div_const _) (hint_g₂.div_const _),
              integral_div, integral_div]
        _ ≤ (A * B) * (A ^ 2 / (2 * A ^ 2) + B ^ 2 / (2 * B ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (div_le_div_of_nonneg_right hI₁ (by positivity))
              (div_le_div_of_nonneg_right hI₂ (by positivity))) (mul_pos hA_pos hB_pos).le
        _ = A * B := by
            have : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_pos.ne'
            have : B ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
            field_simp; ring
    refine hint_bound.trans ?_
    have hsqrt2 : √2 ≤ Real.exp (1 / 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact Real.exp_one_gt_two.le.trans_eq (by rw [sq, ← Real.exp_add]; norm_num)
    have htwo_pow : 2 * (√2) ^ K ≤ Real.exp (((K : ℝ) + 2) / 2) := by
      have h2_eq : 2 * (√2) ^ K = (√2) ^ (K + 2) := by
        rw [pow_add, Real.sq_sqrt (by positivity), mul_comm]
      rw [h2_eq]
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt2 (K + 2)).trans_eq
        (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
    calc
      A * B = (2 * (√2) ^ K) *
          Real.exp ((n : ℝ) * (t ^ 2 / (6 / 5)) + (n : ℝ) * ((7 / 12 : ℝ) * t ^ 2)) := by
            dsimp only [A, B]; rw [mul_mul_mul_comm, ← Real.exp_add]
      _ ≤ Real.exp (((K : ℝ) + 2) / 2) *
          Real.exp ((n : ℝ) * (t ^ 2 / (6 / 5)) + (n : ℝ) * ((7 / 12 : ℝ) * t ^ 2)) :=
            mul_le_mul_of_nonneg_right htwo_pow (Real.exp_nonneg _)
      _ = Real.exp (((K : ℝ) + 2) / 2 + (17 / 3 : ℝ) * lam ^ 2 / (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; simp only [t]; field_simp; ring
      _ ≤ Real.exp (((K : ℝ) + 2) / 2 + 6 * lam ^ 2 / (n : ℝ)) := Real.exp_le_exp.mpr <| by
            have : (17 / 3 : ℝ) * lam ^ 2 / (n : ℝ) ≤ 6 * lam ^ 2 / (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg lam]) hn_pos.le
            linarith

/-- Cumulant-generating bound on the empirical $L^1$ distance between two independent i.i.d. samples
of size `n` from `p` on `Fin K`: when `lam / n < 68 / 100`,
`log E[exp (lam * empiricalLabelL1 Y Y')] ≤ (K + 2) / 2 + 6 * lam ^ 2 / n`. -/
theorem log_integral_exp_empiricalLabelL1_le {n K : ℕ} (hn : 0 < n)
    (p : Measure (Fin K)) [IsProbabilityMeasure p] {lam : ℝ}
    (hlam : lam / (n : ℝ) < 68 / 100) :
    Real.log (∫ yy' : (Fin n → Fin K) × (Fin n → Fin K),
        Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2)
        ∂((Measure.pi fun _ : Fin n ↦ p).prod (Measure.pi fun _ : Fin n ↦ p))) ≤
      ((K : ℝ) + 2) / 2 + 6 * lam ^ 2 / (n : ℝ) := by
  let μn : Measure (Fin n → Fin K) := Measure.pi fun _ : Fin n ↦ p
  have hlow : Real.exp (-2 * |lam|) ≤
      ∫ yy', Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2) ∂(μn.prod μn) := by
    calc
      Real.exp (-2 * |lam|) = ∫ _, Real.exp (-2 * |lam|) ∂(μn.prod μn) := by simp [μn]
      _ ≤ ∫ yy', Real.exp (lam * empiricalLabelL1 yy'.1 yy'.2) ∂(μn.prod μn) := by
        refine integral_mono (integrable_const _) Integrable.of_finite fun yy' ↦
          Real.exp_le_exp.mpr ?_
        have habs : |lam * empiricalLabelL1 yy'.1 yy'.2| ≤ 2 * |lam| := by
          rw [abs_mul, abs_of_nonneg (empiricalLabelL1_nonneg yy'.1 yy'.2)]
          nlinarith [abs_nonneg lam, empiricalLabelL1_le_two yy'.1 yy'.2]
        linarith [(abs_le.mp habs).1]
  exact (Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hlow)).mpr
    (integral_exp_empiricalLabelL1_le hn p hlam)

/-- Specialization of `integral_exp_empiricalLabelL1_le` at half-parameter `lam / 2`: for
`lam / n < 136 / 100`, the moment generating function of `(lam / 2) * empiricalLabelL1` is bounded
by `exp (((K : ℝ) + 2) / 2 + 3 * lam ^ 2 / (2 * n))`. -/
theorem integral_exp_half_mul_empiricalLabelL1_le {n K : ℕ} (hn : 0 < n)
    (p : Measure (Fin K)) [IsProbabilityMeasure p] {lam : ℝ}
    (hlam : lam / (n : ℝ) < 136 / 100) :
    (∫ yy' : (Fin n → Fin K) × (Fin n → Fin K),
        Real.exp ((lam / 2) * empiricalLabelL1 yy'.1 yy'.2)
        ∂((Measure.pi fun _ : Fin n ↦ p).prod (Measure.pi fun _ : Fin n ↦ p))) ≤
      Real.exp (((K : ℝ) + 2) / 2 + 3 * lam ^ 2 / (2 * (n : ℝ))) := by
  have hhalf : (lam / 2) / (n : ℝ) < 68 / 100 := by
    have : (lam / 2) / (n : ℝ) = (lam / (n : ℝ)) / 2 := by ring
    linarith
  refine (integral_exp_empiricalLabelL1_le hn p hhalf).trans_eq ?_
  congr 1; ring

/-! ### Finite Rademacher linear and quadratic sub-Gaussian MGF bounds -/

/-- Exact finite Rademacher exponential-sum bound in terms of `∑ i, d i ^ 2`, valid for all `n`,
`d : Fin n → ℝ`, and `s : ℝ`. -/
theorem rademacher_exp_sum_le_of_sum_sq {n : ℕ} (d : Fin n → ℝ) (s : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ j : Fin n → Bool, Real.exp (s * ∑ i : Fin n, if j i then -d i else d i) ≤
      Real.exp (s ^ 2 / 2 * ∑ i : Fin n, d i ^ 2) := by
  have hsum : ((2 : ℝ) ^ n)⁻¹ *
      ∑ j : Fin n → Bool, Real.exp (s * ∑ i : Fin n, if j i then -d i else d i) =
        ∏ i : Fin n, Real.cosh (s * d i) := by
    have hrewrite : ∀ j : Fin n → Bool,
        Real.exp (s * ∑ i : Fin n, if j i then -d i else d i) =
          ∏ i : Fin n, if j i then Real.exp (-(s * d i)) else Real.exp (s * d i) := fun j ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases j i <;> simp
    simp_rw [hrewrite]
    rw [sum_bool_fun_prod,
      show ((2 : ℝ) ^ n)⁻¹ = ∏ _ : Fin n, (2 : ℝ)⁻¹ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.cosh_eq]; ring
  rw [hsum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun i _ ↦ ?_
  refine (Real.cosh_le_exp_half_sq (s * d i)).trans_eq ?_
  congr 1; ring

/-- Finite Rademacher linear MGF bound: for `0 < n` and `|d i| ≤ 1`,
`2⁻ⁿ ∑_{j : Fin n → Bool} exp ((lam / n) ∑_i ± d_i) ≤ exp (lam ^ 2 / (2 * n))`. -/
theorem rademacher_exp_sum_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i, |d i| ≤ 1) (lam : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ j : Fin n → Bool,
          Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, if j i then -d i else d i) ≤
      Real.exp (lam ^ 2 / (2 * (n : ℝ))) := by
  refine (rademacher_exp_sum_le_of_sum_sq d (lam / (n : ℝ))).trans (Real.exp_le_exp.mpr ?_)
  have hsum_le : (∑ i : Fin n, d i ^ 2) ≤ (n : ℝ) := by
    calc (∑ i : Fin n, d i ^ 2) ≤ ∑ _ : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one (d i)).mpr (hd i)
      _ = (n : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Logarithmic form of `rademacher_exp_sum_le`. -/
theorem log_rademacher_exp_sum_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i, |d i| ≤ 1) (lam : ℝ) :
    Real.log (((2 : ℝ) ^ n)⁻¹ *
        ∑ j : Fin n → Bool,
          Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, if j i then -d i else d i)) ≤
      lam ^ 2 / (2 * (n : ℝ)) := by
  have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ *
      ∑ j : Fin n → Bool, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, if j i then -d i else d i) :=
    mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  exact (Real.log_le_iff_le_exp hpos).mpr (rademacher_exp_sum_le hn hd lam)

/-- Finite Rademacher quadratic MGF bound: for `0 < n` and `|d i| ≤ 1`,
`2⁻ⁿ ∑_{j : Fin n → Bool} exp (((2 * n - 1) / 4) * (n⁻¹ ∑_i ± d_i) ^ 2) ≤ √(2 * n)`. -/
theorem rademacher_exp_sq_sum_le_sqrt_two_mul {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i, |d i| ≤ 1) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ j : Fin n → Bool,
          Real.exp (((2 * (n : ℝ) - 1) / 4) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i) ^ 2) ≤
      √(2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : ℝ := (2 * (n : ℝ) - 1) / 4
  have ha_pos : 0 < a := by simp only [a]; linarith
  let x : (Fin n → Bool) → ℝ := fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i
  have hhs : ∀ j : Fin n → Bool,
      Real.exp (a * (x j) ^ 2) =
        ∫ g : ℝ, Real.exp ((√(2 * a) * x j) * g) ∂gaussianReal 0 1 := by
    intro j
    have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (√(2 * a) * x j)
    rw [mgf] at hmgf; dsimp only [id_eq] at hmgf
    rw [zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    have hexp_arg : (√(2 * a) * x j) ^ 2 / 2 = a * (x j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hmgf, hexp_arg]
  have hint_hs : ∀ j : Fin n → Bool,
      Integrable (fun g : ℝ ↦ Real.exp ((√(2 * a) * x j) * g)) (gaussianReal 0 1) := fun j ↦ by
    have hpos : 0 < mgf id (gaussianReal (0 : ℝ) 1) (√(2 * a) * x j) := by
      rw [mgf_id_gaussianReal]; exact Real.exp_pos _
    simpa only [id_eq] using mgf_pos_iff.mp hpos
  have hhs_sum : (∑ j : Fin n → Bool, Real.exp (a * (x j) ^ 2)) =
      ∑ j : Fin n → Bool, ∫ g : ℝ, Real.exp ((√(2 * a) * x j) * g) ∂gaussianReal 0 1 :=
    Finset.sum_congr rfl fun j _ ↦ hhs j
  change ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Bool, Real.exp (a * (x j) ^ 2) ≤ √(2 * (n : ℝ))
  rw [hhs_sum, ← integral_finsetSum _ fun j _ ↦ hint_hs j, ← integral_const_mul]
  let w : ℝ := a / (n : ℝ)
  have hw : 2 * (1 : ℝ) * w < 1 := by
    simp only [w, a]; rw [div_div, mul_div_assoc', div_lt_one (by positivity)]; linarith
  have hint_sq : Integrable (fun g : ℝ ↦ Real.exp (w * g ^ 2)) (gaussianReal 0 1) := by
    simpa [integrableExpSet] using
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff w 1).mpr hw
  calc
    (∫ g : ℝ, ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Bool, Real.exp ((√(2 * a) * x j) * g)
        ∂gaussianReal 0 1)
      ≤ ∫ g : ℝ, Real.exp (w * g ^ 2) ∂gaussianReal 0 1 := by
        refine integral_mono (((integrable_finsetSum _ fun j _ ↦ hint_hs j)).const_mul _)
          hint_sq fun g ↦ ?_
        have hrew : ∀ j : Fin n → Bool, (√(2 * a) * x j) * g =
            ((√(2 * a) * g) / (n : ℝ)) * ∑ i : Fin n, if j i then -d i else d i := fun j ↦ by
          simp only [x]; ring
        simp_rw [hrew]
        refine (rademacher_exp_sum_le hn hd (√(2 * a) * g)).trans_eq ?_
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [w]; ring
    _ = (1 - 2 * (1 : ℝ) * w) ^ (-1 / 2 : ℝ) := by
        simpa [mgf] using TauCeti.Probability.mgf_mul_sq_gaussianReal (w := w) (t := 1) hw
    _ = √(2 * (n : ℝ)) := by
        have hsub : 1 - 2 * (1 : ℝ) * w = (2 * (n : ℝ))⁻¹ := by simp only [w, a]; field_simp; ring
        rw [hsub, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.inv_rpow (by positivity), inv_inv, ← Real.sqrt_eq_rpow]

/-- Logarithmic form of `rademacher_exp_sq_sum_le_sqrt_two_mul`. -/
theorem log_rademacher_exp_sq_sum_le_log_sqrt_two_mul {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i, |d i| ≤ 1) :
    Real.log (((2 : ℝ) ^ n)⁻¹ *
        ∑ j : Fin n → Bool,
          Real.exp (((2 * (n : ℝ) - 1) / 4) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i) ^ 2)) ≤
      Real.log (√(2 * (n : ℝ))) := by
  have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ *
      ∑ j : Fin n → Bool,
        Real.exp (((2 * (n : ℝ) - 1) / 4) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i) ^ 2) :=
    mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  exact Real.log_le_log hpos (rademacher_exp_sq_sum_le_sqrt_two_mul hn hd)

end Papers.arxiv_2402_03254
