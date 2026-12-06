module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17686.SoftmaxApprox

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constant-Depth Modified Transformer Construction for Conditional $k$-Grams

This module formalizes Section 5 and Appendix C of `arXiv:2407.17686v1` under standard Lean axioms,
proving that a 3-layer, 1-head-per-layer modified transformer (`ModifiedTransformer`) with relative
position encodings, ReLU feed-forward networks, and unregularized coordinatewise layer
normalization (`eps = 0`) uniformly represents the conditional $k$-gram model for every order
$k \in \mathbb{N}$ using embedding dimension $12 S + 6 = O(S)$ independent of $k$ and $T$.

## Main declarations

- `Papers.arxiv_2407_17686.antipodalVec`, `Papers.arxiv_2407_17686.coordMean_antipodalVec`,
  `Papers.arxiv_2407_17686.coordVar_antipodalVec`,
  `Papers.arxiv_2407_17686.layerNorm_zero_antipodalVec_left`.
- `Papers.arxiv_2407_17686.ternaryQueryVec`, `Papers.arxiv_2407_17686.ternaryKeyVec`,
  `Papers.arxiv_2407_17686.ternaryKeyVec_eq_ternaryQueryVec_of_historyMatches`,
  `Papers.arxiv_2407_17686.lemma_normerror`.
- `Papers.arxiv_2407_17686.theorem_main`,
  `Papers.arxiv_2407_17686.exists_constant_depth_represents_condKGram`,
  `Papers.arxiv_2407_17686.exists_nonvacuous_constant_depth_condKGram`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `appendix.tex:418-427`: `antipodalVec`, `coordMean_antipodalVec`,
  `coordVar_antipodalVec`, `layerNorm_zero_antipodalVec_left`.
- `appendix.tex:431-458`: `ternaryQueryVec`, `ternaryKeyVec`,
  `ternaryKeyVec_eq_ternaryQueryVec_of_historyMatches`, `lemma_normerror`.
- `constant-depth.tex:130-132` and `appendix.tex:466-663`:
  `theorem_main`, `exists_constant_depth_represents_condKGram`.

## Formalization Notes

None in this module (in `appendix.tex:574, 626`, the informal geometric-ratio prose writes
$3^{k+1}/5$ vs. $3^k/5$, whereas the exact ratio $\sum_{r=1}^m 9^r / \sum_{r=1}^m 3^r$ produced by
the paper's position encodings is $3(3^m + 1)/4$, preserving the strict separation between $i \ge k$
and $i < k$).
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Antipodal Layer Normalization -/

/-- Antipodal duplication $(y, -y) \in \mathbb{R}^{2 d_0}$ of a vector $y \in \mathbb{R}^{d_0}$,
placing $+y_i$ in coordinate $i < d_0$ and $-y_{i - d_0}$ in coordinate $d_0 \le i < 2 d_0$. -/
def antipodalVec {d₀ : ℕ} (y : Fin d₀ → ℝ) : Fin (2 * d₀) → ℝ :=
  fun a ↦ if h : a.val < d₀ then y ⟨a.val, h⟩ else -y ⟨a.val - d₀, by omega⟩

lemma antipodalVec_def {d₀ : ℕ} (y : Fin d₀ → ℝ) :
    antipodalVec y =
      fun a ↦ if h : a.val < d₀ then y ⟨a.val, h⟩ else -y ⟨a.val - d₀, by omega⟩ := by rfl

@[simp, grind =]
lemma antipodalVec_apply_left {d₀ : ℕ} (y : Fin d₀ → ℝ) (i : Fin d₀) :
    antipodalVec y ⟨i.val, by omega⟩ = y i := by simp [antipodalVec_def, i.isLt]

@[simp, grind =]
lemma antipodalVec_apply_right {d₀ : ℕ} (y : Fin d₀ → ℝ) (i : Fin d₀) :
    antipodalVec y ⟨d₀ + i.val, by omega⟩ = -y i := by
  simp only [antipodalVec_def, show ¬ (d₀ + i.val < d₀) by omega, ↓reduceDIte, neg_inj]
  exact congr_arg y (Fin.ext (by dsimp; omega))

private def antipodalEquiv (d₀ : ℕ) : Fin d₀ ⊕ Fin d₀ ≃ Fin (2 * d₀) where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨d₀ + i.val, by omega⟩
  invFun a := if h : a.val < d₀ then Sum.inl ⟨a.val, h⟩ else Sum.inr ⟨a.val - d₀, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr i => by
        simp only [show ¬ (d₀ + i.val < d₀) by omega, ↓reduceDIte, Sum.inr.injEq]
        exact Fin.ext (by dsimp; omega)
  right_inv a := by
    by_cases h : a.val < d₀ <;> simp only [h, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

private lemma sum_fin_two_mul {d₀ : ℕ} (f : Fin (2 * d₀) → ℝ) :
    ∑ a : Fin (2 * d₀), f a =
      (∑ i : Fin d₀, f ⟨i.val, by omega⟩) + ∑ i : Fin d₀, f ⟨d₀ + i.val, by omega⟩ := by
  rw [← (antipodalEquiv d₀).sum_comp, Fintype.sum_sum_type]; rfl

/-- The coordinate mean of `antipodalVec y` vanishes identically. -/
theorem coordMean_antipodalVec {d₀ : ℕ} (y : Fin d₀ → ℝ) :
    NeuralNetwork.coordMean (antipodalVec y) = 0 := by
  rw [NeuralNetwork.coordMean_def, sum_fin_two_mul]; simp [Finset.sum_neg_distrib]

/-- The empirical coordinate variance of `antipodalVec y` equals `‖WithLp.toLp 2 y‖ ^ 2 / d₀`. -/
theorem coordVar_antipodalVec {d₀ : ℕ} (y : Fin d₀ → ℝ) :
    NeuralNetwork.coordVar (antipodalVec y) = ‖WithLp.toLp 2 y‖ ^ 2 / (d₀ : ℝ) := by
  rw [NeuralNetwork.coordVar_def, coordMean_antipodalVec, sum_fin_two_mul]
  simp only [sub_zero, antipodalVec_apply_left, antipodalVec_apply_right, neg_sq]
  have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d₀, y i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left (∑ i : Fin d₀, y i ^ 2) (d₀ : ℝ) two_ne_zero

private lemma toLp_norm_pos_of_ne_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < ‖WithLp.toLp 2 y‖ :=
  norm_pos_iff.mpr fun h0 ↦ hy (funext fun i ↦ congr_fun ((WithLp.toLp_eq_zero 2).mp h0) i)

/-- Unregularized unit-gain, zero-bias layer normalization of `antipodalVec y` (`y ≠ 0`) evaluates
on the first `d₀` coordinates to `√d₀ * (y i / ‖WithLp.toLp 2 y‖)`. -/
theorem layerNorm_zero_antipodalVec_left {d₀ : ℕ} {y : Fin d₀ → ℝ} (hy : y ≠ 0) (i : Fin d₀) :
    NeuralNetwork.layerNorm 0 1 0 (antipodalVec y) ⟨i.val, by omega⟩ =
      Real.sqrt d₀ * (y i / ‖WithLp.toLp 2 y‖) := by
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hnorm_pos : 0 < ‖WithLp.toLp 2 y‖ := toLp_norm_pos_of_ne_zero hy
  rw [NeuralNetwork.layerNorm_apply, Pi.one_apply, Pi.zero_apply, one_mul, add_zero, add_zero,
    coordMean_antipodalVec, sub_zero, antipodalVec_apply_left, coordVar_antipodalVec,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
  field_simp [hnorm_pos.ne', (Real.sqrt_pos.mpr hd₀_pos).ne']

private lemma layerNorm_zero_antipodalVec_eq_zero_of_eq_zero {d₀ : ℕ} (y : Fin d₀ → ℝ)
    {i : Fin d₀} (hyi : y i = 0) :
    NeuralNetwork.layerNorm 0 1 0 (antipodalVec y) ⟨i.val, by omega⟩ = 0 := by
  simp [NeuralNetwork.layerNorm_apply, coordMean_antipodalVec, hyi]

private lemma continuousAt_layerNorm_zero {d : ℕ} {x₀ : Fin d → ℝ}
    (hvar : 0 < NeuralNetwork.coordVar x₀) :
    ContinuousAt (NeuralNetwork.layerNorm 0 1 0) x₀ := by
  rw [continuousAt_pi]; intro i
  have hmean := (NeuralNetwork.contDiff_coordMean d (r := (0 : WithTop ℕ∞))).continuous
  have hcvar := (NeuralNetwork.contDiff_coordVar d (r := (0 : WithTop ℕ∞))).continuous
  refine (ContinuousAt.div (((continuous_apply i).sub hmean).continuousAt)
    (Real.continuous_sqrt.continuousAt.comp hcvar.continuousAt)
    (Real.sqrt_pos.mpr hvar).ne').congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [NeuralNetwork.layerNorm_apply]

/-! ### Part 2: Ternary History Vectors and Unit-Vector Separation -/

/-- Query ternary history vector $\bm{u}_n = \sum_{j < \min(k, n+1)} 3^j e_{x_{n-j}} \in
\mathbb{R}^S$ encoding up to $k$ symbols ending at index `n`. -/
def ternaryQueryVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) : Fin S → ℝ :=
  ∑ j : Fin (min k (n.val + 1)), (3 : ℝ) ^ j.val • oneHotVec (seq ⟨n.val - j.val, by omega⟩)

lemma ternaryQueryVec_def (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) :
    ternaryQueryVec k seq n =
      ∑ j : Fin (min k (n.val + 1)),
        (3 : ℝ) ^ j.val • oneHotVec (seq ⟨n.val - j.val, by omega⟩) := by rfl

@[simp, grind =]
lemma ternaryQueryVec_apply (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) (s : Fin S) :
    ternaryQueryVec k seq n s =
      ∑ j : Fin (min k (n.val + 1)),
        (3 : ℝ) ^ j.val * oneHotVec (seq ⟨n.val - j.val, by omega⟩) s := by
  simp [ternaryQueryVec_def]

/-- Key ternary history vector $\bm{v}_i = \sum_{j < \min(k, i)} 3^j e_{x_{i-1-j}} \in
\mathbb{R}^S$ encoding up to $k$ symbols strictly preceding index `i`. -/
def ternaryKeyVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T) : Fin S → ℝ :=
  ∑ j : Fin (min k i.val), (3 : ℝ) ^ j.val • oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩)

lemma ternaryKeyVec_def (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T) :
    ternaryKeyVec k seq i =
      ∑ j : Fin (min k i.val),
        (3 : ℝ) ^ j.val • oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩) := by rfl

@[simp, grind =]
lemma ternaryKeyVec_apply (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T) (s : Fin S) :
    ternaryKeyVec k seq i s =
      ∑ j : Fin (min k i.val),
        (3 : ℝ) ^ j.val * oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩) s := by
  simp [ternaryKeyVec_def]

private lemma ternaryQueryVec_nonneg (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T)
    (s : Fin S) : 0 ≤ ternaryQueryVec k seq n s := by
  rw [ternaryQueryVec_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (oneHotVec_nonneg _ _)

private lemma ternaryKeyVec_nonneg (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T)
    (s : Fin S) : 0 ≤ ternaryKeyVec k seq i s := by
  rw [ternaryKeyVec_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (oneHotVec_nonneg _ _)

private lemma ternaryQueryVec_of_le {k T S : ℕ} (seq : Fin T → Fin S) {n : Fin T}
    (hn : k ≤ n.val + 1) :
    ternaryQueryVec k seq n =
      ∑ j : Fin k, (3 : ℝ) ^ j.val • oneHotVec (seq ⟨n.val - j.val, by omega⟩) := by
  rw [ternaryQueryVec_def, ← (finCongr (Nat.min_eq_left hn)).sum_comp]; rfl

private lemma ternaryKeyVec_of_le {k T S : ℕ} (seq : Fin T → Fin S) {i : Fin T} (hi : k ≤ i.val) :
    ternaryKeyVec k seq i =
      ∑ j : Fin k, (3 : ℝ) ^ j.val • oneHotVec (seq ⟨i.val - (j.val + 1), by omega⟩) := by
  rw [ternaryKeyVec_def, ← (finCongr (Nat.min_eq_left hi)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [finCongr, show i.val - 1 - j.val = i.val - (j.val + 1) by omega]

/-- Whenever `HistoryMatches k seq i n` holds, the preceding ternary history vector at `i` equals
the trailing ternary history vector at `n`. -/
theorem ternaryKeyVec_eq_ternaryQueryVec_of_historyMatches {k T S : ℕ} {seq : Fin T → Fin S}
    {i n : Fin T} (hm : HistoryMatches k seq i n) :
    ternaryKeyVec k seq i = ternaryQueryVec k seq n := by
  rcases historyMatches_iff.mp hm with ⟨hi, hn, heq⟩
  rw [ternaryKeyVec_of_le seq hi, ternaryQueryVec_of_le seq hn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heq j]

private lemma abs_apply_le_norm_toLp {S : ℕ} (w : Fin S → ℝ) (s : Fin S) :
    |w s| ≤ ‖WithLp.toLp 2 w‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  rw [show w s ^ 2 = ‖w s‖ ^ 2 by simp [Real.norm_eq_abs, sq_abs]]
  exact Finset.single_le_sum (f := fun t : Fin S ↦ ‖w t‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)

private lemma norm_toLp_ternaryQueryVec_pos {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    (n : Fin T) : 0 < ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖ := by
  let j0 : Fin (min k (n.val + 1)) := ⟨0, by omega⟩
  have h1 : 1 ≤ ternaryQueryVec k seq n (seq n) := by
    rw [ternaryQueryVec_apply]
    simpa [j0] using Finset.single_le_sum
      (f := fun j : Fin (min k (n.val + 1)) ↦
        (3 : ℝ) ^ j.val * oneHotVec (seq ⟨n.val - j.val, by omega⟩) (seq n))
      (fun _ _ ↦ mul_nonneg (by positivity) (oneHotVec_nonneg _ _)) (Finset.mem_univ j0)
  linarith [le_abs_self (ternaryQueryVec k seq n (seq n)),
    abs_apply_le_norm_toLp (ternaryQueryVec k seq n) (seq n)]

private lemma norm_toLp_ternaryKeyVec_pos {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    {i : Fin T} (hi : 1 ≤ i.val) : 0 < ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖ := by
  let j0 : Fin (min k i.val) := ⟨0, by omega⟩
  let s0 : Fin S := seq ⟨i.val - 1, by omega⟩
  have h1 : 1 ≤ ternaryKeyVec k seq i s0 := by
    rw [ternaryKeyVec_apply]
    simpa [j0, s0] using Finset.single_le_sum
      (f := fun j : Fin (min k i.val) ↦
        (3 : ℝ) ^ j.val * oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩) s0)
      (fun _ _ ↦ mul_nonneg (by positivity) (oneHotVec_nonneg _ _)) (Finset.mem_univ j0)
  linarith [le_abs_self (ternaryKeyVec k seq i s0),
    abs_apply_le_norm_toLp (ternaryKeyVec k seq i) s0]

private lemma sum_pow_c_range (b : ℝ) (hb : b ≠ 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, b ^ j = (b ^ m - 1) / (b - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; field_simp [sub_ne_zero.mpr hb]; ring

private lemma sum_pow_three_range (m : ℕ) :
    ∑ j ∈ Finset.range m, (3 : ℝ) ^ j = ((3 : ℝ) ^ m - 1) / 2 := by
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using sum_pow_c_range 3 (by norm_num) m

private lemma norm_toLp_sum_pow_three_oneHot_le {k S : ℕ} (f : Fin k → Fin S) :
    ‖WithLp.toLp 2 (∑ j : Fin k, (3 : ℝ) ^ j.val • oneHotVec (f j))‖ ≤
      ((3 : ℝ) ^ k - 1) / 2 := by
  rw [show WithLp.toLp 2 (∑ j : Fin k, (3 : ℝ) ^ j.val • oneHotVec (f j)) =
    ∑ j : Fin k, (3 : ℝ) ^ j.val • WithLp.toLp 2 (oneHotVec (f j)) by ext s; simp]
  calc ‖∑ j : Fin k, (3 : ℝ) ^ j.val • WithLp.toLp 2 (oneHotVec (f j))‖
      ≤ ∑ j : Fin k, ‖(3 : ℝ) ^ j.val • WithLp.toLp 2 (oneHotVec (f j))‖ := norm_sum_le _ _
    _ = ∑ j : Fin k, (3 : ℝ) ^ j.val := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_toLp_oneHotVec, mul_one]
    _ = ∑ j ∈ Finset.range k, (3 : ℝ) ^ j := Fin.sum_univ_eq_sum_range (fun j ↦ (3 : ℝ) ^ j) k
    _ = ((3 : ℝ) ^ k - 1) / 2 := sum_pow_three_range k

private lemma coord_diff_ternary_ge {k S : ℕ} (f g : Fin k → Fin S) (jStar : Fin k)
    (hagree : ∀ j : Fin k, jStar.val < j.val → f j = g j) (hne : f jStar ≠ g jStar) :
    ((3 : ℝ) ^ jStar.val + 1) / 2 ≤
      (∑ j : Fin k, (3 : ℝ) ^ j.val * oneHotVec (f j) (f jStar)) -
        ∑ j : Fin k, (3 : ℝ) ^ j.val * oneHotVec (g j) (f jStar) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin k,
      (if j = jStar then (3 : ℝ) ^ jStar.val
       else if j.val < jStar.val then -((3 : ℝ) ^ j.val) else 0) ≤
        (3 : ℝ) ^ j.val * oneHotVec (f j) (f jStar) -
          (3 : ℝ) ^ j.val * oneHotVec (g j) (f jStar) := fun j ↦ by
    by_cases hjeq : j = jStar
    · subst hjeq; simp [oneHotVec_apply, hne]
    · simp only [hjeq, ↓reduceIte]; by_cases hjlt : j.val < jStar.val
      · simp only [hjlt, ↓reduceIte]
        have hf0 : 0 ≤ oneHotVec (f j) (f jStar) := oneHotVec_nonneg _ _
        have hg1 : oneHotVec (g j) (f jStar) ≤ 1 := by
          by_cases h : f jStar = g j <;> simp [oneHotVec_apply, h]
        nlinarith [(by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ j.val)]
      · simp only [hjlt, ↓reduceIte]
        rw [hagree j (by have : j.val ≠ jStar.val := fun hv ↦ hjeq (Fin.ext hv); omega), sub_self]
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hlhs : (∑ j : Fin k, if j = jStar then (3 : ℝ) ^ jStar.val
      else if j.val < jStar.val then -((3 : ℝ) ^ j.val) else 0) =
      (3 : ℝ) ^ jStar.val - ∑ j ∈ Finset.range jStar.val, (3 : ℝ) ^ j := by
    simp_rw [show ∀ j : Fin k,
      (if j = jStar then (3 : ℝ) ^ jStar.val
       else if j.val < jStar.val then -((3 : ℝ) ^ j.val) else 0) =
      (if j = jStar then (3 : ℝ) ^ jStar.val else 0) -
        (if j.val < jStar.val then (3 : ℝ) ^ j.val else 0) from fun j ↦ by
      by_cases h1 : j = jStar
      · subst h1; simp
      · by_cases h2 : j.val < jStar.val <;> simp [h1, h2]]
    rw [Finset.sum_sub_distrib,
      show (∑ j : Fin k, if j = jStar then (3 : ℝ) ^ jStar.val else 0) = (3 : ℝ) ^ jStar.val
        by simp,
      Fin.sum_univ_eq_sum_range (fun m ↦ if m < jStar.val then (3 : ℝ) ^ m else 0) k,
      ← Finset.sum_filter, show (Finset.range k).filter (· < jStar.val) = Finset.range jStar.val by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [hlhs, sum_pow_three_range] at hsum_le; linarith

/-- Unit-vector separation for ternary history encodings: for `1 ≤ k`, `k ≤ i.val`, and
`k ≤ n.val + 1`, if `HistoryMatches k seq i n` fails, then both `ternaryQueryVec k seq n` and
`ternaryKeyVec k seq i` have strictly positive Euclidean norm and their $\ell^2$-normalized unit
vectors differ in Euclidean norm by at least $3^{-k}$. -/
theorem lemma_normerror {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) {i n : Fin T}
    (hi : k ≤ i.val) (hn : k ≤ n.val + 1) (hnot : ¬ HistoryMatches k seq i n) :
    0 < ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖ ∧
      0 < ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖ ∧
      (3 : ℝ) ^ (-(k : ℤ)) ≤
        ‖(‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ •
            WithLp.toLp 2 (ternaryKeyVec k seq i)) -
          (‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ •
            WithLp.toLp 2 (ternaryQueryVec k seq n))‖ := by
  set u := WithLp.toLp 2 (ternaryQueryVec k seq n)
  set v := WithLp.toLp 2 (ternaryKeyVec k seq i)
  have hu_pos : 0 < ‖u‖ := norm_toLp_ternaryQueryVec_pos hk seq n
  have hv_pos : 0 < ‖v‖ := norm_toLp_ternaryKeyVec_pos hk seq (by omega)
  refine ⟨hu_pos, hv_pos, ?_⟩
  let fq : Fin k → Fin S := fun j ↦ seq ⟨n.val - j.val, by omega⟩
  let fk : Fin k → Fin S := fun j ↦ seq ⟨i.val - (j.val + 1), by omega⟩
  have hex : ∃ j : Fin k, fk j ≠ fq j := by
    rw [historyMatches_iff] at hnot; push Not at hnot; exact hnot hi hn
  classical
  let D : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ fk j ≠ fq j
  have hD_ne : D.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let jStar : Fin k := D.max' hD_ne
  have hjStar_ne : fk jStar ≠ fq jStar := (Finset.mem_filter.mp (D.max'_mem hD_ne)).2
  have hjStar_max : ∀ j : Fin k, jStar.val < j.val → fk j = fq j := fun j hjgt ↦ by
    by_contra hne
    exact absurd (Fin.le_def.mp (D.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)))
      (by omega)
  have hu_le : ‖u‖ ≤ ((3 : ℝ) ^ k - 1) / 2 := by
    dsimp only [u]; rw [ternaryQueryVec_of_le seq hn]; exact norm_toLp_sum_pow_three_oneHot_le fq
  have hv_le : ‖v‖ ≤ ((3 : ℝ) ^ k - 1) / 2 := by
    dsimp only [v]; rw [ternaryKeyVec_of_le seq hi]; exact norm_toLp_sum_pow_three_oneHot_le fk
  have h3k_gt : (1 : ℝ) < (3 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hgap_base : (3 : ℝ) ^ (-(k : ℤ)) ≤ ((3 : ℝ) ^ jStar.val + 1) / ((3 : ℝ) ^ k - 1) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    exact (div_le_div_of_nonneg_right
      (by linarith [(by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ jStar.val)]) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
  have hstep : ∀ {w₁ w₂ : Fin S → ℝ} {r₁ r₂ : ℝ} (s : Fin S),
      0 < r₁ → 0 < r₂ → r₁ ≤ r₂ → r₂ ≤ ((3 : ℝ) ^ k - 1) / 2 → 0 ≤ w₁ s →
      ((3 : ℝ) ^ jStar.val + 1) / 2 ≤ w₁ s - w₂ s →
      (3 : ℝ) ^ (-(k : ℤ)) ≤ r₁⁻¹ * w₁ s - r₂⁻¹ * w₂ s :=
    fun {w₁ w₂} {r₁ r₂} s hr₁ hr₂ hle hup hnn hsub ↦ by
      have h1 : r₂⁻¹ * w₁ s ≤ r₁⁻¹ * w₁ s := mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ hle) hnn
      have h2 : (w₁ s - w₂ s) / r₂ ≤ r₁⁻¹ * w₁ s - r₂⁻¹ * w₂ s := by
        rw [sub_div, div_eq_inv_mul, div_eq_inv_mul]; linarith
      have hdiv : (((3 : ℝ) ^ jStar.val + 1) / 2) / (((3 : ℝ) ^ k - 1) / 2) =
          ((3 : ℝ) ^ jStar.val + 1) / ((3 : ℝ) ^ k - 1) := by
        field_simp [sub_ne_zero.mpr h3k_gt.ne']
      exact (hgap_base.trans (hdiv ▸ (div_le_div_of_nonneg_left (by positivity) hr₂ hup).trans
        (div_le_div_of_nonneg_right hsub hr₂.le))).trans h2
  let unitDiff : Fin S → ℝ :=
    fun s ↦ ‖v‖⁻¹ * ternaryKeyVec k seq i s - ‖u‖⁻¹ * ternaryQueryVec k seq n s
  rw [show (‖v‖⁻¹ • v) - (‖u‖⁻¹ • u) = WithLp.toLp 2 unitDiff by ext s; rfl]
  by_cases hvu : ‖v‖ ≤ ‖u‖
  · have hvb_sub : ((3 : ℝ) ^ jStar.val + 1) / 2 ≤
        ternaryKeyVec k seq i (fk jStar) - ternaryQueryVec k seq n (fk jStar) := by
      rw [ternaryKeyVec_of_le seq hi, ternaryQueryVec_of_le seq hn]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        coord_diff_ternary_ge fk fq jStar hjStar_max hjStar_ne
    exact (hstep (fk jStar) hv_pos hu_pos hvu hu_le (ternaryKeyVec_nonneg k seq i _) hvb_sub).trans
      ((le_abs_self _).trans (abs_apply_le_norm_toLp unitDiff (fk jStar)))
  · have hua_sub : ((3 : ℝ) ^ jStar.val + 1) / 2 ≤
        ternaryQueryVec k seq n (fq jStar) - ternaryKeyVec k seq i (fq jStar) := by
      rw [ternaryQueryVec_of_le seq hn, ternaryKeyVec_of_le seq hi]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        coord_diff_ternary_ge fq fk jStar (fun j hj ↦ (hjStar_max j hj).symm) hjStar_ne.symm
    have hneg : -unitDiff (fq jStar) =
        ‖u‖⁻¹ * ternaryQueryVec k seq n (fq jStar) - ‖v‖⁻¹ * ternaryKeyVec k seq i (fq jStar) := by
      dsimp only [unitDiff]; ring
    exact (hneg ▸ hstep (fq jStar) hu_pos hv_pos (le_of_not_ge hvu) hv_le
      (ternaryQueryVec_nonneg k seq n _) hua_sub).trans
      ((neg_le_abs _).trans (abs_apply_le_norm_toLp unitDiff (fq jStar)))

/-! ### Part 3: Ambient Coordinates and Matrix Primitives for the 3-Layer Construction -/

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto (fun κ ↦ ∑ i ∈ s, f i κ) Filter.atTop (nhds (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def fslot0 (S : ℕ) : Fin (2 * (6 * S + 3)) := ⟨0, by omega⟩
private def fslot1 (S : ℕ) : Fin (2 * (6 * S + 3)) := ⟨1, by omega⟩
private def fslot2 (S : ℕ) : Fin (2 * (6 * S + 3)) := ⟨2, by omega⟩

private def hblock {S : ℕ} (b : Fin 6) (s : Fin S) : Fin (6 * S + 3) :=
  ⟨3 + b.val * S + s.val, by have := b.isLt; have := s.isLt; nlinarith⟩

private def fblock {S : ℕ} (b : Fin 6) (s : Fin S) : Fin (2 * (6 * S + 3)) :=
  ⟨(hblock b s).val, by have := (hblock b s).isLt; omega⟩

private lemma fblock_val {S : ℕ} (b : Fin 6) (s : Fin S) :
    (fblock b s).val = 3 + b.val * S + s.val := rfl

private lemma sub_block_lt {S : ℕ} (dst : Fin 6) {m : ℕ}
    (h : 3 + dst.val * S ≤ m ∧ m < 3 + (dst.val + 1) * S) : m - (3 + dst.val * S) < S := by
  rw [Nat.add_one_mul] at h; omega

private def placeBlock {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) : Fin (6 * S + 3) → ℝ :=
  fun a ↦ if ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S then
    v ⟨a.val - (3 + dst.val * S), sub_block_lt dst ha⟩ else 0

private lemma placeBlock_hblock_self {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) (s : Fin S) :
    placeBlock dst v (hblock dst s) = v s := by
  have ha : 3 + dst.val * S ≤ (hblock dst s).val ∧
      (hblock dst s).val < 3 + (dst.val + 1) * S := by
    change 3 + dst.val * S ≤ 3 + dst.val * S + s.val ∧
      3 + dst.val * S + s.val < 3 + (dst.val + 1) * S
    have := s.isLt; constructor <;> nlinarith
  simp only [placeBlock, ha, and_self, ↓reduceDIte]
  exact congr_arg v (Fin.ext (by change 3 + dst.val * S + s.val - (3 + dst.val * S) = s.val; omega))

private lemma not_in_block_range_of_ne {S : ℕ} {dst b : Fin 6} (hb : b ≠ dst) (s : Fin S) :
    ¬ (3 + dst.val * S ≤ 3 + b.val * S + s.val ∧
      3 + b.val * S + s.val < 3 + (dst.val + 1) * S) := by
  have := s.isLt; have hbne : b.val ≠ dst.val := fun h ↦ hb (Fin.ext h)
  intro ⟨_, _⟩
  rcases lt_trichotomy b.val dst.val with hlt | heq | hgt
  · have : b.val + 1 ≤ dst.val := hlt; nlinarith
  · exact hbne heq
  · have : dst.val + 1 ≤ b.val := hgt; nlinarith

private lemma placeBlock_hblock_of_ne {S : ℕ} {dst b : Fin 6} (hb : b ≠ dst) (v : Fin S → ℝ)
    (s : Fin S) : placeBlock dst v (hblock b s) = 0 := by
  simp [placeBlock, hblock, not_in_block_range_of_ne hb s]

private lemma placeBlock_lt_three {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) {a : Fin (6 * S + 3)}
    (ha : a.val < 3) : placeBlock dst v a = 0 := by
  simp [placeBlock, show ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S) by omega]

private lemma ln_placeBlock_lt_three {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ)
    {a : Fin (2 * (6 * S + 3))} (ha : a.val < 3) :
    NeuralNetwork.layerNorm 0 1 0 (antipodalVec (placeBlock dst v)) a = 0 :=
  layerNorm_zero_antipodalVec_eq_zero_of_eq_zero _
    (placeBlock_lt_three dst v (a := ⟨a.val, by omega⟩) (by dsimp; exact ha))

private lemma ln_placeBlock_fblock_ne {S : ℕ} {dst b : Fin 6} (hb : b ≠ dst) (v : Fin S → ℝ)
    (s : Fin S) :
    NeuralNetwork.layerNorm 0 1 0 (antipodalVec (placeBlock dst v)) (fblock b s) = 0 :=
  layerNorm_zero_antipodalVec_eq_zero_of_eq_zero _ (placeBlock_hblock_of_ne hb v s)

private lemma norm_toLp_placeBlock {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) :
    ‖WithLp.toLp 2 (placeBlock dst v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  let embIdx : Fin S ↪ Fin (6 * S + 3) := ⟨hblock dst, fun s₁ s₂ h ↦ Fin.ext (by
    have hv := congr_arg Fin.val h
    change 3 + dst.val * S + s₁.val = 3 + dst.val * S + s₂.val at hv; omega)⟩
  let f : Fin (6 * S + 3) → ℝ := fun a ↦ ‖(WithLp.toLp 2 (placeBlock dst v)).ofLp a‖ ^ 2
  change ∑ a : Fin (6 * S + 3), f a = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embIdx))]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ‖placeBlock dst v (hblock dst s)‖ ^ 2 = ‖v s‖ ^ 2; rw [placeBlock_hblock_self]
  · intro a _ hnot
    have hzero : placeBlock dst v a = 0 := by
      by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
      · exfalso; apply hnot; rw [Finset.mem_map]
        exact ⟨⟨a.val - (3 + dst.val * S), sub_block_lt dst ha⟩, Finset.mem_univ _,
          Fin.ext (by change 3 + dst.val * S + (a.val - (3 + dst.val * S)) = a.val; omega)⟩
      · simp [placeBlock, ha]
    simp [f, hzero]

private def constDepthEmb {S : ℕ} (s : Fin S) : Fin (2 * (6 * S + 3)) → ℝ :=
  fun a ↦ if ha : a.val < 6 * S + 3 then placeBlock 0 (oneHotVec s) ⟨a.val, ha⟩ else 0

private lemma constDepthEmb_fblock0 {S : ℕ} (s t : Fin S) :
    constDepthEmb s (fblock 0 t) = oneHotVec s t := by
  simpa [constDepthEmb, (hblock 0 t).isLt, fblock] using placeBlock_hblock_self 0 (oneHotVec s) t

private lemma constDepthEmb_fblock_ne {S : ℕ} (s : Fin S) {b : Fin 6} (hb : b ≠ 0) (t : Fin S) :
    constDepthEmb s (fblock b t) = 0 := by
  simpa [constDepthEmb, (hblock b t).isLt, fblock] using placeBlock_hblock_of_ne hb (oneHotVec s) t

private lemma constDepthEmb_lt_three {S : ℕ} (s : Fin S) {a : Fin (2 * (6 * S + 3))}
    (ha : a.val < 3) : constDepthEmb s a = 0 := by
  simpa [constDepthEmb, show a.val < 6 * S + 3 by omega] using
    placeBlock_lt_three 0 (oneHotVec s) ha

private def blockCopyMat {S : ℕ} (src dst : Fin 6) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of fun a c ↦
    if ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S then
      if c = fblock src ⟨a.val - (3 + dst.val * S), sub_block_lt dst ha⟩ then 1 else 0 else 0

private lemma blockCopyMat_mulVec_self {S : ℕ} (src dst : Fin 6)
    (x : Fin (2 * (6 * S + 3)) → ℝ) (s : Fin S) :
    (blockCopyMat src dst).mulVec x (fblock dst s) = x (fblock src s) := by
  have ha : 3 + dst.val * S ≤ (fblock dst s).val ∧
      (fblock dst s).val < 3 + (dst.val + 1) * S := by
    rw [fblock_val]; have := s.isLt; constructor <;> nlinarith
  simp only [blockCopyMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, and_self, ↓reduceDIte,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congr_arg x (congr_arg (fblock src) (Fin.ext (by dsimp; rw [fblock_val]; omega)))

private lemma blockCopyMat_mulVec_of_not_range {S : ℕ} (src dst : Fin 6)
    (x : Fin (2 * (6 * S + 3)) → ℝ) {a : Fin (2 * (6 * S + 3))}
    (ha : ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S)) :
    (blockCopyMat src dst).mulVec x a = 0 := by
  simp [blockCopyMat, Matrix.mulVec, dotProduct, ha]

private lemma blockCopyMat_mulVec_fblock_of_ne {S : ℕ} (src : Fin 6) {dst b : Fin 6} (hb : b ≠ dst)
    (x : Fin (2 * (6 * S + 3)) → ℝ) (s : Fin S) :
    (blockCopyMat src dst).mulVec x (fblock b s) = 0 :=
  blockCopyMat_mulVec_of_not_range src dst x
    (by rw [fblock_val]; exact not_in_block_range_of_ne hb s)

private def antipodalWriteMat {S : ℕ} (src dst : Fin 6) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of fun a c ↦
    if a.val < 6 * S + 3 then
      if hb : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S then
        if c = fblock src ⟨a.val - (3 + dst.val * S), sub_block_lt dst hb⟩ then 1 else 0 else 0
    else
      let a' := a.val - (6 * S + 3)
      if hb : 3 + dst.val * S ≤ a' ∧ a' < 3 + (dst.val + 1) * S then
        if c = fblock src ⟨a' - (3 + dst.val * S), sub_block_lt dst hb⟩ then -1 else 0 else 0

private lemma antipodalWriteMat_mulVec {S : ℕ} (src dst : Fin 6)
    (z : Fin (2 * (6 * S + 3)) → ℝ) :
    (antipodalWriteMat src dst).mulVec z =
      antipodalVec (placeBlock dst (fun s ↦ z (fblock src s))) := by
  ext a; by_cases h1 : a.val < 6 * S + 3
  · simp only [antipodalWriteMat, Matrix.mulVec, dotProduct, Matrix.of_apply, h1, ↓reduceIte,
      ↓reduceDIte, antipodalVec_def, placeBlock]
    by_cases hb : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S <;> simp [hb]
  · simp only [antipodalWriteMat, Matrix.mulVec, dotProduct, Matrix.of_apply, h1, ↓reduceIte,
      ↓reduceDIte, antipodalVec_def, placeBlock]
    by_cases hb : 3 + dst.val * S ≤ a.val - (6 * S + 3) ∧
        a.val - (6 * S + 3) < 3 + (dst.val + 1) * S <;> simp [hb]

private def outReadout (S : ℕ) : NeuralNetwork.AffineLayer (2 * (6 * S + 3)) S where
  weight := Matrix.of fun x c ↦ if c = fblock 5 x then 1 else 0
  bias := 0

private lemma outReadout_eval {S : ℕ} (z : Fin (2 * (6 * S + 3)) → ℝ) (x : Fin S) :
    (outReadout S).eval z x = z (fblock 5 x) := by
  simp [outReadout, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

private lemma ffn_antipodal_relu_eval {S : ℕ} (src dst : Fin 6)
    (w : AttnOnlyLayer (2 * (6 * S + 3)) 1) (z : Fin (2 * (6 * S + 3)) → ℝ) :
    (ModifiedLayer.mk w (blockCopyMat src src) (antipodalWriteMat src dst)).ffnEval z =
      antipodalVec (placeBlock dst (fun s ↦ NeuralNetwork.relu (z (fblock src s)))) := by
  rw [ModifiedLayer.ffnEval_def, antipodalWriteMat_mulVec]; congr 1; ext a
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp only [placeBlock, ha, and_self, ↓reduceDIte, NeuralNetwork.multidimAct_apply]
    rw [blockCopyMat_mulVec_self]
  · simp [placeBlock, ha]

private lemma modifiedLayer_eval_antipodal_fblock_ne {S T : ℕ} (src dst : Fin 6) {b : Fin 6}
    (hb : b ≠ dst) (w : AttnOnlyLayer (2 * (6 * S + 3)) 1)
    (X : Fin T → Fin (2 * (6 * S + 3)) → ℝ) (n : Fin T) (s : Fin S) :
    (ModifiedLayer.mk w (blockCopyMat src src) (antipodalWriteMat src dst)).eval 0 X n
      (fblock b s) = w.eval X n (fblock b s) := by
  rw [ModifiedLayer.eval_apply, ffn_antipodal_relu_eval, Pi.add_apply,
    ln_placeBlock_fblock_ne hb, zero_add]

/-! ### Case $k = 0$: Exact Uniform Empirical Frequency -/

private noncomputable def constDepthModelZero (S : ℕ) :
    ModifiedTransformer S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) where
  emb := constDepthEmb
  layers ℓ :=
    let hd := if ℓ.val < 2 then ⟨0, 0, 0, 0, 0⟩ else ⟨0, 0, blockCopyMat 0 5, 0, 0⟩
    ⟨AttnOnlyLayer.singleHead hd, blockCopyMat 0 0, antipodalWriteMat 0 1⟩
  outLinear := outReadout S

private lemma modifiedRepresentsCondKGram_zero (S : ℕ) :
    ModifiedRepresentsCondKGram 0 S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) := by
  rw [modifiedRepresentsCondKGram_iff]; intro T hT ε hε
  refine ⟨constDepthModelZero S, fun seq _ x ↦ ?_⟩
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, by omega⟩
  have hid_blk : ∀ (X : Fin T → Fin (2 * (6 * S + 3)) → ℝ) (ℓ : Fin 3) (_ : ℓ.val < 2)
      {b : Fin 6} (_ : b ≠ 1) (n : Fin T) (s : Fin S),
      ((constDepthModelZero S).layers ℓ).eval 0 X n (fblock b s) = X n (fblock b s) := by
    intro X ℓ hℓ b hb n s; simp only [constDepthModelZero, hℓ, ↓reduceIte]
    rw [modifiedLayer_eval_antipodal_fblock_ne 0 1 hb, AttnOnlyLayer.eval_singleHead,
      Pi.add_apply, RelPosHead.eval_apply]; simp
  have hhid2_blk : ∀ {b : Fin 6} (_ : b ≠ 1) (n : Fin T) (s : Fin S),
      (constDepthModelZero S).hiddenAt 0 seq 2 (by omega) n (fblock b s) =
        constDepthEmb (seq n) (fblock b s) := fun hb n s ↦ by
    rw [ModifiedTransformer.hiddenAt_succ, hid_blk _ ⟨1, by omega⟩ (show 1 < 2 by omega) hb,
      ModifiedTransformer.hiddenAt_succ, hid_blk _ ⟨0, by omega⟩ (show 0 < 2 by omega) hb]
    simp [constDepthModelZero]
  let hd3 : RelPosHead (2 * (6 * S + 3)) := ⟨0, 0, blockCopyMat 0 5, 0, 0⟩
  let X2 := (constDepthModelZero S).hiddenAt 0 seq 2 (by omega)
  have hhid3_blk5 : (constDepthModelZero S).finalHidden 0 seq last (fblock 5 x) =
      hd3.eval X2 last (fblock 5 x) := by
    rw [ModifiedTransformer.finalHidden_def, ModifiedTransformer.hiddenAt_succ]
    change ((constDepthModelZero S).layers ⟨2, by omega⟩).eval 0 X2 last (fblock 5 x) = _
    simp only [constDepthModelZero, show ¬ ((⟨2, by omega⟩ : Fin 3).val < 2) by simp, ↓reduceIte]
    rw [modifiedLayer_eval_antipodal_fblock_ne 0 1 (by decide), AttnOnlyLayer.eval_singleHead,
      Pi.add_apply]
    dsimp only [X2]
    rw [hhid2_blk (b := 5) (by decide), constDepthEmb_fblock_ne (seq last) (by decide), zero_add]
  have hmatch_eq : matchIndices 0 seq last = NeuralNetwork.causalMask T last := by
    ext i; simp [mem_matchIndices_iff, NeuralNetwork.mem_causalMask_iff, historyMatches_iff]
  have hlogit : (constDepthModelZero S).logits 0 seq last x = condKGram 0 seq x := by
    rw [ModifiedTransformer.logits_apply]
    change (outReadout S).eval ((constDepthModelZero S).finalHidden 0 seq last) x = _
    rw [outReadout_eval, hhid3_blk5, RelPosHead.eval_apply]
    have hsc : ∀ j : Fin T, hd3.score X2 last j = 0 := fun _ ↦ by simp [hd3]
    have hsum : ∑ i ∈ NeuralNetwork.causalMask T last, hd3.attnWeights X2 last i *
          (hd3.wV.mulVec (X2 i + hd3.posV (last.val - i.val))) (fblock 5 x) =
        ∑ i ∈ NeuralNetwork.causalMask T last,
          ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ * oneHotVec (seq i) x := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hd3.attnWeights_of_mem _ last hi]
      simp only [hsc, Finset.softmax_const (NeuralNetwork.causalMask_nonempty last) 0 i]; congr 1
      change (blockCopyMat 0 5).mulVec (X2 i + 0) (fblock 5 x) = _
      rw [add_zero, blockCopyMat_mulVec_self]
      dsimp only [X2]; rw [hhid2_blk (b := 0) (by decide), constDepthEmb_fblock0]
    rw [hsum, condKGram_eq_sum_oneHotVec 0 hT_pos seq x]
    change _ = (∑ i ∈ matchIndices 0 seq last, oneHotVec (seq i) x) /
      ((matchIndices 0 seq last).card : ℝ)
    rw [hmatch_eq, ← Finset.mul_sum, inv_mul_eq_div]
  rw [ModifiedTransformer.predict_of_pos hT_pos]
  change |NeuralNetwork.relu ((constDepthModelZero S).logits 0 seq last x) - condKGram 0 seq x| < ε
  rw [hlogit, NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 0 seq x), sub_self, abs_zero]
  exact hε

/-! ### Case $k \ge 1$: 3-Layer High-Temperature Construction -/

private def slot12ProjMat (S : ℕ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of fun a c ↦ if (a = fslot1 S ∨ a = fslot2 S) ∧ c = a then 1 else 0

private def posQueryMat (S : ℕ) (κ : ℝ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of fun a c ↦
    if a = fslot1 S then if 3 ≤ c.val ∧ c.val < 3 + S then κ else 0
    else if a = fslot2 S then if 3 ≤ c.val ∧ c.val < 3 + S then 1 else 0
    else 0

private lemma sum_block0_eq {S : ℕ} (v : Fin (2 * (6 * S + 3)) → ℝ) :
    (∑ c : Fin (2 * (6 * S + 3)), if 3 ≤ c.val ∧ c.val < 3 + S then v c else 0) =
      ∑ s : Fin S, v (fblock 0 s) := by
  let emb0 : Fin S ↪ Fin (2 * (6 * S + 3)) :=
    ⟨fblock 0, fun s₁ s₂ h ↦ Fin.ext (by
      have hv := congr_arg Fin.val h; simp [fblock_val] at hv; omega)⟩
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin (2 * (6 * S + 3)))).filter
      (fun c ↦ 3 ≤ c.val ∧ c.val < 3 + S) = Finset.univ.map emb0 := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨c.val - 3, by omega⟩, Fin.ext ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    · change (fblock 0 ⟨c.val - 3, _⟩).val = c.val; simp [fblock_val]; omega
    · subst hs; change 3 ≤ (fblock 0 s).val ∧ (fblock 0 s).val < 3 + S
      have := s.isLt; simp [fblock_val]
  rw [hfilt, Finset.sum_map]; rfl

private lemma dotProduct_slot12_posQuery {S : ℕ} (κ : ℝ) (u v : Fin (2 * (6 * S + 3)) → ℝ)
    {s₀ : Fin S} (hv0 : ∀ s : Fin S, v (fblock 0 s) = oneHotVec s₀ s) :
    dotProduct ((slot12ProjMat S).mulVec u) ((posQueryMat S κ).mulVec v) =
      u (fslot1 S) * κ + u (fslot2 S) := by
  have hmul1 : ∀ a, (slot12ProjMat S).mulVec u a =
      if a = fslot1 S ∨ a = fslot2 S then u a else 0 := fun a ↦ by
    by_cases ha : a = fslot1 S ∨ a = fslot2 S <;>
      simp [slot12ProjMat, Matrix.mulVec, dotProduct, ha]
  have hsum_v : ∑ s : Fin S, v (fblock 0 s) = 1 := by simp_rw [hv0]; exact sum_oneHotVec s₀
  have hq1 : (posQueryMat S κ).mulVec v (fslot1 S) = κ := by
    simp only [posQueryMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte, ite_mul,
      zero_mul]
    rw [show (∑ x : Fin (2 * (6 * S + 3)), if 3 ≤ x.val ∧ x.val < 3 + S then κ * v x else 0) =
      κ * ∑ x : Fin (2 * (6 * S + 3)), if 3 ≤ x.val ∧ x.val < 3 + S then v x else 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      sum_block0_eq, hsum_v, mul_one]
  have hne21 : fslot2 S ≠ fslot1 S := fun h ↦ by
    have hv := congr_arg Fin.val h; change 2 = 1 at hv; omega
  have hq2 : (posQueryMat S κ).mulVec v (fslot2 S) = 1 := by
    simp only [posQueryMat, Matrix.mulVec, dotProduct, Matrix.of_apply, hne21, ↓reduceIte,
      ite_mul, one_mul, zero_mul]
    rw [sum_block0_eq, hsum_v]
  rw [dotProduct]; simp_rw [hmul1]
  have hpair : (Finset.univ : Finset (Fin (2 * (6 * S + 3)))).filter
      (fun a ↦ a = fslot1 S ∨ a = fslot2 S) = {fslot1 S, fslot2 S} := by ext a; simp
  rw [show (∑ a : Fin (2 * (6 * S + 3)),
      (if a = fslot1 S ∨ a = fslot2 S then u a else 0) * ((posQueryMat S κ).mulVec v a)) =
      ∑ a ∈ {fslot1 S, fslot2 S}, u a * ((posQueryMat S κ).mulVec v a) by
    rw [← hpair, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    Finset.sum_pair hne21.symm, hq1, hq2, mul_one]

private noncomputable def posKWindow (W : ℕ → Prop) [DecidablePred W] (S : ℕ) (lag : ℕ) :
    Fin (2 * (6 * S + 3)) → ℝ :=
  fun a ↦ if W lag then
    if a = fslot1 S then 1 else if a = fslot2 S then (lag : ℝ) * Real.log 3 else 0 else 0

private lemma score_posWindow {T S : ℕ} (W : ℕ → Prop) [DecidablePred W] (κ : ℝ)
    (wV : Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ)
    (posV : ℕ → Fin (2 * (6 * S + 3)) → ℝ) (X : Fin T → Fin (2 * (6 * S + 3)) → ℝ)
    {seq : Fin T → Fin S} (hX_lt3 : ∀ t (a : Fin (2 * (6 * S + 3))), a.val < 3 → X t a = 0)
    (hX_blk0 : ∀ t s, X t (fblock 0 s) = oneHotVec (seq t) s) (i j : Fin T) :
    (RelPosHead.mk (posQueryMat S κ) (slot12ProjMat S) wV (posKWindow W S) posV).score X i j =
      if W (i.val - j.val) then κ * 1 + ((i.val - j.val : ℕ) : ℝ) * Real.log 3 else 0 := by
  rw [RelPosHead.score_def]; dsimp only; rw [dotProduct_slot12_posQuery κ _ _ (hX_blk0 i)]
  have hx1 : X j (fslot1 S) = 0 := hX_lt3 j (fslot1 S) (show 1 < 3 by omega)
  have hx2 : X j (fslot2 S) = 0 := hX_lt3 j (fslot2 S) (show 2 < 3 by omega)
  have hne12 : fslot2 S ≠ fslot1 S := fun h ↦ by
    have hv := congr_arg Fin.val h; change 2 = 1 at hv; omega
  simp only [Pi.add_apply, hx1, hx2, zero_add, posKWindow]
  by_cases hw : W (i.val - j.val) <;> simp [hw, hne12]

private def posV2 (k S : ℕ) (lag : ℕ) : Fin (2 * (6 * S + 3)) → ℝ :=
  fun a ↦ if (1 ≤ lag ∧ lag ≤ k) ∧ a = fslot0 S then (3 : ℝ) ^ lag else 0

private def layer2ValMat (S : ℕ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of (fun a c ↦ if a = fslot0 S ∧ c = fslot0 S then 1 else 0) + blockCopyMat 0 3

private lemma layer2ValMat_mulVec_fslot0 {S : ℕ} (x : Fin (2 * (6 * S + 3)) → ℝ) :
    (layer2ValMat S).mulVec x (fslot0 S) = x (fslot0 S) := by
  rw [layer2ValMat, Matrix.add_mulVec, Pi.add_apply,
    blockCopyMat_mulVec_of_not_range 0 3 x (by simp [fslot0]), add_zero]
  simp [Matrix.mulVec, dotProduct]

private lemma layer2ValMat_mulVec_fblock3 {S : ℕ} (x : Fin (2 * (6 * S + 3)) → ℝ) (s : Fin S) :
    (layer2ValMat S).mulVec x (fblock 3 s) = x (fblock 0 s) := by
  rw [layer2ValMat, Matrix.add_mulVec, Pi.add_apply, blockCopyMat_mulVec_self]
  have hne : fblock 3 s ≠ fslot0 S := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [fblock_val, fslot0] at hv
  rw [show (Matrix.of (fun a c : Fin (2 * (6 * S + 3)) ↦
    if a = fslot0 S ∧ c = fslot0 S then (1 : ℝ) else 0)).mulVec x (fblock 3 s) = 0 by
    simp [Matrix.mulVec, dotProduct, hne], zero_add]

private lemma layer2ValMat_mulVec_other {S : ℕ} (x : Fin (2 * (6 * S + 3)) → ℝ)
    {a : Fin (2 * (6 * S + 3))} (ha0 : a ≠ fslot0 S)
    (ha3 : ¬ (3 + 3 * S ≤ a.val ∧ a.val < 3 + 4 * S)) :
    (layer2ValMat S).mulVec x a = 0 := by
  rw [layer2ValMat, Matrix.add_mulVec, Pi.add_apply,
    show (Matrix.of (fun r c : Fin (2 * (6 * S + 3)) ↦
      if r = fslot0 S ∧ c = fslot0 S then (1 : ℝ) else 0)).mulVec x a = 0 by
      simp [Matrix.mulVec, dotProduct, ha0],
    blockCopyMat_mulVec_of_not_range 0 3 x (by simpa using ha3), add_zero]

private def slot0BlockMat {S : ℕ} (src : Fin 6) (c0 cB : ℝ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  Matrix.of fun a c ↦
    if a = fslot0 S then if c = fslot0 S then c0 else 0
    else if ha : 3 ≤ a.val ∧ a.val < 3 + S then
      if c = fblock src ⟨a.val - 3, by omega⟩ then cB else 0 else 0

private lemma slot0BlockMat_mulVec_fslot0 {S : ℕ} (src : Fin 6) (c0 cB : ℝ)
    (u : Fin (2 * (6 * S + 3)) → ℝ) :
    (slot0BlockMat src c0 cB).mulVec u (fslot0 S) = c0 * u (fslot0 S) := by
  simp [slot0BlockMat, Matrix.mulVec, dotProduct]

private lemma slot0BlockMat_mulVec_fblock0 {S : ℕ} (src : Fin 6) (c0 cB : ℝ)
    (u : Fin (2 * (6 * S + 3)) → ℝ) (s : Fin S) :
    (slot0BlockMat src c0 cB).mulVec u (fblock 0 s) = cB * u (fblock src s) := by
  have hne : fblock 0 s ≠ fslot0 S := fun h ↦ by
    have := congr_arg Fin.val h; simp [fblock_val, fslot0] at this
  have ha : 3 ≤ (fblock 0 s).val ∧ (fblock 0 s).val < 3 + S := by
    simp only [fblock_val, Fin.val_zero, zero_mul, add_zero]; have := s.isLt; omega
  simp only [slot0BlockMat, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte, ha,
    and_self, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  exact congr_arg _ (congr_arg u (congr_arg (fblock src) (Fin.ext (by simp [fblock_val]))))

private noncomputable def layer3KeyMat (S : ℕ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  slot0BlockMat 4 1 (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹

private noncomputable def layer3QueryMat (S : ℕ) (κ₃ : ℝ) :
    Matrix (Fin (2 * (6 * S + 3))) (Fin (2 * (6 * S + 3))) ℝ :=
  slot0BlockMat 2 (2 * κ₃) (2 * κ₃ * (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹)

private lemma dotProduct_layer3Key_layer3Query {S : ℕ} (κ₃ : ℝ)
    (u v : Fin (2 * (6 * S + 3)) → ℝ) :
    dotProduct ((layer3KeyMat S).mulVec u) ((layer3QueryMat S κ₃).mulVec v) =
      2 * κ₃ * (u (fslot0 S) * v (fslot0 S) +
        (((6 * S + 3 : ℕ) : ℝ))⁻¹ * ∑ s : Fin S, u (fblock 4 s) * v (fblock 2 s)) := by
  have hk_other : ∀ a : Fin (2 * (6 * S + 3)), a ≠ fslot0 S → ¬ (3 ≤ a.val ∧ a.val < 3 + S) →
      (layer3KeyMat S).mulVec u a = 0 := fun a ha0 hab ↦ by
    simp [layer3KeyMat, slot0BlockMat, Matrix.mulVec, dotProduct, ha0, hab]
  rw [dotProduct]
  let g : Fin (2 * (6 * S + 3)) → ℝ := fun a ↦
    (layer3KeyMat S).mulVec u a * (layer3QueryMat S κ₃).mulVec v a
  change ∑ a : Fin (2 * (6 * S + 3)), g a = _
  have hpt : ∀ a, g a = (if a = fslot0 S then g (fslot0 S) else 0) +
      (if 3 ≤ a.val ∧ a.val < 3 + S then g a else 0) := fun a ↦ by
    by_cases ha0 : a = fslot0 S
    · subst ha0; simp [show ¬ (3 ≤ (fslot0 S).val ∧ (fslot0 S).val < 3 + S) by simp [fslot0]]
    · by_cases hab : 3 ≤ a.val ∧ a.val < 3 + S <;> simp [ha0, hab, g, hk_other a ha0]
  rw [Finset.sum_congr rfl fun a _ ↦ hpt a, Finset.sum_add_distrib,
    show (∑ a : Fin (2 * (6 * S + 3)), if a = fslot0 S then g (fslot0 S) else 0) = g (fslot0 S)
      by simp, sum_block0_eq]
  simp only [g, layer3KeyMat, layer3QueryMat, slot0BlockMat_mulVec_fslot0,
    slot0BlockMat_mulVec_fblock0, one_mul]
  have hsq : (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ =
      (((6 * S + 3 : ℕ) : ℝ))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [show (∑ s : Fin S, (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * u (fblock 4 s) *
      (2 * κ₃ * (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * v (fblock 2 s))) =
      2 * κ₃ * ((((6 * S + 3 : ℕ) : ℝ))⁻¹ * ∑ s : Fin S, u (fblock 4 s) * v (fblock 2 s)) by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * u (fblock 4 s) *
      (2 * κ₃ * (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * v (fblock 2 s)) =
      2 * κ₃ * (((Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ *
        (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹) * (u (fblock 4 s) * v (fblock 2 s))) by ring, hsq]]
  ring

private noncomputable def constDepthHead1 (k S : ℕ) (κ : ℝ) : RelPosHead (2 * (6 * S + 3)) :=
  ⟨posQueryMat S κ, slot12ProjMat S, blockCopyMat 0 1, posKWindow (· < k) S, 0⟩
private noncomputable def constDepthHead2 (k S : ℕ) (κ : ℝ) : RelPosHead (2 * (6 * S + 3)) :=
  ⟨posQueryMat S κ, slot12ProjMat S, layer2ValMat S,
    posKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S, posV2 k S⟩
private noncomputable def constDepthHead3 (S : ℕ) (κ₃ : ℝ) : RelPosHead (2 * (6 * S + 3)) :=
  ⟨layer3QueryMat S κ₃, layer3KeyMat S, blockCopyMat 0 5, 0, 0⟩

private noncomputable def constDepthModel (k S : ℕ) (κ κ₃ : ℝ) :
    ModifiedTransformer S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) where
  emb := constDepthEmb
  layers ℓ :=
    if ℓ.val = 0 then
      ⟨AttnOnlyLayer.singleHead (constDepthHead1 k S κ), blockCopyMat 1 1, antipodalWriteMat 1 2⟩
    else if ℓ.val = 1 then
      ⟨AttnOnlyLayer.singleHead (constDepthHead2 k S κ), blockCopyMat 3 3, antipodalWriteMat 3 4⟩
    else
      ⟨AttnOnlyLayer.singleHead (constDepthHead3 S κ₃),
        blockCopyMat 0 0, antipodalWriteMat 0 1⟩
  outLinear := outReadout S

/-! ### Ideal High-Temperature Limits for Layers 1, 2, and 3 -/

private noncomputable def unitQueryVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) :
    Fin S → ℝ :=
  ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ • ternaryQueryVec k seq n

private noncomputable def unitKeyVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T) :
    Fin S → ℝ :=
  if i.val = 0 then oneHotVec (seq i)
  else ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ • ternaryKeyVec k seq i

private noncomputable def idealZ (k : ℕ) {T : ℕ} (i : Fin T) : ℝ :=
  if i.val = 0 then 0 else 3 * ((3 : ℝ) ^ (min k i.val) + 1) / 4

private noncomputable def idealScore3 (k : ℕ) {T S : ℕ} (κ₃ : ℝ) (seq : Fin T → Fin S)
    (n i : Fin T) : ℝ :=
  2 * κ₃ * (idealZ k i * idealZ k n + dotProduct (unitKeyVec k seq i) (unitQueryVec k seq n))

private noncomputable def idealPredict (k : ℕ) {T S : ℕ} (hT : 0 < T) (κ₃ : ℝ)
    (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  NeuralNetwork.relu (∑ i ∈ NeuralNetwork.causalMask T last,
    (NeuralNetwork.causalMask T last).softmax (idealScore3 k κ₃ seq last) i *
      oneHotVec (seq i) x)

private lemma norm_toLp_unitQueryVec {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (n : Fin T) :
    ‖WithLp.toLp 2 (unitQueryVec k seq n)‖ = 1 := by
  have hpos := norm_toLp_ternaryQueryVec_pos hk seq n
  rw [show WithLp.toLp 2 (unitQueryVec k seq n) =
    ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ • WithLp.toLp 2 (ternaryQueryVec k seq n) by
    ext s; rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma norm_toLp_unitKeyVec {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (i : Fin T) :
    ‖WithLp.toLp 2 (unitKeyVec k seq i)‖ = 1 := by
  by_cases hi0 : i.val = 0
  · simp [unitKeyVec, hi0]
  · have hpos := norm_toLp_ternaryKeyVec_pos hk seq (i := i) (by omega)
    rw [show WithLp.toLp 2 (unitKeyVec k seq i) =
      ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ • WithLp.toLp 2 (ternaryKeyVec k seq i) by
      ext s; simp [unitKeyVec, hi0],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma dotProduct_unit_self {S : ℕ} {w : Fin S → ℝ} (hw : ‖WithLp.toLp 2 w‖ = 1) :
    dotProduct w w = 1 := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by rw [hw, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)] at hsq
  rw [dotProduct, show (∑ s : Fin S, w s * w s) = ∑ s : Fin S, ‖w s‖ ^ 2 from
    Finset.sum_congr rfl fun s _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq], hsq]

private lemma two_mul_dotProduct_eq_two_sub_norm_sq {S : ℕ} {u v : Fin S → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    2 * dotProduct u v = 2 - ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 := by
  have hdiff : ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = ∑ s : Fin S, (u s - v s) ^ 2 := by
    rw [show WithLp.toLp 2 u - WithLp.toLp 2 v = WithLp.toLp 2 (u - v) by ext s; rfl,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hexp : (∑ s : Fin S, (u s - v s) ^ 2) =
      dotProduct u u + dotProduct v v - 2 * dotProduct u v := by
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [dotProduct_unit_self hu, dotProduct_unit_self hv]

private lemma dotProduct_unit_le_one {S : ℕ} {u v : Fin S → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) : dotProduct u v ≤ 1 := by
  linarith [two_mul_dotProduct_eq_two_sub_norm_sq hu hv,
    sq_nonneg ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖]

private lemma tendsto_idealPredict_condKGram {k T S : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    (seq : Fin T → Fin S) (hne : (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty) (x : Fin S) :
    Filter.Tendsto (fun κ₃ ↦ idealPredict k (by omega) κ₃ seq x) Filter.atTop
      (nhds (condKGram k seq x)) := by
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  let M := matchIndices k seq last
  have hMs : M ⊆ NeuralNetwork.causalMask T last := by
    dsimp only [M]; rw [matchIndices_def]; exact Finset.filter_subset _ _
  let zStar : ℝ := 3 * ((3 : ℝ) ^ k + 1) / 4
  have hz_last : idealZ k last = zStar := by
    simp [idealZ, show last.val ≠ 0 by dsimp [last]; omega,
      Nat.min_eq_left (show k ≤ last.val by dsimp [last]; omega), zStar]
  have hzStar_ge : 3 ≤ zStar := by
    dsimp only [zStar]
    linarith [show (3 : ℝ) ≤ (3 : ℝ) ^ k by simpa using pow_le_pow_right₀ (a := 3) (by norm_num) hk]
  let c : ℝ := 2 * (zStar ^ 2 + 1)
  let δ : ℝ := ((3 : ℝ) ^ (-(k : ℤ))) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (zpow_pos (by norm_num) _)
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]
    nlinarith [zpow_le_one_of_nonpos₀ (a := (3 : ℝ)) (by norm_num) (show -(k : ℤ) ≤ 0 by omega),
      (zpow_pos (a := (3 : ℝ)) (by norm_num) (-(k : ℤ))).le]
  have hon : ∀ᶠ κ₃ in Filter.atTop, ∀ i ∈ M, |idealScore3 k κ₃ seq last i - κ₃ * c| ≤ 0 :=
    Filter.Eventually.of_forall fun κ₃ i hiM ↦ by
      have hik : k ≤ i.val := le_val_of_mem_matchIndices hiM
      have hi_ne0 : i.val ≠ 0 := by omega
      have hzi : idealZ k i = zStar := by simp [idealZ, hi_ne0, Nat.min_eq_left hik, zStar]
      have hv_eq_u : unitKeyVec k seq i = unitQueryVec k seq last := by
        simp [unitKeyVec, hi_ne0, unitQueryVec,
          ternaryKeyVec_eq_ternaryQueryVec_of_historyMatches (mem_matchIndices_iff.mp hiM).2]
      have hdot : dotProduct (unitKeyVec k seq i) (unitQueryVec k seq last) = 1 := by
        rw [hv_eq_u]; exact dotProduct_unit_self (norm_toLp_unitQueryVec hk seq last)
      rw [show idealScore3 k κ₃ seq last i = κ₃ * c by
        simp only [idealScore3, hzi, hz_last, hdot, c]; ring]; simp
  have hoff : ∀ᶠ κ₃ in Filter.atTop, ∀ j ∈ NeuralNetwork.causalMask T last, j ∉ M →
      idealScore3 k κ₃ seq last j ≤ κ₃ * (c - δ) + 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with κ₃ hκ₃ j hj hjM
    have hj_le : j.val ≤ last.val := NeuralNetwork.mem_causalMask_iff.mp hj
    have hnot : ¬ HistoryMatches k seq j last := fun hm ↦ hjM (mem_matchIndices_iff.mpr ⟨hj_le, hm⟩)
    have hsc_le : 2 * (idealZ k j * idealZ k last +
        dotProduct (unitKeyVec k seq j) (unitQueryVec k seq last)) ≤ c - δ := by
      by_cases hjk : k ≤ j.val
      · have hj_ne0 : j.val ≠ 0 := by omega
        have hzj : idealZ k j = zStar := by simp [idealZ, hj_ne0, Nat.min_eq_left hjk, zStar]
        have herr := (lemma_normerror hk seq hjk (by dsimp [last]; omega) hnot).2.2
        rw [← (by ext s; simp [unitKeyVec, hj_ne0, unitQueryVec] :
          WithLp.toLp 2 (unitKeyVec k seq j) - WithLp.toLp 2 (unitQueryVec k seq last) =
            (‖WithLp.toLp 2 (ternaryKeyVec k seq j)‖⁻¹ • WithLp.toLp 2 (ternaryKeyVec k seq j)) -
            (‖WithLp.toLp 2 (ternaryQueryVec k seq last)‖⁻¹ •
              WithLp.toLp 2 (ternaryQueryVec k seq last)))] at herr
        have hsq : δ ≤ ‖WithLp.toLp 2 (unitKeyVec k seq j) -
            WithLp.toLp 2 (unitQueryVec k seq last)‖ ^ 2 :=
          pow_le_pow_left₀ (zpow_pos (by norm_num) _).le herr 2
        have hpol := two_mul_dotProduct_eq_two_sub_norm_sq
          (norm_toLp_unitKeyVec hk seq j) (norm_toLp_unitQueryVec hk seq last)
        rw [hzj, hz_last]; dsimp only [c]; linarith
      · have hzj_le : idealZ k j ≤ zStar - 3 / 2 := by
          by_cases hj0 : j.val = 0
          · simp only [idealZ, hj0, ↓reduceIte]; linarith
          · simp only [idealZ, hj0, ↓reduceIte]
            have hpow : (3 : ℝ) ^ (min k j.val) ≤ (3 : ℝ) ^ (k - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h3k_split : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
            have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
            dsimp only [zStar]; linarith
        have hdot_le := dotProduct_unit_le_one
          (norm_toLp_unitKeyVec hk seq j) (norm_toLp_unitQueryVec hk seq last)
        rw [hz_last]
        have hmul_le := mul_le_mul_of_nonneg_right hzj_le (show 0 ≤ zStar by linarith)
        dsimp only [c]; nlinarith
    rw [add_zero, show idealScore3 k κ₃ seq last j = κ₃ * (2 * (idealZ k j * idealZ k last +
      dotProduct (unitKeyVec k seq j) (unitQueryVec k seq last))) by simp only [idealScore3]; ring]
    exact mul_le_mul_of_nonneg_left hsc_le hκ₃
  have hsoft : ∀ i ∈ NeuralNetwork.causalMask T last,
      Filter.Tendsto
        (fun κ₃ ↦ (NeuralNetwork.causalMask T last).softmax (idealScore3 k κ₃ seq last) i)
        Filter.atTop (nhds (if i ∈ M then (M.card : ℝ)⁻¹ else 0)) := fun i hi ↦
    tendsto_softmax_uniform_of_gap hMs hne hδ_pos tendsto_const_nhds hon hoff i hi
  have hsum_lim : (∑ i ∈ NeuralNetwork.causalMask T last,
      (if i ∈ M then (M.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x) = condKGram k seq x := by
    simp_rw [show ∀ i : Fin T, (if i ∈ M then (M.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x =
      if i ∈ M then (M.card : ℝ)⁻¹ * oneHotVec (seq i) x else 0 from fun _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hMs, ← Finset.mul_sum, inv_mul_eq_div,
      condKGram_eq_sum_oneHotVec k hT_pos seq x]
  exact tendsto_relu_of_nonneg (condKGram_nonneg k seq x)
    (hsum_lim ▸ tendsto_sum_finset _ fun i hi ↦ (hsoft i hi).mul_const _)

/-! ### Finite-Temperature Convergence of Layers 1, 2, and 3 as $\kappa \to \infty$ -/

private lemma tendsto_layerNorm_placeBlock_scale {S : ℕ} (dst : Fin 6) {f : ℝ → Fin S → ℝ}
    {v : Fin S → ℝ} (hv_nn : ∀ t : Fin S, 0 ≤ v t) (hv_pos : 0 < ‖WithLp.toLp 2 v‖) {c : ℝ}
    (hc : 0 < c) (hf : ∀ t : Fin S, Filter.Tendsto (fun κ ↦ f κ t) Filter.atTop (nhds (c * v t)))
    (s : Fin S) :
    Filter.Tendsto
      (fun κ ↦ NeuralNetwork.layerNorm 0 1 0
        (antipodalVec (placeBlock dst (fun t ↦ NeuralNetwork.relu (f κ t)))) (fblock dst s))
      Filter.atTop (nhds (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * (‖WithLp.toLp 2 v‖⁻¹ * v s))) := by
  let yLim : Fin (6 * S + 3) → ℝ := placeBlock dst (c • v)
  have hrelu_lim : ∀ t : Fin S, NeuralNetwork.relu (c * v t) = (c • v) t := fun t ↦
    NeuralNetwork.relu_eq_self_of_nonneg (mul_nonneg hc.le (hv_nn t))
  have hant_tendsto : Filter.Tendsto
      (fun κ ↦ antipodalVec (placeBlock dst (fun t ↦ NeuralNetwork.relu (f κ t))))
      Filter.atTop (nhds (antipodalVec yLim)) := by
    rw [tendsto_pi_nhds]; intro a
    by_cases h1 : a.val < 6 * S + 3
    · simp only [antipodalVec_def, h1, ↓reduceDIte, yLim]
      by_cases hb : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
      · simp only [placeBlock, hb, and_self, ↓reduceDIte]
        rw [← hrelu_lim]; exact (NeuralNetwork.continuous_relu.tendsto _).comp (hf _)
      · simp [placeBlock, hb]
    · simp only [antipodalVec_def, h1, ↓reduceDIte, yLim]
      by_cases hb : 3 + dst.val * S ≤ a.val - (6 * S + 3) ∧
          a.val - (6 * S + 3) < 3 + (dst.val + 1) * S
      · simp only [placeBlock, hb, and_self, ↓reduceDIte]
        rw [← hrelu_lim]; exact ((NeuralNetwork.continuous_relu.tendsto _).comp (hf _)).neg
      · simp [placeBlock, hb]
  have hyLim_norm : ‖WithLp.toLp 2 yLim‖ = c * ‖WithLp.toLp 2 v‖ := by
    rw [norm_toLp_placeBlock, show WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v by ext t; rfl,
      norm_smul, Real.norm_of_nonneg hc.le]
  have hyLim_ne : yLim ≠ 0 := fun h0 ↦ by
    have : ‖WithLp.toLp 2 yLim‖ = 0 := by simp [h0]
    nlinarith
  have hvar_pos : 0 < NeuralNetwork.coordVar (antipodalVec yLim) := by
    rw [coordVar_antipodalVec, hyLim_norm]
    exact div_pos (sq_pos_of_pos (mul_pos hc hv_pos)) (by positivity)
  have hln_val : NeuralNetwork.layerNorm 0 1 0 (antipodalVec yLim) (fblock dst s) =
      Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * (‖WithLp.toLp 2 v‖⁻¹ * v s) := by
    change NeuralNetwork.layerNorm 0 1 0 (antipodalVec yLim) ⟨(hblock dst s).val, _⟩ = _
    rw [layerNorm_zero_antipodalVec_left hyLim_ne (hblock dst s), hyLim_norm]
    dsimp only [yLim]; rw [placeBlock_hblock_self, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ hc.ne', div_eq_inv_mul]
  rw [← hln_val]
  exact ((continuous_apply (fblock dst s)).continuousAt.comp
    (continuousAt_layerNorm_zero hvar_pos)).tendsto.comp hant_tendsto

private lemma exp_nat_mul_log_three (m : ℕ) :
    Real.exp ((m : ℝ) * Real.log 3) = (3 : ℝ) ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private lemma tendsto_tilted_causal_sum {d T : ℕ} (hd : ℝ → RelPosHead d)
    (X : ℝ → Fin T → Fin d → ℝ) (t : Fin T) (P : Fin T → Prop) [DecidablePred P]
    (hM_ne : ((NeuralNetwork.causalMask T t).filter P).Nonempty)
    (hsc : ∀ κ (j : Fin T), (hd κ).score (X κ) t j =
      if P j then κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0) (val : Fin T → ℝ) :
    let M := (NeuralNetwork.causalMask T t).filter P
    Filter.Tendsto
      (fun κ ↦ ∑ j ∈ NeuralNetwork.causalMask T t, (hd κ).attnWeights (X κ) t j * val j)
      Filter.atTop (nhds ((∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) * val m) /
        ∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val))) := by
  intro M
  have hM_sub : M ⊆ NeuralNetwork.causalMask T t := Finset.filter_subset _ _
  let r : Fin T → ℝ := fun j ↦ ((t.val - j.val : ℕ) : ℝ) * Real.log 3
  have hsoft : ∀ j ∈ NeuralNetwork.causalMask T t,
      Filter.Tendsto (fun κ ↦ (hd κ).attnWeights (X κ) t j) Filter.atTop
        (nhds (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0)) := by
    intro j hj
    have hon : ∀ᶠ κ in Filter.atTop, ∀ m ∈ M, |(hd κ).score (X κ) t m - (κ * 1 + r m)| ≤ 0 :=
      Filter.Eventually.of_forall fun κ m hmM ↦ by
        rw [hsc κ m]; simp [(Finset.mem_filter.mp hmM).2, r]
    have hoff : ∀ᶠ κ in Filter.atTop, ∀ m ∈ NeuralNetwork.causalMask T t, m ∉ M →
        (hd κ).score (X κ) t m ≤ κ * (1 - 1) + 0 :=
      Filter.Eventually.of_forall fun κ m hm hmM ↦ by
        have hnp : ¬ P m := fun hp ↦ hmM (Finset.mem_filter.mpr ⟨hm, hp⟩)
        rw [hsc κ m]; simp [hnp]
    exact (tendsto_softmax_tilted_of_gap hM_sub hM_ne zero_lt_one r
      tendsto_const_nhds hon hoff j hj).congr fun κ ↦ ((hd κ).attnWeights_of_mem (X κ) t hj).symm
  have hlim_eq : (∑ j ∈ NeuralNetwork.causalMask T t,
      (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0) * val j) =
      (∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) * val m) / ∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) := by
    have hite : ∀ j : Fin T,
        (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0) * val j =
          if j ∈ M then (Real.exp (r j) * val j) / ∑ m ∈ M, Real.exp (r m) else 0 :=
      fun _ ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hM_sub, ← Finset.sum_div]
    dsimp only [r]; simp_rw [exp_nat_mul_log_three]
  rw [← hlim_eq]; exact tendsto_sum_finset _ fun j hj ↦ (hsoft j hj).mul_const _

private lemma causalMask_eq_singleton_of_val_zero {T : ℕ} {i : Fin T} (hi0 : i.val = 0) :
    NeuralNetwork.causalMask T i = {i} := by
  ext j; simp only [NeuralNetwork.mem_causalMask_iff, Finset.mem_singleton]
  exact ⟨fun hj ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩

private lemma layer1_props {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (κ₃ : ℝ) :
    (∀ κ (t : Fin T) (a : Fin (2 * (6 * S + 3))), a.val < 3 →
      (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t a = 0) ∧
    (∀ κ (t : Fin T) (s : Fin S), (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t
      (fblock 0 s) = oneHotVec (seq t) s) ∧
    (∀ κ (t : Fin T) (b : Fin 6), b ≠ 0 → b ≠ 1 → b ≠ 2 → ∀ s : Fin S,
      (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t (fblock b s) = 0) ∧
    (∀ (t : Fin T) (s : Fin S), Filter.Tendsto
      (fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t (fblock 2 s))
      Filter.atTop (nhds (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitQueryVec k seq t s))) := by
  let X0 : Fin T → Fin (2 * (6 * S + 3)) → ℝ := fun t ↦ constDepthEmb (seq t)
  have hX1_eq : ∀ κ t, (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t =
      NeuralNetwork.layerNorm 0 1 0
        (antipodalVec (placeBlock 2 (fun s ↦
          NeuralNetwork.relu ((X0 t + (constDepthHead1 k S κ).eval X0 t) (fblock 1 s))))) +
        (X0 t + (constDepthHead1 k S κ).eval X0 t) := fun κ t ↦ by
    rw [ModifiedTransformer.hiddenAt_succ,
      show (constDepthModel k S κ κ₃).hiddenAt 0 seq 0 (by omega) = X0 by
        ext n; simp [X0, constDepthModel]]
    change ((constDepthModel k S κ κ₃).layers ⟨0, by omega⟩).eval 0 X0 t = _
    simp only [constDepthModel, ↓reduceIte, ModifiedLayer.eval_apply, AttnOnlyLayer.eval_singleHead]
    congr 2; exact ffn_antipodal_relu_eval 1 2 _ _
  have hhd1_lt3 : ∀ κ t (a : Fin (2 * (6 * S + 3))), a.val < 3 →
      (constDepthHead1 k S κ).eval X0 t a = 0 := fun κ t a ha ↦ by
    rw [RelPosHead.eval_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (constDepthHead1 k S κ).wV.mulVec
      (X0 j + (constDepthHead1 k S κ).posV (t.val - j.val)) a = 0 from
      blockCopyMat_mulVec_of_not_range 0 1 _ (by omega), mul_zero]
  have hhd1_blk_ne1 : ∀ κ t (b : Fin 6), b ≠ 1 → ∀ s : Fin S,
      (constDepthHead1 k S κ).eval X0 t (fblock b s) = 0 := fun κ t b hb s ↦ by
    rw [RelPosHead.eval_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (constDepthHead1 k S κ).wV.mulVec
      (X0 j + (constDepthHead1 k S κ).posV (t.val - j.val)) (fblock b s) = 0 from
      blockCopyMat_mulVec_fblock_of_ne 0 hb _ s, mul_zero]
  refine ⟨fun κ t a ha ↦ ?_, fun κ t s ↦ ?_, fun κ t b hb0 hb1 hb2 s ↦ ?_, fun t s ↦ ?_⟩
  · rw [hX1_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_lt_three 2 _ ha, hhd1_lt3 κ t a ha]
    dsimp only [X0]; rw [constDepthEmb_lt_three _ ha, add_zero, add_zero]
  · rw [hX1_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_fblock_ne (by decide) _ s,
      hhd1_blk_ne1 κ t 0 (by decide) s]
    dsimp only [X0]; rw [constDepthEmb_fblock0, zero_add, add_zero]
  · rw [hX1_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_fblock_ne hb2 _ s,
      hhd1_blk_ne1 κ t b hb1 s]
    dsimp only [X0]; rw [constDepthEmb_fblock_ne _ hb0 s, add_zero, add_zero]
  · let P1 : Fin T → Prop := fun j ↦ t.val - j.val < k
    let M1 : Finset (Fin T) := (NeuralNetwork.causalMask T t).filter P1
    have hM1_ne : M1.Nonempty := ⟨t, Finset.mem_filter.mpr
      ⟨NeuralNetwork.self_mem_causalMask t, by dsimp [P1]; omega⟩⟩
    have hsc1 : ∀ κ (j : Fin T), (constDepthHead1 k S κ).score X0 t j =
        if P1 j then κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0 := fun κ j ↦
      score_posWindow (· < k) κ _ _ X0 (fun u _ ha ↦ constDepthEmb_lt_three (seq u) ha)
        (fun u ↦ constDepthEmb_fblock0 (seq u)) t j
    let Z1 : ℝ := ∑ m ∈ M1, (3 : ℝ) ^ (t.val - m.val)
    have hZ1_pos : 0 < Z1 := Finset.sum_pos (fun _ _ ↦ by positivity) hM1_ne
    have hsum_M1_eq : ∀ u : Fin S,
        ∑ m ∈ M1, (3 : ℝ) ^ (t.val - m.val) * oneHotVec (seq m) u =
          ternaryQueryVec k seq t u := fun u ↦ by
      rw [ternaryQueryVec_apply]; symm
      refine Finset.sum_bij
        (fun (j : Fin (min k (t.val + 1))) _ ↦ (⟨t.val - j.val, by omega⟩ : Fin T)) ?_ ?_ ?_ ?_
      · intro j _; rw [Finset.mem_filter, NeuralNetwork.mem_causalMask_iff]
        have := j.isLt; exact ⟨by dsimp; omega, by dsimp [P1]; omega⟩
      · intro j₁ _ j₂ _ h; have hv : t.val - j₁.val = t.val - j₂.val := congr_arg Fin.val h
        have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmc, hlt⟩
        have := NeuralNetwork.mem_causalMask_iff.mp hmc
        exact ⟨⟨t.val - m.val, by dsimp [P1] at hlt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩
      · intro j _; have := j.isLt; dsimp; rw [show t.val - (t.val - j.val) = j.val by omega]
    let f1 : ℝ → Fin S → ℝ := fun κ u ↦ (X0 t + (constDepthHead1 k S κ).eval X0 t) (fblock 1 u)
    have hf1_tendsto : ∀ u : Fin S, Filter.Tendsto (fun κ ↦ f1 κ u) Filter.atTop
        (nhds (Z1⁻¹ * ternaryQueryVec k seq t u)) := fun u ↦ by
      have hf1_eq : ∀ κ, f1 κ u = ∑ j ∈ NeuralNetwork.causalMask T t,
          (constDepthHead1 k S κ).attnWeights X0 t j * oneHotVec (seq j) u := fun κ ↦ by
        dsimp only [f1, X0]; rw [Pi.add_apply, constDepthEmb_fblock_ne (seq t) (by decide) u,
          zero_add, RelPosHead.eval_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; change (blockCopyMat 0 1).mulVec (constDepthEmb (seq j) + 0) (fblock 1 u) = _
        rw [add_zero, blockCopyMat_mulVec_self, constDepthEmb_fblock0]
      simp_rw [hf1_eq]
      have ht := tendsto_tilted_causal_sum (constDepthHead1 k S) (fun _ ↦ X0) t P1 hM1_ne hsc1
        (fun j ↦ oneHotVec (seq j) u)
      dsimp only at ht; rwa [hsum_M1_eq u, div_eq_inv_mul] at ht
    have hX1_blk2 : ∀ κ, (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) t (fblock 2 s) =
        NeuralNetwork.layerNorm 0 1 0
          (antipodalVec (placeBlock 2 (fun u ↦ NeuralNetwork.relu (f1 κ u)))) (fblock 2 s) :=
      fun κ ↦ by
        rw [hX1_eq κ t, Pi.add_apply, Pi.add_apply, hhd1_blk_ne1 κ t 2 (by decide) s]
        dsimp only [X0, f1]; rw [constDepthEmb_fblock_ne (seq t) (by decide) s, add_zero, add_zero]
    simp_rw [hX1_blk2]
    simpa only [unitQueryVec, Pi.smul_apply, smul_eq_mul] using
      tendsto_layerNorm_placeBlock_scale 2 (ternaryQueryVec_nonneg k seq t)
        (norm_toLp_ternaryQueryVec_pos hk seq t) (inv_pos.mpr hZ1_pos) hf1_tendsto s

private lemma ratio_pow_nine_three {m : ℕ} (hm : 1 ≤ m) :
    (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1)) /
      (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1)) = 3 * ((3 : ℝ) ^ m + 1) / 4 := by
  have hden : ∑ r : Fin m, (3 : ℝ) ^ (r.val + 1) = 3 * (((3 : ℝ) ^ m - 1) / 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (3 : ℝ) ^ (r + 1)) m, ← sum_pow_three_range,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnum : ∑ r : Fin m, (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1) =
      9 * (((9 : ℝ) ^ m - 1) / 8) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (3 : ℝ) ^ (r + 1) * (3 : ℝ) ^ (r + 1)) m]
    have hterm : ∀ r ∈ Finset.range m, (3 : ℝ) ^ (r + 1) * (3 : ℝ) ^ (r + 1) = 9 * (9 : ℝ) ^ r :=
      fun r _ ↦ by rw [← mul_pow]; norm_num; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_pow_c_range 9 (by norm_num) m]; norm_num
  have h3m_gt : (1 : ℝ) < (3 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  rw [hnum, hden, show (9 : ℝ) ^ m = ((3 : ℝ) ^ m) ^ 2 by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
  field_simp [sub_ne_zero.mpr h3m_gt.ne']; ring

private lemma layer2_props {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (κ₃ : ℝ) :
    (∀ κ (t : Fin T) (s : Fin S), (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) t
      (fblock 0 s) = oneHotVec (seq t) s) ∧
    (∀ κ (t : Fin T) (s : Fin S), (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) t
      (fblock 5 s) = 0) ∧
    (∀ (t : Fin T), Filter.Tendsto
      (fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) t (fslot0 S))
      Filter.atTop (nhds (idealZ k t))) ∧
    (∀ (t : Fin T) (s : Fin S), Filter.Tendsto
      (fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) t (fblock 2 s))
      Filter.atTop (nhds (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitQueryVec k seq t s))) ∧
    (∀ (t : Fin T) (s : Fin S), Filter.Tendsto
      (fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) t (fblock 4 s))
      Filter.atTop (nhds (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitKeyVec k seq t s))) := by
  let X1 := fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega)
  let X2 := fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega)
  have ⟨hX1_lt3, hX1_blk0, hX1_blk_ne, hX1_blk2⟩ := layer1_props hk seq κ₃
  have hX2_eq : ∀ κ t, X2 κ t =
      NeuralNetwork.layerNorm 0 1 0
        (antipodalVec (placeBlock 4 (fun s ↦
          NeuralNetwork.relu ((X1 κ t + (constDepthHead2 k S κ).eval (X1 κ) t) (fblock 3 s))))) +
        (X1 κ t + (constDepthHead2 k S κ).eval (X1 κ) t) := fun κ t ↦ by
    dsimp only [X2]; rw [ModifiedTransformer.hiddenAt_succ]
    change ((constDepthModel k S κ κ₃).layers ⟨1, by omega⟩).eval 0 (X1 κ) t = _
    have hne0 : (⟨1, by omega⟩ : Fin 3).val ≠ 0 := by simp
    simp only [constDepthModel, hne0, ↓reduceIte, ModifiedLayer.eval_apply,
      AttnOnlyLayer.eval_singleHead]
    congr 2; exact ffn_antipodal_relu_eval 3 4 _ _
  have hhd2_blk_other : ∀ κ t (b : Fin 6), b ≠ 3 → ∀ s : Fin S,
      (constDepthHead2 k S κ).eval (X1 κ) t (fblock b s) = 0 := fun κ t b hb3 s ↦ by
    rw [RelPosHead.eval_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have ha0 : fblock b s ≠ fslot0 S := fun h ↦ by
      have := congr_arg Fin.val h; simp [fblock_val, fslot0] at this
    have ha3 : ¬ (3 + 3 * S ≤ (fblock b s).val ∧ (fblock b s).val < 3 + 4 * S) := by
      rw [fblock_val]; simpa using not_in_block_range_of_ne (dst := 3) hb3 s
    rw [show (constDepthHead2 k S κ).wV.mulVec
      (X1 κ j + (constDepthHead2 k S κ).posV (t.val - j.val)) (fblock b s) = 0 from
      layer2ValMat_mulVec_other _ ha0 ha3, mul_zero]
  have hsc2 : ∀ κ (i j : Fin T), (constDepthHead2 k S κ).score (X1 κ) i j =
      if 1 ≤ i.val - j.val ∧ i.val - j.val ≤ k then
        κ * 1 + ((i.val - j.val : ℕ) : ℝ) * Real.log 3 else 0 := fun κ i j ↦
    score_posWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) κ _ _ (X1 κ) (hX1_lt3 κ) (hX1_blk0 κ) i j
  have hbij_M2 : ∀ (i : Fin T) (F : Fin T → ℝ),
      ∑ m ∈ (NeuralNetwork.causalMask T i).filter (fun j ↦ 1 ≤ i.val - j.val ∧ i.val - j.val ≤ k),
        F m = ∑ r : Fin (min k i.val), F ⟨i.val - 1 - r.val, by omega⟩ := fun i F ↦ by
    symm
    refine Finset.sum_bij
      (fun (r : Fin (min k i.val)) _ ↦ (⟨i.val - 1 - r.val, by omega⟩ : Fin T)) ?_ ?_ ?_ ?_
    · intro r _; rw [Finset.mem_filter, NeuralNetwork.mem_causalMask_iff]
      have := r.isLt; exact ⟨by dsimp; omega, ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · intro r₁ _ r₂ _ h; have hv : i.val - 1 - r₁.val = i.val - 1 - r₂.val := congr_arg Fin.val h
      have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega)
    · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmc, hc1, hc2⟩
      have := NeuralNetwork.mem_causalMask_iff.mp hmc
      exact ⟨⟨i.val - m.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl
  refine ⟨fun κ t s ↦ ?_, fun κ t s ↦ ?_, fun i ↦ ?_, fun t s ↦ ?_, fun i s ↦ ?_⟩
  · change X2 κ t (fblock 0 s) = _
    rw [hX2_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_fblock_ne (by decide) _ s, zero_add,
      hhd2_blk_other κ t 0 (by decide) s, add_zero]; exact hX1_blk0 κ t s
  · change X2 κ t (fblock 5 s) = 0
    rw [hX2_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_fblock_ne (by decide) _ s, zero_add,
      hhd2_blk_other κ t 5 (by decide) s, add_zero]
    exact hX1_blk_ne κ t 5 (by decide) (by decide) (by decide) s
  · let P2 : Fin T → Prop := fun j ↦ 1 ≤ i.val - j.val ∧ i.val - j.val ≤ k
    have hslot0_eq : ∀ κ, X2 κ i (fslot0 S) = ∑ j ∈ NeuralNetwork.causalMask T i,
        (constDepthHead2 k S κ).attnWeights (X1 κ) i j *
          (if P2 j then (3 : ℝ) ^ (i.val - j.val) else 0) := fun κ ↦ by
      rw [hX2_eq κ i, Pi.add_apply, Pi.add_apply,
        ln_placeBlock_lt_three 4 _ (show (fslot0 S).val < 3 by change 0 < 3; omega), zero_add]
      dsimp only [X1]
      rw [hX1_lt3 κ i (fslot0 S) (show 0 < 3 by omega), zero_add, RelPosHead.eval_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; change (layer2ValMat S).mulVec (X1 κ j + posV2 k S (i.val - j.val)) (fslot0 S) = _
      dsimp only [X1]; rw [layer2ValMat_mulVec_fslot0, Pi.add_apply,
        hX1_lt3 κ j (fslot0 S) (show 0 < 3 by omega), zero_add, posV2]
      dsimp only [P2]; simp only [and_true]
    change Filter.Tendsto (fun κ ↦ X2 κ i (fslot0 S)) _ _; simp_rw [hslot0_eq]
    by_cases hi0 : i.val = 0
    · simp [causalMask_eq_singleton_of_val_zero hi0, P2, idealZ, hi0]
    · have hM2_ne : ((NeuralNetwork.causalMask T i).filter P2).Nonempty :=
        ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr
          ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega), by dsimp [P2]; omega⟩⟩
      have ht := tendsto_tilted_causal_sum (constDepthHead2 k S) X1 i P2 hM2_ne
        (fun κ j ↦ hsc2 κ i j) (fun j ↦ if P2 j then (3 : ℝ) ^ (i.val - j.val) else 0)
      dsimp only at ht
      have hnum : (∑ m ∈ (NeuralNetwork.causalMask T i).filter P2,
          (3 : ℝ) ^ (i.val - m.val) * (if P2 m then (3 : ℝ) ^ (i.val - m.val) else 0)) =
          ∑ r : Fin (min k i.val), (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1) := by
        have hc : ∀ m ∈ (NeuralNetwork.causalMask T i).filter P2,
            (3 : ℝ) ^ (i.val - m.val) * (if P2 m then (3 : ℝ) ^ (i.val - m.val) else 0) =
              (3 : ℝ) ^ (i.val - m.val) * (3 : ℝ) ^ (i.val - m.val) :=
          fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]
        rw [Finset.sum_congr rfl hc, hbij_M2 i]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have := r.isLt; dsimp only; rw [show i.val - (i.val - 1 - r.val) = r.val + 1 by omega]
      have hden : (∑ m ∈ (NeuralNetwork.causalMask T i).filter P2, (3 : ℝ) ^ (i.val - m.val)) =
          ∑ r : Fin (min k i.val), (3 : ℝ) ^ (r.val + 1) := by
        rw [hbij_M2 i]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have := r.isLt; dsimp only; rw [show i.val - (i.val - 1 - r.val) = r.val + 1 by omega]
      rwa [hnum, hden, ratio_pow_nine_three (by omega),
        ← (by simp [idealZ, hi0] : idealZ k i = 3 * ((3 : ℝ) ^ min k i.val + 1) / 4)] at ht
  · have heq2 : ∀ κ, X2 κ t (fblock 2 s) = X1 κ t (fblock 2 s) := fun κ ↦ by
      rw [hX2_eq κ t, Pi.add_apply, Pi.add_apply, ln_placeBlock_fblock_ne (by decide) _ s, zero_add,
        hhd2_blk_other κ t 2 (by decide) s, add_zero]
    change Filter.Tendsto (fun κ ↦ X2 κ t (fblock 2 s)) _ _; simp_rw [heq2]; exact hX1_blk2 t s
  · let f2 := fun κ u ↦ (X1 κ i + (constDepthHead2 k S κ).eval (X1 κ) i) (fblock 3 u)
    have hf2_eq : ∀ κ u, f2 κ u = ∑ j ∈ NeuralNetwork.causalMask T i,
        (constDepthHead2 k S κ).attnWeights (X1 κ) i j * oneHotVec (seq j) u := fun κ u ↦ by
      dsimp only [f2, X1]; rw [Pi.add_apply,
        hX1_blk_ne κ i 3 (by decide) (by decide) (by decide) u, zero_add, RelPosHead.eval_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; change (layer2ValMat S).mulVec (X1 κ j + posV2 k S (i.val - j.val)) (fblock 3 u) = _
      have hne : fblock 0 u ≠ fslot0 S := fun h ↦ by
        have := congr_arg Fin.val h; simp [fblock_val, fslot0] at this
      dsimp only [X1]; rw [layer2ValMat_mulVec_fblock3, Pi.add_apply, hX1_blk0 κ j u,
        show posV2 k S (i.val - j.val) (fblock 0 u) = 0 by simp [posV2, hne], add_zero]
    have hX2_blk4 : ∀ κ, X2 κ i (fblock 4 s) = NeuralNetwork.layerNorm 0 1 0
        (antipodalVec (placeBlock 4 (fun u ↦ NeuralNetwork.relu (f2 κ u)))) (fblock 4 s) :=
      fun κ ↦ by
        rw [hX2_eq κ i, Pi.add_apply, Pi.add_apply, hhd2_blk_other κ i 4 (by decide) s, add_zero]
        dsimp only [X1]; rw [hX1_blk_ne κ i 4 (by decide) (by decide) (by decide) s, add_zero]
    change Filter.Tendsto (fun κ ↦ X2 κ i (fblock 4 s)) _ _; simp_rw [hX2_blk4]
    by_cases hi0 : i.val = 0
    · have hcm0 := causalMask_eq_singleton_of_val_zero hi0
      have hf2_const : ∀ u, Filter.Tendsto (fun κ ↦ f2 κ u) Filter.atTop
          (nhds (1 * oneHotVec (seq i) u)) := fun u ↦ by
        simp_rw [show ∀ κ, f2 κ u = 1 * oneHotVec (seq i) u from fun κ ↦ by
          rw [hf2_eq κ u, hcm0, Finset.sum_singleton, (constDepthHead2 k S κ).attnWeights_of_mem
            (X1 κ) i (NeuralNetwork.self_mem_causalMask i), hcm0, Finset.softmax_singleton_self]]
        exact tendsto_const_nhds
      simpa [unitKeyVec, hi0] using tendsto_layerNorm_placeBlock_scale 4 (oneHotVec_nonneg (seq i))
        (by simp) zero_lt_one hf2_const s
    · let P2 : Fin T → Prop := fun j ↦ 1 ≤ i.val - j.val ∧ i.val - j.val ≤ k
      let M2 := (NeuralNetwork.causalMask T i).filter P2
      have hM2_ne : M2.Nonempty := ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr
        ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega), by dsimp [P2]; omega⟩⟩
      let Z2 : ℝ := ∑ m ∈ M2, (3 : ℝ) ^ (i.val - m.val)
      have hZ2_pos : 0 < Z2 := Finset.sum_pos (fun _ _ ↦ by positivity) hM2_ne
      have hsum_M2_vec : ∀ u : Fin S, ∑ m ∈ M2, (3 : ℝ) ^ (i.val - m.val) * oneHotVec (seq m) u =
          3 * ternaryKeyVec k seq i u := fun u ↦ by
        rw [hbij_M2 i, ternaryKeyVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; have := r.isLt; dsimp only
        rw [show i.val - (i.val - 1 - r.val) = r.val + 1 by omega, pow_succ']; ring
      have hf2_tendsto : ∀ u : Fin S, Filter.Tendsto (fun κ ↦ f2 κ u) Filter.atTop
          (nhds ((3 / Z2) * ternaryKeyVec k seq i u)) := fun u ↦ by
        have ht := tendsto_tilted_causal_sum (constDepthHead2 k S) X1 i P2 hM2_ne
          (fun κ j ↦ hsc2 κ i j) (fun j ↦ oneHotVec (seq j) u)
        simp_rw [hf2_eq _ u]; dsimp only at ht
        rwa [show (∑ m ∈ M2, (3 : ℝ) ^ (i.val - m.val) * oneHotVec (seq m) u) / Z2 =
          (3 / Z2) * ternaryKeyVec k seq i u by rw [hsum_M2_vec u]; ring] at ht
      simpa [unitKeyVec, hi0, Pi.smul_apply, smul_eq_mul] using
        tendsto_layerNorm_placeBlock_scale 4 (ternaryKeyVec_nonneg k seq i)
          (norm_toLp_ternaryKeyVec_pos hk seq (i := i) (by omega))
            (div_pos (by norm_num) hZ2_pos) hf2_tendsto s

private lemma tendsto_softmax_of_tendsto {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ℝ → ι → ℝ} {g₀ : ι → ℝ}
    (hg : ∀ j ∈ s, Filter.Tendsto (fun κ ↦ g κ j) Filter.atTop (nhds (g₀ j))) (i : ι) (hi : i ∈ s) :
    Filter.Tendsto (fun κ ↦ s.softmax (g κ) i) Filter.atTop (nhds (s.softmax g₀ i)) := by
  simp only [Finset.softmax_apply]
  have hexp : ∀ j ∈ s,
      Filter.Tendsto (fun κ ↦ Real.exp (g κ j)) Filter.atTop (nhds (Real.exp (g₀ j))) :=
    fun j hj ↦ (Real.continuous_exp.tendsto _).comp (hg j hj)
  exact (hexp i hi).div (tendsto_sum_finset s hexp) (Finset.sum_exp_pos hs g₀).ne'

private lemma tendsto_constDepthModel_idealPredict {k T S : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    (κ₃ : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    Filter.Tendsto (fun κ ↦ (constDepthModel k S κ κ₃).predict 0 seq x) Filter.atTop
      (nhds (idealPredict k (by omega) κ₃ seq x)) := by
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  let X2 := fun κ ↦ (constDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega)
  have ⟨hX2_blk0, hX2_blk5, hX2_slot0, hX2_blk2, hX2_blk4⟩ := layer2_props hk seq κ₃
  have hpred_eq : ∀ κ, (constDepthModel k S κ κ₃).predict 0 seq x =
      NeuralNetwork.relu (∑ i ∈ NeuralNetwork.causalMask T last,
        (NeuralNetwork.causalMask T last).softmax
          (fun j ↦ (constDepthHead3 S κ₃).score (X2 κ) last j) i * oneHotVec (seq i) x) :=
    fun κ ↦ by
      rw [ModifiedTransformer.predict_of_pos hT_pos, ModifiedTransformer.logits_apply]; congr 1
      change (outReadout S).eval ((constDepthModel k S κ κ₃).finalHidden 0 seq last) x = _
      rw [outReadout_eval]
      have hfin : (constDepthModel k S κ κ₃).finalHidden 0 seq last (fblock 5 x) =
          X2 κ last (fblock 5 x) + (constDepthHead3 S κ₃).eval (X2 κ) last (fblock 5 x) := by
        rw [ModifiedTransformer.finalHidden_def, ModifiedTransformer.hiddenAt_succ]
        change ((constDepthModel k S κ κ₃).layers ⟨2, by omega⟩).eval 0 (X2 κ) last (fblock 5 x) = _
        have hne0 : (⟨2, by omega⟩ : Fin 3).val ≠ 0 := by simp
        have hne1 : (⟨2, by omega⟩ : Fin 3).val ≠ 1 := by simp
        simp only [constDepthModel, hne0, hne1, ↓reduceIte]
        rw [modifiedLayer_eval_antipodal_fblock_ne 0 1 (by decide), AttnOnlyLayer.eval_singleHead,
          Pi.add_apply]
      rw [hfin]; dsimp only [X2]
      rw [hX2_blk5 κ last x, zero_add, RelPosHead.eval_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(constDepthHead3 S κ₃).attnWeights_of_mem _ last hi]; congr 1
      change (blockCopyMat 0 5).mulVec (X2 κ i + 0) (fblock 5 x) = _
      dsimp only [X2]; rw [add_zero, blockCopyMat_mulVec_self, hX2_blk0 κ i x]
  simp_rw [hpred_eq]
  have hsc3 : ∀ j ∈ NeuralNetwork.causalMask T last,
      Filter.Tendsto (fun κ ↦ (constDepthHead3 S κ₃).score (X2 κ) last j) Filter.atTop
        (nhds (idealScore3 k κ₃ seq last j)) := fun j _ ↦ by
    have hsc_eq : ∀ κ, (constDepthHead3 S κ₃).score (X2 κ) last j =
        2 * κ₃ * (X2 κ j (fslot0 S) * X2 κ last (fslot0 S) + (((6 * S + 3 : ℕ) : ℝ))⁻¹ *
          ∑ s : Fin S, X2 κ j (fblock 4 s) * X2 κ last (fblock 2 s)) := fun κ ↦ by
      rw [RelPosHead.score_def, constDepthHead3]; dsimp only
      rw [Pi.zero_apply, add_zero, dotProduct_layer3Key_layer3Query]
    simp_rw [hsc_eq]
    have hd_pos : (0 : ℝ) < ((6 * S + 3 : ℕ) : ℝ) := by positivity
    have hsq := Real.mul_self_sqrt hd_pos.le
    have hsum : (∑ s : Fin S, (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitKeyVec k seq j s) *
        (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitQueryVec k seq last s)) =
        ((6 * S + 3 : ℕ) : ℝ) * dotProduct (unitKeyVec k seq j) (unitQueryVec k seq last) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitKeyVec k seq j s) *
        (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitQueryVec k seq last s) =
        (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * Real.sqrt ((6 * S + 3 : ℕ) : ℝ)) *
          (unitKeyVec k seq j s * unitQueryVec k seq last s) by ring, hsq]
    rw [show idealScore3 k κ₃ seq last j =
      2 * κ₃ * (idealZ k j * idealZ k last + (((6 * S + 3 : ℕ) : ℝ))⁻¹ * ∑ s : Fin S,
        (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitKeyVec k seq j s) *
          (Real.sqrt ((6 * S + 3 : ℕ) : ℝ) * unitQueryVec k seq last s)) by
      rw [hsum, inv_mul_cancel_left₀ hd_pos.ne']; rfl]
    exact Filter.Tendsto.const_mul (2 * κ₃) (((hX2_slot0 j).mul (hX2_slot0 last)).add
      (Filter.Tendsto.const_mul _
        (tendsto_sum_finset _ fun s _ ↦ (hX2_blk4 j s).mul (hX2_blk2 last s))))
  exact (NeuralNetwork.continuous_relu.tendsto _).comp (tendsto_sum_finset _ fun i hi ↦
    (tendsto_softmax_of_tendsto (NeuralNetwork.causalMask_nonempty last) hsc3 i hi).mul_const _)

/-! ### Main Theorem and Non-Vacuity Witness -/

/-- Every conditional $k$-gram model over an alphabet of size $S$ is uniformly represented by a
3-layer, 1-head-per-layer modified transformer (`ModifiedTransformer`) with relative position
encodings, ReLU feed-forward networks, and unregularized coordinatewise layer normalization
(`eps = 0`) using embedding dimension $12 S + 6 = O(S)$ independent of $k$ and $T$. -/
theorem theorem_main (k S : ℕ) :
    ModifiedRepresentsCondKGram k S 3 (12 * S + 6) (fun _ ↦ 1) := by
  rw [show 12 * S + 6 = 2 * (6 * S + 3) by omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact modifiedRepresentsCondKGram_zero S
  · rw [modifiedRepresentsCondKGram_iff]; intro T hT ε hε
    let last : Fin T := ⟨T - 1, by omega⟩
    let P : (Fin T → Fin S) × Fin S → Prop := fun p ↦ (matchIndices k p.1 last).Nonempty
    rcases exists_uniform_approx_of_tendsto (P := P)
        (F := fun κ₃ p ↦ idealPredict k (by omega) κ₃ p.1 p.2) (G := fun p ↦ condKGram k p.1 p.2)
        (fun p hp ↦ tendsto_idealPredict_condKGram hk hT p.1 hp p.2) (half_pos hε) with ⟨κ₃, hκ₃⟩
    rcases exists_uniform_approx_of_tendsto (P := P)
        (F := fun κ p ↦ (constDepthModel k S κ κ₃).predict 0 p.1 p.2)
        (G := fun p ↦ idealPredict k (by omega) κ₃ p.1 p.2)
        (fun p _ ↦ tendsto_constDepthModel_idealPredict hk hT κ₃ p.1 p.2) (half_pos hε) with ⟨κ, hκ⟩
    refine ⟨constDepthModel k S κ κ₃, fun seq hne x ↦ ?_⟩
    have h1 := hκ (seq, x) hne; have h2 := hκ₃ (seq, x) hne; dsimp only at h1 h2
    linarith [abs_sub_le ((constDepthModel k S κ κ₃).predict 0 seq x)
      (idealPredict k (by omega) κ₃ seq x) (condKGram k seq x)]

/-- Uniform $O(S)$-width constant-depth expressivity across all Markov orders $k \in \mathbb{N}$:
for every alphabet size $S$, a single embedding dimension $d \le 12 S + 6$ suffices for 3-layer,
1-head-per-layer modified transformers to represent the conditional $k$-gram model for every $k$. -/
theorem exists_constant_depth_represents_condKGram (S : ℕ) :
    ∃ d : ℕ, d ≤ 12 * S + 6 ∧ ∀ k : ℕ, ModifiedRepresentsCondKGram k S 3 d (fun _ ↦ 1) :=
  ⟨12 * S + 6, le_rfl, fun k ↦ theorem_main k S⟩

/-- Non-vacuity witness for `theorem_main` at Markov order $k = 2$ and binary alphabet $S = 2$:
there exists an explicit sequence `seq : Fin 6 → Fin 2` whose trailing 2-gram appears twice with
distinct continuation symbols (`0 < condKGram 2 seq 0 < 1`) together with a concrete 3-layer
`ModifiedTransformer 2 3 30 (fun _ ↦ 1)` approximating `condKGram 2 seq` within `1 / 10`. -/
theorem exists_nonvacuous_constant_depth_condKGram :
    ∃ (seq : Fin 6 → Fin 2) (M : ModifiedTransformer 2 3 30 (fun _ ↦ 1)),
      (matchIndices 2 seq ⟨5, by omega⟩).Nonempty ∧
      (0 < condKGram 2 seq 0 ∧ condKGram 2 seq 0 < 1) ∧
      ∀ x : Fin 2, |M.predict 0 seq x - condKGram 2 seq x| < 1 / 10 := by
  let seq : Fin 6 → Fin 2 := ![0, 0, 1, 0, 0, 0]
  let i2 : Fin 6 := ⟨2, by omega⟩; let i5 : Fin 6 := ⟨5, by omega⟩
  have hm2 : i2 ∈ matchIndices 2 seq i5 := mem_matchIndices_iff.mpr
    ⟨by decide, historyMatches_iff.mpr ⟨by decide, by decide, fun j ↦ by fin_cases j <;> rfl⟩⟩
  have hm5 : i5 ∈ matchIndices 2 seq i5 := mem_matchIndices_iff.mpr
    ⟨by decide, historyMatches_iff.mpr ⟨by decide, by decide, fun j ↦ by fin_cases j <;> rfl⟩⟩
  have hne : (matchIndices 2 seq i5).Nonempty := ⟨i5, hm5⟩
  have hcond_pos : 0 < condKGram 2 seq 0 := by
    rw [condKGram_of_pos 2 (by omega)]; exact div_pos (Nat.cast_pos.mpr
      (Finset.Nonempty.card_pos ⟨i5, Finset.mem_filter.mpr ⟨hm5, rfl⟩⟩))
      (Nat.cast_pos.mpr hne.card_pos)
  have hcond_lt : condKGram 2 seq 0 < 1 := by
    rw [condKGram_of_pos 2 (by omega), div_lt_one (Nat.cast_pos.mpr hne.card_pos)]
    exact_mod_cast Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
      have hseq2 : seq i2 = 0 := (Finset.mem_filter.mp (hsub hm2)).2; revert hseq2; decide⟩
  rcases (modifiedRepresentsCondKGram_iff.mp (theorem_main 2 2)) 6 (by omega)
    (1 / 10) (by norm_num) with ⟨M, hM⟩
  exact ⟨seq, M, hne, ⟨hcond_pos, hcond_lt⟩, hM seq hne⟩

end Papers.arxiv_2407_17686
