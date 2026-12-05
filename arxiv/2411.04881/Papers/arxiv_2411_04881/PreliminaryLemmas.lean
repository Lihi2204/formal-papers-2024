module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, Darko Dimitrov, Martin
   Knor, and Riste Škrekovski, "Some results on $\sigma_{t}$-irregularity", arXiv:2411.04881 (v1),
   https://arxiv.org/abs/2411.04881. Original paper copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2411_04881.Defs

/-!
# Preliminary Variance, Critical-Root, AM-GM, and Bhatia-Davis Lemmas

Formalization of Section 2 (*Preliminary Results*) of *Some results on $\sigma_t$-irregularity*
(`arXiv:2411.04881v1`) by Slobodan Filipovski, Darko Dimitrov, Martin Knor, and Riste Škrekovski:

1. **Degree variance and $\sigma_t$-irregularity**: unconditional identities
   $|V|\,\mathrm{Var}(G) = \sum_u (d(u) - \bar{d}(G))^2$ and
   $\sigma_t(G) = |V|^2\,\mathrm{Var}(G)$.
2. **Sequence mean and variance under unit spread/contraction**: `seqMean`, `seqVariance`, bridge to
   `SimpleGraph.degreeVariance`, strict variance increase when increasing a larger entry by `1` and
   decreasing a smaller entry by `1` (`seqVariance_lt_of_update_add_one_sub_one`,
   `seqVariance_lt_of_antitone`), and strict variance decrease when contracting two entries that
   differ by at least `2` (`seqVariance_update_sub_one_add_one_lt`).
3. **Ceiling and floor evaluations of the split critical root**: `splitCriticalRoot n`
   ($\frac{1}{8}(5n - 2 - \sqrt{9n^2 - 4n + 4})$), strict sandwich
   $\frac{n - 1}{4} < \mathrm{splitCriticalRoot}(n) < \frac{n}{4}$, ceiling evaluation
   $\lceil \mathrm{splitCriticalRoot}(n) \rceil = \lceil n / 4 \rceil$, and floor evaluation
   distinguishing `4 ∣ n` from `¬ 4 ∣ n`.
4. **Strengthened AM-GM and Bhatia-Davis inequalities**: Filipovski's positive-real refinement
   $2 + \frac{(x - y)^2}{2(x^2 + y^2)} \le \sqrt{x/y} + \sqrt{y/x}$ and the Bhatia-Davis variance
   bound $\mathrm{Var}(a) \le (M - \bar{a})(\bar{a} - m)$ with two-value equality characterization.

## Main declarations

- `Papers.arxiv_2411_04881.card_mul_degreeVariance_eq_sum_sq_sub`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance`.
- `Papers.arxiv_2411_04881.seqMean`, `Papers.arxiv_2411_04881.seqVariance`,
  `Papers.arxiv_2411_04881.degreeVariance_eq_seqVariance`,
  `Papers.arxiv_2411_04881.card_mul_seqVariance_update_sub`,
  `Papers.arxiv_2411_04881.seqVariance_lt_of_update_add_one_sub_one`,
  `Papers.arxiv_2411_04881.seqVariance_lt_of_antitone`,
  `Papers.arxiv_2411_04881.seqVariance_update_sub_one_add_one_lt`.
- `Papers.arxiv_2411_04881.splitCriticalRoot`,
  `Papers.arxiv_2411_04881.sub_quarter_lt_splitCriticalRoot`,
  `Papers.arxiv_2411_04881.splitCriticalRoot_lt_div_four`,
  `Papers.arxiv_2411_04881.ceil_splitCriticalRoot_eq`,
  `Papers.arxiv_2411_04881.floor_splitCriticalRoot_eq`.
- `Papers.arxiv_2411_04881.two_add_sq_sub_div_le_sqrt_div_add_sqrt_div`,
  `Papers.arxiv_2411_04881.seqVariance_le_sub_mul_sub`,
  `Papers.arxiv_2411_04881.seqVariance_eq_sub_mul_sub_iff`.

## Source correspondence

- Section 2 (`\label{četiri}`, `\eqref{lema}`, `arXiv:2411.04881v1`):
  `card_mul_degreeVariance_eq_sum_sq_sub`, `sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance`.
- Section 2 (`\label{pet}`, `arXiv:2411.04881v1`): `seqMean`, `seqVariance`,
  `degreeVariance_eq_seqVariance`, `card_mul_seqVariance_update_sub`,
  `seqVariance_lt_of_update_add_one_sub_one`, `seqVariance_lt_of_antitone`,
  `seqVariance_update_sub_one_add_one_lt`.
- Section 2 (`\label{šest}`, `\eqref{ineq}`, `arXiv:2411.04881v1`): `splitCriticalRoot`,
  `sub_quarter_lt_splitCriticalRoot`, `splitCriticalRoot_lt_div_four`, `ceil_splitCriticalRoot_eq`,
  `floor_splitCriticalRoot_eq`.
- Section 2 (`\label{sedum}`, `arXiv:2411.04881v1`): `two_add_sq_sub_div_le_sqrt_div_add_sqrt_div`.
- Section 2 (`\label{osum}`, `arXiv:2411.04881v1`): `seqVariance_le_sub_mul_sub`,
  `seqVariance_eq_sub_mul_sub_iff`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_04881

/-! ### 1. Degree Variance and $\sigma_t$-Irregularity Identity -/

/-- Unconditional identity $|V| \cdot \mathrm{Var}(G) = \sum_{u \in V} (d(u) - \bar{d}(G))^2$
(holding for empty and nonempty vertex types alike). -/
theorem card_mul_degreeVariance_eq_sum_sq_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.degreeVariance =
      ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2 := by
  cases isEmpty_or_nonempty V
  · simp [G.degreeVariance_def]
  · exact G.card_mul_degreeVariance

/-- Exact identity $\sigma_t(G) = |V|^2 \cdot \mathrm{Var}(G)$ relating $\sigma_t$-irregularity and
degree variance on any finite simple graph `G`. -/
theorem sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity = (Fintype.card V : ℝ) ^ 2 * G.degreeVariance :=
  G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance

/-! ### 2. Sequence Variance Under Unit Spread and Contraction -/

/-- The arithmetic mean $\bar{a} = \frac{1}{|\iota|} \sum_{i \in \iota} a_i$ of a finite real
family `a : ι → ℝ` (defaulting to `0` on an empty index type). -/
noncomputable def seqMean {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  (∑ i : ι, a i) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `seqMean`. -/
theorem seqMean_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    seqMean a = (∑ i : ι, a i) / (Fintype.card ι : ℝ) := by rfl

/-- The population variance
$\mathrm{Var}(a) = \frac{1}{|\iota|} \sum_{i \in \iota} (a_i - \bar{a})^2$
of a finite real family `a : ι → ℝ` (defaulting to `0` on an empty index type). -/
noncomputable def seqVariance {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  (∑ i : ι, (a i - seqMean a) ^ 2) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `seqVariance`. -/
theorem seqVariance_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    seqVariance a = (∑ i : ι, (a i - seqMean a) ^ 2) / (Fintype.card ι : ℝ) := by rfl

/-- The sequence variance of any finite real family is nonnegative. -/
theorem seqVariance_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) : 0 ≤ seqVariance a :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Bridge identifying `G.degreeVariance` with the sequence variance `seqVariance` of the degree
function `u ↦ (G.degree u : ℝ)`. -/
theorem degreeVariance_eq_seqVariance {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.degreeVariance = seqVariance (fun u : V ↦ (G.degree u : ℝ)) := by
  rw [G.degreeVariance_def, seqVariance_def, seqMean_def, G.averageDegree_eq_sum_degrees_div]

private lemma seqMean_update_add_one_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    seqMean (Function.update (Function.update a i (a i + 1)) j (a j - 1)) = seqMean a := by
  let b := Function.update (Function.update a i (a i + 1)) j (a j - 1)
  have hbi : b i = a i + 1 := by simp [b, Function.update_of_ne hij]
  have hbj : b j = a j - 1 := by simp [b]
  have hdiff : ∑ k : ι, (b k - a k) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [b, hk.1, hk.2], Finset.sum_pair hij, hbi, hbj]
    ring
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  rw [seqMean_def, seqMean_def, hdiff]

/-- Exact variance increment formula when increasing `a i` by `1` and decreasing `a j` by `1` for
distinct indices `i ≠ j`: $|\iota| (\mathrm{Var}(b) - \mathrm{Var}(a)) = 2(a_i - a_j) + 2$. -/
theorem card_mul_seqVariance_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    (Fintype.card ι : ℝ) *
        (seqVariance (Function.update (Function.update a i (a i + 1)) j (a j - 1)) -
          seqVariance a) =
      2 * (a i - a j) + 2 := by
  have : Nonempty ι := ⟨i⟩
  have hne0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : seqMean (Function.update (Function.update a i (a i + 1)) j (a j - 1)) = seqMean a :=
    seqMean_update_add_one_sub_one a hij
  rw [seqVariance_def, seqVariance_def, hmean, mul_sub, mul_div_cancel₀ _ hne0,
    mul_div_cancel₀ _ hne0, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2],
    Finset.sum_pair hij]
  simp only [Function.update_of_ne hij, Function.update_self]
  ring

/-- Increasing `a i` by `1` and decreasing `a j` by `1` for distinct `i ≠ j` with `a j ≤ a i`
strictly increases `seqVariance`. -/
theorem seqVariance_lt_of_update_add_one_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {i j : ι} (hij : i ≠ j) (hji : a j ≤ a i) :
    seqVariance a < seqVariance (Function.update (Function.update a i (a i + 1)) j (a j - 1)) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨i⟩)
  have hdiff := card_mul_seqVariance_update_sub a hij
  have hpos_rhs : (0 : ℝ) < 2 * (a i - a j) + 2 := by linarith
  rw [← hdiff] at hpos_rhs
  have hsub : 0 < seqVariance (Function.update (Function.update a i (a i + 1)) j (a j - 1)) -
      seqVariance a := pos_of_mul_pos_right hpos_rhs hpos.le
  linarith

/-- For an antitone real sequence `a : Fin n → ℝ` ($a_0 \ge a_1 \ge \dots \ge a_{n-1}$) and indices
`i < j`, increasing `a i` by `1` and decreasing `a j` by `1` strictly increases `seqVariance`. -/
theorem seqVariance_lt_of_antitone {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) {i j : Fin n}
    (hij : i < j) :
    seqVariance a < seqVariance (Function.update (Function.update a i (a i + 1)) j (a j - 1)) :=
  seqVariance_lt_of_update_add_one_sub_one hij.ne (ha hij.le)

/-- Decreasing `a i` by `1` and increasing `a j` by `1` for distinct `i ≠ j` with `a j + 2 ≤ a i`
strictly decreases `seqVariance`. -/
theorem seqVariance_update_sub_one_add_one_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {i j : ι} (hij : i ≠ j) (hji : a j + 2 ≤ a i) :
    seqVariance (Function.update (Function.update a i (a i - 1)) j (a j + 1)) < seqVariance a := by
  let b := Function.update (Function.update a i (a i - 1)) j (a j + 1)
  have hrestore : Function.update (Function.update b i (b i + 1)) j (b j - 1) = a := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [b]
    · by_cases hki : k = i
      · subst hki; simp [b, Function.update_of_ne hij]
      · simp [b, hkj, hki]
  have hb_le : b j ≤ b i := by
    have hbi : b i = a i - 1 := by simp [b, Function.update_of_ne hij]
    have hbj : b j = a j + 1 := by simp [b]
    linarith
  simpa [hrestore] using seqVariance_lt_of_update_add_one_sub_one hij hb_le

/-! ### 3. Critical Split Root Ceiling and Floor Evaluations -/

/-- Critical root $\frac{1}{8}(5n - 2 - \sqrt{9n^2 - 4n + 4})$ governing the extremal split-graph
clique size for maximum $\sigma_t$-irregularity. -/
noncomputable def splitCriticalRoot (n : ℕ) : ℝ :=
  (5 * (n : ℝ) - 2 - Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8

/-- Definitional expansion of `splitCriticalRoot`. -/
theorem splitCriticalRoot_def (n : ℕ) :
    splitCriticalRoot n =
      (5 * (n : ℝ) - 2 - Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8 := by rfl

/-- For `2 ≤ n`, $\frac{n}{4} - \frac{1}{4} < \mathrm{splitCriticalRoot}(n)$. -/
theorem sub_quarter_lt_splitCriticalRoot {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 4 - 1 / 4 < splitCriticalRoot n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) < 3 * (n : ℝ) :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  rw [splitCriticalRoot_def]
  linarith

/-- For `1 ≤ n`, $\mathrm{splitCriticalRoot}(n) < \frac{n}{4}$. -/
theorem splitCriticalRoot_lt_div_four {n : ℕ} (hn : 1 ≤ n) :
    splitCriticalRoot n < (n : ℝ) / 4 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 3 * (n : ℝ) - 2 < Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  rw [splitCriticalRoot_def]
  linarith

/-- For `2 ≤ n`, $\lceil \mathrm{splitCriticalRoot}(n) \rceil = \lceil n / 4 \rceil$. -/
theorem ceil_splitCriticalRoot_eq {n : ℕ} (hn : 2 ≤ n) :
    ⌈splitCriticalRoot n⌉ = ⌈(n : ℝ) / 4⌉ := by
  refine Int.ceil_eq_iff.mpr ⟨?_, (splitCriticalRoot_lt_div_four (by omega)).le.trans
    (Int.le_ceil _)⟩
  let m : ℤ := ((n : ℤ) + 3) / 4
  have hm1 : (n : ℤ) ≤ 4 * m := by omega
  have hm2 : 4 * m ≤ (n : ℤ) + 3 := by omega
  have hceil_le : ⌈(n : ℝ) / 4⌉ ≤ m := by
    refine Int.ceil_le.mpr ?_
    have hm1' : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hceil_le' : (⌈(n : ℝ) / 4⌉ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hceil_le
  have hm2' : 4 * (m : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast hm2
  have hlo := sub_quarter_lt_splitCriticalRoot hn
  linarith

/-- For `2 ≤ n`, $\lfloor \mathrm{splitCriticalRoot}(n) \rfloor$ equals $\lfloor n / 4 \rfloor - 1$
when `4 ∣ n` and $\lfloor n / 4 \rfloor$ otherwise. -/
theorem floor_splitCriticalRoot_eq {n : ℕ} (hn : 2 ≤ n) :
    ⌊splitCriticalRoot n⌋ = if 4 ∣ n then ⌊(n : ℝ) / 4⌋ - 1 else ⌊(n : ℝ) / 4⌋ := by
  let q : ℤ := (n : ℤ) / 4
  have hfl : ⌊(n : ℝ) / 4⌋ = q := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have h1 : 4 * q ≤ (n : ℤ) := by omega
      have h1' : 4 * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    · have h2 : (n : ℤ) < 4 * (q + 1) := by omega
      have h2' : (n : ℝ) < 4 * ((q : ℝ) + 1) := by exact_mod_cast h2
      linarith
  rw [hfl]
  have hlo := sub_quarter_lt_splitCriticalRoot hn
  have hhi := splitCriticalRoot_lt_div_four (by omega : 1 ≤ n)
  split_ifs with h4
  · have hqn : 4 * q = (n : ℤ) := by omega
    have hqn' : 4 * (q : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    refine Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  · have hq1 : 4 * q + 1 ≤ (n : ℤ) := by omega
    have hq2 : (n : ℤ) ≤ 4 * q + 3 := by omega
    have hq1' : 4 * (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hq1
    have hq2' : (n : ℝ) ≤ 4 * (q : ℝ) + 3 := by exact_mod_cast hq2
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-! ### 4. Strengthened AM-GM and Bhatia-Davis Inequalities -/

/-- Strengthened AM-GM inequality for positive reals `0 < x` and `0 < y`:
$2 + \frac{(x - y)^2}{2(x^2 + y^2)} \le \sqrt{\frac{x}{y}} + \sqrt{\frac{y}{x}}$. -/
theorem two_add_sq_sub_div_le_sqrt_div_add_sqrt_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 + (x - y) ^ 2 / (2 * (x ^ 2 + y ^ 2)) ≤ Real.sqrt (x / y) + Real.sqrt (y / x) := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = y := Real.sq_sqrt hy.le
  rw [Real.sqrt_div hx.le y, Real.sqrt_div hy.le x]
  change 2 + (x - y) ^ 2 / (2 * (x ^ 2 + y ^ 2)) ≤ a / b + b / a
  rw [← ha2, ← hb2]
  have hident : a / b + b / a - (2 + (a ^ 2 - b ^ 2) ^ 2 / (2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2))) =
      (a - b) ^ 4 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) / (2 * a * b * (a ^ 4 + b ^ 4)) := by
    field_simp
    ring
  have hnn : 0 ≤ (a - b) ^ 4 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) /
      (2 * a * b * (a ^ 4 + b ^ 4)) := by positivity
  linarith

private lemma bhatia_davis_gap_eq {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (m M : ℝ) :
    (∑ j : ι, (M - a j) * (a j - m)) / (Fintype.card ι : ℝ) =
      (M - seqMean a) * (seqMean a - m) - seqVariance a := by
  have hne0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j : ι, a j = (Fintype.card ι : ℝ) * seqMean a := by
    rw [seqMean_def, mul_div_cancel₀ _ hne0]
  have hzero : ∑ j : ι, (a j - seqMean a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, sub_self]
  have hcongr : ∑ j : ι, (M - a j) * (a j - m) =
      ∑ j : ι, (((M - seqMean a) * (seqMean a - m) +
        (M + m - 2 * seqMean a) * (a j - seqMean a)) - (a j - seqMean a) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, add_zero, sub_div,
    mul_div_cancel_left₀ _ hne0, seqVariance_def]

/-- **Bhatia-Davis inequality**: if `m ≤ a j ≤ M` for all `j` on a nonempty finite index type `ι`,
then $\mathrm{Var}(a) \le (M - \bar{a})(\bar{a} - m)$. -/
theorem seqVariance_le_sub_mul_sub {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {m M : ℝ}
    (hm : ∀ j, m ≤ a j) (hM : ∀ j, a j ≤ M) :
    seqVariance a ≤ (M - seqMean a) * (seqMean a - m) := by
  have hnn : 0 ≤ (∑ j : ι, (M - a j) * (a j - m)) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hM j)) (sub_nonneg.mpr (hm j))) (Nat.cast_nonneg _)
  rw [bhatia_davis_gap_eq a m M] at hnn
  linarith

/-- Equality holds in the Bhatia-Davis inequality $\mathrm{Var}(a) = (M - \bar{a})(\bar{a} - m)$
under `m ≤ a j ≤ M` if and only if every `a j` equals `M` or `m`. -/
theorem seqVariance_eq_sub_mul_sub_iff {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {m M : ℝ}
    (hm : ∀ j, m ≤ a j) (hM : ∀ j, a j ≤ M) :
    seqVariance a = (M - seqMean a) * (seqMean a - m) ↔ ∀ j, a j = M ∨ a j = m := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heq_iff : seqVariance a = (M - seqMean a) * (seqMean a - m) ↔
      (∑ j : ι, (M - a j) * (a j - m)) / (Fintype.card ι : ℝ) = 0 := by
    rw [bhatia_davis_gap_eq a m M]
    constructor <;> intro h <;> linarith
  rw [heq_iff, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hM j)) (sub_nonneg.mpr (hm j))]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero]
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> simp

end Papers.arxiv_2411_04881
