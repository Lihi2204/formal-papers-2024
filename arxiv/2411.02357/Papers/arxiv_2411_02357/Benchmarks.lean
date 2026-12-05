module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "On statistical independence
and density independence", arXiv:2411.02357 (v1), https://arxiv.org/abs/2411.02357v1. Original
paper copyright (c) 2024 Milan Paštéka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.RiemannStieltjes.Basic
public import Papers.arxiv_2411_02357.SelectiveDensity

/-!
# Concrete Benchmarks and Boundary-Sharpness Counterexamples

This module develops four concrete sequence families on $\mathbb{N} \to \mathbb{R}$ and
$\mathrm{Fin}\, m \to \mathbb{N} \to \mathbb{R}$ illustrating the hypotheses, selective-density
quantification, and endpoint conditions in Milan Paštéka, *"On statistical independence and
density independence"* (`arXiv:2411.02357v1`), under standard Lean axioms:

1. **Non-constant period-$4$ independent pair in $(0, 1)$ (`periodFourSeq`)**:
   A bounded non-constant pair taking values in $\{1/4, 3/4\} \subset (0, 1)$ that is
   statistically independent, measurable with respect to natural density ($\kappa = \mathrm{id}$),
   and $\mathrm{id}$-independent.
2. **Statistically independent pair without natural asymptotic density (`dyadicIndepSeq`)**:
   A bounded pair in $(0, 1)$ combining a dyadic-logarithm parity coordinate with an alternating
   parity coordinate. Its first coordinate is not $\mathrm{id}$-measurable, yet the pair is
   statistically independent, witnessing that selective subsequence quantification over $\kappa$ is
   strictly non-vacuous.
3. **Right-endpoint atom counterexample (`rightEndpointAtomSeq`)**:
   An alternating sequence in $[0, 1]$ placing mass $1/2$ at the right endpoint $b = 1$, so its
   distribution function satisfies $F(1) = 1/2 < 1$. For the constant integrand $f \equiv 1$, the
   Riemann--Stieltjes integral $\int_0^1 1 \, dF(x) = 1/2$ differs from the empirical average
   limit $1$ and the $m = 1$ marginal empirical product limit $1$.
4. **Boundary-approach counterexample on fixed $[0, 1]$ (`boundaryApproachSeq`)**:
   A triple of sequences strictly inside $(0, 1)$ whose third coordinate $1 - 1/(n + 2)$ approaches
   the upper endpoint $b = 1$ from below. Along every strictly increasing $\kappa$, compact-interval
   $\kappa$-independence `IsKappaIndependentOn 0 1 k` holds vacuously because $F_2$ is
   discontinuous at $1$ and vanishes strictly below $1$, whereas the first two coordinates are
   identical and fail both statistical independence and global `IsKappaIndependent id`.

## Main declarations

- `periodFourSeq`, `periodFourSeq_mem_Ioo`, `periodFourSeq_bounded`,
  `periodFourSeq_zero_ne_one`, `not_exists_const_periodFourSeq`,
  `isStatisticallyIndependent_periodFourSeq`, `isKappaMeasurableSeq_id_periodFourSeq`,
  `isKappaIndependent_id_periodFourSeq`: intended-domain period-$4$ independent witness.
- `dyadicIndepSeq`, `dyadicIndepSeq_mem_Ioo`, `dyadicIndepSeq_bounded`,
  `not_isKappaMeasurableSeq_id_dyadicIndepSeq`,
  `isStatisticallyIndependent_dyadicIndepSeq`: statistically independent bounded pair lacking
  natural asymptotic density.
- `rightEndpointAtomSeq`, `rightEndpointAtomSeq_mem_Icc`,
  `rightEndpointAtomSeq_bounded`, `isKappaMeasurableSeq_id_rightEndpointAtomSeq`,
  `riemannStieltjesIntegrableOn_const_one_rightEndpointAtomSeq`,
  `riemannStieltjesIntegral_const_one_rightEndpointAtomSeq`,
  `not_tendsto_empAvg_const_one_rightEndpointAtomSeq`,
  `not_tendsto_seqMarginalProd_const_one_rightEndpointAtomSeq`: right-endpoint atom
  counterexample for $[a, b]$ when $F(b) < 1$.
- `boundaryApproachSeq`, `boundaryApproachSeq_mem_Ioo`,
  `boundaryApproachSeq_mem_Icc`, `boundaryApproachSeq_bounded`,
  `kappaDistFun_boundaryApproachSeq_two_of_lt_one`,
  `kappaDistFun_boundaryApproachSeq_two_one`,
  `not_continuousAt_kappaDistFun_boundaryApproachSeq_two_one`,
  `isKappaIndependentOn_boundaryApproachSeq`,
  `not_isKappaIndependent_id_boundaryApproachSeq`,
  `not_isStatisticallyIndependent_boundaryApproachSeq`: fixed-interval boundary-approach
  counterexample.

## Source correspondence

In `main.tex` (`arXiv:2411.02357v1`):
- Section 1, Equation `\label{statind}`, and Section 3, main equivalence theorem:
  `periodFourSeq`, `isStatisticallyIndependent_periodFourSeq`,
  `isKappaIndependent_id_periodFourSeq`, `dyadicIndepSeq`,
  `not_isKappaMeasurableSeq_id_dyadicIndepSeq`,
  `isStatisticallyIndependent_dyadicIndepSeq`.
- Section 2, Equations `\label{wk}` and `\label{produktintegral}`:
  `rightEndpointAtomSeq`, `riemannStieltjesIntegral_const_one_rightEndpointAtomSeq`,
  `not_tendsto_empAvg_const_one_rightEndpointAtomSeq`,
  `not_tendsto_seqMarginalProd_const_one_rightEndpointAtomSeq`.
- Section 2, Equation `\label{kappai}`, and Section 3, `(ii) => (i)`:
  `boundaryApproachSeq`, `isKappaIndependentOn_boundaryApproachSeq`,
  `not_isKappaIndependent_id_boundaryApproachSeq`,
  `not_isStatisticallyIndependent_boundaryApproachSeq`.

## Formalization Notes

1. **Right-endpoint mass in Equations `\label{wk}` and `\label{produktintegral}`**: For
   $F(x) = d_\kappa(v^{-1}((-\infty, x)))$, mass at the right endpoint $v(n) = b$ is invisible to
   $F$ on $[a, b]$ ($F(b) < 1$), causing $\frac{1}{k_N}\sum_{n=1}^{k_N} f(v(n))$ and $\delta_{k_N}$
   to disagree with $\int_a^b f(x)\,dF(x)$ unless $b > \sup_{n \ge 1} v(n)$ (or $F(b) = 1$); see
   `rightEndpointAtomSeq` and `not_tendsto_empAvg_const_one_rightEndpointAtomSeq`.
2. **Upper-endpoint discontinuity in fixed-interval $\kappa$-independence**: Restricting continuity
   test points in Equation `\label{kappai}` to a fixed interval $[a, b]$ with
   $\sup_{n \ge 1} v_i(n) = b$ allows $F_i$ to jump from $0$ to $1$ at $b$ even when
   $v_i(n) \in (a, b)$ for all $n$, making `IsKappaIndependentOn a b k` hold vacuously along
   every $\kappa$ while statistical independence and global `IsKappaIndependent` fail; see
   `boundaryApproachSeq` and `isKappaIndependentOn_boundaryApproachSeq`.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2411_02357

open MeasureTheory

/-! ### Helper Lemmas on Modular Densities and Empirical Averages -/

private lemma isBounded_range_of_mem_Icc {u : ℕ → ℝ} {a b : ℝ} (hu : ∀ n, u n ∈ Set.Icc a b) :
    Bornology.IsBounded (Set.range u) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max |a| |b|, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  obtain ⟨h1, h2⟩ := hu n
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private lemma hasKappaDensity_id_mod {m : ℕ} (hm : m ≠ 0) (r : ℕ) :
    HasKappaDensity id {n : ℕ | n % m = r % m} (1 / (m : ℝ)) :=
  hasKappaDensity_id_iff_hasAsymptoticDensity.mpr (ProbabilityTheory.hasAsymptoticDensity_mod hm r)

private lemma sum_Icc_four_blocks (g : ℕ → ℝ) (q : ℕ) :
    (∑ n ∈ Finset.Icc 1 (4 * q), g n) =
      ∑ j ∈ Finset.range q, (g (4 * j + 1) + g (4 * j + 2) + g (4 * j + 3) + g (4 * j + 4)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (4 * (q + 1)) =
        Finset.Icc 1 (4 * q) ∪ {4 * q + 1, 4 * q + 2, 4 * q + 3, 4 * q + 4} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * q))
        ({4 * q + 1, 4 * q + 2, 4 * q + 3, 4 * q + 4} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hn1 hn2; omega
    have hm1 : 4 * q + 1 ∉ ({4 * q + 2, 4 * q + 3, 4 * q + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hm2 : 4 * q + 2 ∉ ({4 * q + 3, 4 * q + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hm3 : 4 * q + 3 ∉ ({4 * q + 4} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    ring

private lemma tendsto_empAvg_of_period_four {g : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ j : ℕ, g (4 * j + 1) + g (4 * j + 2) + g (4 * j + 3) + g (4 * j + 4) = 4 * c)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |g n| ≤ M) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n)
      Filter.atTop (nhds c) := by
  obtain ⟨M, hM0, hgM⟩ := hbdd
  rw [Metric.tendsto_nhds]; intro ε hε
  have hbound : Filter.Tendsto (fun N : ℕ ↦ (3 * (M + |c|)) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp hbound ε hε] with N hN hNε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg N))] at hNε
  let q := N / 4
  have hqle : 4 * q ≤ N := Nat.mul_div_le N 4
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (4 * q) ∪ Finset.Icc (4 * q + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (4 * q)) (Finset.Icc (4 * q + 1) N) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
  have hmain : (∑ n ∈ Finset.Icc 1 (4 * q), g n) = (4 * q : ℕ) * c := by
    rw [sum_Icc_four_blocks, Finset.sum_congr rfl fun j _ ↦ hblock j, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hcard_rem : (Finset.Icc (4 * q + 1) N).card ≤ 3 := by rw [Nat.card_Icc]; omega
  have hrem_abs : |∑ n ∈ Finset.Icc (4 * q + 1) N, g n| ≤ 3 * M := by
    calc |∑ n ∈ Finset.Icc (4 * q + 1) N, g n|
        ≤ ∑ n ∈ Finset.Icc (4 * q + 1) N, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (4 * q + 1) N, M := Finset.sum_le_sum fun n _ ↦ hgM n
      _ = (Finset.Icc (4 * q + 1) N).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_rem) hM0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff_eq : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g n) - c =
      ((∑ n ∈ Finset.Icc (4 * q + 1) N, g n) - ((N - 4 * q : ℕ) : ℝ) * c) / (N : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj, hmain, Nat.cast_sub hqle]; field_simp; ring
  have hNq : ((N - 4 * q : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show N - 4 * q ≤ 3 by omega)
  have hterm2 : |((N - 4 * q : ℕ) : ℝ) * c| ≤ 3 * |c| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (N - 4 * q))]
    exact mul_le_mul_of_nonneg_right hNq (abs_nonneg c)
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hNpos]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hNpos.le) hNε
  calc |(∑ n ∈ Finset.Icc (4 * q + 1) N, g n) - ((N - 4 * q : ℕ) : ℝ) * c|
      ≤ |∑ n ∈ Finset.Icc (4 * q + 1) N, g n| + |((N - 4 * q : ℕ) : ℝ) * c| := abs_sub _ _
    _ ≤ 3 * M + 3 * |c| := add_le_add hrem_abs hterm2
    _ = 3 * (M + |c|) := by ring

private lemma tendsto_empAvg_of_period_two {g : ℕ → ℝ} {c : ℝ}
    (hpair : ∀ j : ℕ, g (2 * j + 1) + g (2 * j + 2) = 2 * c)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |g n| ≤ M) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n)
      Filter.atTop (nhds c) := by
  refine tendsto_empAvg_of_period_four (fun j ↦ ?_) hbdd
  have h1 := hpair (2 * j)
  have h2 := hpair (2 * j + 1)
  rw [show 2 * (2 * j) + 1 = 4 * j + 1 by omega, show 2 * (2 * j) + 2 = 4 * j + 2 by omega] at h1
  rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega,
    show 2 * (2 * j + 1) + 2 = 4 * j + 4 by omega] at h2
  linarith

private lemma hasKappaDensity_id_two_val {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ n ≥ 1, u n = a ∨ u n = b)
    (hda : HasKappaDensity id {n : ℕ | u n = a} (1 / 2)) (x : ℝ) :
    HasKappaDensity id (u ⁻¹' Set.Iio x)
      (if x ≤ a then 0 else if x ≤ b then 1 / 2 else 1) := by
  split_ifs with hxa hxb
  · refine (hasKappaDensity_empty id).congr_of_ge_one fun n hn ↦ ?_
    simp only [Set.mem_empty_iff_false, Set.mem_preimage, Set.mem_Iio, false_iff, not_lt]
    rcases hu n hn with h | h <;> linarith
  · push Not at hxa
    refine hda.congr_of_ge_one fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    rcases hu n hn with h | h
    · simp [h, hxa]
    · simp [h, hab.ne', not_lt.mpr hxb]
  · push Not at hxa hxb
    refine (hasKappaDensity_univ strictMono_id).congr_of_ge_one fun n hn ↦ ?_
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_Iio, true_iff]
    rcases hu n hn with h | h <;> linarith

private lemma ne_atoms_of_continuousAt_two_val {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hf : ∀ y, f y = if y ≤ a then 0 else if y ≤ b then 1 / 2 else 1)
    (hcont : ContinuousAt f x) : x ≠ a ∧ x ≠ b := by
  refine ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩
  · rw [hxa] at hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num)
    let y := min (a + δ / 2) ((a + b) / 2)
    have hy_gt : a < y := lt_min (by linarith) (by linarith)
    have hy_dist : dist y a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      linarith [min_le_left (a + δ / 2) ((a + b) / 2)]
    have hlt := hball hy_dist
    have hy_le : y ≤ b := (min_le_right _ _).trans (by linarith)
    rw [Real.dist_eq, hf y, hf a] at hlt
    simp only [le_refl, not_le.mpr hy_gt, hy_le, ↓reduceIte] at hlt
    norm_num at hlt
  · rw [hxb] at hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num)
    let y := b + δ / 2
    have hy_dist : dist y b < δ := by
      rw [Real.dist_eq, show y - b = δ / 2 by dsimp [y]; ring, abs_of_pos (half_pos hδ)]; linarith
    have hlt := hball hy_dist
    rw [Real.dist_eq, hf y, hf b] at hlt
    simp only [not_le.mpr hab, le_refl, not_le.mpr (show a < y by dsimp [y]; linarith),
      not_le.mpr (show b < y by dsimp [y]; linarith), ↓reduceIte] at hlt
    norm_num at hlt

/-! ### Benchmark 1: Non-Constant Period-4 Independent Pair in `(0, 1)` -/

/-- Non-constant period-$4$ pair of real sequences in $(0, 1)$ taking all four joint states in
$\{1/4, 3/4\}^2$ equally often across blocks of length $4$. -/
noncomputable def periodFourSeq : Fin 2 → ℕ → ℝ
  | 0, n => if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  | 1, n => if (n / 2) % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)

/-- Definitional unfolding of `Real.periodFourSeq`. -/
theorem periodFourSeq_def (i : Fin 2) (n : ℕ) :
    periodFourSeq i n =
      match i with
      | 0 => if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
      | 1 => if (n / 2) % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem periodFourSeq_zero (n : ℕ) :
    periodFourSeq 0 n = if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

@[simp, grind =]
theorem periodFourSeq_one (n : ℕ) :
    periodFourSeq 1 n = if (n / 2) % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

/-- Every value of `Real.periodFourSeq` lies strictly inside $(0, 1)$. -/
theorem periodFourSeq_mem_Ioo (i : Fin 2) (n : ℕ) :
    periodFourSeq i n ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, periodFourSeq_zero, periodFourSeq_one] <;>
    split_ifs <;> norm_num

/-- Both coordinates of `Real.periodFourSeq` have bounded range in $\mathbb{R}$. -/
theorem periodFourSeq_bounded (i : Fin 2) :
    Bornology.IsBounded (Set.range (periodFourSeq i)) :=
  isBounded_range_of_mem_Icc fun n ↦ Set.Ioo_subset_Icc_self (periodFourSeq_mem_Ioo i n)

/-- The two coordinates of `Real.periodFourSeq` are distinct sequences. -/
theorem periodFourSeq_zero_ne_one : periodFourSeq 0 ≠ periodFourSeq 1 := by
  intro h; have h1 := congrFun h 1; norm_num [periodFourSeq_zero, periodFourSeq_one] at h1

/-- Neither coordinate of `Real.periodFourSeq` is eventually constant on $n \ge 1$. -/
theorem not_exists_const_periodFourSeq (i : Fin 2) :
    ¬ ∃ c : ℝ, ∀ n ≥ 1, periodFourSeq i n = c := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 le_rfl
  have h2 := hc 2 (by omega)
  fin_cases i <;> norm_num [periodFourSeq_zero, periodFourSeq_one] at h1 h2 <;> linarith

/-- `Real.periodFourSeq` is statistically independent (`Real.IsStatisticallyIndependent`). -/
theorem isStatisticallyIndependent_periodFourSeq :
    IsStatisticallyIndependent periodFourSeq := by
  rw [isStatisticallyIndependent_iff]
  intro f _
  let μ0 : ℝ := (f 0 (1 / 4) + f 0 (3 / 4)) / 2
  let μ1 : ℝ := (f 1 (1 / 4) + f 1 (3 / 4)) / 2
  have hjoint : Filter.Tendsto (seqJointAvg periodFourSeq f) Filter.atTop (nhds (μ0 * μ1)) := by
    have heq : seqJointAvg periodFourSeq f = fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          f 0 (periodFourSeq 0 n) * f 1 (periodFourSeq 1 n) := by
      ext N; simp [seqJointAvg_def, Fin.prod_univ_two]
    rw [heq]
    refine tendsto_empAvg_of_period_four (fun j ↦ ?_) ?_
    · have hm1 : (4 * j + 1) % 2 = 1 ∧ ((4 * j + 1) / 2) % 2 = 0 := by omega
      have hm2 : (4 * j + 2) % 2 = 0 ∧ ((4 * j + 2) / 2) % 2 = 1 := by omega
      have hm3 : (4 * j + 3) % 2 = 1 ∧ ((4 * j + 3) / 2) % 2 = 1 := by omega
      have hm4 : (4 * j + 4) % 2 = 0 ∧ ((4 * j + 4) / 2) % 2 = 0 := by omega
      simp only [periodFourSeq_zero, periodFourSeq_one, hm1.1, hm1.2, hm2.1, hm2.2, hm3.1, hm3.2,
        hm4.1, hm4.2, one_ne_zero, ↓reduceIte]
      dsimp only [μ0, μ1]; ring
    · let M0 := max |f 0 (1 / 4)| |f 0 (3 / 4)|
      let M1 := max |f 1 (1 / 4)| |f 1 (3 / 4)|
      refine ⟨M0 * M1, by positivity, fun n ↦ ?_⟩
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · simp only [periodFourSeq_zero]
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      · simp only [periodFourSeq_one]
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hmarg0 : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 0 (periodFourSeq 0 n))
      Filter.atTop (nhds μ0) := by
    refine tendsto_empAvg_of_period_two (fun j ↦ ?_) ?_
    · have hm1 : (2 * j + 1) % 2 = 1 := by omega
      have hm2 : (2 * j + 2) % 2 = 0 := by omega
      simp only [periodFourSeq_zero, hm1, hm2, one_ne_zero, ↓reduceIte]; dsimp only [μ0]; ring
    · refine ⟨max |f 0 (1 / 4)| |f 0 (3 / 4)|, by positivity, fun n ↦ ?_⟩
      simp only [periodFourSeq_zero]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hmarg1 : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 1 (periodFourSeq 1 n))
      Filter.atTop (nhds μ1) := by
    refine tendsto_empAvg_of_period_four (fun j ↦ ?_) ?_
    · have hm1 : ((4 * j + 1) / 2) % 2 = 0 := by omega
      have hm2 : ((4 * j + 2) / 2) % 2 = 1 := by omega
      have hm3 : ((4 * j + 3) / 2) % 2 = 1 := by omega
      have hm4 : ((4 * j + 4) / 2) % 2 = 0 := by omega
      simp only [periodFourSeq_one, hm1, hm2, hm3, hm4, one_ne_zero, ↓reduceIte]
      dsimp only [μ1]; ring
    · refine ⟨max |f 1 (1 / 4)| |f 1 (3 / 4)|, by positivity, fun n ↦ ?_⟩
      simp only [periodFourSeq_one]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hmarg : Filter.Tendsto (seqMarginalProd periodFourSeq f) Filter.atTop (nhds (μ0 * μ1)) := by
    have heq : seqMarginalProd periodFourSeq f = fun N : ℕ ↦
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 0 (periodFourSeq 0 n)) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 1 (periodFourSeq 1 n)) := by
      ext N; simp [seqMarginalProd_def, Fin.prod_univ_two]
    rw [heq]; exact hmarg0.mul hmarg1
  simpa only [sub_self] using hjoint.sub hmarg

private lemma hasKappaDensity_id_periodFourSeq (i : Fin 2) (x : ℝ) :
    HasKappaDensity id (periodFourSeq i ⁻¹' Set.Iio x)
      (if x ≤ 1 / 4 then 0 else if x ≤ 3 / 4 then 1 / 2 else 1) := by
  fin_cases i
  · refine hasKappaDensity_id_two_val (by norm_num) (fun n _ ↦ ?_) ?_ x
    · simp only [Fin.zero_eta, periodFourSeq_zero]; split_ifs <;> [left; right] <;> rfl
    · refine (hasKappaDensity_id_mod (by decide : 2 ≠ 0) 0).congr_of_ge_one fun n _ ↦ ?_
      simp only [Set.mem_ofPred_eq, Fin.zero_eta, periodFourSeq_zero, Nat.zero_mod]
      split_ifs with h <;> norm_num [h]
  · refine hasKappaDensity_id_two_val (by norm_num) (fun n _ ↦ ?_) ?_ x
    · simp only [Fin.mk_one, periodFourSeq_one]; split_ifs <;> [left; right] <;> rfl
    · have h0 := hasKappaDensity_id_mod (by decide : 4 ≠ 0) 0
      have h1 := hasKappaDensity_id_mod (by decide : 4 ≠ 0) 1
      have hdisj : Disjoint {n : ℕ | n % 4 = 0 % 4} {n : ℕ | n % 4 = 1 % 4} := by
        rw [Set.disjoint_left]; intro n hn0 hn1; simp only [Set.mem_ofPred_eq] at hn0 hn1; omega
      have hun := h0.union_disjoint hdisj h1
      rw [show (1 / ((4 : ℕ) : ℝ)) + 1 / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num] at hun
      refine hun.congr_of_ge_one fun n _ ↦ ?_
      simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.mk_one, periodFourSeq_one]
      have hmod : (n / 2) % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1 := by omega
      by_cases h : (n / 2) % 2 = 0
      · simp [h, hmod.mp h]
      · have hnot : ¬ (n % 4 = 0 ∨ n % 4 = 1) := fun hor ↦ h (hmod.mpr hor)
        norm_num [h, hnot]

/-- Both coordinates of `Real.periodFourSeq` are measurable with respect to natural density
($\kappa = \mathrm{id}$). -/
theorem isKappaMeasurableSeq_id_periodFourSeq (i : Fin 2) :
    IsKappaMeasurableSeq id (periodFourSeq i) :=
  fun x ↦ (hasKappaDensity_id_periodFourSeq i x).isKappaMeasurableSet

private lemma kappaDistFun_id_periodFourSeq (i : Fin 2) (x : ℝ) :
    kappaDistFun id (periodFourSeq i) x =
      if x ≤ 1 / 4 then 0 else if x ≤ 3 / 4 then 1 / 2 else 1 :=
  (hasKappaDensity_id_periodFourSeq i x).kappaDensity_eq

/-- `Real.periodFourSeq` is $\mathrm{id}$-independent (`Real.IsKappaIndependent id`). -/
theorem isKappaIndependent_id_periodFourSeq :
    IsKappaIndependent id periodFourSeq := by
  rw [isKappaIndependent_iff]
  intro x hcont
  obtain ⟨hx0a, hx0b⟩ := ne_atoms_of_continuousAt_two_val (by norm_num)
    (kappaDistFun_id_periodFourSeq 0) (hcont 0)
  obtain ⟨hx1a, hx1b⟩ := ne_atoms_of_continuousAt_two_val (by norm_num)
    (kappaDistFun_id_periodFourSeq 1) (hcont 1)
  rw [Fin.prod_univ_two, kappaDistFun_id_periodFourSeq, kappaDistFun_id_periodFourSeq]
  have hinter : (⋂ i : Fin 2, periodFourSeq i ⁻¹' Set.Iio (x i)) =
      (periodFourSeq 0 ⁻¹' Set.Iio (x 0)) ∩ (periodFourSeq 1 ⁻¹' Set.Iio (x 1)) := by
    ext n; simp [Fin.forall_fin_two]
  rw [hinter]
  rcases lt_or_gt_of_ne hx0a with h0low | h0gt
  · simp only [h0low.le, ↓reduceIte, zero_mul]
    refine (hasKappaDensity_empty id).congr_of_ge_one fun n _ ↦ ?_
    simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
      false_iff, not_and, not_lt, periodFourSeq_zero]
    intro h0; split_ifs at h0 <;> linarith
  · simp only [not_le.mpr h0gt, ↓reduceIte]
    rcases lt_or_gt_of_ne hx1a with h1low | h1gt
    · simp only [h1low.le, ↓reduceIte, mul_zero]
      refine (hasKappaDensity_empty id).congr_of_ge_one fun n _ ↦ ?_
      simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
        false_iff, not_and, not_lt, periodFourSeq_one]
      intro _; split_ifs <;> linarith
    · simp only [not_le.mpr h1gt, ↓reduceIte]
      rcases lt_or_gt_of_ne hx0b with h0mid | h0top
      · simp only [h0mid.le, ↓reduceIte]
        rcases lt_or_gt_of_ne hx1b with h1mid | h1top
        · simp only [h1mid.le, ↓reduceIte]
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / ((4 : ℕ) : ℝ) by norm_num]
          refine (hasKappaDensity_id_mod (by decide : 4 ≠ 0) 0).congr_of_ge_one fun n _ ↦ ?_
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
            periodFourSeq_zero, periodFourSeq_one, Nat.zero_mod]
          have hmod : n % 4 = 0 ↔ n % 2 = 0 ∧ (n / 2) % 2 = 0 := by omega
          refine ⟨fun hn4 ↦ ?_, fun ⟨hl0, hl1⟩ ↦ hmod.mpr ⟨?_, ?_⟩⟩
          · obtain ⟨he0, he1⟩ := hmod.mp hn4; simp only [he0, he1, ↓reduceIte]; exact ⟨h0gt, h1gt⟩
          · by_contra hne; simp only [hne, ↓reduceIte] at hl0; linarith
          · by_contra hne; simp only [hne, ↓reduceIte] at hl1; linarith
        · simp only [not_le.mpr h1top, ↓reduceIte, mul_one]
          rw [show (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) by norm_num]
          refine (hasKappaDensity_id_mod (by decide : 2 ≠ 0) 0).congr_of_ge_one fun n _ ↦ ?_
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
            periodFourSeq_zero, periodFourSeq_one, Nat.zero_mod]
          refine ⟨fun hn2 ↦ ?_, fun ⟨hl0, _⟩ ↦ ?_⟩
          · simp only [hn2, ↓reduceIte]; exact ⟨h0gt, by split_ifs <;> linarith⟩
          · by_contra hne; simp only [hne, ↓reduceIte] at hl0; linarith
      · simp only [not_le.mpr h0top, ↓reduceIte, one_mul]
        have hd1 := hasKappaDensity_id_periodFourSeq 1 (x 1)
        simp only [not_le.mpr h1gt, ↓reduceIte] at hd1
        refine hd1.congr_of_ge_one fun n _ ↦ ?_
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_inter_iff, periodFourSeq_zero]
        exact ⟨fun h1 ↦ ⟨by split_ifs <;> linarith, h1⟩, And.right⟩

/-! ### Benchmark 2: Statistically Independent Pair Without Natural Asymptotic Density -/

/-- Bounded pair of real sequences in $(0, 1)$ combining a dyadic-logarithm parity sequence with an
alternating parity sequence. -/
noncomputable def dyadicIndepSeq : Fin 2 → ℕ → ℝ
  | 0, n => if (Nat.log 2 n) % 2 = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)
  | 1, n => if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)

/-- Definitional unfolding of `Real.dyadicIndepSeq`. -/
theorem dyadicIndepSeq_def (i : Fin 2) (n : ℕ) :
    dyadicIndepSeq i n =
      match i with
      | 0 => if (Nat.log 2 n) % 2 = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)
      | 1 => if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem dyadicIndepSeq_zero (n : ℕ) :
    dyadicIndepSeq 0 n = if (Nat.log 2 n) % 2 = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := rfl

@[simp, grind =]
theorem dyadicIndepSeq_one (n : ℕ) :
    dyadicIndepSeq 1 n = if n % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

/-- Every value of `Real.dyadicIndepSeq` lies strictly inside $(0, 1)$. -/
theorem dyadicIndepSeq_mem_Ioo (i : Fin 2) (n : ℕ) :
    dyadicIndepSeq i n ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dyadicIndepSeq_zero, dyadicIndepSeq_one] <;>
    split_ifs <;> norm_num

/-- Both coordinates of `Real.dyadicIndepSeq` have bounded range in $\mathbb{R}$. -/
theorem dyadicIndepSeq_bounded (i : Fin 2) :
    Bornology.IsBounded (Set.range (dyadicIndepSeq i)) :=
  isBounded_range_of_mem_Icc fun n ↦ Set.Ioo_subset_Icc_self (dyadicIndepSeq_mem_Ioo i n)

private lemma nat_log_two_eq_of_Ico_pow {r n : ℕ} (hn : n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1))) :
    Nat.log 2 n = r := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
  have hpos : n ≠ 0 := Nat.ne_zero_of_lt (lt_of_lt_of_le (Nat.two_pow_pos r) h1)
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, hpos⟩)).mpr ⟨h1, h2⟩

private lemma sum_dyadic_even_log_odd_block (m : ℕ) :
    (∑ n ∈ Finset.Ico (2 ^ (2 * m + 1)) (2 ^ (2 * m + 2)),
      if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hlog : Nat.log 2 n = 2 * m + 1 := nat_log_two_eq_of_Ico_pow hn
  simp [hlog, show (2 * m + 1) % 2 = 1 by omega]

private lemma count_dyadic_even_log_odd (m : ℕ) :
    3 * (∑ n ∈ Finset.Ico 1 (2 ^ (2 * m + 1)),
      if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = 2 * 2 ^ (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let a := 2 ^ (2 * m + 1)
    let b := 2 ^ (2 * m + 2)
    let c := 2 ^ (2 * (m + 1) + 1)
    have hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ c := ⟨Nat.one_le_two_pow,
      Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩
    have hdisj1 : Disjoint (Finset.Ico 1 b) (Finset.Ico b c) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    have hdisj2 : Disjoint (Finset.Ico 1 a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    have hsum_bc : (∑ n ∈ Finset.Ico b c,
        if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) = c - b := by
      have hcongr : ∀ n ∈ Finset.Ico b c,
          (if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) = 1 := fun n hn ↦ by
        have hc_pow : c = 2 ^ ((2 * m + 2) + 1) := by dsimp only [c]; congr 1
        rw [hc_pow] at hn
        have hlog : Nat.log 2 n = 2 * m + 2 := nat_log_two_eq_of_Ico_pow hn
        simp [hlog, show (2 * m + 2) % 2 = 0 by omega]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    change 3 * (∑ n ∈ Finset.Ico 1 c, if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = 2 * c
    rw [(Finset.Ico_union_Ico_eq_Ico (hab.1.trans hab.2.1) hab.2.2).symm, Finset.sum_union hdisj1,
      (Finset.Ico_union_Ico_eq_Ico hab.1 hab.2.1).symm, Finset.sum_union hdisj2,
      sum_dyadic_even_log_odd_block m, hsum_bc]
    have hb_eq : b = 2 * a := by
      dsimp only [a, b]; rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
    have hc_eq : c = 2 * b := by
      dsimp only [b, c]; rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ]; ring
    have hih : 3 * (∑ n ∈ Finset.Ico 1 a,
        if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = 2 * a := ih
    omega

private lemma count_dyadic_even_log_even (m : ℕ) :
    3 * (∑ n ∈ Finset.Ico 1 (2 ^ (2 * m + 2)),
      if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = 2 ^ (2 * m + 2) := by
  let a := 2 ^ (2 * m + 1)
  let b := 2 ^ (2 * m + 2)
  have hab : 1 ≤ a ∧ a ≤ b := ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hdisj : Disjoint (Finset.Ico 1 a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  change 3 * (∑ n ∈ Finset.Ico 1 b, if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = b
  rw [(Finset.Ico_union_Ico_eq_Ico hab.1 hab.2).symm, Finset.sum_union hdisj,
    sum_dyadic_even_log_odd_block m, add_zero]
  have hb_eq : b = 2 * a := by
    dsimp only [a, b]; rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
  have hodd : 3 * (∑ n ∈ Finset.Ico 1 a,
      if (Nat.log 2 n) % 2 = 0 then (1 : ℕ) else 0) + 1 = 2 * a := count_dyadic_even_log_odd m
  omega

/-- The first coordinate of `Real.dyadicIndepSeq` is not measurable with respect to natural
density ($\kappa = \mathrm{id}$). -/
theorem not_isKappaMeasurableSeq_id_dyadicIndepSeq :
    ¬ IsKappaMeasurableSeq id (dyadicIndepSeq 0) := by
  rw [isKappaMeasurableSeq_iff]
  intro hall
  obtain ⟨d, hd⟩ := isKappaMeasurableSet_iff.mp (hall (1 / 2))
  rw [hasKappaDensity_iff] at hd
  let S : Set ℕ := dyadicIndepSeq 0 ⁻¹' Set.Iio (1 / 2)
  have hcard : ∀ r : ℕ, 1 ≤ r →
      (Dynamics.prefixCardIcc S (2 ^ r - 1) : ℝ) =
        ∑ n ∈ Finset.Ico 1 (2 ^ r), if (Nat.log 2 n) % 2 = 0 then (1 : ℝ) else 0 := by
    intro r _
    rw [prefixCardIcc_cast_eq_sum_indicator]
    have hIcc : Finset.Icc 1 (2 ^ r - 1) = Finset.Ico 1 (2 ^ r) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]
      have hpos : 0 < 2 ^ r := by positivity
      omega
    rw [hIcc]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hmod : (Nat.log 2 n) % 2 = 0
    · have hmem : n ∈ S := by simp [S, dyadicIndepSeq_zero, hmod]; norm_num
      simp [hmem, hmod]
    · have hnot : n ∉ S := by simp [S, dyadicIndepSeq_zero, hmod]; norm_num
      simp [hnot, hmod]
  let k₁ : ℕ → ℕ := fun m ↦ 2 ^ (2 * m + 1) - 1
  let k₂ : ℕ → ℕ := fun m ↦ 2 ^ (2 * m + 2) - 1
  have hk₁ : StrictMono k₁ := fun m₁ m₂ hm ↦ by
    dsimp only [k₁]
    have hlt : 2 ^ (2 * m₁ + 1) < 2 ^ (2 * m₂ + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hp : 1 ≤ 2 ^ (2 * m₁ + 1) := Nat.one_le_two_pow
    omega
  have hk₂ : StrictMono k₂ := fun m₁ m₂ hm ↦ by
    dsimp only [k₂]
    have hlt : 2 ^ (2 * m₁ + 2) < 2 ^ (2 * m₂ + 2) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hp : 1 ≤ 2 ^ (2 * m₁ + 2) := Nat.one_le_two_pow
    omega
  have hd_ge : 2 / 3 ≤ d := by
    refine ge_of_tendsto (hd.comp hk₁.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    dsimp only [Function.comp_apply, id_eq, k₁]
    have hp2 : 2 ≤ 2 ^ (2 * m + 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos : (0 : ℝ) < ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ (2 * m + 1) - 1 by omega)
    rw [le_div_iff₀ hpos, hcard (2 * m + 1) (by omega)]
    have hcast : 3 * (∑ n ∈ Finset.Ico 1 (2 ^ (2 * m + 1)),
        if (Nat.log 2 n) % 2 = 0 then (1 : ℝ) else 0) + 1 =
          2 * ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
      exact_mod_cast count_dyadic_even_log_odd m
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (2 * m + 1)), Nat.cast_one]
    linarith
  have hd_le : d ≤ 1 / 3 := by
    refine le_of_tendsto (hd.comp hk₂.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    dsimp only [Function.comp_apply, id_eq, k₂]
    have hp4 : 4 ≤ 2 ^ (2 * m + 2) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos : (0 : ℝ) < ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ (2 * m + 2) - 1 by omega)
    rw [div_le_iff₀ hpos, hcard (2 * m + 2) (by omega)]
    have hcast : 3 * (∑ n ∈ Finset.Ico 1 (2 ^ (2 * m + 2)),
        if (Nat.log 2 n) % 2 = 0 then (1 : ℝ) else 0) + 1 =
          ((2 ^ (2 * m + 2) : ℕ) : ℝ) := by
      exact_mod_cast count_dyadic_even_log_even m
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (2 * m + 2)), Nat.cast_one]
    linarith
  linarith

private lemma nat_log_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) :
    Nat.log 2 (2 * j + 1) = Nat.log 2 (2 * j) := by
  rw [Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ 2 * j + 1 by omega),
    Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ 2 * j by omega),
    show (2 * j + 1) / 2 = (2 * j) / 2 by omega]

private lemma sum_Icc_two_to_odd (g : ℕ → ℝ) (q : ℕ) :
    (∑ n ∈ Finset.Icc 2 (2 * q + 1), g n) =
      ∑ j ∈ Finset.Icc 1 q, (g (2 * j) + g (2 * j + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit_lhs : Finset.Icc 2 (2 * (q + 1) + 1) =
        Finset.Icc 2 (2 * q + 1) ∪ {2 * (q + 1), 2 * (q + 1) + 1} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj_lhs : Disjoint (Finset.Icc 2 (2 * q + 1))
        ({2 * (q + 1), 2 * (q + 1) + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hn1 hn2; omega
    have hsplit_rhs : Finset.Icc 1 (q + 1) = Finset.Icc 1 q ∪ {q + 1} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj_rhs : Disjoint (Finset.Icc 1 q) ({q + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2; omega
    have hne : 2 * (q + 1) ∉ ({2 * (q + 1) + 1} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [hsplit_lhs, Finset.sum_union hdisj_lhs, ih, hsplit_rhs, Finset.sum_union hdisj_rhs,
      Finset.sum_insert hne, Finset.sum_singleton, Finset.sum_singleton]

/-- `Real.dyadicIndepSeq` is statistically independent (`Real.IsStatisticallyIndependent`),
witnessing that selective subsequence quantification over $\kappa$ holds on bounded sequences
lacking natural asymptotic density. -/
theorem isStatisticallyIndependent_dyadicIndepSeq :
    IsStatisticallyIndependent dyadicIndepSeq := by
  rw [isStatisticallyIndependent_iff]
  intro f _
  let μ1 : ℝ := (f 1 (1 / 4) + f 1 (3 / 4)) / 2
  let avg0 : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 0 (dyadicIndepSeq 0 n)
  let avg1 : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f 1 (dyadicIndepSeq 1 n)
  let M0 : ℝ := max |f 0 (1 / 3)| |f 0 (2 / 3)|
  let M1 : ℝ := max |f 1 (1 / 4)| |f 1 (3 / 4)|
  have hM0_bound : ∀ n, |f 0 (dyadicIndepSeq 0 n)| ≤ M0 := fun n ↦ by
    simp only [dyadicIndepSeq_zero]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hM1_bound : ∀ n, |f 1 (dyadicIndepSeq 1 n)| ≤ M1 := fun n ↦ by
    simp only [dyadicIndepSeq_one]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hpair_prod : ∀ j : ℕ, 1 ≤ j →
      f 0 (dyadicIndepSeq 0 (2 * j)) * f 1 (dyadicIndepSeq 1 (2 * j)) +
        f 0 (dyadicIndepSeq 0 (2 * j + 1)) * f 1 (dyadicIndepSeq 1 (2 * j + 1)) =
      (f 0 (dyadicIndepSeq 0 (2 * j)) + f 0 (dyadicIndepSeq 0 (2 * j + 1))) * μ1 := by
    intro j hj
    have hd0 : dyadicIndepSeq 0 (2 * j + 1) = dyadicIndepSeq 0 (2 * j) := by
      simp only [dyadicIndepSeq_zero, nat_log_two_mul_add_one hj]
    rw [hd0]
    simp only [dyadicIndepSeq_one, show (2 * j) % 2 = 0 by omega,
      show (2 * j + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    dsimp only [μ1]; ring
  have hjoint_approx : Filter.Tendsto
      (fun N ↦ seqJointAvg dyadicIndepSeq f N - avg0 N * μ1) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := 2 * M0 * (M1 + |μ1|)
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hbound : Filter.Tendsto (fun N : ℕ ↦ C / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    filter_upwards [eventually_ge_atTop 2, Metric.tendsto_nhds.mp hbound ε hε] with N hN hNε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0 (Nat.cast_nonneg N))] at hNε
    let q := (N - 1) / 2
    let g : ℕ → ℝ := fun n ↦
      f 0 (dyadicIndepSeq 0 n) * f 1 (dyadicIndepSeq 1 n) - f 0 (dyadicIndepSeq 0 n) * μ1
    have hg_bound : ∀ n, |g n| ≤ M0 * (M1 + |μ1|) := fun n ↦ by
      dsimp only [g]
      rw [show f 0 (dyadicIndepSeq 0 n) * f 1 (dyadicIndepSeq 1 n) -
        f 0 (dyadicIndepSeq 0 n) * μ1 =
          f 0 (dyadicIndepSeq 0 n) * (f 1 (dyadicIndepSeq 1 n) - μ1) by ring, abs_mul]
      refine mul_le_mul (hM0_bound n) ?_ (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add (hM1_bound n) le_rfl)
    have hpair_g : ∀ j ∈ Finset.Icc 1 q, g (2 * j) + g (2 * j + 1) = 0 := fun j hj ↦ by
      dsimp only [g]; linarith [hpair_prod j (Finset.mem_Icc.mp hj).1]
    have hmid_zero : ∑ n ∈ Finset.Icc 2 (2 * q + 1), g n = 0 := by
      rw [sum_Icc_two_to_odd, Finset.sum_congr rfl hpair_g, Finset.sum_const_zero]
    have hsplit1 : Finset.Icc 1 N = {1} ∪ Finset.Icc 2 N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
    have hsplit2 : Finset.Icc 2 N = Finset.Icc 2 (2 * q + 1) ∪ Finset.Icc (2 * q + 2) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 2 (2 * q + 1)) (Finset.Icc (2 * q + 2) N) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_eq : seqJointAvg dyadicIndepSeq f N - avg0 N * μ1 =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n := by
      dsimp only [avg0, g]
      rw [seqJointAvg_def, mul_assoc (N : ℝ)⁻¹ _ μ1, ← mul_sub, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Fin.prod_univ_two]
    have hcard_tail : (Finset.Icc (2 * q + 2) N).card ≤ 1 := by rw [Nat.card_Icc]; omega
    have htail_abs : |∑ n ∈ Finset.Icc (2 * q + 2) N, g n| ≤ M0 * (M1 + |μ1|) := by
      calc |∑ n ∈ Finset.Icc (2 * q + 2) N, g n|
          ≤ ∑ n ∈ Finset.Icc (2 * q + 2) N, |g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc (2 * q + 2) N, (M0 * (M1 + |μ1|)) :=
          Finset.sum_le_sum fun n _ ↦ hg_bound n
        _ = (Finset.Icc (2 * q + 2) N).card * (M0 * (M1 + |μ1|)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (M0 * (M1 + |μ1|)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_tail) (by positivity)
        _ = M0 * (M1 + |μ1|) := one_mul _
    have htot_abs : |∑ n ∈ Finset.Icc 1 N, g n| ≤ C := by
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_singleton, hsplit2,
        Finset.sum_union hdisj2, hmid_zero, zero_add]
      calc |g 1 + ∑ n ∈ Finset.Icc (2 * q + 2) N, g n|
          ≤ |g 1| + |∑ n ∈ Finset.Icc (2 * q + 2) N, g n| := abs_add_le _ _
        _ ≤ M0 * (M1 + |μ1|) + M0 * (M1 + |μ1|) := add_le_add (hg_bound 1) htail_abs
        _ = C := by dsimp [C]; ring
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero, hsum_eq, ← div_eq_inv_mul, abs_div, abs_of_pos hNpos]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right htot_abs hNpos.le) hNε
  have havg1_tendsto : Filter.Tendsto avg1 Filter.atTop (nhds μ1) := by
    refine tendsto_empAvg_of_period_two (fun j ↦ ?_) ⟨M1, by positivity, hM1_bound⟩
    simp only [dyadicIndepSeq_one, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 2) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]
    dsimp only [μ1]; ring
  have havg0_bound : ∀ N, |avg0 N| ≤ M0 := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · dsimp only [avg0]; rw [Nat.cast_zero, inv_zero, zero_mul, abs_zero]; positivity
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      dsimp only [avg0]
      rw [← div_eq_inv_mul, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
      calc |∑ n ∈ Finset.Icc 1 N, f 0 (dyadicIndepSeq 0 n)|
          ≤ ∑ n ∈ Finset.Icc 1 N, |f 0 (dyadicIndepSeq 0 n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, M0 := Finset.sum_le_sum fun n _ ↦ hM0_bound n
        _ = M0 * N := by
          rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_comm]
  have hmarg_diff : Filter.Tendsto
      (fun N ↦ avg0 N * μ1 - seqMarginalProd dyadicIndepSeq f N) Filter.atTop (nhds 0) := by
    have hsub1 : Filter.Tendsto (fun N ↦ M0 * |μ1 - avg1 N|) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N ↦ |μ1 - avg1 N|) Filter.atTop (nhds 0) := by
        simpa only [sub_self, abs_zero] using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ μ1) Filter.atTop (nhds μ1)).sub
            havg1_tendsto).abs
      simpa only [mul_zero] using h0.const_mul M0
    refine squeeze_zero_norm (fun N ↦ ?_) hsub1
    rw [Real.norm_eq_abs, seqMarginalProd_def, Fin.prod_univ_two, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (havg0_bound N) (abs_nonneg _)
  simpa only [add_zero, sub_add_sub_cancel] using hjoint_approx.add hmarg_diff

/-! ### Benchmark 3: Right-Endpoint Atom Counterexample for `[0, 1]` -/

/-- Alternating real sequence in $[0, 1]$ placing half its asymptotic mass at the right endpoint
$b = 1$ and half at $1/2$. -/
noncomputable def rightEndpointAtomSeq (n : ℕ) : ℝ :=
  if n % 2 = 0 then 1 else 1 / 2

/-- Definitional unfolding of `Real.rightEndpointAtomSeq`. -/
theorem rightEndpointAtomSeq_def (n : ℕ) :
    rightEndpointAtomSeq n = if n % 2 = 0 then 1 else 1 / 2 := rfl

/-- Every value of `Real.rightEndpointAtomSeq` belongs to $[0, 1]$. -/
theorem rightEndpointAtomSeq_mem_Icc (n : ℕ) :
    rightEndpointAtomSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rightEndpointAtomSeq_def]; split_ifs <;> constructor <;> norm_num

/-- `Real.rightEndpointAtomSeq` has bounded range in $\mathbb{R}$. -/
theorem rightEndpointAtomSeq_bounded :
    Bornology.IsBounded (Set.range rightEndpointAtomSeq) :=
  isBounded_range_of_mem_Icc rightEndpointAtomSeq_mem_Icc

private lemma hasKappaDensity_id_rightEndpointAtomSeq (x : ℝ) :
    HasKappaDensity id (rightEndpointAtomSeq ⁻¹' Set.Iio x)
      (if x ≤ 1 / 2 then 0 else if x ≤ 1 then 1 / 2 else 1) := by
  refine hasKappaDensity_id_two_val (by norm_num) (fun n _ ↦ ?_) ?_ x
  · rw [rightEndpointAtomSeq_def]; split_ifs <;> [right; left] <;> rfl
  · have hodd : HasKappaDensity id {n : ℕ | n % 2 = 1 % 2} (1 / 2) := by
      simpa using hasKappaDensity_id_mod (by decide : 2 ≠ 0) 1
    refine hodd.congr_of_ge_one fun n _ ↦ ?_
    simp only [Set.mem_ofPred_eq, rightEndpointAtomSeq_def]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> norm_num [h]

/-- `Real.rightEndpointAtomSeq` is measurable with respect to natural density ($\kappa =
\mathrm{id}$). -/
theorem isKappaMeasurableSeq_id_rightEndpointAtomSeq :
    IsKappaMeasurableSeq id rightEndpointAtomSeq :=
  fun x ↦ (hasKappaDensity_id_rightEndpointAtomSeq x).isKappaMeasurableSet

/-- The $\mathrm{id}$-distribution function of `Real.rightEndpointAtomSeq` vanishes at $0$. -/
@[simp, grind =]
theorem kappaDistFun_id_rightEndpointAtomSeq_zero :
    kappaDistFun id rightEndpointAtomSeq 0 = 0 := by
  rw [kappaDistFun_def, (hasKappaDensity_id_rightEndpointAtomSeq 0).kappaDensity_eq]; norm_num

/-- The $\mathrm{id}$-distribution function of `Real.rightEndpointAtomSeq` equals $1/2 < 1$ at the
right endpoint $1$ because $v^{-1}((-\infty, 1))$ omits the even indices where $v(n) = 1$. -/
@[simp, grind =]
theorem kappaDistFun_id_rightEndpointAtomSeq_one :
    kappaDistFun id rightEndpointAtomSeq 1 = 1 / 2 := by
  rw [kappaDistFun_def, (hasKappaDensity_id_rightEndpointAtomSeq 1).kappaDensity_eq]; norm_num

/-- The constant function $f \equiv 1$ is Riemann--Stieltjes integrable on $[0, 1]$ with respect to
`kappaDistFun id rightEndpointAtomSeq`. -/
theorem riemannStieltjesIntegrableOn_const_one_rightEndpointAtomSeq :
    RiemannStieltjesIntegrableOn (fun _ : ℝ ↦ (1 : ℝ))
      (kappaDistFun id rightEndpointAtomSeq) 0 1 :=
  riemannStieltjesIntegrableOn_const_left zero_le_one 1 _

/-- On $[0, 1]$, the Riemann--Stieltjes integral $\int_0^1 1 \, dF(x)$ for
`Real.rightEndpointAtomSeq` equals $1/2$. -/
theorem riemannStieltjesIntegral_const_one_rightEndpointAtomSeq :
    riemannStieltjesIntegral (fun _ : ℝ ↦ (1 : ℝ))
      (kappaDistFun id rightEndpointAtomSeq) 0 1 = 1 / 2 := by
  rw [riemannStieltjesIntegral_const_left zero_le_one, kappaDistFun_id_rightEndpointAtomSeq_one,
    kappaDistFun_id_rightEndpointAtomSeq_zero]
  norm_num

/-- Empirical averages of the constant integrand $f \equiv 1$ converge to $1$ along
$\kappa = \mathrm{id}$. -/
theorem tendsto_empAvg_const_one_id :
    Filter.Tendsto (fun N : ℕ ↦ ((id N : ℝ))⁻¹ * ∑ _n ∈ Finset.Icc 1 (id N), (1 : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [id_eq, Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hN0]

/-- Right-endpoint atom counterexample on $[0, 1]$ when $F(1) < 1$: for $f \equiv 1$ and
$v = \mathrm{rightEndpointAtomSeq}$, $f$ is Riemann--Stieltjes integrable with respect to $F$ on
$[0, 1]$, yet $\frac{1}{k_N}\sum_{n=1}^{k_N} f(v(n)) \to 1 \ne \frac{1}{2} = \int_0^1 f(x)\,dF(x)$.
-/
theorem not_tendsto_empAvg_const_one_rightEndpointAtomSeq :
    ¬ Filter.Tendsto (fun N : ℕ ↦ ((id N : ℝ))⁻¹ * ∑ _n ∈ Finset.Icc 1 (id N), (1 : ℝ))
      Filter.atTop
      (nhds (riemannStieltjesIntegral (fun _ : ℝ ↦ (1 : ℝ))
        (kappaDistFun id rightEndpointAtomSeq) 0 1)) := by
  intro h
  have heq := tendsto_nhds_unique tendsto_empAvg_const_one_id h
  rw [riemannStieltjesIntegral_const_one_rightEndpointAtomSeq] at heq; norm_num at heq

/-- Right-endpoint atom counterexample for the $m = 1$ marginal empirical product $\delta_{k_N}$ on
$[0, 1]$ when $F_1(1) < 1$: for $h_0 \equiv 1$ and $v_0 = \mathrm{rightEndpointAtomSeq}$,
$\delta_{k_N}(h) \to 1 \ne \frac{1}{2} = \prod_{i} \int_0^1 h_i(x)\,dF_i(x)$. -/
theorem not_tendsto_seqMarginalProd_const_one_rightEndpointAtomSeq :
    let v : Fin 1 → ℕ → ℝ := fun _ ↦ rightEndpointAtomSeq
    let h : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    (∀ i, RiemannStieltjesIntegrableOn (h i) (kappaDistFun id (v i)) 0 1) ∧
      Filter.Tendsto (fun N : ℕ ↦ seqMarginalProd v h (id N)) Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto (fun N : ℕ ↦ seqMarginalProd v h (id N)) Filter.atTop
        (nhds (∏ i : Fin 1, riemannStieltjesIntegral (h i) (kappaDistFun id (v i)) 0 1)) := by
  intro v h
  have htend : Filter.Tendsto (fun N : ℕ ↦ seqMarginalProd v h (id N)) Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [id_eq, Fin.prod_univ_one] using
      (seqMarginalProd_const v (fun _ ↦ (1 : ℝ)) hN).symm
  refine ⟨fun _ ↦ riemannStieltjesIntegrableOn_const_one_rightEndpointAtomSeq, htend, fun hlim ↦ ?_⟩
  have heq := tendsto_nhds_unique htend hlim
  rw [Fin.prod_univ_one, show h 0 = fun _ : ℝ ↦ (1 : ℝ) from rfl,
    show v 0 = rightEndpointAtomSeq from rfl,
    riemannStieltjesIntegral_const_one_rightEndpointAtomSeq] at heq
  norm_num at heq

/-! ### Benchmark 4: Boundary-Approach Counterexample for Fixed-Interval `(ii) => (i)` -/

/-- Triple of sequences strictly inside $(0, 1)$ whose first two coordinates coincide and whose
third coordinate $1 - 1/(n + 2)$ approaches the upper endpoint $b = 1$ from below. -/
noncomputable def boundaryApproachSeq : Fin 3 → ℕ → ℝ
  | 0, n => if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
  | 1, n => if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
  | 2, n => 1 - 1 / ((n : ℝ) + 2)

/-- Definitional unfolding of `Real.boundaryApproachSeq`. -/
theorem boundaryApproachSeq_def (i : Fin 3) (n : ℕ) :
    boundaryApproachSeq i n =
      match i with
      | 0 => if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
      | 1 => if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
      | 2 => 1 - 1 / ((n : ℝ) + 2) := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem boundaryApproachSeq_zero (n : ℕ) :
    boundaryApproachSeq 0 n = if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem boundaryApproachSeq_one (n : ℕ) :
    boundaryApproachSeq 1 n = if n % 2 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem boundaryApproachSeq_two (n : ℕ) :
    boundaryApproachSeq 2 n = 1 - 1 / ((n : ℝ) + 2) := rfl

/-- Every value of `Real.boundaryApproachSeq` lies strictly inside $(0, 1)$, placing zero mass at
either endpoint $0$ or $1$. -/
theorem boundaryApproachSeq_mem_Ioo (i : Fin 3) (n : ℕ) :
    boundaryApproachSeq i n ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, boundaryApproachSeq_zero]; split_ifs <;> norm_num
  · simp only [Fin.mk_one, boundaryApproachSeq_one]; split_ifs <;> norm_num
  · simp only [Fin.reduceFinMk, boundaryApproachSeq_two, Set.mem_Ioo]
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
    constructor <;> linarith

/-- Every value of `Real.boundaryApproachSeq` lies in $[0, 1]$. -/
theorem boundaryApproachSeq_mem_Icc (i : Fin 3) (n : ℕ) :
    boundaryApproachSeq i n ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (boundaryApproachSeq_mem_Ioo i n)

/-- Every coordinate of `Real.boundaryApproachSeq` has bounded range in $\mathbb{R}$. -/
theorem boundaryApproachSeq_bounded (i : Fin 3) :
    Bornology.IsBounded (Set.range (boundaryApproachSeq i)) :=
  isBounded_range_of_mem_Icc (boundaryApproachSeq_mem_Icc i)

private lemma finite_preimage_boundaryApproachSeq_two {x : ℝ} (hx : x < 1) :
    (boundaryApproachSeq 2 ⁻¹' Set.Iio x).Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - x))
  refine (Set.finite_Iio M).subset fun n hn ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Iio, boundaryApproachSeq_two] at hn ⊢
  by_contra hge
  have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hmul : (1 - x) * ((n : ℝ) + 2) < 1 := (lt_div_iff₀ hden).mp (by linarith)
  have hM' : 1 < (1 - x) * (M : ℝ) := (div_lt_iff₀' h1x).mp hM
  nlinarith

/-- Along any strictly increasing $k : \mathbb{N} \to \mathbb{N}$, the third coordinate
`boundaryApproachSeq 2` is $\kappa$-measurable (`Real.IsKappaMeasurableSeq`). -/
theorem isKappaMeasurableSeq_boundaryApproachSeq_two {k : ℕ → ℕ} (hk : StrictMono k) :
    IsKappaMeasurableSeq k (boundaryApproachSeq 2) := by
  rw [isKappaMeasurableSeq_iff]; intro x
  rcases lt_or_ge x 1 with hx | hx
  · exact (hasKappaDensity_zero_of_finite hk
      (finite_preimage_boundaryApproachSeq_two hx)).isKappaMeasurableSet
  · refine ((hasKappaDensity_univ hk).congr_of_ge_one fun n _ ↦ ?_).isKappaMeasurableSet
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_Iio, true_iff]
    exact (boundaryApproachSeq_mem_Ioo 2 n).2.trans_le hx

/-- Along any strictly increasing $k : \mathbb{N} \to \mathbb{N}$ and any $x < 1$, the
$\kappa$-distribution function of `boundaryApproachSeq 2` vanishes at $x$. -/
theorem kappaDistFun_boundaryApproachSeq_two_of_lt_one {k : ℕ → ℕ} (hk : StrictMono k)
    {x : ℝ} (hx : x < 1) :
    kappaDistFun k (boundaryApproachSeq 2) x = 0 :=
  (hasKappaDensity_zero_of_finite hk (finite_preimage_boundaryApproachSeq_two hx)).kappaDensity_eq

/-- Along any strictly increasing $k : \mathbb{N} \to \mathbb{N}$, the $\kappa$-distribution
function of `boundaryApproachSeq 2` equals $1$ at $x = 1$. -/
@[simp, grind =]
theorem kappaDistFun_boundaryApproachSeq_two_one {k : ℕ → ℕ} (hk : StrictMono k) :
    kappaDistFun k (boundaryApproachSeq 2) 1 = 1 :=
  kappaDistFun_eq_one_of_forall_lt hk fun n _ ↦ (boundaryApproachSeq_mem_Ioo 2 n).2

/-- Along any strictly increasing $k : \mathbb{N} \to \mathbb{N}$, the $\kappa$-distribution
function of `boundaryApproachSeq 2` is discontinuous at $x = 1$. -/
theorem not_continuousAt_kappaDistFun_boundaryApproachSeq_two_one {k : ℕ → ℕ} (hk : StrictMono k) :
    ¬ ContinuousAt (kappaDistFun k (boundaryApproachSeq 2)) 1 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let y := 1 - δ / 2
  have hy_lt : y < 1 := by dsimp [y]; linarith
  have hy_dist : dist y 1 < δ := by
    rw [Real.dist_eq, show y - 1 = -(δ / 2) by dsimp [y]; ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hlt := hball hy_dist
  rw [Real.dist_eq, kappaDistFun_boundaryApproachSeq_two_of_lt_one hk hy_lt,
    kappaDistFun_boundaryApproachSeq_two_one hk] at hlt
  norm_num at hlt

/-- Along every strictly increasing $k : \mathbb{N} \to \mathbb{N}$, `boundaryApproachSeq`
satisfies compact-interval $\kappa$-independence `IsKappaIndependentOn 0 1 k` on $[0, 1]$
because every continuity point $x_2 \in [0, 1]$ of $F_2$ satisfies $x_2 < 1$, where both the
intersection density and the product $\prod_i F_i(x_i)$ vanish. -/
theorem isKappaIndependentOn_boundaryApproachSeq {k : ℕ → ℕ} (hk : StrictMono k) :
    IsKappaIndependentOn 0 1 k boundaryApproachSeq := by
  rw [isKappaIndependentOn_iff]; intro x hx hcont
  have hx2_ne : x 2 ≠ 1 := fun h1 ↦
    not_continuousAt_kappaDistFun_boundaryApproachSeq_two_one hk (h1 ▸ hcont 2)
  have hx2_lt : x 2 < 1 := lt_of_le_of_ne (hx 2).2 hx2_ne
  rw [Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3))
    (kappaDistFun_boundaryApproachSeq_two_of_lt_one hk hx2_lt)]
  have hfin : (⋂ i : Fin 3, boundaryApproachSeq i ⁻¹' Set.Ico 0 (x i)).Finite := by
    refine (finite_preimage_boundaryApproachSeq_two hx2_lt).subset fun n hn ↦ ?_
    have hn2 : n ∈ boundaryApproachSeq 2 ⁻¹' Set.Ico 0 (x 2) := Set.mem_iInter.mp hn 2
    exact hn2.2
  exact hasKappaDensity_zero_of_finite hk hfin

private lemma hasKappaDensity_id_boundaryApproachSeq_zero (x : ℝ) :
    HasKappaDensity id (boundaryApproachSeq 0 ⁻¹' Set.Iio x)
      (if x ≤ 1 / 4 then 0 else if x ≤ 1 / 2 then 1 / 2 else 1) := by
  refine hasKappaDensity_id_two_val (by norm_num) (fun n _ ↦ ?_) ?_ x
  · rw [boundaryApproachSeq_zero]; split_ifs <;> [left; right] <;> rfl
  · refine (hasKappaDensity_id_mod (by decide : 2 ≠ 0) 0).congr_of_ge_one fun n _ ↦ ?_
    simp only [Set.mem_ofPred_eq, boundaryApproachSeq_zero, Nat.zero_mod]
    split_ifs with h <;> norm_num [h]

/-- All three coordinates of `Real.boundaryApproachSeq` are measurable with respect to natural
density ($\kappa = \mathrm{id}$). -/
theorem isKappaMeasurableSeq_id_boundaryApproachSeq (i : Fin 3) :
    IsKappaMeasurableSeq id (boundaryApproachSeq i) := by
  fin_cases i
  · exact fun x ↦ (hasKappaDensity_id_boundaryApproachSeq_zero x).isKappaMeasurableSet
  · exact fun x ↦ (hasKappaDensity_id_boundaryApproachSeq_zero x).isKappaMeasurableSet
  · exact isKappaMeasurableSeq_boundaryApproachSeq_two strictMono_id

/-- In contrast to `Real.IsKappaIndependentOn 0 1 id`, global `Real.IsKappaIndependent id` fails
for `Real.boundaryApproachSeq` (tested at $x = (3/8, 3/8, 2)$, where $x_2 = 2 > 1$ lies above the
jump discontinuity at $1$). -/
theorem not_isKappaIndependent_id_boundaryApproachSeq :
    ¬ IsKappaIndependent id boundaryApproachSeq := by
  rw [isKappaIndependent_iff]; intro hall
  let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 3 / 8
  have hx0 : x 0 = 3 / 8 := rfl
  have hx1 : x 1 = 3 / 8 := rfl
  have hx2 : x 2 = 2 := rfl
  have hcont0 : ContinuousAt (kappaDistFun id (boundaryApproachSeq 0)) (3 / 8) := by
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) (3 / 8)).congr ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 8)
      (by norm_num : (3 / 8 : ℝ) < 1 / 2)] with y hy
    rw [kappaDistFun_def, (hasKappaDensity_id_boundaryApproachSeq_zero y).kappaDensity_eq]
    simp only [not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  have hcont : ∀ i : Fin 3, ContinuousAt (kappaDistFun id (boundaryApproachSeq i)) (x i) := by
    intro i; fin_cases i
    · exact hcont0
    · exact hcont0
    · exact continuousAt_kappaDistFun_of_gt_upper strictMono_id
        (fun n _ ↦ (boundaryApproachSeq_mem_Icc 2 n).2) (by norm_num : (1 : ℝ) < 2)
  have hd_inter := hall x hcont
  have hF0 : kappaDistFun id (boundaryApproachSeq 0) (3 / 8) = 1 / 2 := by
    rw [kappaDistFun_def, (hasKappaDensity_id_boundaryApproachSeq_zero (3 / 8)).kappaDensity_eq]
    norm_num
  have hF2 : kappaDistFun id (boundaryApproachSeq 2) 2 = 1 :=
    kappaDistFun_eq_one_of_forall_lt strictMono_id fun n _ ↦
      (boundaryApproachSeq_mem_Ioo 2 n).2.trans (by norm_num)
  have hprod : (∏ i : Fin 3, kappaDistFun id (boundaryApproachSeq i) (x i)) = 1 / 4 := by
    have h1 : boundaryApproachSeq 1 = boundaryApproachSeq 0 := rfl
    rw [Fin.prod_univ_three, hx0, hx1, hx2, h1, hF0, hF2]; norm_num
  rw [hprod] at hd_inter
  have heven : HasKappaDensity id
      (⋂ i : Fin 3, boundaryApproachSeq i ⁻¹' Set.Iio (x i)) (1 / 2) := by
    have hm := hasKappaDensity_id_mod (by decide : 2 ≠ 0) 0
    rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at hm
    refine hm.congr_of_ge_one fun n _ ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Nat.zero_mod]
    have hn2 : boundaryApproachSeq 2 n < 2 :=
      (boundaryApproachSeq_mem_Ioo 2 n).2.trans (by norm_num)
    refine ⟨fun hmod i ↦ ?_, fun hall_lt ↦ ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, boundaryApproachSeq_zero, hx0, hmod, ↓reduceIte]; norm_num
      · simp only [Fin.mk_one, boundaryApproachSeq_one, hx1, hmod, ↓reduceIte]; norm_num
      · simpa only [Fin.reduceFinMk, hx2] using hn2
    · have h0 := hall_lt 0
      rw [boundaryApproachSeq_zero, hx0] at h0
      by_contra hne; simp only [hne, ↓reduceIte] at h0; norm_num at h0
  have heq := hd_inter.unique heven
  norm_num at heq

/-- `Real.boundaryApproachSeq` is not statistically independent
(`¬ Real.IsStatisticallyIndependent`), demonstrating that `Real.IsKappaIndependentOn 0 1` across
all strictly increasing $\kappa$ does not imply statistical independence when
$\sup_{n \ge 1} v_i(n) = b$. -/
theorem not_isStatisticallyIndependent_boundaryApproachSeq :
    ¬ IsStatisticallyIndependent boundaryApproachSeq := by
  rw [isStatisticallyIndependent_iff]; intro hsi
  let f : Fin 3 → ℝ → ℝ := fun i ↦ if i = 2 then fun _ ↦ 1 else id
  have hf0 : f 0 = id := rfl
  have hf1 : f 1 = id := rfl
  have hf2 : f 2 = fun _ ↦ 1 := rfl
  have hf : ∀ i : Fin 3, Continuous (f i) := by
    intro i; fin_cases i <;> [exact continuous_id; exact continuous_id; exact continuous_const]
  have hdiff := hsi f hf
  have hjoint : Filter.Tendsto (seqJointAvg boundaryApproachSeq f) Filter.atTop
      (nhds (5 / 32)) := by
    have heq : seqJointAvg boundaryApproachSeq f = fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (boundaryApproachSeq 0 n) ^ 2 := by
      ext N; rw [seqJointAvg_def]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Fin.prod_univ_three, hf0, hf1, hf2]
      simp only [id_eq, boundaryApproachSeq_zero, boundaryApproachSeq_one]; ring
    rw [heq]
    refine tendsto_empAvg_of_period_two (fun j ↦ ?_) ⟨1, zero_le_one, fun n ↦ ?_⟩
    · simp only [boundaryApproachSeq_zero, show (2 * j + 1) % 2 = 1 by omega,
        show (2 * j + 2) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]; norm_num
    · simp only [boundaryApproachSeq_zero]; split_ifs <;> norm_num
  have hmarg0 : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, boundaryApproachSeq 0 n)
      Filter.atTop (nhds (3 / 8)) := by
    refine tendsto_empAvg_of_period_two (fun j ↦ ?_) ⟨1, zero_le_one, fun n ↦ ?_⟩
    · simp only [boundaryApproachSeq_zero, show (2 * j + 1) % 2 = 1 by omega,
        show (2 * j + 2) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]; norm_num
    · simp only [boundaryApproachSeq_zero]; split_ifs <;> norm_num
  have hmarg : Filter.Tendsto (seqMarginalProd boundaryApproachSeq f) Filter.atTop
      (nhds (9 / 64)) := by
    have heq : seqMarginalProd boundaryApproachSeq f = fun N : ℕ ↦
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, boundaryApproachSeq 0 n) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, boundaryApproachSeq 0 n) *
          ((N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ)) := by
      ext N; rw [seqMarginalProd_def, Fin.prod_univ_three, hf0, hf1, hf2]
      simp only [id_eq, boundaryApproachSeq_zero, boundaryApproachSeq_one, mul_assoc]
    rw [heq, show (9 / 64 : ℝ) = (3 / 8) * (3 / 8) * 1 by norm_num]
    exact (hmarg0.mul hmarg0).mul tendsto_empAvg_const_one_id
  have heq := tendsto_nhds_unique hdiff (hjoint.sub hmarg)
  norm_num at heq

end Papers.arxiv_2411_02357
