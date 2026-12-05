module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Method of Types on `PMF (Fin k)` and Cover–Thomas Bounds

This module develops the finite-alphabet method-of-types machinery for `arXiv:2403.03537`:

1. **Empirical counts and empirical type distributions**: empirical symbol counts
   (`Papers.«arxiv-2403.03537».empiricalCount`) and empirical type distributions
   (`Papers.«arxiv-2403.03537».empiricalPMF`).
2. **Type sets and type classes**: the denominator-`n` type set $\mathcal{P}_n$
   (`Papers.«arxiv-2403.03537».empiricalTypeSet`), type classes $\mathcal{T}(\tilde{P})$
   (`Papers.«arxiv-2403.03537».pmfTypeClass`), polynomial type counting
   $|\mathcal{P}_n| \le (n + 1)^k$, integer-count characterization, and partition summation over
   $\mathcal{P}_n$.
3. **Cover–Thomas likelihood and concentration bounds**: discrete Shannon entropy and
   Kullback–Leibler divergence on `PMF (Fin k)` (`Papers.«arxiv-2403.03537».pmfEntropy`,
   `Papers.«arxiv-2403.03537».pmfKL`), exact sample and type-class likelihood formulas,
   non-asymptotic Cover–Thomas upper and lower bounds on $Q^n(\mathcal{T}(\tilde{P}))$, and
   exponential boundary decay.

## Main declarations

* `Papers.«arxiv-2403.03537».empiricalCount`, `Papers.«arxiv-2403.03537».empiricalPMF`,
  `Papers.«arxiv-2403.03537».empiricalTypeSet`, `Papers.«arxiv-2403.03537».pmfTypeClass`,
  `Papers.«arxiv-2403.03537».pmfEntropy`, `Papers.«arxiv-2403.03537».pmfKL`.
* `Papers.«arxiv-2403.03537».finite_empiricalTypeSet`,
  `Papers.«arxiv-2403.03537».ncard_empiricalTypeSet_le`,
  `Papers.«arxiv-2403.03537».mem_empiricalTypeSet_iff_exists_count`,
  `Papers.«arxiv-2403.03537».measureReal_pi_mem_eq_sum_pmfTypeClass`,
  `Papers.«arxiv-2403.03537».measureReal_pi_singleton_eq_exp_neg_mul`,
  `Papers.«arxiv-2403.03537».measureReal_pi_pmfTypeClass_le_exp`,
  `Papers.«arxiv-2403.03537».inv_pow_mul_exp_le_measureReal_pi_pmfTypeClass`,
  `Papers.«arxiv-2403.03537».measureReal_pi_pmfTypeClass_bounds`,
  `Papers.«arxiv-2403.03537».tendsto_measureReal_pi_exists_empiricalPMF_eq_zero`.

## Source correspondence

* `model.tex` (lines 44–46): `empiricalCount`, `empiricalPMF`.
* `part1proof.tex` (`\eqref{eq:typeclass}`, `\eqref{eq:tyerr}`,
  `\eqref{eq:tyerror}`), `part2proof.tex` (`\eqref{eq:sec3ca}`, `\eqref{eq:prtyclc}`), and
  `apdxE_type.tex` (`\eqref{eq:z8}`): `empiricalTypeSet`, `pmfTypeClass`, `pmfKL`,
  `ncard_empiricalTypeSet_le`, `mem_empiricalTypeSet_iff_exists_count`,
  `measureReal_pi_mem_eq_sum_pmfTypeClass`, `measureReal_pi_pmfTypeClass_le_exp`,
  `inv_pow_mul_exp_le_measureReal_pi_pmfTypeClass`, `measureReal_pi_pmfTypeClass_bounds`,
  `tendsto_measureReal_pi_exists_empiricalPMF_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_03537

/-! ### 1. Empirical Counts -/

section EmpiricalCounts

/-- Number of occurrences $N(a \mid z^n) = |\{\ell \in \{0, \ldots, n - 1\} \mid z_\ell = a\}|$
of a symbol `a : α` in an `n`-sample `z : Fin n → α`. -/
def empiricalCount {α : Type*} [DecidableEq α] {n : ℕ} (z : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin n ↦ z ℓ = a).card

/-- Definitional expansion of `Papers.«arxiv-2403.03537».empiricalCount`. -/
theorem empiricalCount_def {α : Type*} [DecidableEq α] {n : ℕ} (z : Fin n → α) (a : α) :
    empiricalCount z a = (Finset.univ.filter fun ℓ : Fin n ↦ z ℓ = a).card := by
  rw [empiricalCount]

@[simp, grind =]
theorem empiricalCount_zero {α : Type*} [DecidableEq α] (z : Fin 0 → α) (a : α) :
    empiricalCount z a = 0 := by simp [empiricalCount]

/-- Every symbol count in a length-`n` sample is at most `n`. -/
theorem empiricalCount_le {α : Type*} [DecidableEq α] {n : ℕ} (z : Fin n → α) (a : α) :
    empiricalCount z a ≤ n := by
  simpa [empiricalCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (z · = a)

/-- Indicator-sum expansion of `empiricalCount` in `ℝ`. -/
theorem cast_empiricalCount_eq_sum_ite {α : Type*} [DecidableEq α] {n : ℕ} (z : Fin n → α)
    (a : α) : (empiricalCount z a : ℝ) = ∑ ℓ : Fin n, if z ℓ = a then (1 : ℝ) else 0 := by
  rw [empiricalCount, Finset.card_filter]; push_cast; rfl

/-- Total symbol counts across a finite alphabet `α` sum to the sample size `n`. -/
@[simp, grind =]
theorem sum_empiricalCount {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (z : Fin n → α) :
    ∑ a : α, empiricalCount z a = n := by
  have hu : (Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun ℓ : Fin n ↦ z ℓ = a) =
      Finset.univ := by ext ℓ; simp
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun a ↦ Finset.univ.filter fun ℓ : Fin n ↦ z ℓ = a) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun ℓ hℓa hℓb ↦
      hab ((Finset.mem_filter.mp hℓa).2.symm.trans (Finset.mem_filter.mp hℓb).2)
  simpa [empiricalCount, hu] using (Finset.card_biUnion hdisj).symm

end EmpiricalCounts

/-! ### 2. Empirical Type PMFs, Type Sets, and Type Classes -/

section EmpiricalPMFAndTypes

/-- For `n ≠ 0` and `1 ≤ k`, the normalized empirical counts `empiricalCount z a / n` embedded into
`ℝ≥0∞` sum to `1` across `Fin k`. -/
theorem sum_ofReal_empiricalCount_div {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0)
    (z : Fin n → Fin k) :
    ∑ a : Fin k, ENNReal.ofReal ((empiricalCount z a : ℝ) / (n : ℝ)) = 1 := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le,
    ← Finset.sum_div, ← Nat.cast_sum, sum_empiricalCount, div_self hn_pos.ne', ENNReal.ofReal_one]

/-- Empirical type distribution $\tilde{P}_{z^n} \in \mathrm{PMF}(\mathrm{Fin}\,k)$ of a sample
`z : Fin n → Fin k`, equal to `PMF.pure ⟨0, hk⟩` when `n = 0` and assigning probability mass
`N(a | z^n) / n` to each symbol `a : Fin k` when `1 ≤ n`. -/
def empiricalPMF {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : Fin n → Fin k) : PMF (Fin k) :=
  if hn : n = 0 then PMF.pure ⟨0, hk⟩
  else PMF.ofFintype (fun a : Fin k ↦ ENNReal.ofReal ((empiricalCount z a : ℝ) / (n : ℝ)))
    (sum_ofReal_empiricalCount_div hk hn z)

/-- Definitional expansion of `Papers.«arxiv-2403.03537».empiricalPMF`. -/
theorem empiricalPMF_def {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : Fin n → Fin k) :
    empiricalPMF hk n z = if hn : n = 0 then PMF.pure ⟨0, hk⟩
      else PMF.ofFintype (fun a : Fin k ↦ ENNReal.ofReal ((empiricalCount z a : ℝ) / (n : ℝ)))
        (sum_ofReal_empiricalCount_div hk hn z) := by
  rw [empiricalPMF]

@[simp, grind =]
theorem empiricalPMF_zero {k : ℕ} (hk : 1 ≤ k) (z : Fin 0 → Fin k) :
    empiricalPMF hk 0 z = PMF.pure ⟨0, hk⟩ := by simp [empiricalPMF]

@[simp, grind =]
theorem empiricalPMF_apply_of_ne_zero {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0)
    (z : Fin n → Fin k) (a : Fin k) :
    empiricalPMF hk n z a = ENNReal.ofReal ((empiricalCount z a : ℝ) / (n : ℝ)) := by
  simp [empiricalPMF, hn]

/-- Evaluation of `empiricalPMF` at `a : Fin k` when `1 ≤ n`. -/
theorem empiricalPMF_apply_of_one_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → Fin k) (a : Fin k) :
    empiricalPMF hk n z a = ENNReal.ofReal ((empiricalCount z a : ℝ) / (n : ℝ)) :=
  empiricalPMF_apply_of_ne_zero hk (by omega) z a

/-- Real probability mass `(empiricalPMF hk n z a).toReal = empiricalCount z a / n` for `n ≠ 0`. -/
@[grind =]
theorem toReal_empiricalPMF_apply_of_ne_zero {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0)
    (z : Fin n → Fin k) (a : Fin k) :
    (empiricalPMF hk n z a).toReal = (empiricalCount z a : ℝ) / (n : ℝ) := by
  rw [empiricalPMF_apply_of_ne_zero hk hn,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- Real probability mass `(empiricalPMF hk n z a).toReal = empiricalCount z a / n` for `1 ≤ n`. -/
theorem toReal_empiricalPMF_apply_of_one_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → Fin k) (a : Fin k) :
    (empiricalPMF hk n z a).toReal = (empiricalCount z a : ℝ) / (n : ℝ) :=
  toReal_empiricalPMF_apply_of_ne_zero hk (by omega) z a

@[simp, grind =]
theorem empiricalPMF_apply_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → Fin k) (a : Fin k) :
    empiricalPMF hk n z a = 0 ↔ empiricalCount z a = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h1 : (empiricalPMF hk n z a).toReal = 0 ↔ empiricalPMF hk n z a = 0 := by
    simp [ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top]
  rw [← h1, toReal_empiricalPMF_apply_of_one_le hk hn, div_eq_zero_iff]; simp [hn_ne]

/-- Two `n`-samples (`1 ≤ n`) have the same `empiricalPMF` if and only if they have the same
symbol counts. -/
theorem empiricalPMF_eq_iff_empiricalCount_eq {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {z w : Fin n → Fin k} :
    empiricalPMF hk n z = empiricalPMF hk n w ↔
      ∀ a : Fin k, empiricalCount z a = empiricalCount w a := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun h a ↦ ?_, fun h ↦ PMF.ext fun a ↦ ?_⟩
  · have hreal : (empiricalPMF hk n z a).toReal = (empiricalPMF hk n w a).toReal := by rw [h]
    rw [toReal_empiricalPMF_apply_of_one_le hk hn, toReal_empiricalPMF_apply_of_one_le hk hn,
      div_left_inj₀ hn_ne] at hreal
    exact Nat.cast_injective hreal
  · rw [empiricalPMF_apply_of_one_le hk hn, empiricalPMF_apply_of_one_le hk hn, h a]

/-- The set $\mathcal{P}_n \subseteq \mathrm{PMF}(\mathrm{Fin}\,k)$ of denominator-`n` empirical
types on `Fin k`. -/
def empiricalTypeSet {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : Set (PMF (Fin k)) :=
  Set.range (empiricalPMF hk n)

/-- Definitional expansion of `Papers.«arxiv-2403.03537».empiricalTypeSet`. -/
theorem empiricalTypeSet_def {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    empiricalTypeSet hk n = Set.range (empiricalPMF hk n) := by
  rw [empiricalTypeSet]

@[simp, grind =]
theorem mem_empiricalTypeSet_iff {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {P_tilde : PMF (Fin k)} :
    P_tilde ∈ empiricalTypeSet hk n ↔ ∃ z : Fin n → Fin k, empiricalPMF hk n z = P_tilde := by
  rw [empiricalTypeSet]; rfl

/-- Every empirical PMF of an `n`-sample lies in `empiricalTypeSet hk n`. -/
theorem empiricalPMF_mem_empiricalTypeSet {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : Fin n → Fin k) :
    empiricalPMF hk n z ∈ empiricalTypeSet hk n :=
  mem_empiricalTypeSet_iff.mpr ⟨z, rfl⟩

/-- The empirical type set `empiricalTypeSet hk n` is nonempty. -/
theorem empiricalTypeSet_nonempty {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (empiricalTypeSet hk n).Nonempty :=
  ⟨empiricalPMF hk n (fun _ ↦ ⟨0, hk⟩), empiricalPMF_mem_empiricalTypeSet hk n _⟩

/-- The empirical type set `empiricalTypeSet hk n` is finite. -/
theorem finite_empiricalTypeSet {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (empiricalTypeSet hk n).Finite := by
  rw [empiricalTypeSet_def]; exact Set.finite_range (empiricalPMF hk n)

/-- Canonical `Finite` instance on the subtype `empiricalTypeSet hk n`. -/
instance instFiniteEmpiricalTypeSet {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Finite (empiricalTypeSet hk n) := finite_empiricalTypeSet hk n

/-- The type class $\mathcal{T}(\tilde{P}) = \{z^n \mid \tilde{P}_{z^n} = \tilde{P}\}$ of sequences
having empirical distribution `P_tilde`. -/
def pmfTypeClass {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (P_tilde : PMF (Fin k)) : Set (Fin n → Fin k) :=
  { z | empiricalPMF hk n z = P_tilde }

/-- Definitional expansion of `Papers.«arxiv-2403.03537».pmfTypeClass`. -/
theorem pmfTypeClass_def {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (P_tilde : PMF (Fin k)) :
    pmfTypeClass hk n P_tilde = { z | empiricalPMF hk n z = P_tilde } := by
  rw [pmfTypeClass]

@[simp, grind =]
theorem mem_pmfTypeClass_iff {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {P_tilde : PMF (Fin k)}
    {z : Fin n → Fin k} : z ∈ pmfTypeClass hk n P_tilde ↔ empiricalPMF hk n z = P_tilde := by
  rw [pmfTypeClass]; rfl

@[simp, grind =]
theorem pmfTypeClass_nonempty_iff {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {P_tilde : PMF (Fin k)} :
    (pmfTypeClass hk n P_tilde).Nonempty ↔ P_tilde ∈ empiricalTypeSet hk n := by
  rw [pmfTypeClass, empiricalTypeSet]; rfl

/-- If `P_tilde` is not an `n`-type, its type class is empty. -/
theorem pmfTypeClass_eq_empty_of_notMem {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {P_tilde : PMF (Fin k)}
    (h : P_tilde ∉ empiricalTypeSet hk n) : pmfTypeClass hk n P_tilde = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt pmfTypeClass_nonempty_iff.mp h)

/-- Distinct target distributions determine disjoint type classes. -/
theorem disjoint_pmfTypeClass {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {P₁ P₂ : PMF (Fin k)} (h : P₁ ≠ P₂) :
    Disjoint (pmfTypeClass hk n P₁) (pmfTypeClass hk n P₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ h (hz₁.symm.trans hz₂)

/-- **Cover–Thomas type counting bound**: the number of denominator-`n` empirical types on `Fin k`
satisfies `|\mathcal{P}_n| \le (n + 1)^k`. -/
theorem ncard_empiricalTypeSet_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (empiricalTypeSet hk n).ncard ≤ (n + 1) ^ k := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : empiricalTypeSet hk 0 ⊆ {PMF.pure ⟨0, hk⟩} := by
      rintro _ ⟨z, rfl⟩
      simp
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  · rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypeSet hk n)]
    let S := (finite_empiricalTypeSet hk n).toFinset
    have hchoose : ∀ P : S, ∃ z : Fin n → Fin k, empiricalPMF hk n z = P.1 := fun P ↦
      (finite_empiricalTypeSet hk n).mem_toFinset.mp P.2
    choose rep hrep using hchoose
    let Φ : S → (Fin k → Fin (n + 1)) := fun P i ↦
      ⟨empiricalCount (rep P) i, Nat.lt_succ_of_le (empiricalCount_le (rep P) i)⟩
    have hinj : Function.Injective Φ := fun P₁ P₂ h12 ↦ Subtype.ext <| by
      rw [← hrep P₁, ← hrep P₂, empiricalPMF_eq_iff_empiricalCount_eq hk hn]
      intro i
      exact congrArg Fin.val (congrFun h12 i)
    simpa [S, Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
      Fintype.card_le_of_injective Φ hinj

private lemma empiricalCount_cons {α : Type*} [DecidableEq α] {m : ℕ} (a₀ : α) (z : Fin m → α)
    (a : α) :
    empiricalCount (Fin.cons a₀ z) a = (if a₀ = a then 1 else 0) + empiricalCount z a := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_empiricalCount_eq_sum_ite, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, Nat.cast_add, ← cast_empiricalCount_eq_sum_ite]; split_ifs <;> simp

private lemma exists_sample_of_sum_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ {n : ℕ} (c : Fin k → ℕ), (∑ i, c i = n) → ∃ z : Fin n → Fin k, ∀ i, empiricalCount z i = c i
  | 0, c, hc =>
    ⟨Fin.elim0, fun i ↦ by simp [Finset.sum_eq_zero_iff.mp hc i (Finset.mem_univ i)]⟩
  | m + 1, c, hc => by
    have hex : ∃ i₀ : Fin k, 0 < c i₀ := by
      by_contra! hle
      have h0 : ∑ i, c i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hle i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let c' : Fin k → ℕ := Function.update c i₀ (c i₀ - 1)
    have hc'_sum : ∑ i, c' i = m := by
      have h_er_c' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ i₀)
      have h_er_c := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
      have heq_erase : ∑ i ∈ Finset.univ.erase i₀, c' i = ∑ i ∈ Finset.univ.erase i₀, c i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      have hci₀ : c' i₀ = c i₀ - 1 := Function.update_self i₀ (c i₀ - 1) c
      omega
    obtain ⟨z', hz'⟩ := exists_sample_of_sum_eq hk c' hc'_sum
    refine ⟨Fin.cons i₀ z', fun i ↦ ?_⟩
    rw [empiricalCount_cons, hz' i]
    by_cases h : i₀ = i
    · subst h; simp only [↓reduceIte, c', Function.update_self]; omega
    · simp [h, c', Function.update_of_ne (Ne.symm h)]

/-- **Exact integer-count characterization of $\mathcal{P}_n$**: for `1 ≤ n`, a distribution
`P_tilde : PMF (Fin k)` belongs to `empiricalTypeSet hk n` if and only if its probability weights
have the form `c i / n` for nonnegative integers `c : Fin k → ℕ` summing to `n`. -/
theorem mem_empiricalTypeSet_iff_exists_count {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {P_tilde : PMF (Fin k)} :
    P_tilde ∈ empiricalTypeSet hk n ↔
      ∃ c : Fin k → ℕ, (∑ i, c i = n) ∧ ∀ i, (P_tilde i).toReal = (c i : ℝ) / (n : ℝ) where
  mp := fun ⟨z, hz⟩ ↦ hz ▸
    ⟨empiricalCount z, sum_empiricalCount z, toReal_empiricalPMF_apply_of_one_le hk hn z⟩
  mpr := fun ⟨c, hc_sum, hc_val⟩ ↦ by
    obtain ⟨z, hz⟩ := exists_sample_of_sum_eq hk c hc_sum
    refine ⟨z, PMF.ext fun i ↦ ?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      toReal_empiricalPMF_apply_of_one_le hk hn, hz i, hc_val i]

/-- **Type-class partition summation identity**: for any distribution `Q : PMF (Fin k)`, sample
size `n : ℕ`, and subset `S : Set (PMF (Fin k))` with decidable membership, the product probability
`Q^n({z | empiricalPMF hk n z ∈ S})` decomposes as the sum of `Q^n(pmfTypeClass hk n P_tilde)` over
`P_tilde ∈ empiricalTypeSet hk n` lying in `S`. -/
theorem measureReal_pi_mem_eq_sum_pmfTypeClass {k : ℕ} (hk : 1 ≤ k) (Q : PMF (Fin k)) (n : ℕ)
    (S : Set (PMF (Fin k))) [DecidablePred (· ∈ S)] :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real
        { z : Fin n → Fin k | empiricalPMF hk n z ∈ S } =
      ∑ P_tilde ∈ (empiricalTypeSet hk n).toFinite.toFinset.filter (· ∈ S),
        (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) := by
  let F := (empiricalTypeSet hk n).toFinite.toFinset.filter (· ∈ S)
  rw [show { z : Fin n → Fin k | empiricalPMF hk n z ∈ S } =
      ⋃ P_tilde ∈ F, pmfTypeClass hk n P_tilde by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_pmfTypeClass_iff, F, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    exact ⟨fun hz ↦ ⟨empiricalPMF hk n z, ⟨⟨z, rfl⟩, hz⟩, rfl⟩,
      fun ⟨_, ⟨_, hPS⟩, hzP⟩ ↦ hzP ▸ hPS⟩]
  exact measureReal_biUnion_finset
    (fun _ _ _ _ hne ↦ disjoint_pmfTypeClass hne) (fun _ _ ↦ .of_discrete)

/-- Decidable-free companion to
`Papers.«arxiv-2403.03537».measureReal_pi_mem_eq_sum_pmfTypeClass` summing over
`((finite_empiricalTypeSet hk n).inter_of_left S).toFinset`. -/
theorem measureReal_pi_mem_eq_sum_inter_pmfTypeClass {k : ℕ} (hk : 1 ≤ k) (Q : PMF (Fin k))
    (n : ℕ) (S : Set (PMF (Fin k))) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real
        { z : Fin n → Fin k | empiricalPMF hk n z ∈ S } =
      ∑ P_tilde ∈ ((finite_empiricalTypeSet hk n).inter_of_left S).toFinset,
        (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) := by
  classical
  rw [measureReal_pi_mem_eq_sum_pmfTypeClass hk Q n S]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end EmpiricalPMFAndTypes

/-! ### 3. Entropy, KL Divergence, and Cover–Thomas Likelihood Bounds -/

section CoverThomasLikelihoodAndBounds

/-- Discrete Shannon entropy $H(P) = -\sum_{i=1}^k P_i \ln P_i$ of `P : PMF (Fin k)`, guarded by
`if P i = 0 then 1 else (P i).toReal` on zero-mass coordinates. -/
def pmfEntropy {k : ℕ} (P : PMF (Fin k)) : ℝ :=
  ∑ i : Fin k, -(P i).toReal * Real.log (if P i = 0 then 1 else (P i).toReal)

/-- Definitional expansion of `Papers.«arxiv-2403.03537».pmfEntropy`. -/
theorem pmfEntropy_def {k : ℕ} (P : PMF (Fin k)) : pmfEntropy P =
    ∑ i : Fin k, -(P i).toReal * Real.log (if P i = 0 then 1 else (P i).toReal) := by
  rw [pmfEntropy]

/-- Discrete Shannon entropy on `PMF (Fin k)` is nonnegative. -/
theorem pmfEntropy_nonneg {k : ℕ} (P : PMF (Fin k)) : 0 ≤ pmfEntropy P := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hPi : P i = 0
  · simp [hPi]
  · simp only [hPi, ↓reduceIte]
    have hpos : 0 < (P i).toReal := ENNReal.toReal_pos hPi (PMF.apply_ne_top P i)
    have hle1 : (P i).toReal ≤ 1 := ENNReal.toReal_one ▸
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P i)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le) (Real.log_nonpos hpos.le hle1)

/-- Discrete Kullback–Leibler divergence
$D_{\mathrm{KL}}(P \Vert Q) = \sum_{i=1}^k P_i \ln(P_i / Q_i)$ on `PMF (Fin k)`, guarded by
`if P i = 0 then 1 else (P i).toReal / (Q i).toReal` on zero-mass coordinates of `P`. -/
def pmfKL {k : ℕ} (P Q : PMF (Fin k)) : ℝ :=
  ∑ i : Fin k, (P i).toReal * Real.log (if P i = 0 then 1 else (P i).toReal / (Q i).toReal)

/-- Definitional expansion of `Papers.«arxiv-2403.03537».pmfKL`. -/
theorem pmfKL_def {k : ℕ} (P Q : PMF (Fin k)) : pmfKL P Q =
    ∑ i : Fin k, (P i).toReal *
      Real.log (if P i = 0 then 1 else (P i).toReal / (Q i).toReal) := by
  rw [pmfKL]

/-- When `P : PMF (Fin k)` assigns strictly nonzero mass to every coordinate, `pmfKL P Q` equals
`∑ i : Fin k, (P i).toReal * Real.log ((P i).toReal / (Q i).toReal)`. -/
theorem pmfKL_eq_sum_of_ne_zero {k : ℕ} {P : PMF (Fin k)} (hP : ∀ i, P i ≠ 0) (Q : PMF (Fin k)) :
    pmfKL P Q = ∑ i : Fin k, (P i).toReal * Real.log ((P i).toReal / (Q i).toReal) :=
  Finset.sum_congr rfl fun i _ ↦ by simp [hP i]

@[simp, grind =]
theorem pmfKL_self {k : ℕ} (P : PMF (Fin k)) : pmfKL P P = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    by_cases hPi : P i = 0
    · simp [hPi]
    · simp [hPi, div_self (ENNReal.toReal_pos hPi (PMF.apply_ne_top P i)).ne']

/-- Gibbs' inequality for `pmfKL`: when `∀ i, Q i ≠ 0`, `0 ≤ pmfKL P Q`. -/
theorem pmfKL_nonneg {k : ℕ} (P : PMF (Fin k)) {Q : PMF (Fin k)} (hQ : ∀ i, Q i ≠ 0) :
    0 ≤ pmfKL P Q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pmfKL]
  · have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hterm (i : Fin k) : (P i).toReal - (Q i).toReal ≤
        (P i).toReal * Real.log (if P i = 0 then 1 else (P i).toReal / (Q i).toReal) := by
      have hQi : 0 < (Q i).toReal := ENNReal.toReal_pos (hQ i) (PMF.apply_ne_top Q i)
      by_cases hPi : P i = 0
      · simp [hPi, hQi.le]
      · simp only [hPi, ↓reduceIte]
        have hPi_pos : 0 < (P i).toReal := ENNReal.toReal_pos hPi (PMF.apply_ne_top P i)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hQi hPi_pos)
        rw [Real.log_div hQi.ne' hPi_pos.ne'] at hlog
        have hdiv : (P i).toReal * ((Q i).toReal / (P i).toReal - 1) =
            (Q i).toReal - (P i).toReal := by field_simp [hPi_pos.ne']
        rw [Real.log_div hPi_pos.ne' hQi.ne']; nlinarith
    calc (0 : ℝ) = ∑ i : Fin k, (P i).toReal - ∑ i : Fin k, (Q i).toReal := by
          rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
      _ = ∑ i : Fin k, ((P i).toReal - (Q i).toReal) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ pmfKL P Q := Finset.sum_le_sum fun i _ ↦ hterm i

private lemma pi_toMeasure_singleton {k n : ℕ} (Q : PMF (Fin k)) (z : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure) {z} = ∏ i : Fin k, Q i ^ empiricalCount z i := by
  rw [Measure.pi_singleton]
  simp_rw [fun ℓ : Fin n ↦ PMF.toMeasure_apply_singleton Q (z ℓ) (measurableSet_singleton (z ℓ))]
  conv_lhs => rw [show (Finset.univ : Finset (Fin n)) =
    Finset.univ.biUnion fun a : Fin k ↦ Finset.univ.filter fun ℓ ↦ z ℓ = a by ext; simp]
  rw [Finset.prod_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun ℓ hℓa hℓb ↦
    hab ((Finset.mem_filter.mp hℓa).2.symm.trans (Finset.mem_filter.mp hℓb).2)]
  exact Finset.prod_congr rfl fun a _ ↦
    (Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]).trans
      (by simp [empiricalCount])

private lemma measureReal_pi_singleton_eq_prod {k n : ℕ} (Q : PMF (Fin k)) (z : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {z} =
      ∏ i : Fin k, (Q i).toReal ^ empiricalCount z i := by
  rw [measureReal_def, pi_toMeasure_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_pow (Q i) (empiricalCount z i)

/-- **Cover–Thomas exact sample likelihood identity**: for `1 ≤ k`, `1 ≤ n`, `z : Fin n → Fin k`,
and `Q : PMF (Fin k)` assigning nonzero mass to every symbol appearing in `z`,
`Q^n({z}) = exp (-n * (pmfEntropy (empiricalPMF hk n z) + pmfKL (empiricalPMF hk n z) Q))`. -/
theorem measureReal_pi_singleton_eq_exp_neg_mul {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (Q : PMF (Fin k)) (z : Fin n → Fin k)
    (hQ : ∀ i : Fin k, empiricalPMF hk n z i ≠ 0 → Q i ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {z} =
      Real.exp (-(n : ℝ) * (pmfEntropy (empiricalPMF hk n z) +
        pmfKL (empiricalPMF hk n z) Q)) := by
  set P_tilde := empiricalPMF hk n z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [measureReal_pi_singleton_eq_prod, pmfEntropy_def, pmfKL_def, ← Finset.sum_add_distrib,
    Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hc : empiricalCount z i = 0
  · have hP0 : P_tilde i = 0 := (empiricalPMF_apply_eq_zero_iff hk hn z i).mpr hc
    simp [hc, hP0]
  · have hP_ne : P_tilde i ≠ 0 :=
      mt (empiricalPMF_apply_eq_zero_iff hk hn z i).mp hc
    have hQ_ne : Q i ≠ 0 := hQ i hP_ne
    have hPi_pos : 0 < (P_tilde i).toReal := ENNReal.toReal_pos hP_ne (PMF.apply_ne_top P_tilde i)
    have hQi_pos : 0 < (Q i).toReal := ENNReal.toReal_pos hQ_ne (PMF.apply_ne_top Q i)
    have hpow_pos : 0 < (Q i).toReal ^ empiricalCount z i := pow_pos hQi_pos _
    have hc_eq : (empiricalCount z i : ℝ) = (n : ℝ) * (P_tilde i).toReal := by
      rw [toReal_empiricalPMF_apply_of_one_le hk hn]
      field_simp [hn_pos.ne']
    rw [← Real.exp_log hpow_pos, Real.log_pow, hc_eq]
    congr 1
    simp only [hP_ne, ↓reduceIte, Real.log_div hPi_pos.ne' hQi_pos.ne']
    ring

/-- **Exact type-class probability formula**: for `1 ≤ k`, `1 ≤ n`, `P_tilde : PMF (Fin k)`, and
`Q : PMF (Fin k)` satisfying `∀ i, P_tilde i ≠ 0 → Q i ≠ 0`, `Q^n(pmfTypeClass hk n P_tilde)`
equals `|pmfTypeClass hk n P_tilde| * exp(-n * (pmfEntropy P_tilde + pmfKL P_tilde Q))`. -/
theorem measureReal_pi_pmfTypeClass_eq_ncard_mul_exp {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (Q P_tilde : PMF (Fin k)) (hQ : ∀ i : Fin k, P_tilde i ≠ 0 → Q i ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) =
      ((pmfTypeClass hk n P_tilde).ncard : ℝ) *
        Real.exp (-(n : ℝ) * (pmfEntropy P_tilde + pmfKL P_tilde Q)) := by
  classical
  have hfin : (pmfTypeClass hk n P_tilde).Finite := Set.toFinite _
  rw [show (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) =
      ∑ z ∈ hfin.toFinset, (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {z} by
    conv_lhs => rw [← hfin.coe_toFinset, ← sum_measureReal_singleton]]
  have hterm : ∀ z ∈ hfin.toFinset, (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {z} =
      Real.exp (-(n : ℝ) * (pmfEntropy P_tilde + pmfKL P_tilde Q)) := fun z hz ↦ by
    have hzP : empiricalPMF hk n z = P_tilde := hfin.mem_toFinset.mp hz
    simpa only [hzP] using measureReal_pi_singleton_eq_exp_neg_mul hk hn Q z (hzP.symm ▸ hQ)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ hfin]

private lemma factorial_mul_pow_le_factorial_mul_pow (m c : ℕ) :
    m.factorial * m ^ c ≤ c.factorial * m ^ m := by
  rcases le_or_gt m c with hmc | hcm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmc
    calc m.factorial * m ^ (m + d) = (m.factorial * m ^ d) * m ^ m := by rw [pow_add]; ring
      _ ≤ (m.factorial * (m + 1).ascFactorial d) * m ^ m := Nat.mul_le_mul_right _ <|
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) d).trans
            (Nat.pow_succ_le_ascFactorial (m + 1) d))
      _ = (m + d).factorial * m ^ m := by rw [Nat.factorial_mul_ascFactorial]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcm.le
    calc (c + d).factorial * (c + d) ^ c
        = (c.factorial * (c + 1).ascFactorial d) * (c + d) ^ c := by
          rw [← Nat.factorial_mul_ascFactorial]
      _ ≤ (c.factorial * (c + d) ^ d) * (c + d) ^ c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add c d))
      _ = c.factorial * (c + d) ^ (c + d) := by rw [mul_assoc, ← pow_add, add_comm d c]

private lemma pi_pmfTypeClass_le_self {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {P_tilde : PMF (Fin k)} (hP : P_tilde ∈ empiricalTypeSet hk n) (τ : PMF (Fin k)) :
    (Measure.pi fun _ : Fin n ↦ P_tilde.toMeasure) (pmfTypeClass hk n τ) ≤
      (Measure.pi fun _ : Fin n ↦ P_tilde.toMeasure) (pmfTypeClass hk n P_tilde) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_cases hτ : τ ∈ empiricalTypeSet hk n
  swap; · simp [pmfTypeClass_eq_empty_of_notMem hτ]
  rcases hP with ⟨z₀, rfl⟩; rcases hτ with ⟨w₀, rfl⟩
  set P_tilde := empiricalPMF hk n z₀; set τ' := empiricalPMF hk n w₀
  let m : Fin k → ℕ := empiricalCount z₀; let c : Fin k → ℕ := empiricalCount w₀
  obtain ⟨p, hp⟩ := P_tilde.toMeasure.exists_categoricalMeasure_eq
  have hm_meas (i : Fin k) : P_tilde.toMeasure {i} = ((n : ℝ≥0∞)⁻¹) * (m i : ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      empiricalPMF_apply_of_one_le hk hn, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hmass_eq (w : Fin n → Fin k) :
      (Measure.pi fun _ : Fin n ↦ P_tilde.toMeasure) (pmfTypeClass hk n (empiricalPMF hk n w)) =
        (((n : ℝ≥0∞)⁻¹) ^ n) * ((Nat.multinomial Finset.univ (empiricalCount w) : ℝ≥0∞) *
          ∏ i : Fin k, (m i : ℝ≥0∞) ^ empiricalCount w i) := by
    have happ := congrArg (fun μ ↦ μ {empiricalCount w})
      (TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin n) p)
    simp only [hp, Fintype.card_fin, TauCeti.Probability.multinomialMeasure_singleton,
      sum_empiricalCount w, ↓reduceIte, TauCeti.Probability.multinomialWeight_def] at happ
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show ((fun (z : Fin n → Fin k) i ↦ (Finset.univ.filter fun j ↦ z j = i).card) ⁻¹'
        {empiricalCount w}) = pmfTypeClass hk n (empiricalPMF hk n w) by
          ext z; simp [empiricalPMF_eq_iff_empiricalCount_eq hk hn, empiricalCount, funext_iff]]
      at happ
    rw [happ, (Finset.prod_congr rfl fun i _ ↦ by
      rw [← TauCeti.Probability.categoricalMeasure_singleton, hp, hm_meas i, mul_pow]).trans
      (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_empiricalCount w])]; ring
  rw [hmass_eq w₀, hmass_eq z₀]
  refine mul_le_mul_of_nonneg_left ?_ bot_le; norm_cast
  have hpos : 0 < (∏ i : Fin k, (c i).factorial) * (∏ i : Fin k, (m i).factorial) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hident : ∀ (u v : Fin k → ℕ), ∑ i, u i = n →
      ((∏ i, (u i).factorial) * (∏ i, (v i).factorial)) *
        (Nat.multinomial Finset.univ u * ∏ i, m i ^ u i) =
        n.factorial * ∏ i, ((v i).factorial * m i ^ u i) := fun u v hu ↦ by
    rw [show ((∏ i, (u i).factorial) * (∏ i, (v i).factorial)) *
        (Nat.multinomial Finset.univ u * ∏ i, m i ^ u i) =
      ((∏ i, (u i).factorial) * Nat.multinomial Finset.univ u) *
        ((∏ i, (v i).factorial) * ∏ i, m i ^ u i) by ring,
      Nat.multinomial_spec, hu, Finset.prod_mul_distrib]
  rw [hident c m (sum_empiricalCount w₀), mul_comm (∏ i, (c i).factorial),
    hident m c (sum_empiricalCount z₀)]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦
    factorial_mul_pow_le_factorial_mul_pow (m i) (c i))

/-- **Cover–Thomas type-class upper bound**: for `1 ≤ k`, `1 ≤ n`, `Q : PMF (Fin k)` with
`∀ i, Q i ≠ 0`, and any `P_tilde : PMF (Fin k)`,
`Q^n(\mathcal{T}(\tilde{P})) \le \exp(-n \, D_{\mathrm{KL}}(\tilde{P} \Vert Q))`. -/
theorem measureReal_pi_pmfTypeClass_le_exp {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {Q : PMF (Fin k)} (hQ : ∀ i : Fin k, Q i ≠ 0) (P_tilde : PMF (Fin k)) :
    (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) ≤
      Real.exp (-(n : ℝ) * pmfKL P_tilde Q) := by
  have h1 : (Measure.pi fun _ : Fin n ↦ P_tilde.toMeasure).real
      (pmfTypeClass hk n P_tilde) ≤ 1 := measureReal_le_one
  rw [measureReal_pi_pmfTypeClass_eq_ncard_mul_exp hk hn P_tilde P_tilde (fun _ h ↦ h),
    pmfKL_self, add_zero] at h1
  rw [measureReal_pi_pmfTypeClass_eq_ncard_mul_exp hk hn Q P_tilde (fun i _ ↦ hQ i),
    mul_add, Real.exp_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq (one_mul _)

/-- **Cover–Thomas type-class lower bound**: for `1 ≤ k`, `1 ≤ n`, `Q : PMF (Fin k)` with
`∀ i, Q i ≠ 0`, and `P_tilde ∈ empiricalTypeSet hk n`,
`(n + 1)^{-k} \exp(-n \, D_{\mathrm{KL}}(\tilde{P} \Vert Q)) \le Q^n(\mathcal{T}(\tilde{P}))`. -/
theorem inv_pow_mul_exp_le_measureReal_pi_pmfTypeClass {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {Q : PMF (Fin k)} (hQ : ∀ i : Fin k, Q i ≠ 0) {P_tilde : PMF (Fin k)}
    (hP : P_tilde ∈ empiricalTypeSet hk n) :
    ((n + 1 : ℝ) ^ k)⁻¹ * Real.exp (-(n : ℝ) * pmfKL P_tilde Q) ≤
      (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) := by
  classical
  let S := (finite_empiricalTypeSet hk n).toFinset
  let mP := Measure.pi fun _ : Fin n ↦ P_tilde.toMeasure
  have huniv : (Set.univ : Set (Fin n → Fin k)) = ⋃ τ ∈ S, pmfTypeClass hk n τ := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, mem_pmfTypeClass_iff, true_iff, S,
      Set.Finite.mem_toFinset]; exact ⟨empiricalPMF hk n z, ⟨z, rfl⟩, rfl⟩
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ k) * mP.real (pmfTypeClass hk n P_tilde) := by
    have hsum_eq : ∑ τ ∈ S, mP.real (pmfTypeClass hk n τ) = 1 := by
      rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_pmfTypeClass hne)
        (fun _ _ ↦ .of_discrete), ← huniv, probReal_univ]
    have hcard : (S.card : ℝ) ≤ (n + 1 : ℝ) ^ k := by
      have hb := ncard_empiricalTypeSet_le hk n
      rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypeSet hk n)] at hb; exact_mod_cast hb
    calc (1 : ℝ) = ∑ τ ∈ S, mP.real (pmfTypeClass hk n τ) := hsum_eq.symm
      _ ≤ ∑ _τ ∈ S, mP.real (pmfTypeClass hk n P_tilde) := Finset.sum_le_sum fun τ _ ↦
            ENNReal.toReal_mono (measure_ne_top _ _) (pi_pmfTypeClass_le_self hk hn hP τ)
      _ = (S.card : ℝ) * mP.real (pmfTypeClass hk n P_tilde) := by simp
      _ ≤ ((n + 1 : ℝ) ^ k) * mP.real (pmfTypeClass hk n P_tilde) :=
            mul_le_mul_of_nonneg_right hcard measureReal_nonneg
  have hself_ge : ((n + 1 : ℝ) ^ k)⁻¹ ≤ ((pmfTypeClass hk n P_tilde).ncard : ℝ) *
      Real.exp (-(n : ℝ) * pmfEntropy P_tilde) := by
    have heq := measureReal_pi_pmfTypeClass_eq_ncard_mul_exp hk hn P_tilde P_tilde (fun _ h ↦ h)
    rw [pmfKL_self, add_zero] at heq; rw [← heq]
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1
  rw [measureReal_pi_pmfTypeClass_eq_ncard_mul_exp hk hn Q P_tilde (fun i _ ↦ hQ i),
    mul_add, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hself_ge (Real.exp_nonneg _)

/-- **Two-sided Cover–Thomas type-class sandwich bounds**: for `1 ≤ k`, `1 ≤ n`, `Q : PMF (Fin k)`
with `∀ i, Q i ≠ 0`, and `P_tilde ∈ empiricalTypeSet hk n`, `Q^n(\mathcal{T}(\tilde{P}))` lies
between `(n + 1)^{-k} \exp(-n \, D_{\mathrm{KL}}(\tilde{P} \Vert Q))` and
`\exp(-n \, D_{\mathrm{KL}}(\tilde{P} \Vert Q))`. -/
theorem measureReal_pi_pmfTypeClass_bounds {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {Q : PMF (Fin k)} (hQ : ∀ i : Fin k, Q i ≠ 0) {P_tilde : PMF (Fin k)}
    (hP : P_tilde ∈ empiricalTypeSet hk n) :
    ((n + 1 : ℝ) ^ k)⁻¹ * Real.exp (-(n : ℝ) * pmfKL P_tilde Q) ≤
        (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) ∧
      (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (pmfTypeClass hk n P_tilde) ≤
        Real.exp (-(n : ℝ) * pmfKL P_tilde Q) :=
  ⟨inv_pow_mul_exp_le_measureReal_pi_pmfTypeClass hk hn hQ hP,
    measureReal_pi_pmfTypeClass_le_exp hk hn hQ P_tilde⟩

/-- Non-asymptotic union bound on the boundary probability `P^n({∃ i, empiricalPMF hk n z i = 0})`:
for `1 ≤ n`, it is at most `∑ i : Fin k, (1 - (P i).toReal) ^ n`. -/
theorem measureReal_pi_exists_empiricalPMF_eq_zero_le_sum {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : 1 ≤ n) (P : PMF (Fin k)) :
    (Measure.pi fun _ : Fin n ↦ P.toMeasure).real
        { z : Fin n → Fin k | ∃ i : Fin k, empiricalPMF hk n z i = 0 } ≤
      ∑ i : Fin k, (1 - (P i).toReal) ^ n := by
  rw [show { z : Fin n → Fin k | ∃ i : Fin k, empiricalPMF hk n z i = 0 } =
      ⋃ i : Fin k, { z : Fin n → Fin k | empiricalPMF hk n z i = 0 } by ext z; simp]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hset : { z : Fin n → Fin k | empiricalPMF hk n z i = 0 } =
      Set.univ.pi (fun _ : Fin n ↦ ({i}ᶜ : Set (Fin k))) := by
    ext z; simp only [Set.mem_ofPred_eq, empiricalPMF_apply_eq_zero_iff hk hn, empiricalCount,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left,
      Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [hset, measureReal_def, Measure.pi_pi]
  simp_rw [show P.toMeasure ({i}ᶜ : Set (Fin k)) = 1 - P i by
    rw [measure_compl (measurableSet_singleton i) (measure_ne_top _ _), measure_univ,
      PMF.toMeasure_apply_singleton P i (measurableSet_singleton i)]]
  rw [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (PMF.coe_le_one P i) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Quantitative boundary tail bound: if `1 ≤ n` and `p_min ≤ (P i).toReal` for all `i : Fin k`,
then `P^n({∃ i, empiricalPMF hk n z i = 0}) ≤ k * (1 - p_min) ^ n`. -/
theorem measureReal_pi_exists_empiricalPMF_eq_zero_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (P : PMF (Fin k)) {p_min : ℝ} (hp : ∀ i : Fin k, p_min ≤ (P i).toReal) :
    (Measure.pi fun _ : Fin n ↦ P.toMeasure).real
        { z : Fin n → Fin k | ∃ i : Fin k, empiricalPMF hk n z i = 0 } ≤
      (k : ℝ) * (1 - p_min) ^ n := by
  refine (measureReal_pi_exists_empiricalPMF_eq_zero_le_sum hk hn P).trans ?_
  calc ∑ i : Fin k, (1 - (P i).toReal) ^ n ≤ ∑ _i : Fin k, (1 - p_min) ^ n :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
          (by linarith [ENNReal.toReal_one ▸
            ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P i)]) (by linarith [hp i]) n
    _ = (k : ℝ) * (1 - p_min) ^ n := by simp

/-- **Exponential boundary concentration**: for any strictly positive distribution `P : PMF (Fin k)`
(`∀ i, P i ≠ 0`), the probability that `empiricalPMF hk n z` assigns zero mass to at least one
coordinate converges to `0` as `n → ∞`. -/
theorem tendsto_measureReal_pi_exists_empiricalPMF_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {P : PMF (Fin k)} (hP : ∀ i : Fin k, P i ≠ 0) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P.toMeasure).real
      { z : Fin n → Fin k | ∃ i : Fin k, empiricalPMF hk n z i = 0 }) atTop (𝓝 0) := by
  have hsum_zero : Tendsto (fun n : ℕ ↦ ∑ i : Fin k, (1 - (P i).toReal) ^ n) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) by simp]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hpos : 0 < (P i).toReal := ENNReal.toReal_pos (hP i) (PMF.apply_ne_top P i)
    have hle1 : (P i).toReal ≤ 1 := ENNReal.toReal_one ▸
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P i)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact measureReal_pi_exists_empiricalPMF_eq_zero_le_sum hk hn P

end CoverThomasLikelihoodAndBounds

end Papers.arxiv_2403_03537
end
