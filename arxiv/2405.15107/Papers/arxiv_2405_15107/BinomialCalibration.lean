module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Binomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sample-Splitting Budget and Randomized Binomial Threshold Calibration

Effective sample-splitting fold count and unique randomized binomial cutoff calibration for
Yuetian Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under
Computational Constraints* (`arXiv:2405.15107v1`):
1. `kappaEff` and `splitCount`: effective sample-splitting budget accounting for $2n - 1$ training
   points per fold, $n$ labeled training points per fold, and $n + 1$ combined pool points per fold.
2. `binomThresholdPred`, `existsUnique_binomThreshold`, `binomCutoffK`, and `binomCutoffA`: unique
   randomized binomial cutoff $(k_*, a_*)$ with $0 \le a_* < 1$ calibrating
   $\mathbb{P}(\mathrm{Bin}(K, \delta) < k_*) + a_* \mathbb{P}(\mathrm{Bin}(K, \delta) = k_*) =
   \alpha$, plus the boundary formula $k_* = 0$, $a_* = \alpha / (1 - \delta)^K$ when
   $\delta < 1 - \alpha^{1/K}$.

## Main declarations

- `kappaEff`, `splitCount`, `splitCount_mul_train_le`, `splitCount_mul_le_labeled`,
  `splitCount_mul_add_one_le_total`.
- `binomThresholdPred`, `existsUnique_binomThreshold`, `binomCutoffK`, `binomCutoffA`,
  `binomCutoff_spec`, `binomCutoff_unique`, `binomCutoff_eq_zero_of_lt`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 2.2 (`\eqref{def:kappa}`, lines 297–301): `kappaEff`, `splitCount`.
- Section 3 (`\eqref{eqn:binomial-test}`, lines 390–402, 875–877): `binomThresholdPred`,
  `existsUnique_binomThreshold`, `binomCutoffK`, `binomCutoffA`, `binomCutoff_eq_zero_of_lt`.

## Formalization Notes

In `\eqref{def:kappa}` and `\label{prop:test-power}`, the paper writes
$\kappa = \min\{B_{\mathrm{train}}/n, N_\ell/n, (N_\ell + N_u)/n\}$, omitting the $(n - 1)$-point
second training query per fold and the $(n + 1)$-st test feature per fold; `kappaEff` and
`splitCount` formalize the sharp effective fold count
$\lfloor \min\{B_{\mathrm{train}}/(2n - 1), N_\ell/n, (N_\ell + N_u)/(n + 1)\} \rfloor$
(see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2405_15107

/-! ### 1. Effective Sample-Splitting Budget -/

section SplitBudget

/-- Effective continuous sample-splitting budget
$\kappa_{\mathrm{eff}} = \min\{B_{\mathrm{train}} / (2n - 1), N_\ell / n,
(N_\ell + N_u) / (n + 1)\}$. -/
noncomputable def kappaEff (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) : ℝ :=
  min (B_train / (2 * (n : ℝ) - 1))
    (min ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)))
theorem kappaEff_def (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) :
    kappaEff n B_train N_ℓ N_u =
      min (B_train / (2 * (n : ℝ) - 1))
        (min ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1))) := rfl

/-- Integer number of sample-splitting folds $K = \lfloor \kappa_{\mathrm{eff}} \rfloor_+$. -/
noncomputable def splitCount (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) : ℕ :=
  Nat.floor (kappaEff n B_train N_ℓ N_u)
theorem splitCount_def (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) :
    splitCount n B_train N_ℓ N_u = Nat.floor (kappaEff n B_train N_ℓ N_u) := rfl

/-- Nonnegativity of `kappaEff` whenever $1 \le n$ and $0 \le B_{\mathrm{train}}$. -/
theorem kappaEff_nonneg {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train) (N_ℓ N_u : ℕ) :
    0 ≤ kappaEff n B_train N_ℓ N_u := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [kappaEff_def]
  exact le_min (div_nonneg hB (by linarith))
    (le_min (div_nonneg (Nat.cast_nonneg _) (by linarith))
      (div_nonneg (Nat.cast_nonneg _) (by linarith)))

/-- Total training sample budget bound $K (2n - 1) \le B_{\mathrm{train}}$ for `splitCount`. -/
theorem splitCount_mul_train_le {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train)
    (N_ℓ N_u : ℕ) :
    ((splitCount n B_train N_ℓ N_u * (2 * n - 1) : ℕ) : ℝ) ≤ B_train := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hle : (splitCount n B_train N_ℓ N_u : ℝ) ≤ B_train / (2 * (n : ℝ) - 1) :=
    (Nat.floor_le (kappaEff_nonneg hn hB N_ℓ N_u)).trans (min_le_left _ _)
  have h2n : 1 ≤ 2 * n := by omega
  simpa [Nat.cast_mul, Nat.cast_sub h2n] using (le_div_iff₀ hpos).mp hle

/-- Labeled training pool bound $K n \le N_\ell$ for `splitCount`. -/
theorem splitCount_mul_le_labeled {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train)
    (N_ℓ N_u : ℕ) :
    splitCount n B_train N_ℓ N_u * n ≤ N_ℓ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hle : (splitCount n B_train N_ℓ N_u : ℝ) ≤ (N_ℓ : ℝ) / (n : ℝ) :=
    (Nat.floor_le (kappaEff_nonneg hn hB N_ℓ N_u)).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  exact_mod_cast (le_div_iff₀ hnR).mp hle

/-- Combined labeled-and-unlabeled pool bound $K (n + 1) \le N_\ell + N_u$ for `splitCount`. -/
theorem splitCount_mul_add_one_le_total {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train)
    (N_ℓ N_u : ℕ) :
    splitCount n B_train N_ℓ N_u * (n + 1) ≤ N_ℓ + N_u := by
  have hnR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (splitCount n B_train N_ℓ N_u : ℝ) ≤ ((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1) :=
    (Nat.floor_le (kappaEff_nonneg hn hB N_ℓ N_u)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  exact_mod_cast (le_div_iff₀ hnR).mp hle
end SplitBudget

/-! ### 2. Randomized Binomial Rejection Threshold -/

section BinomThreshold

/-- Calibration condition for the randomized binomial cutoff $(k, a)$ at level $\alpha$ for
$\mathrm{Bin}(K, \delta)$: $a \in [0, 1)$ and
$\mathbb{P}(B < k) + a \mathbb{P}(B = k) = \alpha$. -/
def binomThresholdPred (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (k : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ a < 1 ∧
    (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1⟩).real {j : ℕ | j < k} +
      a * (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1⟩).real {k} = α

theorem binomThresholdPred_def (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (k : ℕ) (a : ℝ) :
    binomThresholdPred K δ α hδ0 hδ1 k a =
      (0 ≤ a ∧ a < 1 ∧
        (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1⟩).real {j : ℕ | j < k} +
          a * (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1⟩).real {k} = α) := rfl

private lemma binomial_real_Iio_succ (K k : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial K p).real {j : ℕ | j < k + 1} =
      (ProbabilityTheory.binomial K p).real {j : ℕ | j < k} +
        (ProbabilityTheory.binomial K p).real {k} := by
  have hun : {j : ℕ | j < k + 1} = {j : ℕ | j < k} ∪ {k} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [hun, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton k)]

private lemma binomial_real_Iio_gt (K : ℕ) (p : unitInterval) {k : ℕ} (hk : K < k) :
    (ProbabilityTheory.binomial K p).real {j : ℕ | j < k} = 1 := by
  have hfull : {j : ℕ | j < k} =ᵐ[ProbabilityTheory.binomial K p] Set.univ := by
    filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial
      (P := ProbabilityTheory.binomial K p) ProbabilityTheory.HasLaw.id] with j hj
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_of_le_of_lt hj hk⟩
  rw [measureReal_congr hfull, probReal_univ]

private lemma binomial_real_Iio_mono (K : ℕ) (p : unitInterval) :
    Monotone (fun k : ℕ ↦ (ProbabilityTheory.binomial K p).real {j : ℕ | j < k}) :=
  fun _ _ hab ↦ measureReal_mono fun _ hj ↦ lt_of_lt_of_le hj hab

private lemma binomial_real_Iio_eq_one_of_singleton_eq_zero {K k : ℕ} (hk : k ≤ K)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hz : (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1.le⟩).real {k} = 0) :
    (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1.le⟩).real {j : ℕ | j < k} = 1 := by
  rw [ProbabilityTheory.binomial_real_singleton] at hz
  have hchoose : (K.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have h1d : (1 - δ) ^ (K - k) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hδ1.ne')
  have hdk : δ ^ k = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | h2'
      · exact False.elim (hchoose h1')
      · exact h2'
    · exact False.elim (h1d h2)
  have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hdk
  have hδz : δ = 0 := eq_zero_of_pow_eq_zero hdk
  have hsub : ({0} : Set ℕ) ⊆ {j : ℕ | j < k} := by
    intro j hj; rw [Set.mem_singleton_iff.mp hj]; exact Nat.pos_of_ne_zero hk0
  have hge : (1 : ℝ) ≤ (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1.le⟩).real {j : ℕ | j < k} := by
    calc (1 : ℝ) = (1 - (⟨δ, hδ0, hδ1.le⟩ : unitInterval) : ℝ) ^ K := by simp [hδz]
      _ = (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1.le⟩).real {0} :=
        (ProbabilityTheory.binomial_real_zero K ⟨δ, hδ0, hδ1.le⟩).symm
      _ ≤ (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1.le⟩).real {j : ℕ | j < k} :=
        measureReal_mono hsub
  exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hge

/-- Any threshold `(k, a)` satisfying `binomThresholdPred` with `α < 1` has `k ≤ K`. -/
theorem binomThresholdPred_le {K : ℕ} {δ α : ℝ} {hδ0 : 0 ≤ δ} {hδ1 : δ ≤ 1}
    (hα1 : α < 1) {k : ℕ} {a : ℝ} (h : binomThresholdPred K δ α hδ0 hδ1 k a) : k ≤ K := by
  by_contra hlt
  rcases h with ⟨ha0, _, haeq⟩
  have h1 := binomial_real_Iio_gt K ⟨δ, hδ0, hδ1⟩ (lt_of_not_ge hlt)
  have hnonneg : 0 ≤ a * (ProbabilityTheory.binomial K ⟨δ, hδ0, hδ1⟩).real {k} :=
    mul_nonneg ha0 measureReal_nonneg
  linarith

/-- Existence and uniqueness of the randomized binomial threshold `(k_*, a_*)` for
`K : ℕ`, `δ ∈ [0, 1)`, and `α ∈ (0, 1)`, with `k_* ≤ K`. -/
theorem existsUnique_binomThreshold (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! p : ℕ × ℝ, p.1 ≤ K ∧ binomThresholdPred K δ α hδ0 hδ1.le p.1 p.2 := by
  let pδ : unitInterval := ⟨δ, hδ0, hδ1.le⟩
  let F : ℕ → ℝ := fun k ↦ (ProbabilityTheory.binomial K pδ).real {j : ℕ | j < k}
  have hF0 : F 0 = 0 := by simp [F]
  have hFK1 : F (K + 1) = 1 := binomial_real_Iio_gt K pδ (Nat.lt_succ_self K)
  have hFsucc (k : ℕ) : F (k + 1) = F k + (ProbabilityTheory.binomial K pδ).real {k} :=
    binomial_real_Iio_succ K k pδ
  have hFmono : Monotone F := binomial_real_Iio_mono K pδ
  have hnonempty : {k : ℕ | α < F (k + 1)}.Nonempty := ⟨K, show α < F (K + 1) by linarith⟩
  let k₀ : ℕ := Nat.find hnonempty
  have hk₀_le : k₀ ≤ K := Nat.find_le (show α < F (K + 1) by linarith)
  have hk₀_gt : α < F (k₀ + 1) := Nat.find_spec hnonempty
  have hk₀_le_F : F k₀ ≤ α := by
    cases hk₀ : k₀ with
    | zero => rw [hF0]; exact hα0.le
    | succ m => exact le_of_not_gt (Nat.find_min hnonempty (show m < k₀ by omega))
  have hmass_pos : 0 < (ProbabilityTheory.binomial K pδ).real {k₀} := by
    have hdiff := lt_of_le_of_lt hk₀_le_F hk₀_gt
    rw [hFsucc] at hdiff; linarith
  let a₀ : ℝ := (α - F k₀) / (ProbabilityTheory.binomial K pδ).real {k₀}
  have ha₀0 : 0 ≤ a₀ := div_nonneg (sub_nonneg.mpr hk₀_le_F) hmass_pos.le
  have ha₀1 : a₀ < 1 := by
    rw [div_lt_one hmass_pos]; rw [hFsucc] at hk₀_gt; linarith
  have ha₀_eq : F k₀ + a₀ * (ProbabilityTheory.binomial K pδ).real {k₀} = α := by
    dsimp only [a₀]; rw [div_mul_cancel₀ _ hmass_pos.ne']; ring
  refine ⟨(k₀, a₀), ⟨hk₀_le, ha₀0, ha₀1, ha₀_eq⟩, ?_⟩
  rintro ⟨k, a⟩ ⟨hkK, ha0, ha1, haeq⟩
  dsimp only at hkK ha0 ha1 haeq
  have hk_eq : k = k₀ := by
    have hFk_le : F k ≤ α := by
      have : 0 ≤ a * (ProbabilityTheory.binomial K pδ).real {k} := mul_nonneg ha0 measureReal_nonneg
      change F k + a * (ProbabilityTheory.binomial K pδ).real {k} = α at haeq; linarith
    have hF_lt_succ : α < F (k + 1) := by
      rw [hFsucc]
      change F k + a * (ProbabilityTheory.binomial K pδ).real {k} = α at haeq
      have hpk_pos : 0 < (ProbabilityTheory.binomial K pδ).real {k} := by
        by_contra hle
        have hpz : (ProbabilityTheory.binomial K pδ).real {k} = 0 :=
          le_antisymm (le_of_not_gt hle) measureReal_nonneg
        have hFk_one : F k = 1 :=
          binomial_real_Iio_eq_one_of_singleton_eq_zero hkK hδ0 hδ1 hpz
        rw [hpz, mul_zero, add_zero, hFk_one] at haeq; linarith
      have : a * (ProbabilityTheory.binomial K pδ).real {k} <
          1 * (ProbabilityTheory.binomial K pδ).real {k} :=
        mul_lt_mul_of_pos_right ha1 hpk_pos
      linarith
    apply le_antisymm
    · by_contra hgt
      have hle' : F (k₀ + 1) ≤ F k := hFmono (lt_of_not_ge hgt)
      linarith
    · exact Nat.find_le hF_lt_succ
  subst k
  have ha_eq : a = a₀ := by
    change F k₀ + a * (ProbabilityTheory.binomial K pδ).real {k₀} = α at haeq
    exact mul_right_cancel₀ hmass_pos.ne' (by linarith)
  exact Prod.ext rfl ha_eq

/-- Unique integer cutoff $k_*$ of the randomized binomial test at level $\alpha$. -/
noncomputable def binomCutoffK (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) : ℕ :=
  (existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).exists.choose.1
/-- Unique randomization weight $a_* \in [0, 1)$ of the randomized binomial test at level
$\alpha$. -/
noncomputable def binomCutoffA (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) : ℝ :=
  (existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).exists.choose.2
/-- The pair `(binomCutoffK, binomCutoffA)` satisfies `binomThresholdPred`. -/
theorem binomCutoff_spec (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    binomThresholdPred K δ α hδ0 hδ1.le
      (binomCutoffK K δ α hδ0 hδ1 hα0 hα1) (binomCutoffA K δ α hδ0 hδ1 hα0 hα1) :=
  (existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).exists.choose_spec.2
/-- Upper bound `binomCutoffK ≤ K`. -/
theorem binomCutoffK_le (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    binomCutoffK K δ α hδ0 hδ1 hα0 hα1 ≤ K :=
  (existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).exists.choose_spec.1
/-- Any `(k, a)` satisfying `binomThresholdPred` coincides with `(binomCutoffK, binomCutoffA)`. -/
theorem binomCutoff_unique (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} {a : ℝ}
    (h : binomThresholdPred K δ α hδ0 hδ1.le k a) :
    binomCutoffK K δ α hδ0 hδ1 hα0 hα1 = k ∧ binomCutoffA K δ α hδ0 hδ1 hα0 hα1 = a := by
  have hk := binomThresholdPred_le hα1 h
  exact Prod.mk.inj ((existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).unique
    (y₂ := (k, a)) (existsUnique_binomThreshold K δ α hδ0 hδ1 hα0 hα1).exists.choose_spec ⟨hk, h⟩)
/-- When $1 \le K$ and $\delta < 1 - \alpha^{1/K}$, the randomized binomial cutoff satisfies
$k_* = 0$ and $a_* = \alpha / (1 - \delta)^K$. -/
theorem binomCutoff_eq_zero_of_lt (K : ℕ) (δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 1 ≤ K)
    (hδ_lt : δ < 1 - α ^ (1 / (K : ℝ))) :
    binomCutoffK K δ α hδ0 hδ1 hα0 hα1 = 0 ∧
      binomCutoffA K δ α hδ0 hδ1 hα0 hα1 = α / (1 - δ) ^ K := by
  have hK_ne : K ≠ 0 := by omega
  have hpow : (α ^ (1 / (K : ℝ))) ^ K < (1 - δ) ^ K :=
    pow_lt_pow_left₀ (by linarith) (Real.rpow_nonneg hα0.le _) hK_ne
  have hα_lt : α < (1 - δ) ^ K := by
    rwa [one_div, Real.rpow_inv_natCast_pow hα0.le hK_ne] at hpow
  have hden_pos : 0 < (1 - δ) ^ K := pow_pos (sub_pos.mpr hδ1) K
  refine binomCutoff_unique K δ α hδ0 hδ1 hα0 hα1
    ⟨div_nonneg hα0.le hden_pos.le, (div_lt_one hden_pos).mpr hα_lt, ?_⟩
  have hzero : ({j : ℕ | j < 0} : Set ℕ) = ∅ := by ext j; simp
  rw [hzero, measureReal_empty, zero_add, ProbabilityTheory.binomial_real_zero]
  exact div_mul_cancel₀ α hden_pos.ne'
end BinomThreshold

end Papers.arxiv_2405_15107
