module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Darian Colgrove,
   "Conditional Park--Pham Bounds under Positive Correlation", arXiv:2402.17872v3,
   https://arxiv.org/abs/2402.17872v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BellThreshold
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Background: Product Measures and Bell's $\varepsilon$-Dependent Park–Pham Theorem

Formalization of Section 1 of Bryce Alan Christopherson and Darian Colgrove,
*Conditional Park--Pham Bounds under Positive Correlation* (`arXiv:2402.17872v3`), connecting the
$p$-biased product measure `BooleanFunction.pBiasedMeasure` to genuine `MeasureTheory.Measure` and
`ProbabilityTheory.cond` probability spaces on `Finset X`, and recording Theorem 1.1 (Bell's
$\varepsilon$-dependent Park–Pham theorem).

## Main declarations

- `Papers.arxiv_2402_17872.pBiasedPMF`,
  `Papers.arxiv_2402_17872.pBiasedProbMeasure`,
  `Papers.arxiv_2402_17872.pBiasedProbMeasure_apply_toReal`,
  `Papers.arxiv_2402_17872.pBiasedProbMeasure_cond_apply_toReal`,
  `Papers.arxiv_2402_17872.pBiasedMeasure_pos_of_nonempty`,
  `Papers.arxiv_2402_17872.pBiasedProbMeasure_ne_zero_of_nonempty`
- `Papers.arxiv_2402_17872.bell_optimal_eps_bound`,
  `Papers.arxiv_2402_17872.bell_optimal_eps_bound_measure`
  (Theorem 1.1)
-/

public section
noncomputable section

namespace Papers.arxiv_2402_17872

open BooleanFunction MeasureTheory ProbabilityTheory

/-! ### Genuine Probability-Measure Realization of $\mu_p$ on `Finset X` -/

section ProductMeasureProb

variable {X : Type*} [Fintype X]

/-- The $p$-biased product distribution on `Finset X` packaged as a `PMF (Finset X)` for
$p \in [0, 1]$. -/
@[expose] def pBiasedPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF (Finset X) :=
  PMF.ofFintype (fun A : Finset X ↦ ENNReal.ofReal (pBiasedWeight p A)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ pBiasedWeight_nonneg hp A),
      sum_pBiasedWeight_eq_one, ENNReal.ofReal_one]

/-- Evaluation of `pBiasedPMF` at a subset $A \subseteq X$. -/
@[simp] lemma pBiasedPMF_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (A : Finset X) :
    pBiasedPMF p hp A = ENNReal.ofReal (pBiasedWeight p A) := rfl

/-- The $p$-biased product measure $\mu_p$ on `Finset X` realized as a genuine
`MeasureTheory.Measure (Finset X)` on the discrete measurable space `⊤`. -/
@[expose] def pBiasedProbMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    @Measure (Finset X) ⊤ :=
  @PMF.toMeasure (Finset X) ⊤ (pBiasedPMF p hp)

/-- `pBiasedProbMeasure` is a probability measure on `(Finset X, ⊤)`. -/
lemma isProbabilityMeasure_pBiasedProbMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    @IsProbabilityMeasure (Finset X) ⊤ (pBiasedProbMeasure p hp) :=
  @PMF.toMeasure.isProbabilityMeasure (Finset X) ⊤ (pBiasedPMF p hp)

/-- The `ENNReal` measure of any family $\mathcal{F} \subseteq 2^X$ under `pBiasedProbMeasure`
equals `ENNReal.ofReal (pBiasedMeasure p ℱ)`. -/
theorem pBiasedProbMeasure_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (ℱ : Set (Finset X)) :
    pBiasedProbMeasure p hp ℱ = ENNReal.ofReal (pBiasedMeasure p ℱ) := by
  classical
  let _ : MeasurableSpace (Finset X) := ⊤
  rw [pBiasedProbMeasure, PMF.toMeasure_apply_fintype, pBiasedMeasure_def,
    ENNReal.ofReal_sum_of_nonneg fun A _ ↦ by
      split_ifs; exacts [pBiasedWeight_nonneg hp A, le_rfl]]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : A ∈ ℱ
  · simp [Set.indicator, hA]
  · simp [Set.indicator, hA]

/-- The real-valued probability of $\mathcal{F} \subseteq 2^X$ under `pBiasedProbMeasure` equals
`BooleanFunction.pBiasedMeasure p ℱ`. -/
@[simp] theorem pBiasedProbMeasure_apply_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ℱ : Set (Finset X)) :
    (pBiasedProbMeasure p hp ℱ).toReal = pBiasedMeasure p ℱ := by
  rw [pBiasedProbMeasure_apply, ENNReal.toReal_ofReal (pBiasedMeasure_nonneg hp ℱ)]

/-- Real-valued conditional probability identity for `pBiasedProbMeasure`:
$\mathbb{P}(X_p \in A \mid X_p \in B) = \mu_p(A \cap B) / \mu_p(B)$. -/
theorem pBiasedProbMeasure_cond_apply_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A B : Set (Finset X)) :
    (@ProbabilityTheory.cond (Finset X) ⊤ (pBiasedProbMeasure p hp) B A).toReal =
      pBiasedMeasure p (A ∩ B) / pBiasedMeasure p B := by
  let _ : MeasurableSpace (Finset X) := ⊤
  have hMeasB : MeasurableSet B := trivial
  rw [ProbabilityTheory.cond_apply hMeasB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    pBiasedProbMeasure_apply_toReal, pBiasedProbMeasure_apply_toReal, Set.inter_comm,
    inv_mul_eq_div]

/-- For $p \in (0, 1)$, every nonempty family $A \subseteq 2^X$ has strictly positive $p$-biased
measure. -/
lemma pBiasedMeasure_pos_of_nonempty {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Finset X)} (hA : A.Nonempty) : 0 < pBiasedMeasure p A := by
  obtain ⟨S, hS⟩ := hA
  have hWPos : 0 < pBiasedWeight p S := pBiasedWeight_pos hp S
  have hLe : pBiasedMeasure p ({S} : Set (Finset X)) ≤ pBiasedMeasure p A :=
    pBiasedMeasure_mono ⟨hp.1.le, hp.2.le⟩ (Set.singleton_subset_iff.mpr hS)
  rw [pBiasedMeasure_singleton] at hLe
  exact hWPos.trans_le hLe

/-- For $p \in (0, 1)$, every nonempty family $A \subseteq 2^X$ has nonzero `pBiasedProbMeasure`. -/
lemma pBiasedProbMeasure_ne_zero_of_nonempty {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Finset X)} (hA : A.Nonempty) :
    pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp) A ≠ 0 := by
  rw [pBiasedProbMeasure_apply]
  exact (ENNReal.ofReal_pos.mpr (pBiasedMeasure_pos_of_nonempty hp hA)).ne'

end ProductMeasureProb

/-! ### Theorem 1.1: Bell's $\varepsilon$-Dependent Park–Pham Theorem -/

section BackgroundTheorems

/-- Theorem 1.1 (Bell's $\varepsilon$-dependent Park–Pham theorem): for every finite set $X$,
every nontrivial upper set $\mathcal{F} \subseteq 2^X$, every $\varepsilon \in (0, 1)$, and every
$p \in [0, 1]$ with $p > 48\,q(\mathcal{F})\,\log_2(\ell(\mathcal{F}) / \varepsilon)$,
$\mathbb{P}(X_p \in \mathcal{F}) > 1 - \varepsilon$. -/
theorem bell_optimal_eps_bound {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) {ε p : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (pBiasedProbMeasure p hp ℱ).toReal := by
  rw [pBiasedProbMeasure_apply_toReal]
  exact bell_park_pham_eps_bound ℱ hℱ hε hp hpGt

/-- Direct `BooleanFunction.pBiasedMeasure` form of Theorem 1.1. -/
theorem bell_optimal_eps_bound_measure {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) {ε p : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < pBiasedMeasure p ℱ :=
  bell_park_pham_eps_bound ℱ hℱ hε hp hpGt

end BackgroundTheorems

end Papers.arxiv_2402_17872
