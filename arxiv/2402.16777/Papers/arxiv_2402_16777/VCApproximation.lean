module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hamid Beigy, Mohammad Mahini, Salman Qadami, and
Morteza Saghafian, "Approximating Simplet Frequency Distribution for Simplicial Complexes",
arXiv:2402.16777 (v1), https://arxiv.org/abs/2402.16777v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.EmpiricalProcess.VCSampleComplexity
public import Papers.arxiv_2402_16777.Simplet

/-!
# Empirical Approximation, VC Sample Complexity, and SFD Sample Complexity

This module formalizes Section 3, Section 3.1 Theorem 3.2, and Section 3.1 Proposition 3.3 of
Beigy, Mahini, Qadami, and Saghafian, *Approximating Simplet Frequency Distribution for Simplicial
Complexes* (`arXiv:2402.16777v1`), under standard Lean axioms.

## Main declarations

- **Section 3 & Theorem 3.2** (recalled from
  `PaperLib.Probability.EmpiricalProcess.VCSampleComplexity`):
  - `Papers.arxiv_2402_16777.empiricalFreq`, `IsEmpiricalEpsApprox`, `IsEpsDeltaApprox`,
    `vcSampleComplexityConst`, `vcSampleComplexityConst_pos`.
  - `isEpsDeltaApprox_of_vcSampleComplexity`, `exists_vc_sample_complexity_bound`.
  - `isEpsDeltaApprox_closedLeftHalfRays` (non-vacuity witness on $\mathbb{R}$ at $d = 1$),
    `exists_counterexample_vc_sample_complexity_zero` (sharpness counterexample at $d = 0$).
- **Proposition 3.3 (SFD sample complexity via uniform i.i.d. simplet sampling)**:
  - `simpletUniformMeasure`, `simpletUniformMeasure_def`,
    `isProbabilityMeasure_simpletUniformMeasure`, `simpletUniformMeasure_real_singleton`,
    `simpletUniformMeasure_real_finset`, `simpletUniformMeasure_real_simpletsOfType`.
  - `empiricalSfdVector`, `empiricalSfdVector_def`, `empiricalSfdVector_nonneg`,
    `empiricalSfdVector_le_one`, `sum_empiricalSfdVector_eq_one`, `isProbDist_empiricalSfdVector`.
  - `isEmpiricalEpsApprox_simpletSetFamily_iff`, `isEpsDeltaApprox_simpletSetFamily`,
    `le_measureReal_forall_abs_sfdVector_sub_empiricalSfdVector_le`.
  - `simplets_top_fin_three_nonempty`, `isEpsDeltaApprox_simpletSetFamily_top_fin_three`
    (non-vacuity witness on the filled triangle $\Delta^2$).

## Source correspondence

- `eurocg24.tex`, Section 3,
  lines 191–198: `empiricalFreq`, `IsEmpiricalEpsApprox`, `IsEpsDeltaApprox`.
- `eurocg24.tex`, Section 3.1 Theorem 3.2, lines 233–236: `vcSampleComplexityConst`,
  `isEpsDeltaApprox_of_vcSampleComplexity`, `exists_vc_sample_complexity_bound`.
- `eurocg24.tex`, Section 3.1 Proposition 3.3, lines 240–264: `simpletUniformMeasure`,
  `empiricalSfdVector`, `isEmpiricalEpsApprox_simpletSetFamily_iff`,
  `isEpsDeltaApprox_simpletSetFamily`,
  `le_measureReal_forall_abs_sfdVector_sub_empiricalSfdVector_le`.

## Formalization notes

- In Theorem 3.2 (, lines 233–236), the sample complexity bound
  $|X| \ge \frac{c}{\epsilon^2}(d + \ln\frac{1}{\delta})$ requires $1 \le d$: when $d = 0$, a
  singleton family on `Bool` violates the bound at $k = 1$ for every $c > 0$
  (`exists_counterexample_vc_sample_complexity_zero`). In Proposition 3.3 (line 242), the theorem
  is applied at $d = 1$.
-/

public section

namespace Papers.arxiv_2402_16777

open MeasureTheory
open scoped BigOperators

/-! ### 1. Empirical Frequency, $(\epsilon, \delta)$-Approximation, and VC Sample Complexity -/

section VCSampleComplexity

/-- The empirical frequency $\hat{\phi}^X(A) = \frac{1}{|\kappa|} \sum_{j \in \kappa}
\mathbf{1}_A(X_j)$ of a subset $A \subseteq D$ on a finite sample $X : \kappa \to D$. -/
noncomputable abbrev empiricalFreq {D κ : Type*} [Fintype κ] (X : κ → D) (A : Set D) : ℝ :=
  ProbabilityTheory.empiricalSetFreq X A

/-- Deterministic uniform $\epsilon$-approximation of a set system $(\mathcal{R}, \phi)$ by a
finite sample $X : \kappa \to D$. -/
abbrev IsEmpiricalEpsApprox {D κ : Type*} [MeasurableSpace D] [Fintype κ]
    (ℛ : Set (Set D)) (φ : Measure D) (ε : ℝ) (X : κ → D) : Prop :=
  ProbabilityTheory.IsEmpiricalEpsApprox ℛ φ ε X

/-- Probabilistic $(\epsilon, \delta)$-approximation of a set system $(\mathcal{R}, \phi)$ by an
i.i.d. sample of size $k$ drawn from $\phi^{\otimes k}$. -/
abbrev IsEpsDeltaApprox {D : Type*} [MeasurableSpace D]
    (ℛ : Set (Set D)) (φ : Measure D) (ε δ : ℝ) (k : ℕ) : Prop :=
  ProbabilityTheory.IsEpsDeltaApprox ℛ φ ε δ k

/-- Explicit universal sample complexity constant $c = 36864$ for uniform empirical approximation
of VC classes. -/
noncomputable abbrev vcSampleComplexityConst : ℝ :=
  ProbabilityTheory.vcSampleComplexityConst

/-- Strict positivity of `vcSampleComplexityConst`. -/
theorem vcSampleComplexityConst_pos : 0 < vcSampleComplexityConst :=
  ProbabilityTheory.vcSampleComplexityConst_pos

/-- **VC Sample Complexity Bound**: for any measurable space $D$, countable family $\mathcal{R}$
of measurable subsets with VC dimension at most $d$ ($1 \le d$), probability measure $\phi$ on
$D$, and $\epsilon, \delta \in (0, 1)$, every i.i.d. sample size
$k \ge \frac{c}{\epsilon^2}(d + \ln\frac{1}{\delta})$ yields an $(\epsilon, \delta)$-approximation
of $(\mathcal{R}, \phi)$. -/
theorem isEpsDeltaApprox_of_vcSampleComplexity {D : Type*} [MeasurableSpace D]
    {ℛ : Set (Set D)} {d : ℕ} (hvc : ProbabilityTheory.HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (hcount : ℛ.Countable) (hmeas : ∀ A ∈ ℛ, MeasurableSet A)
    (φ : Measure D) [IsProbabilityMeasure φ]
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k : ℕ}
    (hk : vcSampleComplexityConst / ε ^ 2 * ((d : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ)) :
    IsEpsDeltaApprox ℛ φ ε δ k :=
  hvc.isEpsDeltaApprox_of_vcSampleComplexity hd hcount hmeas φ hε hδ hk

/-- Existential-constant formulation of the VC sample complexity bound: there exists a positive
universal constant $c > 0$ such that every countable measurable set family with VC dimension at
most $d$ ($1 \le d$) admits an $(\epsilon, \delta)$-approximation at sample size
$k \ge \frac{c}{\epsilon^2}(d + \ln\frac{1}{\delta})$. -/
theorem exists_vc_sample_complexity_bound :
    ∃ c > 0, ∀ {D : Type*} [MeasurableSpace D] {ℛ : Set (Set D)} {d : ℕ},
      ProbabilityTheory.HasVCDimLe ℛ d → 1 ≤ d → ℛ.Countable →
      (∀ A ∈ ℛ, MeasurableSet A) →
      ∀ (φ : Measure D) [IsProbabilityMeasure φ] {ε δ : ℝ},
        ε ∈ Set.Ioo 0 1 → δ ∈ Set.Ioo 0 1 →
        ∀ {k : ℕ}, c / ε ^ 2 * ((d : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ) →
          IsEpsDeltaApprox ℛ φ ε δ k :=
  ProbabilityTheory.exists_vc_sample_complexity_bound

/-- Non-vacuity witness for the VC sample complexity bound on the family of closed left half-rays
on $\mathbb{R}$ ($d = 1$) under an arbitrary Borel probability measure. -/
theorem isEpsDeltaApprox_closedLeftHalfRays (φ : Measure ℝ) [IsProbabilityMeasure φ]
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k : ℕ}
    (hk : vcSampleComplexityConst / ε ^ 2 * ((1 : ℕ) + Real.log (1 / δ)) ≤ (k : ℝ)) :
    IsEpsDeltaApprox ProbabilityTheory.closedLeftHalfRays φ ε δ k :=
  ProbabilityTheory.isEpsDeltaApprox_closedLeftHalfRays φ hε hδ hk

/-- Sharpness counterexample showing that the hypothesis $1 \le d$ in the VC sample complexity
bound cannot be omitted: for every $c > 0$, a singleton family on `Bool` with VC dimension $0$
violates the bound at $k = 1$. -/
theorem exists_counterexample_vc_sample_complexity_zero (c : ℝ) (hc : 0 < c) :
    ∃ (ℛ : Set (Set Bool)) (φ : Measure Bool) (ε δ : ℝ),
      ℛ.Countable ∧ (∀ A ∈ ℛ, MeasurableSet A) ∧ ProbabilityTheory.HasVCDimLe ℛ 0 ∧
      IsProbabilityMeasure φ ∧
      ε ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioo 0 1 ∧
      c / ε ^ 2 * ((0 : ℕ) + Real.log (1 / δ)) ≤ ((1 : ℕ) : ℝ) ∧
      ¬ IsEpsDeltaApprox ℛ φ ε δ 1 :=
  ProbabilityTheory.exists_counterexample_vc_sample_complexity_zero c hc

end VCSampleComplexity

/-! ### 2. SFD Sample Complexity via Uniform Simplet Sampling -/

section SFDSampleComplexity
variable {V : Type*} [Fintype V]

/-- The uniform probability measure on `Simplet K m` induced by `simpletUniformDist K m`. -/
noncomputable def simpletUniformMeasure {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) : Measure (Simplet K m) :=
  (isProbDist_simpletUniformDist hne).toPMF.toMeasure

/-- Definitional expansion of `simpletUniformMeasure`. -/
theorem simpletUniformMeasure_def {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) :
    simpletUniformMeasure hne = (isProbDist_simpletUniformDist hne).toPMF.toMeasure := by rfl

/-- `simpletUniformMeasure hne` is a probability measure on `Simplet K m`. -/
theorem isProbabilityMeasure_simpletUniformMeasure {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) :
    IsProbabilityMeasure (simpletUniformMeasure hne) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Under `simpletUniformMeasure hne`, every singleton `{s}` has real measure
$1 / |\mathcal{S}_{\mathcal{K}}^m|$. -/
@[simp] theorem simpletUniformMeasure_real_singleton {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) (s : Simplet K m) :
    (simpletUniformMeasure hne).real ({s} : Set (Simplet K m)) =
      1 / ((simplets K m).card : ℝ) := by
  rw [Measure.real, simpletUniformMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
    ProbabilityTheory.IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal ((isProbDist_simpletUniformDist hne).nonneg s),
    simpletUniformDist_apply]

/-- Under `simpletUniformMeasure hne`, any finite set `A : Finset (Simplet K m)` has real measure
$|A| / |\mathcal{S}_{\mathcal{K}}^m|$. -/
theorem simpletUniformMeasure_real_finset {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) (A : Finset (Simplet K m)) :
    (simpletUniformMeasure hne).real (A : Set (Simplet K m)) =
      (A.card : ℝ) / ((simplets K m).card : ℝ) := by
  have := isProbabilityMeasure_simpletUniformMeasure hne
  induction A using Finset.induction_on with
  | empty => simp
  | insert s A hs ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hs))
        MeasurableSet.of_discrete,
      simpletUniformMeasure_real_singleton, ih, Finset.card_insert_of_notMem hs, Nat.cast_add,
      Nat.cast_one]
    ring

/-- The uniform measure of simplets of type `i : SimpletType m` equals `sfdVector K i`. -/
@[simp, grind =] theorem simpletUniformMeasure_real_simpletsOfType
    {K : AbstractSimplicialComplex V} {m : ℕ} (hne : (simplets K m).Nonempty)
    (i : SimpletType m) :
    (simpletUniformMeasure hne).real (simpletsOfType K i : Set (Simplet K m)) =
      sfdVector K i := by
  rw [simpletUniformMeasure_real_finset, sfdVector_eq_div_card_simplets]

/-- The **empirical SFD vector** $\hat{\phi}_{\mathcal{K}}^X(i)$ of a finite sample `X` of
`m`-bounded simplets of `K`. -/
noncomputable def empiricalSfdVector (K : AbstractSimplicialComplex V) {m : ℕ} {κ : Type*}
    [Fintype κ] (X : κ → Simplet K m) (i : SimpletType m) : ℝ :=
  empiricalFreq X (simpletsOfType K i : Set (Simplet K m))

/-- Definitional expansion of `empiricalSfdVector`. -/
theorem empiricalSfdVector_def (K : AbstractSimplicialComplex V) {m : ℕ} {κ : Type*}
    [Fintype κ] (X : κ → Simplet K m) (i : SimpletType m) :
    empiricalSfdVector K X i =
      empiricalFreq X (simpletsOfType K i : Set (Simplet K m)) := by rfl

/-- Every coordinate of `empiricalSfdVector K X` is nonnegative. -/
theorem empiricalSfdVector_nonneg (K : AbstractSimplicialComplex V) {m : ℕ} {κ : Type*}
    [Fintype κ] (X : κ → Simplet K m) (i : SimpletType m) :
    0 ≤ empiricalSfdVector K X i :=
  ProbabilityTheory.empiricalSetFreq_nonneg X _

/-- Every coordinate of `empiricalSfdVector K X` is at most `1`. -/
theorem empiricalSfdVector_le_one (K : AbstractSimplicialComplex V) {m : ℕ} {κ : Type*}
    [Fintype κ] (X : κ → Simplet K m) (i : SimpletType m) :
    empiricalSfdVector K X i ≤ 1 :=
  ProbabilityTheory.empiricalSetFreq_le_one X _

/-- For any nonempty finite sample `X`, the coordinates of `empiricalSfdVector K X` sum to `1`. -/
@[simp] theorem sum_empiricalSfdVector_eq_one (K : AbstractSimplicialComplex V) {m : ℕ}
    {κ : Type*} [Fintype κ] [Nonempty κ] (X : κ → Simplet K m) :
    (∑ i : SimpletType m, empiricalSfdVector K X i) = 1 := by
  simp_rw [empiricalSfdVector_def, ProbabilityTheory.empiricalSetFreq_eq_inv_card_mul_sum,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpoint (j : κ) :
      (∑ i : SimpletType m,
        (simpletsOfType K i : Set (Simplet K m)).indicator (1 : Simplet K m → ℝ) (X j)) = 1 := by
    have hind (i : SimpletType m) :
        (simpletsOfType K i : Set (Simplet K m)).indicator (1 : Simplet K m → ℝ) (X j) =
          if simpletTypeOf K (X j) = i then 1 else 0 := by
      by_cases h : simpletTypeOf K (X j) = i <;> simp [Set.indicator, mem_simpletsOfType_iff, h]
    simp [hind]
  simp_rw [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For any nonempty finite sample `X`, `empiricalSfdVector K X` is a probability distribution on
`SimpletType m`. -/
theorem isProbDist_empiricalSfdVector (K : AbstractSimplicialComplex V) {m : ℕ}
    {κ : Type*} [Fintype κ] [Nonempty κ] (X : κ → Simplet K m) :
    ProbabilityTheory.IsProbDist (empiricalSfdVector K X) :=
  ⟨empiricalSfdVector_nonneg K X, sum_empiricalSfdVector_eq_one K X⟩

/-- Deterministic uniform $\epsilon$-approximation on `simpletSetFamily K m` is equivalent to
coordinatewise $\epsilon$-approximation of `sfdVector K` by `empiricalSfdVector K X`. -/
theorem isEmpiricalEpsApprox_simpletSetFamily_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {κ : Type*} [Fintype κ] [Nonempty κ] (hne : (simplets K m).Nonempty)
    (X : κ → Simplet K m) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEmpiricalEpsApprox (simpletSetFamily K m) (simpletUniformMeasure hne) ε X ↔
      ∀ i : SimpletType m, |sfdVector K i - empiricalSfdVector K X i| ≤ ε := by
  have := isProbabilityMeasure_simpletUniformMeasure hne
  rw [IsEmpiricalEpsApprox, ProbabilityTheory.isEmpiricalEpsApprox_iff_forall_abs_sub_le
    (simpletUniformMeasure hne) (fun _ _ ↦ MeasurableSet.of_discrete) X hε]
  refine ⟨fun h i ↦ ?_, fun h A hA ↦ ?_⟩
  · simpa [simpletUniformMeasure_real_simpletsOfType, empiricalSfdVector_def] using
      h (simpletsOfType K i : Set (Simplet K m)) (mem_simpletSetFamily_iff.mpr ⟨i, rfl⟩)
  · obtain ⟨i, rfl⟩ := mem_simpletSetFamily_iff.mp hA
    simpa [simpletUniformMeasure_real_simpletsOfType, empiricalSfdVector_def] using h i

/-- Any sample size $k \ge \frac{c}{\epsilon^2}(1 + \ln\frac{1}{\delta})$ of independent uniform
simplets forms an $(\epsilon, \delta)$-approximation of
`(simpletSetFamily K m, simpletUniformMeasure hne)`. -/
theorem isEpsDeltaApprox_simpletSetFamily {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k : ℕ}
    (hk : vcSampleComplexityConst / ε ^ 2 * (1 + Real.log (1 / δ)) ≤ (k : ℝ)) :
    IsEpsDeltaApprox (simpletSetFamily K m) (simpletUniformMeasure hne) ε δ k := by
  have := isProbabilityMeasure_simpletUniformMeasure hne
  exact isEpsDeltaApprox_of_vcSampleComplexity (hasVCDimLe_simpletSetFamily_one K m) le_rfl
    (Set.to_countable _) (fun _ _ ↦ MeasurableSet.of_discrete) (simpletUniformMeasure hne)
    hε hδ (by simpa using hk)

/-- Any sample size $k \ge \frac{c}{\epsilon^2}(1 + \ln\frac{1}{\delta})$ of independent uniform
simplets approximates every coordinate of `sfdVector K` within $\epsilon$ with probability at least
$1 - \delta$. -/
theorem le_measureReal_forall_abs_sfdVector_sub_empiricalSfdVector_le
    {K : AbstractSimplicialComplex V} {m : ℕ} (hne : (simplets K m).Nonempty)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) {k : ℕ}
    (hk : vcSampleComplexityConst / ε ^ 2 * (1 + Real.log (1 / δ)) ≤ (k : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin k ↦ simpletUniformMeasure hne).real
      {X : Fin k → Simplet K m |
        ∀ i : SimpletType m, |sfdVector K i - empiricalSfdVector K X i| ≤ ε} := by
  have happrox := isEpsDeltaApprox_simpletSetFamily hne hε hδ hk
  have hε_pos : 0 < ε := hε.1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hc_pos := vcSampleComplexityConst_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have : Nonempty (Fin k) := ⟨⟨0, Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)⟩⟩
  rw [IsEpsDeltaApprox, ProbabilityTheory.isEpsDeltaApprox_iff] at happrox
  have hset : {X : Fin k → Simplet K m |
      IsEmpiricalEpsApprox (simpletSetFamily K m) (simpletUniformMeasure hne) ε X} =
      {X : Fin k → Simplet K m |
        ∀ i : SimpletType m, |sfdVector K i - empiricalSfdVector K X i| ≤ ε} := by
    ext X
    exact isEmpiricalEpsApprox_simpletSetFamily_iff hne X hε.1.le
  rwa [hset] at happrox

/-- The filled triangle $\Delta^2 = \top$ on `Fin 3` has at least one `3`-bounded simplet. -/
theorem simplets_top_fin_three_nonempty :
    (simplets (⊤ : AbstractSimplicialComplex (Fin 3)) 3).Nonempty := by
  refine simplets_nonempty_of_adj (u := (0 : Fin 3)) (v := 1) ?_ (by decide)
  rw [AbstractSimplicialComplex.oneSkeleton_adj]
  exact ⟨by decide, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)⟩

/-- Unconditional non-vacuity witness for SFD sample complexity on the filled triangle
$\Delta^2 = \top$ on `Fin 3` at $m = 3$, $\epsilon = 1/2$, $\delta = 1/2$, and sample size
$k = 294912$. -/
theorem isEpsDeltaApprox_simpletSetFamily_top_fin_three :
    IsEpsDeltaApprox (simpletSetFamily (⊤ : AbstractSimplicialComplex (Fin 3)) 3)
      (simpletUniformMeasure simplets_top_fin_three_nonempty) (1 / 2) (1 / 2) 294912 := by
  refine isEpsDeltaApprox_simpletSetFamily simplets_top_fin_three_nonempty
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    rw [one_div_one_div]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [vcSampleComplexityConst, ProbabilityTheory.vcSampleComplexityConst_def]
  norm_num
  linarith

end SFDSampleComplexity

end Papers.arxiv_2402_16777
