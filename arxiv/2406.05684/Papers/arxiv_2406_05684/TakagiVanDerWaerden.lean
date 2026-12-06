module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Ziemowit Wójcicki,
   "Takagi-van der Waerden functions in metric spaces and its Lipschitz derivatives",
   arXiv:2406.05684v2, https://arxiv.org/abs/2406.05684v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Papers.arxiv_2406_05684.LipschitzDerivatives
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Takagi–van der Waerden Functions in Metric Spaces

Formalization of Sections 4 and 5 of Maslyuchenko and Wójcicki (`arXiv:2406.05684v2`), defining
`ε`-separated, maximal `ε`-separated, and `ε`-dense sets in metric spaces, constructing nested
sequences of maximal `a⁻ⁿ`-separated sets via Zorn's lemma, defining Takagi–van der Waerden (TW)
functions and monotonic TW functions of type `(a, b)`, establishing their continuity, boundedness,
and partial-sum Lipschitz bounds, and proving that `Lip f x = ⊤` at every non-isolated point `x`
for monotonic TW functions with `a > b > 2`.

## Main declarations

* `IsEpsilonSeparated`, `IsMaximalEpsilonSeparated`, `IsEpsilonDense`: separation, maximal
  separation, and `ε`-density predicates for subsets of a metric space.
* `exists_isMaximalEpsilonSeparated`, `exists_monotone_isMaximalEpsilonSeparated`,
  `isMaximalEpsilonSeparated_iff_isEpsilonDense`, `infDist_lt_of_isEpsilonDense`,
  `lipschitzWith_one_infDist`: existence, equivalence with `ε`-density, and `1`-Lipschitz
  properties of maximal `ε`-separated sets.
* `twTerm`, `twPartialSum`, `twRemainder`, `IsTWFunction`, `IsMonotoneTWFunction`: terms, partial
  sums, remainders, and predicates defining (monotonic) Takagi–van der Waerden functions.
* `standardTWSeq`, `standardTWFunction`: standard grid `a⁻ⁿℤ` in `ℝ` and the standard TW
  function, proving non-vacuity of `IsTWFunction` and `IsMonotoneTWFunction`.
* `continuous_twFunction`, `twFunction_nonneg`, `twFunction_le`, `continuous_twRemainder`,
  `twRemainder_nonneg`, `twRemainder_le`, `twRemainder_le_of_pos`, `lipschitzWith_twPartialSum`:
  continuity, uniform bounds, and partial-sum Lipschitz estimates.
* `bigLipDeriv_eq_top_of_isMonotoneTWFunction`: divergence of the big Lipschitz derivative
  `Lip f x = ⊤` at every non-isolated point `x` when `2 < b < a`.

## Source correspondence

* Section 4, Definition 4 (`main.tex`, lines 570–577).
* Section 4, Proposition 4.1 (`main.tex`, lines 579–587).
* Section 4, Definition 5 and standard examples (`main.tex`, lines 591–619).
* Section 4, Proposition 4.2 (`main.tex`, lines 623–630).
* Section 5, Theorem 5.1 (`main.tex`, lines 655–687).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05684

variable {X : Type*} [MetricSpace X]

/-! ### `ε`-separated, maximal `ε`-separated, and `ε`-dense sets (Definition 4 & Proposition 4.1) -/

/-- A subset `S ⊆ X` is `ε`-separated if any two distinct points `x, y ∈ S` satisfy
`ε ≤ dist x y`. -/
@[nolint defsWithUnderscore]
def IsEpsilonSeparated (ε : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y

/-- A subset `S ⊆ X` is maximal `ε`-separated if it is `ε`-separated and equals every
`ε`-separated superset `T ⊇ S`. -/
@[nolint defsWithUnderscore]
def IsMaximalEpsilonSeparated (ε : ℝ) (S : Set X) : Prop :=
  IsEpsilonSeparated ε S ∧ ∀ T : Set X, IsEpsilonSeparated ε T → S ⊆ T → S = T

/-- A subset `S ⊆ X` is `ε`-dense if every point `x ∈ X` has some `s ∈ S` with `dist x s < ε`. -/
@[nolint defsWithUnderscore]
def IsEpsilonDense (ε : ℝ) (S : Set X) : Prop :=
  ∀ x : X, ∃ s ∈ S, dist x s < ε

theorem isEpsilonSeparated_def (ε : ℝ) (S : Set X) :
    IsEpsilonSeparated ε S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y := Iff.rfl

@[simp]
theorem isEpsilonSeparated_iff {ε : ℝ} {S : Set X} :
    IsEpsilonSeparated ε S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y := Iff.rfl

theorem isMaximalEpsilonSeparated_def (ε : ℝ) (S : Set X) :
    IsMaximalEpsilonSeparated ε S ↔
      IsEpsilonSeparated ε S ∧ ∀ T : Set X, IsEpsilonSeparated ε T → S ⊆ T → S = T := Iff.rfl

@[simp]
theorem isMaximalEpsilonSeparated_iff {ε : ℝ} {S : Set X} :
    IsMaximalEpsilonSeparated ε S ↔
      IsEpsilonSeparated ε S ∧ ∀ T : Set X, IsEpsilonSeparated ε T → S ⊆ T → S = T := Iff.rfl

theorem isEpsilonDense_def (ε : ℝ) (S : Set X) :
    IsEpsilonDense ε S ↔ ∀ x : X, ∃ s ∈ S, dist x s < ε := Iff.rfl

@[simp]
theorem isEpsilonDense_iff {ε : ℝ} {S : Set X} :
    IsEpsilonDense ε S ↔ ∀ x : X, ∃ s ∈ S, dist x s < ε := Iff.rfl

/-- `IsEpsilonSeparated ε S` is equivalent to pairwise `ENNReal.ofReal ε ≤ edist x y` on `S`. -/
theorem isEpsilonSeparated_iff_pairwise_edist {ε : ℝ} {S : Set X} :
    IsEpsilonSeparated ε S ↔ S.Pairwise (fun x y ↦ ENNReal.ofReal ε ≤ edist x y) := by
  simp only [IsEpsilonSeparated, Set.Pairwise, edist_dist]
  refine ⟨fun h x hx y hy hxy ↦ ENNReal.ofReal_le_ofReal (h x hx y hy hxy), ?_⟩
  intro h x hx y hy hxy
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 (h hx hy hxy)

/-- Every `Metric.IsSeparated (ENNReal.ofReal ε)` set is `ε`-separated. -/
theorem IsEpsilonSeparated.of_metricIsSeparated {ε : ℝ} {S : Set X}
    (hS : Metric.IsSeparated (ENNReal.ofReal ε) S) : IsEpsilonSeparated ε S :=
  isEpsilonSeparated_iff_pairwise_edist.2 fun _ hx _ hy hxy ↦ (hS hx hy hxy).le

private lemma isEpsilonSeparated_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Set X}
    (hS : IsEpsilonSeparated ε₂ S) : IsEpsilonSeparated ε₁ S :=
  fun x hx y hy hxy ↦ hε.trans (hS x hx y hy hxy)

/-- Proposition 4.1(i): every `ε`-separated set `S₀` is contained in a maximal `ε`-separated
set `S`. -/
theorem exists_isMaximalEpsilonSeparated {ε : ℝ} (_hε : 0 < ε) {S₀ : Set X}
    (hS₀ : IsEpsilonSeparated ε S₀) :
    ∃ S : Set X, S₀ ⊆ S ∧ IsMaximalEpsilonSeparated ε S := by
  let 𝒞 : Set (Set X) := {T : Set X | S₀ ⊆ T ∧ IsEpsilonSeparated ε T}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ T ∈ c, T ⊆ ub := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
    · exact ⟨S₀, ⟨Subset.rfl, hS₀⟩, fun T hT ↦ False.elim hT⟩
    · refine ⟨⋃₀ c, ⟨(hc hT₀).1.trans (subset_sUnion_of_mem hT₀), ?_⟩,
        fun T hT ↦ subset_sUnion_of_mem hT⟩
      intro x hx y hy hxy
      rcases mem_sUnion.1 hx with ⟨T₁, hT₁, hx₁⟩
      rcases mem_sUnion.1 hy with ⟨T₂, hT₂, hy₂⟩
      rcases hch.total hT₁ hT₂ with h12 | h21
      · exact (hc hT₂).2 x (h12 hx₁) y hy₂ hxy
      · exact (hc hT₁).2 x hx₁ y (h21 hy₂) hxy
  obtain ⟨S, hS_mem, hmax⟩ := zorn_subset 𝒞 hchain
  refine ⟨S, hS_mem.1, hS_mem.2, ?_⟩
  intro T hT hST
  exact Subset.antisymm hST (hmax ⟨hS_mem.1.trans hST, hT⟩ hST)

/-- Proposition 4.1(ii): for any `a > 1`, there exists a monotone sequence `(S_n)_{n ≥ 0}` of
maximal `a⁻ⁿ`-separated sets in `X`. -/
theorem exists_monotone_isMaximalEpsilonSeparated {a : ℝ} (ha : 1 < a) :
    ∃ S : ℕ → Set X, Monotone S ∧ ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h0 : ∃ S₀ : Set X, IsMaximalEpsilonSeparated (1 / a ^ 0) S₀ := by
    obtain ⟨S₀, _, hmax⟩ := exists_isMaximalEpsilonSeparated (by positivity : 0 < 1 / a ^ 0)
      (by simp : IsEpsilonSeparated (1 / a ^ 0) (∅ : Set X))
    exact ⟨S₀, hmax⟩
  let step : ∀ n : ℕ, {T : Set X // IsMaximalEpsilonSeparated (1 / a ^ n) T} :=
    Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩ fun n prev ↦
      have hle : 1 / a ^ (n + 1) ≤ 1 / a ^ n :=
        one_div_le_one_div_of_le (pow_pos ha0 n) (pow_le_pow_right₀ ha.le (Nat.le_succ n))
      have hsep : IsEpsilonSeparated (1 / a ^ (n + 1)) prev.1 :=
        isEpsilonSeparated_mono hle prev.2.1
      have hex := exists_isMaximalEpsilonSeparated (by positivity : 0 < 1 / a ^ (n + 1)) hsep
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  refine ⟨fun n ↦ (step n).1, monotone_nat_of_le_succ fun n ↦ ?_, fun n ↦ (step n).2⟩
  have hle : 1 / a ^ (n + 1) ≤ 1 / a ^ n :=
    one_div_le_one_div_of_le (pow_pos ha0 n) (pow_le_pow_right₀ ha.le (Nat.le_succ n))
  have hsep : IsEpsilonSeparated (1 / a ^ (n + 1)) (step n).1 :=
    isEpsilonSeparated_mono hle (step n).2.1
  exact (Classical.choose_spec
    (exists_isMaximalEpsilonSeparated (by positivity : 0 < 1 / a ^ (n + 1)) hsep)).1

/-- Proposition 4.1(iii): for `ε > 0`, an `ε`-separated set `S` is maximal `ε`-separated if and
only if `S` is `ε`-dense. -/
theorem isMaximalEpsilonSeparated_iff_isEpsilonDense {ε : ℝ} (hε : 0 < ε) {S : Set X}
    (hS : IsEpsilonSeparated ε S) :
    IsMaximalEpsilonSeparated ε S ↔ IsEpsilonDense ε S := by
  constructor
  · intro hmax x
    by_contra hnot
    push Not at hnot
    have hxS : x ∉ S := fun hx ↦ not_lt_of_ge (hnot x hx) (by simpa using hε)
    have hT : IsEpsilonSeparated ε (insert x S) := by
      intro u hu v hv huv
      rcases mem_insert_iff.1 hu with rfl | huS
      · rcases mem_insert_iff.1 hv with rfl | hvS
        · exact absurd rfl huv
        · exact hnot v hvS
      · rcases mem_insert_iff.1 hv with rfl | hvS
        · rw [dist_comm]
          exact hnot u huS
        · exact hS u huS v hvS huv
    have heq : S = insert x S := hmax.2 (insert x S) hT (subset_insert x S)
    exact hxS (heq ▸ mem_insert x S)
  · intro hdense
    refine ⟨hS, fun T hT hST ↦ Subset.antisymm hST fun x hxT ↦ ?_⟩
    by_contra hxS
    obtain ⟨s, hsS, hxs⟩ := hdense x
    have hne : x ≠ s := fun h ↦ hxS (h ▸ hsS)
    exact not_lt_of_ge (hT x hxT s (hST hsS) hne) hxs

/-- Proposition 4.1(iv), first part: for any `ε`-dense set `S`, `Metric.infDist x S < ε` for all
`x ∈ X`. -/
theorem infDist_lt_of_isEpsilonDense {ε : ℝ} {S : Set X} (hS : IsEpsilonDense ε S) (x : X) :
    Metric.infDist x S < ε := by
  obtain ⟨s, hsS, hxs⟩ := hS x
  exact (Metric.infDist_le_dist_of_mem hsS).trans_lt hxs

/-- Proposition 4.1(iv), second part: the distance function `x ↦ Metric.infDist x S` is
`1`-Lipschitz. -/
theorem lipschitzWith_one_infDist (S : Set X) :
    LipschitzWith 1 (fun x : X ↦ Metric.infDist x S) :=
  Metric.lipschitz_infDist_pt S

/-! ### Takagi–van der Waerden functions and standard examples (Definition 5) -/

/-- The `n`-th summand `b^n · d(x, S_n)` of a Takagi–van der Waerden series. -/
@[nolint defsWithUnderscore]
def twTerm (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) : ℝ :=
  b ^ n * Metric.infDist x (S n)

theorem twTerm_def (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twTerm b S n x = b ^ n * Metric.infDist x (S n) := by
  unfold twTerm; rfl

@[simp]
theorem twTerm_apply (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twTerm b S n x = b ^ n * Metric.infDist x (S n) := by
  unfold twTerm; rfl

/-- The `n`-th partial sum `s_n(x) = ∑_{k=0}^{n-1} b^k · d(x, S_k)`. -/
@[nolint defsWithUnderscore]
def twPartialSum (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range n, twTerm b S k x

theorem twPartialSum_def (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twPartialSum b S n x = ∑ k ∈ Finset.range n, twTerm b S k x := by
  unfold twPartialSum; rfl

@[simp]
theorem twPartialSum_apply (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twPartialSum b S n x = ∑ k ∈ Finset.range n, twTerm b S k x := by
  unfold twPartialSum; rfl

theorem twPartialSum_zero (b : ℝ) (S : ℕ → Set X) (x : X) :
    twPartialSum b S 0 x = 0 := by
  simp

/-- The `n`-th remainder `r_n(x) = ∑_{k=n}^∞ b^k · d(x, S_k)`. -/
@[nolint defsWithUnderscore]
def twRemainder (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) : ℝ :=
  ∑' k : ℕ, twTerm b S (n + k) x

theorem twRemainder_def (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twRemainder b S n x = ∑' k : ℕ, twTerm b S (n + k) x := by
  unfold twRemainder; rfl

@[simp]
theorem twRemainder_apply (b : ℝ) (S : ℕ → Set X) (n : ℕ) (x : X) :
    twRemainder b S n x = ∑' k : ℕ, twTerm b S (n + k) x := by
  unfold twRemainder; rfl

theorem twRemainder_zero (b : ℝ) (S : ℕ → Set X) (x : X) :
    twRemainder b S 0 x = ∑' k : ℕ, twTerm b S k x := by
  simp

/-- Definition 5 (part 1): `f : X → ℝ` is a Takagi–van der Waerden (TW) function of type `(a, b)`
if there exists a sequence `(S_n)_{n ≥ 0}` of maximal `a⁻ⁿ`-separated sets such that
`f(x) = ∑_{n=0}^∞ b^n · d(x, S_n)` for all `x ∈ X`. -/
@[nolint defsWithUnderscore]
def IsTWFunction (a b : ℝ) (f : X → ℝ) : Prop :=
  ∃ S : ℕ → Set X, (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
    ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x

theorem isTWFunction_def (a b : ℝ) (f : X → ℝ) :
    IsTWFunction a b f ↔
      ∃ S : ℕ → Set X, (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
        ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x := Iff.rfl

@[simp]
theorem isTWFunction_iff {a b : ℝ} {f : X → ℝ} :
    IsTWFunction a b f ↔
      ∃ S : ℕ → Set X, (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
        ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x := Iff.rfl

/-- Definition 5 (part 2): `f : X → ℝ` is a TW-function of monotonic type `(a, b)` if the
witnessing sequence `(S_n)_{n ≥ 0}` of maximal `a⁻ⁿ`-separated sets satisfies `S_n ⊆ S_{n+1}` for
all `n`. -/
@[nolint defsWithUnderscore]
def IsMonotoneTWFunction (a b : ℝ) (f : X → ℝ) : Prop :=
  ∃ S : ℕ → Set X, Monotone S ∧ (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
    ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x

theorem isMonotoneTWFunction_def (a b : ℝ) (f : X → ℝ) :
    IsMonotoneTWFunction a b f ↔
      ∃ S : ℕ → Set X, Monotone S ∧ (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
        ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x := Iff.rfl

@[simp]
theorem isMonotoneTWFunction_iff {a b : ℝ} {f : X → ℝ} :
    IsMonotoneTWFunction a b f ↔
      ∃ S : ℕ → Set X, Monotone S ∧ (∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) ∧
        ∀ x : X, f x = ∑' n : ℕ, twTerm b S n x := Iff.rfl

/-- Every TW-function of monotonic type `(a, b)` is a TW-function of type `(a, b)`. -/
theorem IsMonotoneTWFunction.isTWFunction {a b : ℝ} {f : X → ℝ} (hf : IsMonotoneTWFunction a b f) :
    IsTWFunction a b f := by
  obtain ⟨S, _, hS, heq⟩ := hf
  exact ⟨S, hS, heq⟩

/-- The standard grid `a⁻ⁿℤ` in `ℝ`. -/
@[nolint defsWithUnderscore]
def standardTWSeq (a : ℝ) (n : ℕ) : Set ℝ :=
  Set.range (fun k : ℤ ↦ (k : ℝ) / a ^ n)

theorem standardTWSeq_def (a : ℝ) (n : ℕ) :
    standardTWSeq a n = Set.range (fun k : ℤ ↦ (k : ℝ) / a ^ n) := by
  unfold standardTWSeq; rfl

@[simp]
theorem mem_standardTWSeq {a : ℝ} {n : ℕ} {x : ℝ} :
    x ∈ standardTWSeq a n ↔ ∃ k : ℤ, (k : ℝ) / a ^ n = x := by
  rw [standardTWSeq_def]; rfl

/-- For `a > 0`, the grid `a⁻ⁿℤ` is `a⁻ⁿ`-separated in `ℝ`. -/
theorem isEpsilonSeparated_standardTWSeq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsEpsilonSeparated (1 / a ^ n) (standardTWSeq a n) := by
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
  have hsub : (k₁ - k₂ : ℤ) ≠ 0 := sub_ne_zero.2 hk
  have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs hsub
    exact_mod_cast h1
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (pow_pos ha n)]
  exact div_le_div_of_nonneg_right habs (pow_nonneg ha.le n)

/-- For `a > 0`, the grid `a⁻ⁿℤ` is `a⁻ⁿ`-dense in `ℝ`. -/
theorem isEpsilonDense_standardTWSeq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsEpsilonDense (1 / a ^ n) (standardTWSeq a n) := by
  intro x
  let k : ℤ := ⌊x * a ^ n⌋
  refine ⟨(k : ℝ) / a ^ n, ⟨k, rfl⟩, ?_⟩
  have hlo : (k : ℝ) ≤ x * a ^ n := Int.floor_le (x * a ^ n)
  have hhi : x * a ^ n - (k : ℝ) < 1 := by
    have := Int.lt_floor_add_one (x * a ^ n)
    linarith
  have habs : |x * a ^ n - (k : ℝ)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 hlo)]
    exact hhi
  have hpos : 0 < a ^ n := pow_pos ha n
  rw [Real.dist_eq, ← mul_div_cancel_right₀ x hpos.ne', ← sub_div, abs_div, abs_of_pos hpos]
  exact div_lt_div_of_pos_right habs hpos

/-- For `a > 0`, the grid `a⁻ⁿℤ` is maximal `a⁻ⁿ`-separated in `ℝ`. -/
theorem isMaximalEpsilonSeparated_standardTWSeq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsMaximalEpsilonSeparated (1 / a ^ n) (standardTWSeq a n) :=
  (isMaximalEpsilonSeparated_iff_isEpsilonDense (by positivity)
    (isEpsilonSeparated_standardTWSeq ha n)).2 (isEpsilonDense_standardTWSeq ha n)

/-- For an integer base `a ≥ 1`, the grids `a⁻ⁿℤ` form a monotone sequence of subsets of `ℝ`. -/
theorem monotone_standardTWSeq_natCast {a : ℕ} (ha : 1 ≤ a) :
    Monotone (standardTWSeq (a : ℝ)) := by
  intro m n hmn x hx
  rw [mem_standardTWSeq] at hx ⊢
  rcases hx with ⟨k, rfl⟩
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨k * (a : ℤ) ^ (n - m), ?_⟩
  push_cast
  have hpow : (a : ℝ) ^ n = (a : ℝ) ^ m * (a : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ ha0)]

/-- The standard Takagi–van der Waerden function on `ℝ` built from the grids `a⁻ⁿℤ`. -/
@[nolint defsWithUnderscore]
def standardTWFunction (a b : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, twTerm b (standardTWSeq a) n x

theorem standardTWFunction_def (a b : ℝ) (x : ℝ) :
    standardTWFunction a b x = ∑' n : ℕ, twTerm b (standardTWSeq a) n x := by
  unfold standardTWFunction; rfl

@[simp]
theorem standardTWFunction_apply (a b : ℝ) (x : ℝ) :
    standardTWFunction a b x = ∑' n : ℕ, twTerm b (standardTWSeq a) n x := by
  unfold standardTWFunction; rfl

/-- For `a > 0`, `standardTWFunction a b` is a TW-function of type `(a, b)` on `ℝ`. -/
theorem isTWFunction_standardTWFunction {a b : ℝ} (ha : 0 < a) :
    IsTWFunction a b (standardTWFunction a b) :=
  ⟨standardTWSeq a, isMaximalEpsilonSeparated_standardTWSeq ha,
    fun x ↦ standardTWFunction_apply a b x⟩

/-- For an integer base `a ≥ 1` (such as `a = 2` for Takagi or `a = 10` for van der Waerden),
`standardTWFunction a b` is a TW-function of monotonic type `(a, b)` on `ℝ`. -/
theorem isMonotoneTWFunction_standardTWFunction_natCast {a : ℕ} (ha : 1 ≤ a) (b : ℝ) :
    IsMonotoneTWFunction (a : ℝ) b (standardTWFunction (a : ℝ) b) :=
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  ⟨standardTWSeq (a : ℝ), monotone_standardTWSeq_natCast ha,
    isMaximalEpsilonSeparated_standardTWSeq ha0,
    fun x ↦ standardTWFunction_apply (a : ℝ) b x⟩

/-! ### Continuity, uniform bounds, and partial-sum Lipschitz bounds (Proposition 4.2) -/

private lemma twTerm_nonneg {b : ℝ} (hb : 0 ≤ b) (S : ℕ → Set X) (n : ℕ) (x : X) :
    0 ≤ twTerm b S n x := by
  rw [twTerm_apply]
  exact mul_nonneg (pow_nonneg hb n) Metric.infDist_nonneg

private lemma twTerm_le_div_pow {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) (x : X) :
    twTerm b S n x ≤ (b / a) ^ n := by
  have ha : 0 < a := hb.trans hba
  have hdense : IsEpsilonDense (1 / a ^ n) (S n) :=
    (isMaximalEpsilonSeparated_iff_isEpsilonDense (by positivity) (hS n).1).1 (hS n)
  have hdist : Metric.infDist x (S n) ≤ 1 / a ^ n := (infDist_lt_of_isEpsilonDense hdense x).le
  calc twTerm b S n x = b ^ n * Metric.infDist x (S n) := twTerm_apply b S n x
    _ ≤ b ^ n * (1 / a ^ n) := mul_le_mul_of_nonneg_left hdist (pow_nonneg hb.le n)
    _ = (b / a) ^ n := by rw [div_pow, mul_one_div]

private lemma summable_twTerm_nat_add {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) (x : X) :
    Summable (fun k : ℕ ↦ twTerm b S (n + k) x) := by
  have ha : 0 < a := hb.trans hba
  have hgeom : Summable (fun k : ℕ ↦ (b / a) ^ (n + k)) := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff n).2
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha).2 hba))
  exact Summable.of_nonneg_of_le (fun k ↦ twTerm_nonneg hb.le S (n + k) x)
    (fun k ↦ twTerm_le_div_pow hb hba hS (n + k) x) hgeom

/-- Summability of the TW series `∑' n, b^n · d(x, S_n)` when `0 < b < a`. -/
theorem summable_twTerm {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (x : X) :
    Summable (fun n : ℕ ↦ twTerm b S n x) := by
  simpa using summable_twTerm_nat_add hb hba hS 0 x

/-- Decomposition `∑' k, twTerm b S k x = twPartialSum b S n x + twRemainder b S n x`. -/
theorem twFunction_eq_twPartialSum_add_twRemainder {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {S : ℕ → Set X} (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n))
    (n : ℕ) (x : X) :
    (∑' k : ℕ, twTerm b S k x) = twPartialSum b S n x + twRemainder b S n x := by
  have hsum := (summable_twTerm hb hba hS x).sum_add_tsum_nat_add n
  rw [← hsum, twPartialSum_apply, twRemainder_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [add_comm]

/-- Proposition 4.2(ii), continuity: the `n`-th remainder `r_n` is continuous on `X`. -/
theorem continuous_twRemainder {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) :
    Continuous (twRemainder b S n) := by
  have ha : 0 < a := hb.trans hba
  have hgeom : Summable (fun k : ℕ ↦ (b / a) ^ (n + k)) := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff n).2
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha).2 hba))
  have hcont : ∀ k : ℕ, Continuous (fun x : X ↦ twTerm b S (n + k) x) := by
    intro k
    simp only [twTerm_apply]
    exact continuous_const.mul (lipschitzWith_one_infDist (S (n + k))).continuous
  have hfun : twRemainder b S n = fun x : X ↦ ∑' k : ℕ, twTerm b S (n + k) x :=
    funext fun x ↦ twRemainder_apply b S n x
  rw [hfun]
  refine continuous_tsum hcont hgeom fun k x ↦ ?_
  rw [Real.norm_of_nonneg (twTerm_nonneg hb.le S (n + k) x)]
  exact twTerm_le_div_pow hb hba hS (n + k) x

/-- Proposition 4.2(ii), lower bound: `0 ≤ r_n(x)`. -/
theorem twRemainder_nonneg {a b : ℝ} (hb : 0 < b) (_hba : b < a) {S : ℕ → Set X}
    (_hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) (x : X) :
    0 ≤ twRemainder b S n x := by
  rw [twRemainder_apply]
  exact tsum_nonneg fun k ↦ twTerm_nonneg hb.le S (n + k) x

/-- Proposition 4.2(ii), geometric upper bound: `r_n(x) ≤ (b / a)^n / (1 - b / a)`. -/
theorem twRemainder_le {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) (x : X) :
    twRemainder b S n x ≤ (b / a) ^ n / (1 - b / a) := by
  have ha : 0 < a := hb.trans hba
  have hr_lt : b / a < 1 := (div_lt_one ha).2 hba
  have hsum_term := summable_twTerm_nat_add hb hba hS n x
  have hsum_geom : Summable (fun k : ℕ ↦ (b / a) ^ n * (b / a) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  calc twRemainder b S n x
      = ∑' k : ℕ, twTerm b S (n + k) x := twRemainder_apply b S n x
    _ ≤ ∑' k : ℕ, (b / a) ^ n * (b / a) ^ k :=
        Summable.tsum_le_tsum (fun k ↦ by
          rw [← pow_add]
          exact twTerm_le_div_pow hb hba hS (n + k) x) hsum_term hsum_geom
    _ = (b / a) ^ n * ∑' k : ℕ, (b / a) ^ k := tsum_mul_left
    _ = (b / a) ^ n / (1 - b / a) := by
        rw [tsum_geometric_of_lt_one (by positivity) hr_lt, ← div_eq_mul_inv]

/-- Proposition 4.2(ii), simplified upper bound for `n ≥ 1`:
`r_n(x) ≤ b^n / ((a - b) * a^(n - 1))`. -/
theorem twRemainder_le_of_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    twRemainder b S n x ≤ b ^ n / ((a - b) * a ^ (n - 1)) := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  refine (twRemainder_le hb hba hS n x).trans_eq ?_
  have hpow : a ^ n = a * a ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [div_pow, hpow]
  field_simp

/-- Proposition 4.2(i), continuity: every TW-function of type `(a, b)` with `0 < b < a` is
continuous on `X`. -/
theorem continuous_twFunction {a b : ℝ} (hb : 0 < b) (hba : b < a) {f : X → ℝ}
    (hf : IsTWFunction a b f) : Continuous f := by
  obtain ⟨S, hS, heq⟩ := hf
  have hfun : f = twRemainder b S 0 := funext fun x ↦ by simp [heq]
  rw [hfun]
  exact continuous_twRemainder hb hba hS 0

/-- Proposition 4.2(i), lower bound: `0 ≤ f(x)` for every TW-function of type `(a, b)`. -/
theorem twFunction_nonneg {a b : ℝ} (hb : 0 < b) (hba : b < a) {f : X → ℝ}
    (hf : IsTWFunction a b f) (x : X) : 0 ≤ f x := by
  obtain ⟨S, hS, heq⟩ := hf
  rw [heq, ← twRemainder_zero]
  exact twRemainder_nonneg hb hba hS 0 x

/-- Proposition 4.2(i), upper bound: `f(x) ≤ a / (a - b)` for every TW-function of type
`(a, b)`. -/
theorem twFunction_le {a b : ℝ} (hb : 0 < b) (hba : b < a) {f : X → ℝ}
    (hf : IsTWFunction a b f) (x : X) : f x ≤ a / (a - b) := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  obtain ⟨S, hS, heq⟩ := hf
  rw [heq, ← twRemainder_zero]
  refine (twRemainder_le hb hba hS 0 x).trans_eq ?_
  rw [pow_zero]
  field_simp

/-- Proposition 4.2(iii): if `b > 1`, then the `n`-th partial sum `s_n` is Lipschitz with
constant `b^n / (b - 1)`. -/
theorem lipschitzWith_twPartialSum {b : ℝ} (hb : 1 < b) (S : ℕ → Set X) (n : ℕ) :
    LipschitzWith ⟨b ^ n / (b - 1), by positivity⟩ (twPartialSum b S n) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b - 1 := sub_pos.2 hb
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (twPartialSum b S n x) (twPartialSum b S n y) ≤ (b ^ n / (b - 1)) * dist x y
  rw [twPartialSum_apply, twPartialSum_apply, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ k ∈ Finset.range n, (twTerm b S k x - twTerm b S k y)| ≤
      (∑ k ∈ Finset.range n, b ^ k) * dist x y := by
    calc |∑ k ∈ Finset.range n, (twTerm b S k x - twTerm b S k y)|
        ≤ ∑ k ∈ Finset.range n, |twTerm b S k x - twTerm b S k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, b ^ k * dist x y := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [twTerm_apply, twTerm_apply, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb0.le k)]
          have hlip := (lipschitzWith_one_infDist (S k)).dist_le_mul x y
          rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
          exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hb0.le k)
      _ = (∑ k ∈ Finset.range n, b ^ k) * dist x y := by rw [← Finset.sum_mul]
  refine hsum_le.trans ?_
  rw [geom_sum_eq hb.ne' n]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb1.le

/-! ### Big Lipschitz derivative of monotonic TW functions (Theorem 5.1) -/

private lemma bigLipDeriv_eq_top_of_seq (f : X → ℝ) (x : X) (u : ℕ → X)
    (hu_ne : ∀ n : ℕ, u n ≠ x) (hu_tendsto : Tendsto u atTop (𝓝 x))
    (h_tendsto : Tendsto (fun n : ℕ ↦ |f (u n) - f x| / dist (u n) x) atTop atTop) :
    bigLipDeriv f x = ⊤ := by
  rw [bigLipDeriv_eq_iInf_supBigLipBall]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ le_iInf₂ fun r hr ↦ ?_
  have hev_ball : ∀ᶠ n : ℕ in atTop, u n ∈ Metric.ball x (r / 2) :=
    hu_tendsto (Metric.ball_mem_nhds x (half_pos hr))
  have hev_ge : ∀ᶠ n : ℕ in atTop, 2 * (M : ℝ) ≤ |f (u n) - f x| / dist (u n) x :=
    tendsto_atTop.1 h_tendsto (2 * (M : ℝ))
  obtain ⟨n, hball, hge⟩ := (hev_ball.and hev_ge).exists
  have hdist_pos : 0 < dist (u n) x := dist_pos.2 (hu_ne n)
  have hdist_lt : dist (u n) x < r / 2 := Metric.mem_ball.1 hball
  let ρ : ℝ := 2 * dist (u n) x
  have hρ_pos : 0 < ρ := mul_pos two_pos hdist_pos
  have hρ_lt : ρ < r := by linarith
  have hu_in_ball : u n ∈ Metric.ball x ρ := Metric.mem_ball.2 (by linarith)
  rw [supBigLipBall_def]
  refine le_trans ?_ (le_iSup₂_of_le ρ hρ_pos (le_iSup_of_le hρ_lt le_rfl))
  rw [bigLipBall_def]
  refine le_trans ?_ (le_iSup₂_of_le (u n) hu_in_ball le_rfl)
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hρ_pos]
  have hquot : (M : ℝ) ≤ |f (u n) - f x| / ρ := by
    have hmul : 2 * (M : ℝ) * dist (u n) x ≤ |f (u n) - f x| :=
      (le_div_iff₀ hdist_pos).1 hge
    rw [le_div_iff₀ hρ_pos]
    linarith
  simpa using ENNReal.ofReal_le_ofReal hquot

private lemma twRemainder_eq_zero_of_mem {b : ℝ} {S : ℕ → Set X} (hS_mono : Monotone S)
    {n : ℕ} {z : X} (hz : z ∈ S n) : twRemainder b S n z = 0 := by
  simp [twRemainder_apply, Metric.infDist_zero_of_mem (hS_mono (Nat.le_add_right n _) hz)]

private lemma le_twRemainder_of_summable {a b : ℝ} (hb : 0 < b) (hba : b < a) {S : ℕ → Set X}
    (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n)) (n : ℕ) (z : X) :
    b ^ n * Metric.infDist z (S n) ≤ twRemainder b S n z := by
  have hsum := summable_twTerm_nat_add hb hba hS n z
  have h0 : twTerm b S (n + 0) z ≤ ∑' k : ℕ, twTerm b S (n + k) z :=
    hsum.le_tsum 0 fun k _ ↦ twTerm_nonneg hb.le S (n + k) z
  simpa [twRemainder_apply] using h0

/-- Theorem 5.1: let `X` be a metric space, `a > b > 2`, and `f : X → ℝ` be a TW-function of
monotonic type `(a, b)`. Then `Lip f(x) = ⊤` for every non-isolated point `x ∈ X^d`. -/
theorem bigLipDeriv_eq_top_of_isMonotoneTWFunction {a b : ℝ} (hb : 2 < b) (hba : b < a)
    {f : X → ℝ} (hf : IsMonotoneTWFunction a b f) {x : X} (hx : x ∈ derivedSet (univ : Set X)) :
    bigLipDeriv f x = ⊤ := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have ha0 : 0 < a := hb0.trans hba
  have ha1 : 1 < a := hb1.trans hba
  obtain ⟨S, hS_mono, hS_max, hf_eq⟩ := hf
  have hS_sep : ∀ n : ℕ, IsEpsilonSeparated (1 / a ^ n) (S n) := fun n ↦ (hS_max n).1
  have hS_dense : ∀ n : ℕ, IsEpsilonDense (1 / a ^ n) (S n) :=
    fun n ↦ (isMaximalEpsilonSeparated_iff_isEpsilonDense (by positivity) (hS_sep n)).1 (hS_max n)
  by_cases hxU : x ∈ ⋃ n : ℕ, S n
  · obtain ⟨n₀, hx_n₀⟩ := mem_iUnion.1 hxU
    have hne_bot : (𝓝[≠] x).NeBot := mem_derivedSet_univ_iff.1 hx
    have hex_u : ∀ n : ℕ, ∃ u : X, u ∈ Metric.ball x (1 / (2 * a ^ n)) ∧ u ≠ x := by
      intro n
      have hpos : 0 < 1 / (2 * a ^ n) := by positivity
      obtain ⟨u, hu_ne, hu_ball⟩ := hne_bot.nonempty_of_mem
        (inter_mem_nhdsWithin {x}ᶜ (Metric.ball_mem_nhds x hpos))
      exact ⟨u, hu_ball, hu_ne⟩
    let u : ℕ → X := fun n ↦ Classical.choose (hex_u n)
    have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball x (1 / (2 * a ^ n)) :=
      fun n ↦ (Classical.choose_spec (hex_u n)).1
    have hu_ne : ∀ n : ℕ, u n ≠ x := fun n ↦ (Classical.choose_spec (hex_u n)).2
    have hρ_pos : ∀ n : ℕ, 0 < dist (u n) x := fun n ↦ dist_pos.2 (hu_ne n)
    have hρ_lt : ∀ n : ℕ, dist (u n) x < 1 / (2 * a ^ n) :=
      fun n ↦ Metric.mem_ball.1 (hu_ball n)
    have hbound_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * a ^ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt ha1).const_mul_atTop two_pos)
    have hu_tendsto : Tendsto u atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
          (fun _ ↦ dist_nonneg) (fun n ↦ (hρ_lt n).le))
    have hquot_ge : ∀ n : ℕ, n₀ ≤ n →
        ((b - 2) / (b - 1)) * b ^ n ≤ |f (u n) - f x| / dist (u n) x := by
      intro n hn
      have hx_Sn : x ∈ S n := hS_mono hn hx_n₀
      have hrem_x : twRemainder b S n x = 0 := twRemainder_eq_zero_of_mem hS_mono hx_Sn
      have hinf_eq : Metric.infDist (u n) (S n) = dist (u n) x := by
        refine le_antisymm (Metric.infDist_le_dist_of_mem hx_Sn) ?_
        refine (Metric.le_infDist ⟨x, hx_Sn⟩).2 fun s hs ↦ ?_
        by_cases hsx : s = x
        · subst hsx; exact le_rfl
        · have hsep_xs : 1 / a ^ n ≤ dist x s := hS_sep n x hx_Sn s hs (Ne.symm hsx)
          have htri : dist x s ≤ dist x (u n) + dist (u n) s := dist_triangle x (u n) s
          rw [dist_comm x (u n)] at htri
          have hhalf : dist (u n) x < 1 / (2 * a ^ n) := hρ_lt n
          have htwo : 1 / a ^ n = 2 * (1 / (2 * a ^ n)) := by ring
          linarith
      have hrem_u : b ^ n * dist (u n) x ≤ twRemainder b S n (u n) := by
        rw [← hinf_eq]
        exact le_twRemainder_of_summable hb0 hba hS_max n (u n)
      have hpart : |twPartialSum b S n (u n) - twPartialSum b S n x| ≤
          (b ^ n / (b - 1)) * dist (u n) x := by
        have hlip := (lipschitzWith_twPartialSum hb1 S n).dist_le_mul (u n) x
        rw [Real.dist_eq] at hlip
        exact hlip
      have hdiff_eq : f (u n) - f x =
          twRemainder b S n (u n) + (twPartialSum b S n (u n) - twPartialSum b S n x) := by
        rw [hf_eq (u n), hf_eq x,
          twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n (u n),
          twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n x, hrem_x, add_zero]
        ring
      have habs_ge : ((b - 2) / (b - 1)) * b ^ n * dist (u n) x ≤ |f (u n) - f x| := by
        calc ((b - 2) / (b - 1)) * b ^ n * dist (u n) x
            = b ^ n * dist (u n) x - (b ^ n / (b - 1)) * dist (u n) x := by
              have : b - 1 ≠ 0 := by linarith
              field_simp
              ring
          _ ≤ twRemainder b S n (u n) -
                |twPartialSum b S n (u n) - twPartialSum b S n x| :=
              sub_le_sub hrem_u hpart
          _ ≤ |twRemainder b S n (u n)| -
                |twPartialSum b S n (u n) - twPartialSum b S n x| :=
              sub_le_sub_right (le_abs_self _) _
          _ ≤ |twRemainder b S n (u n) + (twPartialSum b S n (u n) - twPartialSum b S n x)| :=
              abs_sub_abs_le_abs_add _ _
          _ = |f (u n) - f x| := by rw [← hdiff_eq]
      exact (le_div_iff₀ (hρ_pos n)).2 habs_ge
    have hα_pos : 0 < (b - 2) / (b - 1) := div_pos (by linarith) (by linarith)
    have hquot_tendsto : Tendsto (fun n : ℕ ↦ |f (u n) - f x| / dist (u n) x) atTop atTop :=
      tendsto_atTop_mono' atTop ((eventually_ge_atTop n₀).mono fun n hn ↦ hquot_ge n hn)
        ((tendsto_pow_atTop_atTop_of_one_lt hb1).const_mul_atTop hα_pos)
    exact bigLipDeriv_eq_top_of_seq f x u hu_ne hu_tendsto hquot_tendsto
  · have hx_not_S : ∀ n : ℕ, x ∉ S n := fun n hn ↦ hxU (mem_iUnion.2 ⟨n, hn⟩)
    have hφ_pos : ∀ n : ℕ, 0 < Metric.infDist x (S n) := by
      intro n
      refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 ↦ ?_)
      obtain ⟨s₀, hs₀, _⟩ := hS_dense n x
      have hx_cl : x ∈ closure (S n) := (Metric.mem_closure_iff_infDist_zero ⟨s₀, hs₀⟩).2 h0
      have hε2 : 0 < (1 / a ^ n) / 2 := by positivity
      obtain ⟨s₁, hs₁, hxs₁⟩ := Metric.mem_closure_iff.1 hx_cl ((1 / a ^ n) / 2) hε2
      have hxs₁_pos : 0 < dist x s₁ := dist_pos.2 fun h ↦ hx_not_S n (h ▸ hs₁)
      obtain ⟨s₂, hs₂, hxs₂⟩ := Metric.mem_closure_iff.1 hx_cl
        (min ((1 / a ^ n) / 2) (dist x s₁)) (lt_min hε2 hxs₁_pos)
      have hs₁₂ : s₁ ≠ s₂ := fun h ↦ by
        rw [← h] at hxs₂
        exact lt_irrefl _ (hxs₂.trans_le (min_le_right _ _))
      have htri : dist s₁ s₂ < 1 / a ^ n := by
        calc dist s₁ s₂ ≤ dist s₁ x + dist x s₂ := dist_triangle s₁ x s₂
          _ = dist x s₁ + dist x s₂ := by rw [dist_comm]
          _ < (1 / a ^ n) / 2 + (1 / a ^ n) / 2 :=
              add_lt_add hxs₁ (hxs₂.trans_le (min_le_left _ _))
          _ = 1 / a ^ n := add_halves _
      exact not_lt_of_ge (hS_sep n s₁ hs₁ s₂ hs₂ hs₁₂) htri
    have hex_u : ∀ n : ℕ, ∃ u ∈ S n, dist x u < (b / 2) * Metric.infDist x (S n) := by
      intro n
      obtain ⟨s₀, hs₀, _⟩ := hS_dense n x
      have hlt : Metric.infDist x (S n) < (b / 2) * Metric.infDist x (S n) :=
        lt_mul_of_one_lt_left (hφ_pos n) (by linarith)
      exact (Metric.infDist_lt_iff ⟨s₀, hs₀⟩).1 hlt
    let u : ℕ → X := fun n ↦ Classical.choose (hex_u n)
    have hu_mem : ∀ n : ℕ, u n ∈ S n := fun n ↦ (Classical.choose_spec (hex_u n)).1
    have hu_lt : ∀ n : ℕ, dist x (u n) < (b / 2) * Metric.infDist x (S n) :=
      fun n ↦ (Classical.choose_spec (hex_u n)).2
    have hu_ne : ∀ n : ℕ, u n ≠ x := fun n h ↦ hx_not_S n (h ▸ hu_mem n)
    have hρ_pos : ∀ n : ℕ, 0 < dist (u n) x := fun n ↦ dist_pos.2 (hu_ne n)
    have hρ_le : ∀ n : ℕ, dist (u n) x ≤ (b / 2) * (1 / a ^ n) := by
      intro n
      rw [dist_comm]
      exact (hu_lt n).le.trans (mul_le_mul_of_nonneg_left
        (infDist_lt_of_isEpsilonDense (hS_dense n) x).le (by positivity))
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / a ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha1)
    have hbound_tendsto : Tendsto (fun n : ℕ ↦ (b / 2) * (1 / a ^ n)) atTop (𝓝 0) := by
      simpa using h1.const_mul (b / 2)
    have hu_tendsto : Tendsto u atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
          (fun _ ↦ dist_nonneg) hρ_le)
    have hquot_ge : ∀ n : ℕ,
        ((b - 2) / (b * (b - 1))) * b ^ n ≤ |f (u n) - f x| / dist (u n) x := by
      intro n
      have hrem_u : twRemainder b S n (u n) = 0 := twRemainder_eq_zero_of_mem hS_mono (hu_mem n)
      have hrem_x : b ^ n * Metric.infDist x (S n) ≤ twRemainder b S n x :=
        le_twRemainder_of_summable hb0 hba hS_max n x
      have hφ_ge : (2 / b) * dist (u n) x ≤ Metric.infDist x (S n) := by
        have hlt := hu_lt n
        rw [dist_comm] at hlt
        rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
        linarith
      have hpart : |twPartialSum b S n x - twPartialSum b S n (u n)| ≤
          (b ^ n / (b - 1)) * dist (u n) x := by
        have hlip := (lipschitzWith_twPartialSum hb1 S n).dist_le_mul x (u n)
        rw [Real.dist_eq, dist_comm x (u n)] at hlip
        exact hlip
      have hdiff_eq : f x - f (u n) =
          twRemainder b S n x + (twPartialSum b S n x - twPartialSum b S n (u n)) := by
        rw [hf_eq x, hf_eq (u n),
          twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n x,
          twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n (u n), hrem_u, add_zero]
        ring
      have habs_ge : ((b - 2) / (b * (b - 1))) * b ^ n * dist (u n) x ≤ |f (u n) - f x| := by
        calc ((b - 2) / (b * (b - 1))) * b ^ n * dist (u n) x
            = b ^ n * ((2 / b) * dist (u n) x) - (b ^ n / (b - 1)) * dist (u n) x := by
              have : b ≠ 0 := by linarith
              have : b - 1 ≠ 0 := by linarith
              field_simp
              ring
          _ ≤ b ^ n * Metric.infDist x (S n) -
                |twPartialSum b S n x - twPartialSum b S n (u n)| :=
              sub_le_sub (mul_le_mul_of_nonneg_left hφ_ge (pow_nonneg hb0.le n)) hpart
          _ ≤ twRemainder b S n x -
                |twPartialSum b S n x - twPartialSum b S n (u n)| :=
              sub_le_sub_right hrem_x _
          _ ≤ |twRemainder b S n x| -
                |twPartialSum b S n x - twPartialSum b S n (u n)| :=
              sub_le_sub_right (le_abs_self _) _
          _ ≤ |twRemainder b S n x + (twPartialSum b S n x - twPartialSum b S n (u n))| :=
              abs_sub_abs_le_abs_add _ _
          _ = |f x - f (u n)| := by rw [← hdiff_eq]
          _ = |f (u n) - f x| := abs_sub_comm _ _
      exact (le_div_iff₀ (hρ_pos n)).2 habs_ge
    have hβ_pos : 0 < (b - 2) / (b * (b - 1)) := div_pos (by linarith) (by positivity)
    have hquot_tendsto : Tendsto (fun n : ℕ ↦ |f (u n) - f x| / dist (u n) x) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ hquot_ge n)
        ((tendsto_pow_atTop_atTop_of_one_lt hb1).const_mul_atTop hβ_pos)
    exact bigLipDeriv_eq_top_of_seq f x u hu_ne hu_tendsto hquot_tendsto

end Papers.arxiv_2406_05684
