module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07189.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2407_07189.TopologicalLoev

/-!
# LOEV Principle in Complete Metric Spaces (Section 4)

This module formalizes, under standard Lean axioms, Section 4 (`\label{sec:cmp}`) of M. Ivanov,
D. Kamburova, and N. Zlateva, *On Long Orbit Empty Value (LOEV) principle* (`arXiv:2407.07189`):

- **Set-valued lower semicontinuity and property $(\widehat{\ast_1})$**: `IsSetValuedLscAt`,
  `IsSetValuedLsc`, `SatisfiesHatStar1`, and the implication chain from $(\ast)$ and $(\ast_1)$ to
  $(\widehat{\ast_1})$.
- **Finite-length orbit ending predicate**: `IsFiniteLengthOrbitEndingAt` and monotonic transfer
  lemmas for orbits.
- **Complete-metric LOEV principle**: `loev_completeMetric` under $(\widehat{\ast_1})$ and
  `loev_idempotent_closed` for idempotent closed-valued maps (via `S'(x) = S(x) \setminus \{x\}`
  and the intersection inclusion `IsIdempotentMap.subset_iInter_of_infiniteOrbit`).
- **Variational principles derived from `loev_idempotent_closed`**: Ekeland's variational principle
  `ekeland_completeMetric`, the Oettli–Théra theorem `oettli_thera`, and the Fabián–Preiss theorem
  `fabian_preiss` (with `IsPseudometricFn`).
- **Intended-domain witnesses and strict separation**: `hatStar1ExampleMap` separating
  $(\widehat{\ast_1})$ from $(\ast_1)$ on `(ℝ, dist)` and witnessing `loev_completeMetric`, together
  with concrete witnesses for `ekeland_completeMetric`, `oettli_thera`, and `fabian_preiss`.

## Main declarations

- `Papers.«arxiv-2407.07189».IsSetValuedLscAt`, `Papers.«arxiv-2407.07189».IsSetValuedLsc`,
  `Papers.«arxiv-2407.07189».SatisfiesStar.isSetValuedLsc`
- `Papers.«arxiv-2407.07189».SatisfiesHatStar1`,
  `Papers.«arxiv-2407.07189».SatisfiesStar1.satisfiesHatStar1`,
  `Papers.«arxiv-2407.07189».SatisfiesStar.satisfiesHatStar1`
- `Papers.«arxiv-2407.07189».IsFiniteLengthOrbitEndingAt`,
  `Papers.«arxiv-2407.07189».IsFiniteOrbit.isFiniteLengthOrbitEndingAt`,
  `Papers.«arxiv-2407.07189».IsInfiniteOrbit.isFiniteLengthOrbitEndingAt`,
  `Papers.«arxiv-2407.07189».IsFiniteLengthOrbitEndingAt.isOrbitEndingAt`
- `Papers.«arxiv-2407.07189».loev_completeMetric`,
  `Papers.«arxiv-2407.07189».IsIdempotentMap.subset_iInter_of_infiniteOrbit`,
  `Papers.«arxiv-2407.07189».loev_idempotent_closed`
- `Papers.«arxiv-2407.07189».ekeland_completeMetric`, `Papers.«arxiv-2407.07189».oettli_thera`,
  `Papers.«arxiv-2407.07189».IsPseudometricFn`, `Papers.«arxiv-2407.07189».isPseudometricFn_dist`,
  `Papers.«arxiv-2407.07189».fabian_preiss`
- `Papers.«arxiv-2407.07189».hatStar1ExampleMap`,
  `Papers.«arxiv-2407.07189».satisfiesHatStar1_hatStar1ExampleMap`,
  `Papers.«arxiv-2407.07189».not_satisfiesStar1_hatStar1ExampleMap`,
  `Papers.«arxiv-2407.07189».loev_completeMetric_hatStar1ExampleMap_witness`,
  `Papers.«arxiv-2407.07189».ekeland_completeMetric_abs_witness`,
  `Papers.«arxiv-2407.07189».oettliTheraExampleP`,
  `Papers.«arxiv-2407.07189».oettli_thera_witness`,
  `Papers.«arxiv-2407.07189».fabianPreissExampleP`,
  `Papers.«arxiv-2407.07189».fabianPreissExampleF`,
  `Papers.«arxiv-2407.07189».fabian_preiss_witness`

## Source correspondence

- `LOEV-arxive.tex`, Section 4, lines 560–564, Definition 4.1 (`\label{def:hat-st-1}`):
  `IsSetValuedLscAt`, `IsSetValuedLsc`, `SatisfiesStar.isSetValuedLsc`, `SatisfiesHatStar1`,
  `SatisfiesStar1.satisfiesHatStar1`, `SatisfiesStar.satisfiesHatStar1`.
- `LOEV-arxive.tex`, Section 4, lines 566–586, Theorem 4.2 (`\label{thm:loev-cmp}`):
  `IsFiniteLengthOrbitEndingAt`, `loev_completeMetric`.
- `LOEV-arxive.tex`, Section 4, lines 593–619, Theorem 4.3 (`\label{thm:loev-mon}`) and
  `\eqref{eq:s-in-cap}` (`\label{eq:s-in-cap}`):
  `IsIdempotentMap.subset_iInter_of_infiniteOrbit`, `loev_idempotent_closed`.
- `LOEV-arxive.tex`, Section 4, lines 621–653, Theorem 4.4 (`\label{thm:eke-cmp}`):
  `ekeland_completeMetric`.
- `LOEV-arxive.tex`, Section 4, lines 657–694, Theorem 4.5 (`\label{thm:thera}`):
  `oettli_thera`.
- `LOEV-arxive.tex`, Section 4, lines 695–730, Theorem 4.6 (`\label{thm:fap}`):
  `IsPseudometricFn`, `isPseudometricFn_dist`, `fabian_preiss`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2407_07189

/-! ### Set-Valued Lower Semicontinuity and Property $(\widehat{\ast_1})$ -/

section HatStar1

variable {X : Type*} [TopologicalSpace X]

/-- Sequential lower semicontinuity of a set-valued map `S : X → Set X` at `x : X`: for every
`y ∈ S x` and every sequence `u` converging to `x`, some subsequence `u ∘ φ` admits selections
`v k ∈ S (u (φ k))` converging to `y`. -/
def IsSetValuedLscAt (S : X → Set X) (x : X) : Prop :=
  ∀ y ∈ S x, ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
    ∃ (φ : ℕ → ℕ) (v : ℕ → X),
      StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y)

theorem isSetValuedLscAt_def (S : X → Set X) (x : X) :
    IsSetValuedLscAt S x =
      (∀ y ∈ S x, ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
        ∃ (φ : ℕ → ℕ) (v : ℕ → X),
          StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y)) := rfl

@[simp, grind =]
theorem isSetValuedLscAt_iff {S : X → Set X} {x : X} :
    IsSetValuedLscAt S x ↔
      ∀ y ∈ S x, ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
        ∃ (φ : ℕ → ℕ) (v : ℕ → X),
          StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y) :=
  Iff.rfl

/-- Global sequential lower semicontinuity of a set-valued map `S : X → Set X`. -/
def IsSetValuedLsc (S : X → Set X) : Prop :=
  ∀ x, IsSetValuedLscAt S x

theorem isSetValuedLsc_def (S : X → Set X) :
    IsSetValuedLsc S = ∀ x, IsSetValuedLscAt S x := rfl

@[simp, grind =]
theorem isSetValuedLsc_iff {S : X → Set X} :
    IsSetValuedLsc S ↔ ∀ x, IsSetValuedLscAt S x := Iff.rfl

/-- Property $(\ast)$ implies sequential set-valued lower semicontinuity at every point. -/
theorem SatisfiesStar.isSetValuedLscAt {S : X → Set X} (hS : SatisfiesStar S) (x : X) :
    IsSetValuedLscAt S x := by
  intro y hy u hu
  obtain ⟨φ, hφ, hyφ⟩ := (satisfiesStar_iff.1 hS).2 x y hy u hu
  exact ⟨φ, fun _ ↦ y, hφ, hyφ, tendsto_const_nhds⟩

/-- Property $(\ast)$ implies global sequential set-valued lower semicontinuity. -/
theorem SatisfiesStar.isSetValuedLsc {S : X → Set X} (hS : SatisfiesStar S) :
    IsSetValuedLsc S :=
  fun x ↦ hS.isSetValuedLscAt x

/-- Orbitwise lower semicontinuity property $(\widehat{\ast_1})$ at `x₀ : X` for `S : X → Set X`:
`S` is non-stationary and, along every infinite `S`-orbit `u` starting at `x₀` and converging to
`x`, every `y ∈ S x` is the limit of selections `v k ∈ S (u (φ k))` along a subsequence `u ∘ φ`. -/
def SatisfiesHatStar1 (S : X → Set X) (x₀ : X) : Prop :=
  IsNonStationary S ∧
    ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
      ∀ y ∈ S x, ∃ (φ : ℕ → ℕ) (v : ℕ → X),
        StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y)

theorem satisfiesHatStar1_def (S : X → Set X) (x₀ : X) :
    SatisfiesHatStar1 S x₀ =
      (IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
          ∀ y ∈ S x, ∃ (φ : ℕ → ℕ) (v : ℕ → X),
            StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y)) :=
  rfl

@[simp, grind =]
theorem satisfiesHatStar1_iff {S : X → Set X} {x₀ : X} :
    SatisfiesHatStar1 S x₀ ↔
      IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
          ∀ y ∈ S x, ∃ (φ : ℕ → ℕ) (v : ℕ → X),
            StrictMono φ ∧ (∀ k, v k ∈ S (u (φ k))) ∧ Filter.Tendsto v Filter.atTop (nhds y) :=
  Iff.rfl

/-- Non-stationarity of a set-valued map satisfying `SatisfiesHatStar1`. -/
theorem SatisfiesHatStar1.isNonStationary {S : X → Set X} {x₀ : X}
    (hS : SatisfiesHatStar1 S x₀) : IsNonStationary S :=
  hS.1

/-- Any non-stationary set-valued lower semicontinuous map satisfies $(\widehat{\ast_1})$ at every
base point `x₀`. -/
theorem IsSetValuedLsc.satisfiesHatStar1 {S : X → Set X} (hns : IsNonStationary S)
    (hlsc : IsSetValuedLsc S) (x₀ : X) : SatisfiesHatStar1 S x₀ :=
  ⟨hns, fun u _ x hx y hy ↦ hlsc x y hy u hx⟩

/-- Property $(\ast_1)$ at `x₀` implies property $(\widehat{\ast_1})$ at `x₀`. -/
theorem SatisfiesStar1.satisfiesHatStar1 {S : X → Set X} {x₀ : X}
    (hS : SatisfiesStar1 S x₀) : SatisfiesHatStar1 S x₀ := by
  obtain ⟨hns, h1⟩ := satisfiesStar1_iff.1 hS
  refine ⟨hns, fun u hu x hx y hy ↦ ?_⟩
  obtain ⟨φ, hφ, hyφ⟩ := h1 u hu x hx y hy
  exact ⟨φ, fun _ ↦ y, hφ, hyφ, tendsto_const_nhds⟩

/-- Property $(\ast)$ implies property $(\widehat{\ast_1})$ at every base point `x₀`. -/
theorem SatisfiesStar.satisfiesHatStar1 {S : X → Set X} (hS : SatisfiesStar S) (x₀ : X) :
    SatisfiesHatStar1 S x₀ :=
  (hS.satisfiesStar1 x₀).satisfiesHatStar1

end HatStar1

/-! ### Finite-Length Orbit Ending Predicate and Orbit Monotonicity -/

section OrbitMonotonicity

variable {X : Type*}

/-- Monotonicity of finite orbits with respect to pointwise inclusion of set-valued maps. -/
theorem IsFiniteOrbit.mono {S S' : X → Set X} (hsub : ∀ x, S' x ⊆ S x) {x₀ : X} {n : ℕ}
    {u : Fin (n + 1) → X} (hu : IsFiniteOrbit S' x₀ n u) : IsFiniteOrbit S x₀ n u := by
  rw [isFiniteOrbit_iff] at hu ⊢
  exact ⟨hu.1, fun i ↦ hsub _ (hu.2 i)⟩

/-- Monotonicity of infinite orbits with respect to pointwise inclusion of set-valued maps. -/
theorem IsInfiniteOrbit.mono {S S' : X → Set X} (hsub : ∀ x, S' x ⊆ S x) {x₀ : X}
    {u : ℕ → X} (hu : IsInfiniteOrbit S' x₀ u) : IsInfiniteOrbit S x₀ u := by
  rw [isInfiniteOrbit_iff] at hu ⊢
  exact ⟨hu.1, fun i ↦ hsub _ (hu.2 i)⟩

end OrbitMonotonicity

section FiniteLengthOrbit

variable {X : Type*} [MetricSpace X]

/-- An `S`-orbit of finite metric length starting at `x₀` and ending at `xbar`: either a finite
`S`-orbit ending at `xbar`, or an infinite `S`-orbit of finite `dist`-length converging to
`xbar`. -/
def IsFiniteLengthOrbitEndingAt (S : X → Set X) (x₀ xbar : X) : Prop :=
  (∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
    (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ HasFiniteGLength dist u ∧
      Filter.Tendsto u Filter.atTop (nhds xbar))

theorem isFiniteLengthOrbitEndingAt_def (S : X → Set X) (x₀ xbar : X) :
    IsFiniteLengthOrbitEndingAt S x₀ xbar =
      ((∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
        (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ HasFiniteGLength dist u ∧
          Filter.Tendsto u Filter.atTop (nhds xbar))) := rfl

@[simp, grind =]
theorem isFiniteLengthOrbitEndingAt_iff {S : X → Set X} {x₀ xbar : X} :
    IsFiniteLengthOrbitEndingAt S x₀ xbar ↔
      (∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
        (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ HasFiniteGLength dist u ∧
          Filter.Tendsto u Filter.atTop (nhds xbar)) := Iff.rfl

/-- Every finite `S`-orbit starting at `x₀` is a finite-length `S`-orbit ending at its last
term. -/
theorem IsFiniteOrbit.isFiniteLengthOrbitEndingAt {S : X → Set X} {x₀ : X} {n : ℕ}
    {u : Fin (n + 1) → X} (hu : IsFiniteOrbit S x₀ n u) :
    IsFiniteLengthOrbitEndingAt S x₀ (u (Fin.last n)) :=
  Or.inl ⟨n, u, hu, rfl⟩

/-- Every convergent infinite `S`-orbit of finite metric length starting at `x₀` ends at its
limit. -/
theorem IsInfiniteOrbit.isFiniteLengthOrbitEndingAt {S : X → Set X} {x₀ xbar : X} {u : ℕ → X}
    (hu : IsInfiniteOrbit S x₀ u) (hlen : HasFiniteGLength dist u)
    (hlim : Filter.Tendsto u Filter.atTop (nhds xbar)) :
    IsFiniteLengthOrbitEndingAt S x₀ xbar :=
  Or.inr ⟨u, hu, hlen, hlim⟩

/-- Forgetting the finite-length witness yields an `S`-orbit ending at `xbar`. -/
theorem IsFiniteLengthOrbitEndingAt.isOrbitEndingAt {S : X → Set X} {x₀ xbar : X}
    (h : IsFiniteLengthOrbitEndingAt S x₀ xbar) : IsOrbitEndingAt S x₀ xbar := by
  rw [isOrbitEndingAt_iff]
  rcases h with hfin | ⟨u, hu, _, hlim⟩
  · exact Or.inl hfin
  · exact Or.inr ⟨u, hu, hlim⟩

/-- Monotonicity of `IsFiniteLengthOrbitEndingAt` under pointwise inclusion of set-valued maps. -/
theorem IsFiniteLengthOrbitEndingAt.mono {S S' : X → Set X} (hsub : ∀ x, S' x ⊆ S x)
    {x₀ xbar : X} (h : IsFiniteLengthOrbitEndingAt S' x₀ xbar) :
    IsFiniteLengthOrbitEndingAt S x₀ xbar := by
  rcases h with ⟨n, u, hu, hlast⟩ | ⟨u, hu, hlen, hlim⟩
  · exact Or.inl ⟨n, u, hu.mono hsub, hlast⟩
  · exact Or.inr ⟨u, hu.mono hsub, hlen, hlim⟩

end FiniteLengthOrbit

/-! ### Complete-Metric LOEV Principle and Idempotent Closed-Valued Maps -/

section CompleteMetricLoev

/-- In a complete metric space, if `S : X → Set X` satisfies $(\widehat{\ast_1})$ at `x₀`, then
either there exists a finite-length `S`-orbit starting at `x₀` and ending outside `domSet S`, or
there exists an infinite `S`-orbit starting at `x₀` of infinite metric length. -/
theorem loev_completeMetric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : X → Set X} {x₀ : X} (hS : SatisfiesHatStar1 S x₀) :
    (∃ xbar : X, IsFiniteLengthOrbitEndingAt S x₀ xbar ∧ xbar ∉ domSet S) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ HasFiniteGLength dist u) := by
  rcases loev_induction hS.isNonStationary (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) x₀
    with ⟨n, u, hu_fin, hu_empty⟩ | ⟨u, hu_inf, hu_jump⟩
  · exact Or.inl ⟨u (Fin.last n), hu_fin.isFiniteLengthOrbitEndingAt, notMem_domSet_iff.2 hu_empty⟩
  · by_cases hlen : HasFiniteGLength dist u
    · obtain ⟨x, hx_lim⟩ :=
        isSigmaComplete_iff.1 isSigmaComplete_dist u (isSigmaCauchy_iff.2 hlen)
      have hsup : Filter.Tendsto (fun i ↦ orbitStepSup dist S (u i)) Filter.atTop (nhds 0) :=
        tendsto_orbitStepSup_zero_of_lt hu_jump hlen.tendsto_zero
      refine Or.inl ⟨x, hu_inf.isFiniteLengthOrbitEndingAt hlen hx_lim, fun hx_dom ↦ ?_⟩
      obtain ⟨y, hy⟩ := mem_domSet_iff.1 hx_dom
      obtain ⟨φ, v, hφ_mono, hv_mem, hv_lim⟩ :=
        (satisfiesHatStar1_iff.1 hS).2 u hu_inf x hx_lim y hy
      have hsup_sub :
          Filter.Tendsto (fun k ↦ orbitStepSup dist S (u (φ k))) Filter.atTop (nhds 0) :=
        hsup.comp hφ_mono.tendsto_atTop
      have hdist_zero : Filter.Tendsto (fun k ↦ dist (v k) (u (φ k))) Filter.atTop (nhds 0) :=
        tendsto_of_orbitStepSup_tendsto_zero (fun _ _ ↦ dist_nonneg) hv_mem hsup_sub
      have hdist_lim :
          Filter.Tendsto (fun k ↦ dist (v k) (u (φ k))) Filter.atTop (nhds (dist y x)) :=
        hv_lim.dist (hx_lim.comp hφ_mono.tendsto_atTop)
      have hpos : 0 < dist y x := dist_pos.2 (hS.isNonStationary.ne_of_mem hy)
      linarith [tendsto_nhds_unique hdist_lim hdist_zero]
    · exact Or.inr ⟨u, hu_inf, hlen⟩

/-- Along a convergent infinite orbit `u` of an idempotent closed-valued map `S` with limit `xbar`,
the limit `xbar` belongs to `S (u n)` for every `n : ℕ`. -/
theorem IsIdempotentMap.mem_of_infiniteOrbit_tendsto {X : Type*} [TopologicalSpace X]
    {S : X → Set X} (hid : IsIdempotentMap S) (hcl : ∀ x, IsClosed (S x)) {x₀ xbar : X}
    {u : ℕ → X} (hu : IsInfiniteOrbit S x₀ u)
    (hlim : Filter.Tendsto u Filter.atTop (nhds xbar)) (n : ℕ) :
    xbar ∈ S (u n) := by
  refine (hcl (u n)).mem_of_tendsto hlim ?_
  refine Filter.eventually_atTop.2 ⟨n + 1, fun k hk ↦ ?_⟩
  exact hid.mem_of_lt_infiniteOrbit hu (by omega)

/-- Along a convergent infinite orbit `u` of an idempotent closed-valued map `S` with limit `xbar`,
`S xbar` is contained in `⋂ n, S (u n)`. -/
theorem IsIdempotentMap.subset_iInter_of_infiniteOrbit {X : Type*} [TopologicalSpace X]
    {S : X → Set X} (hid : IsIdempotentMap S) (hcl : ∀ x, IsClosed (S x)) {x₀ xbar : X}
    {u : ℕ → X} (hu : IsInfiniteOrbit S x₀ u)
    (hlim : Filter.Tendsto u Filter.atTop (nhds xbar)) :
    S xbar ⊆ ⋂ n : ℕ, S (u n) := by
  intro y hy
  rw [Set.mem_iInter]
  intro n
  exact hid.trans (hid.mem_of_infiniteOrbit_tendsto hcl hu hlim n) hy

private lemma mem_initial_or_eq_of_isFiniteOrbit {X : Type*} {S : X → Set X}
    (hid : IsIdempotentMap S) {x₀ : X} :
    ∀ {n : ℕ} {u : Fin (n + 1) → X}, IsFiniteOrbit S x₀ n u →
      u (Fin.last n) = x₀ ∨ u (Fin.last n) ∈ S x₀
  | 0, u, hu => Or.inl hu.head
  | n + 1, u, hu => by
    let u' : Fin (n + 1) → X := fun i ↦ u i.castSucc
    have hu' : IsFiniteOrbit S x₀ n u' := by
      rw [isFiniteOrbit_iff]
      exact ⟨hu.head, fun i ↦ hu.step i.castSucc⟩
    have hstep : u (Fin.last (n + 1)) ∈ S (u' (Fin.last n)) := by
      simpa [u', Fin.succ_last, Fin.castSucc_succ] using hu.step (Fin.last n)
    rcases mem_initial_or_eq_of_isFiniteOrbit hid hu' with h0 | hmem
    · exact Or.inr (h0 ▸ hstep)
    · exact Or.inr (hid.trans hmem hstep)

/-- If `S` is idempotent with closed values and `x₀ ∈ S x₀`, then the endpoint `xbar` of any
`S`-orbit starting at `x₀` belongs to `S x₀`. -/
theorem IsIdempotentMap.mem_of_isOrbitEndingAt {X : Type*} [TopologicalSpace X]
    {S : X → Set X} (hid : IsIdempotentMap S) (hcl : ∀ x, IsClosed (S x)) {x₀ xbar : X}
    (hx₀ : x₀ ∈ S x₀) (horb : IsOrbitEndingAt S x₀ xbar) :
    xbar ∈ S x₀ := by
  rcases isOrbitEndingAt_iff.1 horb with ⟨n, u, hu, rfl⟩ | ⟨u, hu, hlim⟩
  · rcases mem_initial_or_eq_of_isFiniteOrbit hid hu with h0 | hmem
    · exact h0 ▸ hx₀
    · exact hmem
  · simpa only [hu.head] using hid.mem_of_infiniteOrbit_tendsto hcl hu hlim 0

/-- In a complete metric space, if `S : X → Set X` is idempotent and has closed values, then for
every `x₀ : X` either there exists a finite-length `S`-orbit starting at `x₀` and ending at some
`xbar` with `S xbar ⊆ {xbar}`, or there exists an infinite `S`-orbit starting at `x₀` of infinite
metric length. -/
theorem loev_idempotent_closed {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : X → Set X} (hid : IsIdempotentMap S) (hcl : ∀ x, IsClosed (S x)) (x₀ : X) :
    (∃ xbar : X, IsFiniteLengthOrbitEndingAt S x₀ xbar ∧ S xbar ⊆ {xbar}) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ HasFiniteGLength dist u) := by
  let S' : X → Set X := fun x ↦ S x \ {x}
  have hsub : ∀ x, S' x ⊆ S x := fun x ↦ Set.sdiff_subset
  have hS'1 : SatisfiesStar1 S' x₀ := by
    rw [satisfiesStar1_iff]
    refine ⟨isNonStationary_iff.2 fun x hx ↦ hx.2 rfl, fun u hu' xbar hlim y hy ↦ ?_⟩
    have hu : IsInfiniteOrbit S x₀ u := hu'.mono hsub
    have hy_all : ∀ n : ℕ, y ∈ S (u n) :=
      Set.mem_iInter.1 (hid.subset_iInter_of_infiniteOrbit hcl hu hlim hy.1)
    have hy_ne : xbar ≠ y := Ne.symm hy.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim (isOpen_compl_singleton.mem_nhds hy_ne))
    refine ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun k ↦ ?_⟩
    exact ⟨hy_all (k + N), Ne.symm (hN (k + N) (Nat.le_add_left N k))⟩
  rcases loev_completeMetric hS'1.satisfiesHatStar1 with
    ⟨xbar, horb', hndom'⟩ | ⟨u, hu', hinf_len⟩
  · have hempty : S xbar \ {xbar} = ∅ := notMem_domSet_iff.1 hndom'
    exact Or.inl ⟨xbar, horb'.mono hsub, Set.sdiff_eq_empty.1 hempty⟩
  · exact Or.inr ⟨u, hu'.mono hsub, hinf_len⟩

end CompleteMetricLoev

/-! ### Ekeland's Variational Principle in Complete Metric Spaces -/

section Ekeland

/-- Ekeland's variational principle in a complete metric space: for any lower semicontinuous,
bounded-below function `f : X → WithTop ℝ`, any point `x₀ ∈ effDom f`, and any `lam > 0`, there
exists `x_lam : X` such that `f x_lam + lam * dist x_lam x₀ ≤ f x₀` and
`f x_lam < f x + lam * dist x_lam x` for all `x ≠ x_lam`. -/
theorem ekeland_completeMetric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → WithTop ℝ} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBddBelowTop f)
    {x₀ : X} (hx₀ : x₀ ∈ effDom f) {lam : ℝ} (hlam : 0 < lam) :
    ∃ x_lam : X, f x_lam + ((lam * dist x_lam x₀ : ℝ) : WithTop ℝ) ≤ f x₀ ∧
      ∀ x : X, x ≠ x_lam → f x_lam < f x + ((lam * dist x_lam x : ℝ) : WithTop ℝ) := by
  let S : X → Set X := fun x ↦ {y | f y + ((lam * dist y x : ℝ) : WithTop ℝ) ≤ f x}
  have hid : IsIdempotentMap S := by
    rw [isIdempotentMap_iff]
    intro x y z hy hz
    calc
      f z + ((lam * dist z x : ℝ) : WithTop ℝ)
        ≤ f z + ((lam * (dist z y + dist y x) : ℝ) : WithTop ℝ) := by
          gcongr
          exact dist_triangle z y x
      _ = (f z + ((lam * dist z y : ℝ) : WithTop ℝ)) + ((lam * dist y x : ℝ) : WithTop ℝ) := by
          rw [mul_add, WithTop.coe_add, add_assoc]
      _ ≤ f y + ((lam * dist y x : ℝ) : WithTop ℝ) := by gcongr; exact hz
      _ ≤ f x := hy
  have hcl : ∀ x, IsClosed (S x) := fun x ↦ by
    have hg : Continuous (fun y : X ↦ lam * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    exact lowerSemicontinuous_iff_isClosed_preimage.1
      (LowerSemicontinuous.add_coe hf_lsc hg) (f x)
  rcases loev_idempotent_closed hid hcl x₀ with ⟨x_lam, horb, hsub⟩ | ⟨u, hu, hinf_len⟩
  · have hx₀S : x₀ ∈ S x₀ := by
      change f x₀ + ((lam * dist x₀ x₀ : ℝ) : WithTop ℝ) ≤ f x₀
      simp
    have h1 : f x_lam + ((lam * dist x_lam x₀ : ℝ) : WithTop ℝ) ≤ f x₀ :=
      hid.mem_of_isOrbitEndingAt hcl hx₀S horb.isOrbitEndingAt
    refine ⟨x_lam, h1, fun x hx_ne ↦ ?_⟩
    have hx_not : x ∉ S x_lam := fun hxS ↦ hx_ne (Set.mem_singleton_iff.1 (hsub hxS))
    have hlt : f x_lam < f x + ((lam * dist x x_lam : ℝ) : WithTop ℝ) := not_le.1 hx_not
    rwa [dist_comm x x_lam] at hlt
  · exfalso
    obtain ⟨r₀, hr₀⟩ := eq_coe_of_mem_effDom hx₀
    obtain ⟨m, hm⟩ := isBddBelowTop_iff.1 hf_bdd
    have htel : ∀ n : ℕ,
        f (u n) + ((lam * ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤
          f x₀ := by
      intro n
      induction n with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, mul_zero, hu.head]
        simp
      | succ n ih =>
        have hstep : f (u (n + 1)) + ((lam * dist (u (n + 1)) (u n) : ℝ) : WithTop ℝ) ≤
            f (u n) := hu.step n
        calc
          f (u (n + 1)) +
              ((lam * ∑ i ∈ Finset.range (n + 1), dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ)
            = (f (u (n + 1)) + ((lam * dist (u (n + 1)) (u n) : ℝ) : WithTop ℝ)) +
                ((lam * ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) := by
              rw [Finset.sum_range_succ, mul_add, WithTop.coe_add,
                add_comm ((lam * ∑ i ∈ Finset.range n, _ : ℝ) : WithTop ℝ), add_assoc]
          _ ≤ f (u n) +
                ((lam * ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) := by
              gcongr
          _ ≤ f x₀ := ih
    have hsum_le : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) ≤ (r₀ - m) / lam := by
      intro n
      have hcoe :
          ((m + lam * ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤
            (r₀ : WithTop ℝ) := by
        rw [WithTop.coe_add, ← hr₀]
        exact (add_le_add (hm (u n)) le_rfl).trans (htel n)
      have hreal : m + lam * ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) ≤ r₀ :=
        WithTop.coe_le_coe.1 hcoe
      exact (le_div_iff₀ hlam).2 (by linarith)
    exact hinf_len (hasFiniteGLength_iff.2
      (summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le))

end Ekeland

/-! ### Oettli–Théra Theorem -/

section OettliThera

/-- The Oettli–Théra theorem in a complete metric space: let `p : X → X → WithTop ℝ` satisfy
`p x x = 0`, the triangle inequality `p x z ≤ p x y + p y z`, lower semicontinuity in its second
argument, and boundedness from below of `x ↦ p x₀ x`. If every point `x` of
`A \ Ψ` (where `A = {z | p x₀ z + dist x₀ z ≤ 0}`) admits `y ≠ x` with `p x y + dist x y ≤ 0`,
then `A ∩ Ψ` is nonempty. -/
theorem oettli_thera {X : Type*} [MetricSpace X] [CompleteSpace X]
    {p : X → X → WithTop ℝ} (hp_diag : ∀ x, p x x = 0)
    (hp_tri : ∀ x y z, p x z ≤ p x y + p y z)
    (hp_lsc : ∀ x, LowerSemicontinuous (fun y ↦ p x y))
    {x₀ : X} (hp_bdd : IsBddBelowTop (fun x ↦ p x₀ x))
    {Ψ : Set X}
    (hΨ : ∀ x ∈ {z : X | p x₀ z + (dist x₀ z : WithTop ℝ) ≤ 0} \ Ψ,
      ∃ y : X, y ≠ x ∧ p x y + (dist x y : WithTop ℝ) ≤ 0) :
    ({z : X | p x₀ z + (dist x₀ z : WithTop ℝ) ≤ 0} ∩ Ψ).Nonempty := by
  let S : X → Set X := fun x ↦ {y : X | p x y + (dist x y : WithTop ℝ) ≤ 0}
  have hid : IsIdempotentMap S := by
    rw [isIdempotentMap_iff]
    intro x y z hy hz
    change p x z + (dist x z : WithTop ℝ) ≤ 0
    calc
      p x z + (dist x z : WithTop ℝ)
        ≤ (p x y + p y z) + ((dist x y + dist y z : ℝ) : WithTop ℝ) := by
          gcongr
          · exact hp_tri x y z
          · exact dist_triangle x y z
      _ = (p x y + (dist x y : WithTop ℝ)) + (p y z + (dist y z : WithTop ℝ)) := by
          rw [WithTop.coe_add, add_add_add_comm]
      _ ≤ 0 + 0 := add_le_add hy hz
      _ = 0 := add_zero 0
  have hcl : ∀ x, IsClosed (S x) := fun x ↦
    LowerSemicontinuous.isClosed_sublevel
      (LowerSemicontinuous.add_coe (hp_lsc x) (continuous_const.dist continuous_id)) 0
  rcases loev_idempotent_closed hid hcl x₀ with ⟨xbar, horb, hsub⟩ | ⟨u, hu, hinf_len⟩
  · have hx₀S : x₀ ∈ S x₀ := by
      change p x₀ x₀ + (dist x₀ x₀ : WithTop ℝ) ≤ 0
      simp [hp_diag x₀]
    have hxbar_S : xbar ∈ S x₀ :=
      hid.mem_of_isOrbitEndingAt hcl hx₀S horb.isOrbitEndingAt
    have hxbar_Ψ : xbar ∈ Ψ := by
      by_contra hxbar_not
      obtain ⟨y, hy_ne, hy_S⟩ := hΨ xbar ⟨hxbar_S, hxbar_not⟩
      exact hy_ne (Set.mem_singleton_iff.1 (hsub hy_S))
    exact ⟨xbar, hxbar_S, hxbar_Ψ⟩
  · exfalso
    obtain ⟨m, hm⟩ := isBddBelowTop_iff.1 hp_bdd
    have htel : ∀ n : ℕ,
        p x₀ (u n) + ((∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤ 0 := by
      intro n
      induction n with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, hu.head, hp_diag x₀]
        simp
      | succ n ih =>
        have hstep : p (u n) (u (n + 1)) + (dist (u n) (u (n + 1)) : WithTop ℝ) ≤ 0 := hu.step n
        calc
          p x₀ (u (n + 1)) +
              ((∑ i ∈ Finset.range (n + 1), dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ)
            ≤ (p x₀ (u n) + p (u n) (u (n + 1))) +
                (((∑ i ∈ Finset.range n, dist (u (i + 1)) (u i)) +
                  dist (u n) (u (n + 1)) : ℝ) : WithTop ℝ) := by
              rw [Finset.sum_range_succ, dist_comm (u (n + 1)) (u n)]
              gcongr
              exact hp_tri x₀ (u n) (u (n + 1))
          _ = (p x₀ (u n) + ((∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ)) +
                (p (u n) (u (n + 1)) + (dist (u n) (u (n + 1)) : WithTop ℝ)) := by
              rw [WithTop.coe_add, add_add_add_comm]
          _ ≤ 0 + 0 := add_le_add ih hstep
          _ = 0 := add_zero 0
    have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) ≤ -m := by
      intro n
      have hcoe :
          ((m + ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤
            ((0 : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_add]
        exact (add_le_add (hm (u n)) le_rfl).trans (htel n)
      have hreal : m + ∑ i ∈ Finset.range n, dist (u (i + 1)) (u i) ≤ 0 :=
        WithTop.coe_le_coe.1 hcoe
      linarith
    exact hinf_len (hasFiniteGLength_iff.2
      (summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le))

end OettliThera

/-! ### Pseudometric Functions and Fabián–Preiss Theorem -/

section FabianPreiss

/-- Real-valued pseudometric function `p : X → X → ℝ` vanishing on the diagonal, symmetric, and
satisfying the triangle inequality. -/
def IsPseudometricFn {X : Type*} (p : X → X → ℝ) : Prop :=
  (∀ x, p x x = 0) ∧ (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)

theorem isPseudometricFn_def {X : Type*} (p : X → X → ℝ) :
    IsPseudometricFn p =
      ((∀ x, p x x = 0) ∧ (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)) := rfl

@[simp, grind =]
theorem isPseudometricFn_iff {X : Type*} {p : X → X → ℝ} :
    IsPseudometricFn p ↔
      (∀ x, p x x = 0) ∧ (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z) := Iff.rfl

/-- Diagonal vanishing `p x x = 0` of a pseudometric function. -/
theorem IsPseudometricFn.self {X : Type*} {p : X → X → ℝ} (hp : IsPseudometricFn p) (x : X) :
    p x x = 0 := hp.1 x

/-- Symmetry `p x y = p y x` of a pseudometric function. -/
theorem IsPseudometricFn.symm {X : Type*} {p : X → X → ℝ} (hp : IsPseudometricFn p) (x y : X) :
    p x y = p y x := hp.2.1 x y

/-- Triangle inequality `p x z ≤ p x y + p y z` of a pseudometric function. -/
theorem IsPseudometricFn.triangle {X : Type*} {p : X → X → ℝ} (hp : IsPseudometricFn p)
    (x y z : X) : p x z ≤ p x y + p y z := hp.2.2 x y z

/-- Nonnegativity `0 ≤ p x y` of a pseudometric function. -/
theorem IsPseudometricFn.nonneg {X : Type*} {p : X → X → ℝ} (hp : IsPseudometricFn p) (x y : X) :
    0 ≤ p x y := by
  have h0 : 0 ≤ p x y + p y x := by rw [← hp.self x]; exact hp.triangle x y x
  rw [hp.symm y x] at h0; linarith

/-- The metric `dist` on any metric space is a pseudometric function. -/
theorem isPseudometricFn_dist {X : Type*} [MetricSpace X] : IsPseudometricFn (dist : X → X → ℝ) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

/-- The Fabián–Preiss theorem in a complete metric space: let `{p i}` be a family of jointly
continuous pseudometrics on `X` with `p i₀ = dist`, let `{f i}` be lower semicontinuous functions
`X → WithTop ℝ`, and let `x₀ ∈ ⋂ i, effDom (f i)`. Set
`Φ = {z | ∀ i, f i z + p i x₀ z ≤ f i x₀}`. If every `x ∈ Φ` with `0 < f i₀ x` admits `y ≠ x`
satisfying `∀ i, f i y + p i x y ≤ f i x`, then there exists `xbar ∈ Φ` with `f i₀ xbar ≤ 0`. -/
theorem fabian_preiss {X I : Type*} [MetricSpace X] [CompleteSpace X]
    {p : I → X → X → ℝ} {f : I → X → WithTop ℝ}
    (hp : ∀ i, IsPseudometricFn (p i))
    (hp_cont : ∀ i, Continuous (fun q : X × X ↦ p i q.1 q.2))
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    {i₀ : I} (hi₀ : p i₀ = dist)
    {x₀ : X} (hx₀ : x₀ ∈ ⋂ i, effDom (f i))
    (hnext : ∀ x ∈ {z : X | ∀ i, f i z + (p i x₀ z : WithTop ℝ) ≤ f i x₀},
      (0 : WithTop ℝ) < f i₀ x →
        ∃ y : X, y ≠ x ∧ ∀ i, f i y + (p i x y : WithTop ℝ) ≤ f i x) :
    ∃ xbar ∈ {z : X | ∀ i, f i z + (p i x₀ z : WithTop ℝ) ≤ f i x₀}, f i₀ xbar ≤ 0 := by
  let Φ : Set X := {z : X | ∀ i, f i z + (p i x₀ z : WithTop ℝ) ≤ f i x₀}
  have hcont_right : ∀ (i : I) (a : X), Continuous (fun z : X ↦ p i a z) := fun i a ↦
    (hp_cont i).comp (continuous_const.prodMk continuous_id)
  have hclosed_step : ∀ a : X,
      IsClosed {z : X | ∀ i, f i z + (p i a z : WithTop ℝ) ≤ f i a} := by
    intro a
    have heq : {z : X | ∀ i, f i z + (p i a z : WithTop ℝ) ≤ f i a} =
        ⋂ i : I, {z : X | f i z + (p i a z : WithTop ℝ) ≤ f i a} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      lowerSemicontinuous_iff_isClosed_preimage.1
        (LowerSemicontinuous.add_coe (hf_lsc i) (hcont_right i a)) (f i a)
  have hΦ_closed : IsClosed Φ := hclosed_step x₀
  have hx₀_Φ : x₀ ∈ Φ := fun i ↦ by simp [(hp i).self x₀]
  have hstep_trans : ∀ {a b c : X},
      (∀ i, f i b + (p i a b : WithTop ℝ) ≤ f i a) →
      (∀ i, f i c + (p i b c : WithTop ℝ) ≤ f i b) →
      ∀ i, f i c + (p i a c : WithTop ℝ) ≤ f i a := by
    intro a b c hab hbc i
    calc
      f i c + (p i a c : WithTop ℝ)
        ≤ f i c + ((p i a b + p i b c : ℝ) : WithTop ℝ) := by
          gcongr; exact (hp i).triangle a b c
      _ = (f i c + (p i b c : WithTop ℝ)) + (p i a b : WithTop ℝ) := by
          rw [WithTop.coe_add, add_comm (p i a b : WithTop ℝ), add_assoc]
      _ ≤ f i b + (p i a b : WithTop ℝ) := by gcongr; exact hbc i
      _ ≤ f i a := hab i
  let S : ↥Φ → Set ↥Φ := fun x ↦ {y : ↥Φ | ∀ i, f i y.1 + (p i x.1 y.1 : WithTop ℝ) ≤ f i x.1}
  have hid : IsIdempotentMap S :=
    isIdempotentMap_iff.2 fun _ _ _ hy hz ↦ hstep_trans hy hz
  have hcl : ∀ x : ↥Φ, IsClosed (S x) := fun x ↦
    (hclosed_step x.1).preimage continuous_subtype_val
  let x₀_sub : ↥Φ := ⟨x₀, hx₀_Φ⟩
  rcases @loev_idempotent_closed ↥Φ inferInstance hΦ_closed.completeSpace_coe S hid hcl x₀_sub
    with ⟨xbar, _, hsub⟩ | ⟨u, hu, hinf_len⟩
  · refine ⟨xbar.1, xbar.2, ?_⟩
    by_contra! hpos
    obtain ⟨y, hy_ne, hy_step⟩ := hnext xbar.1 xbar.2 hpos
    let y_sub : ↥Φ := ⟨y, hstep_trans xbar.2 hy_step⟩
    have hy_eq : y_sub = xbar := Set.mem_singleton_iff.1 (hsub hy_step)
    exact hy_ne (congrArg Subtype.val hy_eq)
  · by_contra! hall_pos
    obtain ⟨r₀, hr₀⟩ := eq_coe_of_mem_effDom (Set.mem_iInter.1 hx₀ i₀)
    have htel : ∀ n : ℕ,
        f i₀ (u n).1 + ((∑ j ∈ Finset.range n, dist (u (j + 1)) (u j) : ℝ) : WithTop ℝ) ≤
          f i₀ x₀ := by
      intro n
      induction n with
      | zero =>
        have hu0 : (u 0).1 = x₀ := congrArg Subtype.val hu.head
        rw [Finset.range_zero, Finset.sum_empty, hu0]
        simp
      | succ n ih =>
        have hstep : f i₀ (u (n + 1)).1 + (p i₀ (u n).1 (u (n + 1)).1 : WithTop ℝ) ≤
            f i₀ (u n).1 := hu.step n i₀
        have hp_dist : p i₀ (u n).1 (u (n + 1)).1 = dist (u (n + 1)) (u n) := by
          rw [hi₀, Subtype.dist_eq, dist_comm]
        calc
          f i₀ (u (n + 1)).1 +
              ((∑ j ∈ Finset.range (n + 1), dist (u (j + 1)) (u j) : ℝ) : WithTop ℝ)
            = (f i₀ (u (n + 1)).1 + (p i₀ (u n).1 (u (n + 1)).1 : WithTop ℝ)) +
                ((∑ j ∈ Finset.range n, dist (u (j + 1)) (u j) : ℝ) : WithTop ℝ) := by
              rw [Finset.sum_range_succ, hp_dist, WithTop.coe_add,
                add_comm ((∑ j ∈ Finset.range n, _ : ℝ) : WithTop ℝ), add_assoc]
          _ ≤ f i₀ (u n).1 +
                ((∑ j ∈ Finset.range n, dist (u (j + 1)) (u j) : ℝ) : WithTop ℝ) := by
              gcongr
          _ ≤ f i₀ x₀ := ih
    have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, dist (u (j + 1)) (u j) ≤ r₀ := fun n ↦ by
      have hpos_n : ((0 : ℝ) : WithTop ℝ) ≤ f i₀ (u n).1 := (hall_pos (u n).1 (u n).2).le
      have hcoe : ((0 + ∑ j ∈ Finset.range n, dist (u (j + 1)) (u j) : ℝ) : WithTop ℝ) ≤
          (r₀ : WithTop ℝ) := by
        rw [WithTop.coe_add, ← hr₀]
        exact (add_le_add hpos_n le_rfl).trans (htel n)
      simpa only [zero_add, WithTop.coe_le_coe] using hcoe
    exact hinf_len (hasFiniteGLength_iff.2
      (summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le))

end FabianPreiss

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Set-valued map on `ℝ` separating $(\widehat{\ast_1})$ from $(\ast_1)$ at `x₀ = 1`:
`0 ↦ {1}`, `x ∈ (0, 1] ↦ {x / 2, 1 + x}`, and `x ∉ [0, 1] ↦ ∅`. -/
noncomputable def hatStar1ExampleMap (x : ℝ) : Set ℝ :=
  if x = 0 then {1} else if 0 < x ∧ x ≤ 1 then {x / 2, 1 + x} else ∅

theorem hatStar1ExampleMap_def (x : ℝ) :
    hatStar1ExampleMap x =
      if x = 0 then {1} else if 0 < x ∧ x ≤ 1 then {x / 2, 1 + x} else ∅ := rfl

@[simp, grind =]
theorem mem_hatStar1ExampleMap_iff {x y : ℝ} :
    y ∈ hatStar1ExampleMap x ↔
      (x = 0 ∧ y = 1) ∨ (0 < x ∧ x ≤ 1 ∧ (y = x / 2 ∨ y = 1 + x)) := by
  rw [hatStar1ExampleMap_def]
  split_ifs with h0 hIoc
  · simp [h0]
  · refine ⟨fun hy ↦ Or.inr ⟨hIoc.1, hIoc.2, by simpa using hy⟩, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨_, _, hy⟩)
    · exact absurd rfl h0
    · simpa using hy
  · refine ⟨fun hy ↦ False.elim (by simp at hy), ?_⟩
    rintro (⟨rfl, _⟩ | ⟨hx1, hx2, _⟩)
    · exact absurd rfl h0
    · exact absurd ⟨hx1, hx2⟩ hIoc

/-- `hatStar1ExampleMap` is non-stationary on `ℝ`. -/
theorem isNonStationary_hatStar1ExampleMap : IsNonStationary hatStar1ExampleMap := by
  rw [isNonStationary_iff]
  intro x hx
  rw [mem_hatStar1ExampleMap_iff] at hx
  rcases hx with ⟨rfl, h1⟩ | ⟨hx_pos, _, h0 | h1⟩ <;> linarith

/-- Every infinite `hatStar1ExampleMap`-orbit starting at `1` equals `n ↦ (1 / 2) ^ n`, because
any jump to `1 + x > 1` lands outside `domSet hatStar1ExampleMap`. -/
theorem eq_halfPow_of_isInfiniteOrbit_hatStar1ExampleMap {u : ℕ → ℝ}
    (hu : IsInfiniteOrbit hatStar1ExampleMap 1 u) (n : ℕ) :
    u n = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using hu.head
  | succ n ih =>
    have hstep1 := (mem_hatStar1ExampleMap_iff.1 (hu.step n))
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [ih] at hstep1
    rcases hstep1 with ⟨h0, _⟩ | ⟨_, _, hhalf | hjump⟩
    · linarith
    · rw [hhalf, pow_succ]
      ring
    · exfalso
      have hgt1 : 1 < u (n + 1) := by linarith
      have hstep2 := mem_hatStar1ExampleMap_iff.1 (hu.step (n + 1))
      rcases hstep2 with ⟨h0, _⟩ | ⟨_, hle1, _⟩ <;> linarith

/-- `hatStar1ExampleMap` satisfies $(\widehat{\ast_1})$ at `1` on `ℝ`. -/
theorem satisfiesHatStar1_hatStar1ExampleMap : SatisfiesHatStar1 hatStar1ExampleMap 1 := by
  rw [satisfiesHatStar1_iff]
  refine ⟨isNonStationary_hatStar1ExampleMap, fun u hu x hx y hy ↦ ?_⟩
  have hu_eq : u = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    funext (eq_halfPow_of_isInfiniteOrbit_hatStar1ExampleMap hu)
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [hu_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx0 : x = 0 := tendsto_nhds_unique hx hu_zero
  subst hx0
  have hy1 : y = 1 := by
    rcases mem_hatStar1ExampleMap_iff.1 hy with ⟨_, rfl⟩ | ⟨hlt, _, _⟩
    · rfl
    · linarith
  subst hy1
  refine ⟨id, fun k ↦ 1 + u k, strictMono_id, fun k ↦ ?_, ?_⟩
  · dsimp only [id_eq]
    rw [hu_eq, mem_hatStar1ExampleMap_iff]
    refine Or.inr ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num), Or.inr rfl⟩
  · simpa using tendsto_const_nhds.add hu_zero

/-- `hatStar1ExampleMap` does NOT satisfy $(\ast_1)$ at `1` on `ℝ`, strictly separating
$(\widehat{\ast_1})$ from $(\ast_1)`. -/
theorem not_satisfiesStar1_hatStar1ExampleMap : ¬ SatisfiesStar1 hatStar1ExampleMap 1 := by
  intro hS1
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hu : IsInfiniteOrbit hatStar1ExampleMap 1 u := by
    rw [isInfiniteOrbit_iff]
    refine ⟨by simp [u], fun i ↦ ?_⟩
    rw [mem_hatStar1ExampleMap_iff]
    refine Or.inr ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num), Or.inl ?_⟩
    dsimp [u]
    rw [pow_succ]
    ring
  have hlim : Filter.Tendsto u Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1_mem : (1 : ℝ) ∈ hatStar1ExampleMap 0 :=
    mem_hatStar1ExampleMap_iff.2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨φ, _, hyφ⟩ := (satisfiesStar1_iff.1 hS1).2 u hu 0 hlim 1 h1_mem
  have h0 := mem_hatStar1ExampleMap_iff.1 (hyφ 0)
  have hpos : (0 : ℝ) < u (φ 0) := by dsimp [u]; positivity
  have hle1 : u (φ 0) ≤ 1 := by dsimp [u]; exact pow_le_one₀ (by norm_num) (by norm_num)
  rcases h0 with ⟨hu0, _⟩ | ⟨_, _, hhalf | hjump⟩ <;> linarith

/-- Joint intended-domain witness for `loev_completeMetric` via `hatStar1ExampleMap` at `x₀ = 1`:
`hatStar1ExampleMap` satisfies $(\widehat{\ast_1})$ at `1` while failing $(\ast_1)$ at `1`, and
`loev_completeMetric` applies and is realized by the finite-length orbit `![1, 2]` ending at
`2 ∉ domSet hatStar1ExampleMap`. -/
theorem loev_completeMetric_hatStar1ExampleMap_witness :
    SatisfiesHatStar1 hatStar1ExampleMap 1 ∧
      ¬ SatisfiesStar1 hatStar1ExampleMap 1 ∧
      IsFiniteLengthOrbitEndingAt hatStar1ExampleMap 1 2 ∧
      (2 : ℝ) ∉ domSet hatStar1ExampleMap := by
  refine ⟨satisfiesHatStar1_hatStar1ExampleMap, not_satisfiesStar1_hatStar1ExampleMap, ?_, ?_⟩
  · let u : Fin 2 → ℝ := ![1, 2]
    have hu : IsFiniteOrbit hatStar1ExampleMap 1 1 u := by
      rw [isFiniteOrbit_iff]
      refine ⟨rfl, fun i ↦ ?_⟩
      fin_cases i
      change (2 : ℝ) ∈ hatStar1ExampleMap 1
      rw [mem_hatStar1ExampleMap_iff]
      exact Or.inr ⟨by norm_num, by norm_num, Or.inr (by norm_num)⟩
    simpa [u] using hu.isFiniteLengthOrbitEndingAt
  · rw [notMem_domSet_iff, Set.eq_empty_iff_forall_notMem]
    intro y hy
    rcases mem_hatStar1ExampleMap_iff.1 hy with ⟨h0, _⟩ | ⟨_, hle, _⟩ <;> linarith

private lemma lowerSemicontinuous_coe_of_continuous {Y : Type*} [TopologicalSpace Y]
    {g : Y → ℝ} (hg : Continuous g) : LowerSemicontinuous (fun y ↦ (g y : WithTop ℝ)) := by
  simpa only [zero_add] using
    LowerSemicontinuous.add_coe (f := fun _ ↦ (0 : WithTop ℝ)) lowerSemicontinuous_const hg

/-- Concrete intended-domain witness for `ekeland_completeMetric` on `(ℝ, dist)` with
`f x = |x|`, `x₀ = 1`, and `lam = 1 / 2`. -/
theorem ekeland_completeMetric_abs_witness :
    let f : ℝ → WithTop ℝ := fun x ↦ ((|x| : ℝ) : WithTop ℝ)
    LowerSemicontinuous f ∧ IsBddBelowTop f ∧ (1 : ℝ) ∈ effDom f ∧
      ∃ x_lam : ℝ, f x_lam + (((1 / 2 : ℝ) * dist x_lam 1 : ℝ) : WithTop ℝ) ≤ f 1 ∧
        ∀ x : ℝ, x ≠ x_lam →
          f x_lam < f x + (((1 / 2 : ℝ) * dist x_lam x : ℝ) : WithTop ℝ) := by
  intro f
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_coe_of_continuous continuous_abs
  have hf_bdd : IsBddBelowTop f :=
    isBddBelowTop_iff.2 ⟨0, fun x ↦ WithTop.coe_le_coe.2 (abs_nonneg x)⟩
  have hx₀ : (1 : ℝ) ∈ effDom f := mem_effDom_iff.2 WithTop.coe_ne_top
  exact ⟨hf_lsc, hf_bdd, hx₀, ekeland_completeMetric hf_lsc hf_bdd hx₀ (by norm_num)⟩

/-- Asymmetric `WithTop ℝ`-valued generalized pseudometric on `ℝ` witnessing `oettli_thera`:
`p x y = 2 * (|y| - |x|)` for `y ≤ x` and `⊤` for `x < y`. -/
noncomputable def oettliTheraExampleP (x y : ℝ) : WithTop ℝ :=
  if y ≤ x then ((2 * (|y| - |x|) : ℝ) : WithTop ℝ) else ⊤

theorem oettliTheraExampleP_def (x y : ℝ) :
    oettliTheraExampleP x y =
      if y ≤ x then ((2 * (|y| - |x|) : ℝ) : WithTop ℝ) else ⊤ := rfl

@[simp, grind =]
theorem oettliTheraExampleP_apply (x y : ℝ) :
    oettliTheraExampleP x y =
      if y ≤ x then ((2 * (|y| - |x|) : ℝ) : WithTop ℝ) else ⊤ := rfl

/-- Joint intended-domain witness for `oettli_thera` on `(ℝ, dist)` using the genuinely extended,
asymmetric generalized pseudometric `oettliTheraExampleP` at `x₀ = 1` and `Ψ = Set.Iic 0`. -/
theorem oettli_thera_witness :
    (∀ x : ℝ, oettliTheraExampleP x x = 0) ∧
      (∀ x y z : ℝ,
        oettliTheraExampleP x z ≤ oettliTheraExampleP x y + oettliTheraExampleP y z) ∧
      (∀ x : ℝ, LowerSemicontinuous (fun y ↦ oettliTheraExampleP x y)) ∧
      IsBddBelowTop (fun x ↦ oettliTheraExampleP 1 x) ∧
      oettliTheraExampleP 1 2 = ⊤ ∧
      ({z : ℝ | oettliTheraExampleP 1 z + (dist 1 z : WithTop ℝ) ≤ 0} ∩ Set.Iic 0).Nonempty := by
  have hp_diag : ∀ x : ℝ, oettliTheraExampleP x x = 0 := fun x ↦ by simp
  have hp_tri : ∀ x y z : ℝ,
      oettliTheraExampleP x z ≤ oettliTheraExampleP x y + oettliTheraExampleP y z := by
    intro x y z
    by_cases hyx : y ≤ x
    · by_cases hzy : z ≤ y
      · have hzx : z ≤ x := hzy.trans hyx
        simp only [oettliTheraExampleP_apply, hyx, hzy, hzx, ↓reduceIte, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        linarith
      · simp [oettliTheraExampleP_apply, hzy]
    · simp [oettliTheraExampleP_apply, hyx]
  have hp_lsc : ∀ x : ℝ, LowerSemicontinuous (fun y ↦ oettliTheraExampleP x y) := by
    intro x
    rw [lowerSemicontinuous_withTop_iff_isClosed_sublevel]
    intro r
    have heq : {y : ℝ | oettliTheraExampleP x y ≤ (r : WithTop ℝ)} =
        Set.Iic x ∩ {y : ℝ | 2 * (|y| - |x|) ≤ r} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, oettliTheraExampleP_apply]
      split_ifs with hyx
      · simp only [WithTop.coe_le_coe, hyx, true_and]
      · simp [hyx]
    rw [heq]
    exact isClosed_Iic.inter (isClosed_le (continuous_const.mul
      (continuous_abs.sub continuous_const)) continuous_const)
  have hp_bdd : IsBddBelowTop (fun x ↦ oettliTheraExampleP 1 x) := by
    rw [isBddBelowTop_iff]
    refine ⟨-2, fun y ↦ ?_⟩
    simp only [oettliTheraExampleP_apply]
    split_ifs with hy1
    · rw [WithTop.coe_le_coe, abs_of_pos one_pos]
      linarith [abs_nonneg y]
    · exact le_top
  have hΨ : ∀ x ∈ {z : ℝ | oettliTheraExampleP 1 z + (dist 1 z : WithTop ℝ) ≤ 0} \ Set.Iic 0,
      ∃ y : ℝ, y ≠ x ∧ oettliTheraExampleP x y + (dist x y : WithTop ℝ) ≤ 0 := by
    rintro x ⟨_, hxΨ⟩
    have hx_pos : 0 < x := not_le.1 hxΨ
    refine ⟨0, hx_pos.ne, ?_⟩
    simp only [oettliTheraExampleP_apply, hx_pos.le, ↓reduceIte, abs_zero, abs_of_pos hx_pos,
      Real.dist_eq, sub_zero]
    change ((2 * (0 - x) : ℝ) : WithTop ℝ) + (x : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  exact ⟨hp_diag, hp_tri, hp_lsc, hp_bdd, by simp, oettli_thera hp_diag hp_tri hp_lsc hp_bdd hΨ⟩

/-- Two-element family of continuous pseudometrics on `ℝ × ℝ` witnessing `fabian_preiss`:
`0 ↦ dist` and `1 ↦ (a, b) ↦ |a.1 - b.1|` (a degenerate pseudometric distinct from `dist`). -/
def fabianPreissExampleP (i : Fin 2) (a b : ℝ × ℝ) : ℝ :=
  Fin.cases (dist a b) (fun _ ↦ |a.1 - b.1|) i

theorem fabianPreissExampleP_def (i : Fin 2) (a b : ℝ × ℝ) :
    fabianPreissExampleP i a b = Fin.cases (dist a b) (fun _ ↦ |a.1 - b.1|) i := rfl

@[simp, grind =]
theorem fabianPreissExampleP_zero (a b : ℝ × ℝ) : fabianPreissExampleP 0 a b = dist a b := rfl

@[simp, grind =]
theorem fabianPreissExampleP_one (a b : ℝ × ℝ) : fabianPreissExampleP 1 a b = |a.1 - b.1| := rfl

/-- Two-element family of lower semicontinuous objectives on `ℝ × ℝ` accompanying
`fabianPreissExampleP`. -/
def fabianPreissExampleF (i : Fin 2) (q : ℝ × ℝ) : WithTop ℝ :=
  Fin.cases ((2 * (|q.1| + |q.2|) : ℝ) : WithTop ℝ) (fun _ ↦ ((|q.1| : ℝ) : WithTop ℝ)) i

theorem fabianPreissExampleF_def (i : Fin 2) (q : ℝ × ℝ) :
    fabianPreissExampleF i q =
      Fin.cases ((2 * (|q.1| + |q.2|) : ℝ) : WithTop ℝ)
        (fun _ ↦ ((|q.1| : ℝ) : WithTop ℝ)) i := rfl

@[simp, grind =]
theorem fabianPreissExampleF_zero (q : ℝ × ℝ) :
    fabianPreissExampleF 0 q = ((2 * (|q.1| + |q.2|) : ℝ) : WithTop ℝ) := rfl

@[simp, grind =]
theorem fabianPreissExampleF_one (q : ℝ × ℝ) :
    fabianPreissExampleF 1 q = ((|q.1| : ℝ) : WithTop ℝ) := rfl

/-- Joint intended-domain witness for `fabian_preiss` on `ℝ × ℝ` indexed by `I = Fin 2` with two
distinct continuous pseudometrics (`dist` and the first-coordinate pseudometric). -/
theorem fabian_preiss_witness :
    fabianPreissExampleP 0 ≠ fabianPreissExampleP 1 ∧
      (∀ i : Fin 2, IsPseudometricFn (fabianPreissExampleP i)) ∧
      (∀ i : Fin 2,
        Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ fabianPreissExampleP i q.1 q.2)) ∧
      (∀ i : Fin 2, LowerSemicontinuous (fabianPreissExampleF i)) ∧
      fabianPreissExampleP 0 = dist ∧
      ((1 : ℝ), (1 : ℝ)) ∈ (⋂ i : Fin 2, effDom (fabianPreissExampleF i)) ∧
      ∃ xbar ∈ {z : ℝ × ℝ | ∀ i : Fin 2,
          fabianPreissExampleF i z + (fabianPreissExampleP i (1, 1) z : WithTop ℝ) ≤
            fabianPreissExampleF i (1, 1)},
        fabianPreissExampleF 0 xbar ≤ 0 := by
  have hdistinct : fabianPreissExampleP 0 ≠ fabianPreissExampleP 1 := fun heq ↦ by
    have hval := congrFun (congrFun heq (0, 0)) (0, 1)
    simp [Prod.dist_eq, Real.dist_eq] at hval
  have hp : ∀ i : Fin 2, IsPseudometricFn (fabianPreissExampleP i) :=
    Fin.forall_fin_two.2 ⟨isPseudometricFn_dist, isPseudometricFn_iff.2
      ⟨fun x ↦ by simp, fun x y ↦ abs_sub_comm x.1 y.1, fun x y z ↦ abs_sub_le x.1 y.1 z.1⟩⟩
  have hp_cont : ∀ i : Fin 2,
      Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ fabianPreissExampleP i q.1 q.2) :=
    Fin.forall_fin_two.2 ⟨continuous_dist,
      ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).abs⟩
  have hf_lsc : ∀ i : Fin 2, LowerSemicontinuous (fabianPreissExampleF i) :=
    Fin.forall_fin_two.2
      ⟨lowerSemicontinuous_coe_of_continuous
        (continuous_const.mul (continuous_fst.abs.add continuous_snd.abs)),
      lowerSemicontinuous_coe_of_continuous continuous_fst.abs⟩
  have hi₀ : fabianPreissExampleP 0 = dist := rfl
  have hx₀ : ((1 : ℝ), (1 : ℝ)) ∈ ⋂ i : Fin 2, effDom (fabianPreissExampleF i) :=
    Set.mem_iInter.2 (Fin.forall_fin_two.2
      ⟨mem_effDom_iff.2 WithTop.coe_ne_top, mem_effDom_iff.2 WithTop.coe_ne_top⟩)
  have hnext : ∀ x ∈ {z : ℝ × ℝ | ∀ i : Fin 2,
        fabianPreissExampleF i z + (fabianPreissExampleP i (1, 1) z : WithTop ℝ) ≤
          fabianPreissExampleF i (1, 1)},
      (0 : WithTop ℝ) < fabianPreissExampleF 0 x →
        ∃ y : ℝ × ℝ, y ≠ x ∧ ∀ i : Fin 2,
          fabianPreissExampleF i y + (fabianPreissExampleP i x y : WithTop ℝ) ≤
            fabianPreissExampleF i x := by
    intro x _ hx_pos
    rw [fabianPreissExampleF_zero, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx_pos
    have hx_ne : ((0 : ℝ), (0 : ℝ)) ≠ x := fun h0 ↦ by rw [← h0] at hx_pos; norm_num at hx_pos
    refine ⟨(0, 0), hx_ne, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · simp only [fabianPreissExampleF_zero, fabianPreissExampleP_zero]
      rw [← WithTop.coe_add, WithTop.coe_le_coe, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [abs_zero, add_zero, mul_zero, zero_add, sub_zero]
      exact max_le (by linarith [abs_nonneg x.1, abs_nonneg x.2])
        (by linarith [abs_nonneg x.1, abs_nonneg x.2])
    · simp only [fabianPreissExampleF_one, fabianPreissExampleP_one]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      simp only [abs_zero, zero_add, sub_zero, le_rfl]
  exact ⟨hdistinct, hp, hp_cont, hf_lsc, hi₀, hx₀,
    fabian_preiss hp hp_cont hf_lsc hi₀ hx₀ hnext⟩

end Witnesses

end Papers.arxiv_2407_07189
