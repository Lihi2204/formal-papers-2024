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
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Sequences
import Papers.arxiv_2407_07189.SemicompleteLoev

/-!
# Converse Characterizations of $\Sigma_g$-Semicompleteness (Section 3)

This module formalizes, under standard Lean axioms, the converse characterizations and full
equivalences for $\Sigma_g$-semicompleteness in Section 3 (`\label{sec:semicomplete}`) of
M. Ivanov, D. Kamburova, and N. Zlateva, *On Long Orbit Empty Value (LOEV) principle*
(`arXiv:2407.07189`):

- **Discrete-range characterization for injective sequences**:
  `isDiscreteSet_range_iff_of_injective` and closedness of subsets
  `IsDiscreteSet.isClosed_subset`.
- **Failure of $\Sigma_g$-semicompleteness witness construction**:
  `exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete`, extracting an injective
  $\Sigma_g$-Cauchy sequence `x` with discrete range and a strictly positive, proper, lower
  semicontinuous, bounded-below extended-real tail function `f : X → WithTop ℝ` satisfying
  `effDom f = Set.range x`, `realInf f = 0`, and
  `f (x (n + 1)) + (g (x (n + 1)) (x n) : WithTop ℝ) = f (x n)`.
- **Discrete shift map**: `discreteShiftMap`, its API lemmas, non-stationarity, property $(\ast)$
  (and hence $(\ast_2)$ at `x 0`), nonemptiness, and uniqueness of infinite orbits from `x 0`.
- **Converse theorems and full equivalences characterizing $\Sigma_g$-semicompleteness**:
  `isSigmaSemicomplete_of_loev`, `isSigmaSemicomplete_of_caristi` (with
  `isSigmaSemicomplete_of_caristi'`), `isSigmaSemicomplete_of_takahashi`,
  `isSigmaSemicomplete_of_ekeland`, and the four two-sided equivalences
  `isSigmaSemicomplete_iff_loev`, `isSigmaSemicomplete_iff_caristi`,
  `isSigmaSemicomplete_iff_takahashi`, and `isSigmaSemicomplete_iff_ekeland`.
- **Intended-domain witness**: `unitOpenIntervalSeq` on `Set.Ioo (0 : ℝ) 1` with `dist`,
  proving `IsPremetricFn`, `¬ IsSigmaSemicomplete`, and instantiating
  `exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete`.

## Main declarations

- `Papers.«arxiv-2407.07189».isDiscreteSet_range_iff_of_injective`
- `Papers.«arxiv-2407.07189».IsDiscreteSet.isClosed_subset`
- `Papers.«arxiv-2407.07189».exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete`
- `Papers.«arxiv-2407.07189».discreteShiftMap`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_of_notMem`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_apply_seq`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_nonempty`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_isNonStationary`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_satisfiesStar`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_satisfiesStar2`,
  `Papers.«arxiv-2407.07189».discreteShiftMap_infiniteOrbit_eq`
- `Papers.«arxiv-2407.07189».isSigmaSemicomplete_of_loev`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_of_caristi`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_of_caristi'`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_of_takahashi`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_of_ekeland`
- `Papers.«arxiv-2407.07189».isSigmaSemicomplete_iff_loev`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_iff_caristi`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_iff_takahashi`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_iff_ekeland`
- `Papers.«arxiv-2407.07189».unitOpenIntervalSeq`,
  `Papers.«arxiv-2407.07189».isSigmaCauchy_unitOpenIntervalSeq`,
  `Papers.«arxiv-2407.07189».isPremetricFn_dist_unitOpenInterval`,
  `Papers.«arxiv-2407.07189».not_isSigmaSemicomplete_dist_unitOpenInterval`,
  `Papers.«arxiv-2407.07189».nonSemicomplete_unitOpenInterval_witness`

## Source correspondence

- `LOEV-arxive.tex`, Section 2 (line 247) and Section 3 (line 398):
  `isDiscreteSet_range_iff_of_injective`.
- `LOEV-arxive.tex`, Section 3, Lemma 3.4 (`\label{rem:1}`, `\label{eq:f-g-M-rel}`,
  `\label{eq:f}`, lines 358–417):
  `exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete`.
- `LOEV-arxive.tex`, Section 3, `\eqref{eq:S-M-def}` (lines 420–428): `discreteShiftMap` and
  its orbit/continuity properties.
- `LOEV-arxive.tex`, Section 3, Theorem 3.3 (`\label{LOEV inverse}`, lines 347–356, 419–436):
  `isSigmaSemicomplete_of_loev`, `isSigmaSemicomplete_iff_loev`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.6 (`\label{Caristi inverse}`, lines 435, 468–475):
  `isSigmaSemicomplete_of_caristi`, `isSigmaSemicomplete_of_caristi'`,
  `isSigmaSemicomplete_iff_caristi`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.8 (`\label{Takahashi invers}`, lines 435, 503–508):
  `isSigmaSemicomplete_of_takahashi`, `isSigmaSemicomplete_iff_takahashi`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.10 (`\label{Ekeland invers}`, lines 48, 67, 435,
  539–552): `isSigmaSemicomplete_of_ekeland`, `isSigmaSemicomplete_iff_ekeland`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2407_07189

/-! ### Discrete-Range Characterization and Closed Subsets -/

section DiscreteRange

/-- In a first countable `T₁` space, the range of an injective sequence `u : ℕ → X` is a discrete
set if and only if `u` has no convergent subsequence. -/
theorem isDiscreteSet_range_iff_of_injective {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T1Space X] {u : ℕ → X} (hu_inj : Function.Injective u) :
    IsDiscreteSet (Set.range u) ↔
      ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X,
        Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) := by
  refine ⟨fun hdisc ⟨φ, hφ_mono, x, hx_lim⟩ ↦ ?_,
    isDiscreteSet_range_of_not_exists_convergent_subseq⟩
  have hx_mem : x ∈ Set.range u := hdisc.isClosed.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun k ↦ Set.mem_range_self (φ k))
  obtain ⟨m, hm⟩ := hx_mem
  obtain ⟨U, hU, hUM⟩ := hdisc.exists_isOpen_inter_eq_singleton ⟨m, hm⟩
  have hxU : x ∈ U := by
    have : x ∈ ({x} : Set X) := rfl
    rw [← hUM] at this
    exact this.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx_lim (hU.mem_nhds hxU))
  have h_eq : ∀ k ≥ N, φ k = m := fun k hk ↦ by
    have hk_mem : u (φ k) ∈ U ∩ Set.range u := ⟨hN k hk, Set.mem_range_self (φ k)⟩
    rw [hUM, Set.mem_singleton_iff, ← hm] at hk_mem
    exact hu_inj hk_mem
  have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  rw [h_eq N le_rfl, h_eq (N + 1) (Nat.le_succ N)] at hlt
  exact Nat.lt_irrefl m hlt

/-- Every subset of a discrete set in a topological space is closed. -/
theorem IsDiscreteSet.isClosed_subset {X : Type*} [TopologicalSpace X] {M S : Set X}
    (hM : IsDiscreteSet M) (hSM : S ⊆ M) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hyM : y ∈ M := (hM.isClosed.closure_subset_iff.2 hSM) hy
  obtain ⟨U, hU, hUM⟩ := hM.exists_isOpen_inter_eq_singleton hyM
  have hyU : y ∈ U := by
    have : y ∈ ({y} : Set X) := rfl
    rw [← hUM] at this
    exact this.1
  obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.1 hy U hU hyU
  have hzy : z = y := by
    have hzM : z ∈ U ∩ M := ⟨hzU, hSM hzS⟩
    rwa [hUM, Set.mem_singleton_iff] at hzM
  exact hzy ▸ hzS

end DiscreteRange

/-! ### Discrete $\Sigma_g$-Cauchy and Lower Semicontinuous Witness -/

section NonSemicompleteLemma

/-- If a first countable premetric space `(X, g)` is not $\Sigma_g$-semicomplete, then there
exist an injective $\Sigma_g$-Cauchy sequence `x : ℕ → X` with discrete range and a strictly
positive, proper, lower semicontinuous, bounded-below function `f : X → WithTop ℝ` with
`effDom f = Set.range x`, `realInf f = 0`, and
`f (x (n + 1)) + (g (x (n + 1)) (x n) : WithTop ℝ) = f (x n)` for all `n`. -/
theorem exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → X → ℝ} (hg : IsPremetricFn g) (hnot : ¬ IsSigmaSemicomplete g) :
    ∃ (x : ℕ → X) (f : X → WithTop ℝ),
      Function.Injective x ∧
      IsDiscreteSet (Set.range x) ∧
      IsSigmaCauchy g x ∧
      IsProper f ∧
      LowerSemicontinuous f ∧
      IsBddBelowTop f ∧
      realInf f = 0 ∧
      effDom f = Set.range x ∧
      (∀ y : X, (0 : WithTop ℝ) < f y) ∧
      (∀ n : ℕ, f (x (n + 1)) + (g (x (n + 1)) (x n) : WithTop ℝ) = f (x n)) := by
  classical
  have := hg.t2Space
  rw [isSigmaSemicomplete_iff] at hnot
  push Not at hnot
  obtain ⟨z, hz_cauchy, hz_no_sub⟩ := hnot
  have hbound : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, z k ≠ z n := by
    intro n
    by_contra! hfreq
    obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hfreq)
    have hconst : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds (z n)) :=
      tendsto_const_nhds.congr fun j ↦ (hφ_eq j).symm
    exact hz_no_sub φ hφ_mono (z n) hconst
  let bound : ℕ → ℕ := fun n ↦ Classical.choose (hbound n)
  have hbound_spec : ∀ n k, bound n ≤ k → z k ≠ z n :=
    fun n ↦ Classical.choose_spec (hbound n)
  let σSet : ℕ → Finset ℕ := fun n ↦ (Finset.range (bound n + n + 1)).filter (fun k ↦ z k = z n)
  have hσ_ne : ∀ n, (σSet n).Nonempty := fun n ↦ by
    refine ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), rfl⟩⟩
  let σ : ℕ → ℕ := fun n ↦ (σSet n).max' (hσ_ne n)
  have hσ_le : ∀ n, n ≤ σ n := fun n ↦
    Finset.le_max' (σSet n) n (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), rfl⟩)
  have hσ_eq : ∀ n, z (σ n) = z n := fun n ↦
    (Finset.mem_filter.1 (Finset.max'_mem (σSet n) (hσ_ne n))).2
  have hσ_gt : ∀ n k, σ n < k → z k ≠ z n := fun n k hk hzk ↦ by
    by_cases hlt : k < bound n + n + 1
    · have hk_mem : k ∈ σSet n := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hzk⟩
      exact absurd (Finset.le_max' (σSet n) k hk_mem) (not_le_of_gt hk)
    · exact hbound_spec n k (by omega) hzk
  let k : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ σ prev + 1)
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n ↦ by
    change k n < σ (k n) + 1
    have := hσ_le (k n)
    omega
  have hσk_mono : StrictMono (fun n ↦ σ (k n)) := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 : σ (k n) < k (n + 1) := by change σ (k n) < σ (k n) + 1; omega
    exact lt_of_lt_of_le h1 (hσ_le (k (n + 1)))
  let x : ℕ → X := fun n ↦ z (k n)
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : σ (k i) < k j := by
        have hsucc : k (i + 1) ≤ k j := hk_mono.monotone (Nat.succ_le_of_lt hlt)
        have hstep : k (i + 1) = σ (k i) + 1 := rfl
        omega
      exact hσ_gt (k i) (k j) h1 hij.symm
    · have h1 : σ (k j) < k i := by
        have hsucc : k (j + 1) ≤ k i := hk_mono.monotone (Nat.succ_le_of_lt hgt)
        have hstep : k (j + 1) = σ (k j) + 1 := rfl
        omega
      exact hσ_gt (k j) (k i) h1 hij
  have hx_no_sub : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l : X,
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds l) := by
    rintro ⟨φ, hφ_mono, l, hl⟩
    exact hz_no_sub (k ∘ φ) (hk_mono.comp hφ_mono) l hl
  have hx_disc : IsDiscreteSet (Set.range x) :=
    isDiscreteSet_range_of_not_exists_convergent_subseq hx_no_sub
  have hx_summable : Summable (fun n ↦ g (x (n + 1)) (x n)) := by
    have heq : (fun n ↦ g (x (n + 1)) (x n)) = fun n ↦ g (z (σ (k n) + 1)) (z (σ (k n))) := by
      ext n
      have h1 : x n = z (σ (k n)) := (hσ_eq (k n)).symm
      have h2 : x (n + 1) = z (σ (k n) + 1) := rfl
      rw [h1, h2]
    rw [heq]
    exact hz_cauchy.hasFiniteGLength.summable.comp_injective hσk_mono.injective
  let r : ℕ → ℝ := fun n ↦ ∑' j : ℕ, g (x (n + j + 1)) (x (n + j))
  have hr_summable : ∀ n : ℕ, Summable (fun j : ℕ ↦ g (x (n + j + 1)) (x (n + j))) := fun n ↦ by
    have := (summable_nat_add_iff n).2 hx_summable
    refine this.congr fun j ↦ ?_
    congr 1 <;> [ring_nf; ring_nf]
  have hr_step : ∀ n : ℕ, r (n + 1) + g (x (n + 1)) (x n) = r n := fun n ↦ by
    dsimp [r]
    rw [(hr_summable n).tsum_eq_zero_add]
    have hshift : (fun j ↦ g (x (n + (j + 1) + 1)) (x (n + (j + 1)))) =
        fun j ↦ g (x (n + 1 + j + 1)) (x (n + 1 + j)) := by
      ext j
      congr 1 <;> [ring_nf; ring_nf]
    simp only [Nat.add_zero, hshift]
    ring
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hne : x (n + 1) ≠ x n := hx_inj.ne (Nat.succ_ne_self n)
    have hpos : 0 < g (x (n + 1)) (x n) := hg.pos_of_ne hne
    have hnn : 0 ≤ r (n + 1) := tsum_nonneg fun j ↦ hg.nonneg _ _
    linarith [hr_step n]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have hsum_tail : ∀ n : ℕ,
        r n = (∑' i, g (x (i + 1)) (x i)) - ∑ i ∈ Finset.range n, g (x (i + 1)) (x i) := by
      intro n
      have hsplit := hx_summable.sum_add_tsum_nat_add n
      have heq_tail : (∑' j : ℕ, g (x (j + n + 1)) (x (j + n))) = r n := by
        dsimp [r]
        congr 1
        ext j
        congr 1 <;> [ring_nf; ring_nf]
      rw [heq_tail] at hsplit
      linarith
    have h_partial : Filter.Tendsto
        (fun n ↦ ∑ i ∈ Finset.range n, g (x (i + 1)) (x i)) Filter.atTop
        (nhds (∑' i, g (x (i + 1)) (x i))) := hx_summable.hasSum.tendsto_sum_nat
    have hlim := (tendsto_const_nhds (x := ∑' i, g (x (i + 1)) (x i))).sub h_partial
    simp only [sub_self] at hlim
    exact hlim.congr fun n ↦ (hsum_tail n).symm
  let f : X → WithTop ℝ := fun y ↦
    if hy : y ∈ Set.range x then (r (Classical.choose (Set.mem_range.1 hy)) : WithTop ℝ) else ⊤
  have hf_seq : ∀ n : ℕ, f (x n) = (r n : WithTop ℝ) := fun n ↦ by
    have hmem : x n ∈ Set.range x := Set.mem_range_self n
    dsimp [f]
    split_ifs
    rw [hx_inj (Classical.choose_spec (Set.mem_range.1 hmem))]
  have hf_notMem : ∀ {y : X}, y ∉ Set.range x → f y = ⊤ := fun {y} hy ↦ by
    dsimp [f]
    split_ifs
    rfl
  have hf_dom : effDom f = Set.range x := by
    ext y
    rw [mem_effDom_iff]
    by_cases hy : y ∈ Set.range x
    · obtain ⟨n, rfl⟩ := hy
      simp [hf_seq n]
    · simp [hf_notMem hy, hy]
  have hf_prop : IsProper f := ⟨x 0, by rw [hf_dom]; exact Set.mem_range_self 0⟩
  have hf_pos : ∀ y : X, (0 : WithTop ℝ) < f y := fun y ↦ by
    by_cases hy : y ∈ Set.range x
    · obtain ⟨n, rfl⟩ := hy
      rw [hf_seq n]
      exact WithTop.coe_lt_coe.2 (hr_pos n)
    · rw [hf_notMem hy]
      exact WithTop.coe_lt_top 0
  have hf_bdd : IsBddBelowTop f := ⟨0, fun y ↦ (hf_pos y).le⟩
  have hf_inf : realInf f = 0 := by
    have h0_le : 0 ≤ realInf f := le_realInf hf_prop fun y ↦ (hf_pos y).le
    have h_le0 : realInf f ≤ 0 := by
      by_contra! hpos
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hr_tendsto (Iio_mem_nhds hpos))
      have hle : realInf f ≤ r N := realInf_le_of_eq hf_bdd (hf_seq N)
      exact not_lt_of_ge hle (hN N le_rfl)
    exact le_antisymm h_le0 h0_le
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_withTop_iff_isClosed_sublevel]
    intro c
    refine hx_disc.isClosed_subset fun y hy ↦ ?_
    have hne : f y ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hy
    rwa [← hf_dom, mem_effDom_iff]
  have hf_rel : ∀ n : ℕ, f (x (n + 1)) + (g (x (n + 1)) (x n) : WithTop ℝ) = f (x n) := by
    intro n
    rw [hf_seq (n + 1), hf_seq n, ← WithTop.coe_add, hr_step n]
  exact ⟨x, f, hx_inj, hx_disc, hx_summable, hf_prop, hf_lsc, hf_bdd, hf_inf, hf_dom, hf_pos,
    hf_rel⟩

end NonSemicompleteLemma

/-! ### Discrete Shift Map and Orbit Properties -/

section ShiftMap

/-- Discrete shift map associated to a sequence `x : ℕ → X`: sends `x n` to `{x (n + 1)}`
(when `x` is injective) and any point outside `Set.range x` to `Set.range x`. -/
noncomputable def discreteShiftMap {X : Type*} (x : ℕ → X) (z : X) : Set X := by
  classical
  exact if hz : z ∈ Set.range x then {x (Classical.choose (Set.mem_range.1 hz) + 1)}
    else Set.range x

theorem discreteShiftMap_def {X : Type*} (x : ℕ → X) (z : X) :
    discreteShiftMap x z = by
      classical
      exact if hz : z ∈ Set.range x then {x (Classical.choose (Set.mem_range.1 hz) + 1)}
        else Set.range x := rfl

@[simp, grind =]
theorem discreteShiftMap_of_notMem {X : Type*} {x : ℕ → X} {z : X} (hz : z ∉ Set.range x) :
    discreteShiftMap x z = Set.range x := by
  classical
  rw [discreteShiftMap_def]
  split_ifs
  rfl

theorem discreteShiftMap_apply_seq {X : Type*} {x : ℕ → X} (hx : Function.Injective x)
    (n : ℕ) : discreteShiftMap x (x n) = {x (n + 1)} := by
  classical
  have hz : x n ∈ Set.range x := Set.mem_range_self n
  rw [discreteShiftMap_def]
  split_ifs
  rw [hx (Classical.choose_spec (Set.mem_range.1 hz))]

/-- Every value of `discreteShiftMap x` is nonempty. -/
theorem discreteShiftMap_nonempty {X : Type*} (x : ℕ → X) (z : X) :
    (discreteShiftMap x z).Nonempty := by
  classical
  rw [discreteShiftMap_def]
  split_ifs
  · exact Set.singleton_nonempty _
  · exact ⟨x 0, Set.mem_range_self 0⟩

/-- Every value of `discreteShiftMap x` is non-empty as an inequality `≠ ∅`. -/
theorem discreteShiftMap_ne_empty {X : Type*} (x : ℕ → X) (z : X) :
    discreteShiftMap x z ≠ ∅ :=
  (discreteShiftMap_nonempty x z).ne_empty

/-- For an injective sequence `x`, `discreteShiftMap x` is non-stationary. -/
theorem discreteShiftMap_isNonStationary {X : Type*} {x : ℕ → X}
    (hx : Function.Injective x) : IsNonStationary (discreteShiftMap x) := by
  rw [isNonStationary_iff]
  intro z hz
  by_cases hmem : z ∈ Set.range x
  · obtain ⟨n, rfl⟩ := hmem
    rw [discreteShiftMap_apply_seq hx n, Set.mem_singleton_iff] at hz
    exact absurd (hx hz) (Nat.ne_of_lt (Nat.lt_succ_self n))
  · rw [discreteShiftMap_of_notMem hmem] at hz
    exact hmem hz

/-- When `x` is injective and `Set.range x` is discrete, `discreteShiftMap x` satisfies
$(\ast)$. -/
theorem discreteShiftMap_satisfiesStar {X : Type*} [TopologicalSpace X] {x : ℕ → X}
    (hx_inj : Function.Injective x) (hx_disc : IsDiscreteSet (Set.range x)) :
    SatisfiesStar (discreteShiftMap x) := by
  rw [satisfiesStar_iff]
  refine ⟨discreteShiftMap_isNonStationary hx_inj, fun y z hz u hu ↦ ?_⟩
  by_cases hy : y ∈ Set.range x
  · obtain ⟨k, rfl⟩ := hy
    rw [discreteShiftMap_apply_seq hx_inj k, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨U, hU, hUM⟩ := hx_disc.exists_isOpen_inter_eq_singleton (Set.mem_range_self k)
    have hxkU : x k ∈ U := by
      have : x k ∈ ({x k} : Set X) := rfl
      rw [← hUM] at this
      exact this.1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu (hU.mem_nhds hxkU))
    refine ⟨fun j ↦ j + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun j ↦ ?_⟩
    have huU : u (j + N) ∈ U := hN (j + N) (Nat.le_add_left N j)
    by_cases hum : u (j + N) ∈ Set.range x
    · have heq : u (j + N) = x k := by
        have hmem : u (j + N) ∈ U ∩ Set.range x := ⟨huU, hum⟩
        rwa [hUM, Set.mem_singleton_iff] at hmem
      rw [heq, discreteShiftMap_apply_seq hx_inj k]
      exact Set.mem_singleton _
    · rw [discreteShiftMap_of_notMem hum]
      exact Set.mem_range_self (k + 1)
  · rw [discreteShiftMap_of_notMem hy] at hz
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu (hx_disc.isClosed.isOpen_compl.mem_nhds hy))
    refine ⟨fun j ↦ j + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun j ↦ ?_⟩
    rw [discreteShiftMap_of_notMem (hN (j + N) (Nat.le_add_left N j))]
    exact hz

/-- When `x` is injective and `Set.range x` is discrete, `discreteShiftMap x` satisfies
$(\ast_2)$ at `x 0`. -/
theorem discreteShiftMap_satisfiesStar2 {X : Type*} [TopologicalSpace X] {x : ℕ → X}
    (hx_inj : Function.Injective x) (hx_disc : IsDiscreteSet (Set.range x)) :
    SatisfiesStar2 (discreteShiftMap x) (x 0) :=
  (discreteShiftMap_satisfiesStar hx_inj hx_disc).satisfiesStar2 (x 0)

/-- For an injective sequence `x`, `x` itself is the unique infinite `discreteShiftMap x`-orbit
starting at `x 0`. -/
theorem discreteShiftMap_infiniteOrbit_eq {X : Type*} {x : ℕ → X}
    (hx_inj : Function.Injective x) {u : ℕ → X}
    (hu : IsInfiniteOrbit (discreteShiftMap x) (x 0) u) : ∀ n : ℕ, u n = x n := by
  intro n
  induction n with
  | zero => exact hu.head
  | succ n ih =>
    have hstep : u (n + 1) ∈ discreteShiftMap x (x n) := ih ▸ hu.step n
    rwa [discreteShiftMap_apply_seq hx_inj n, Set.mem_singleton_iff] at hstep

end ShiftMap

/-! ### Four Converse Theorems Characterizing $\Sigma_g$-Semicompleteness -/

section Converses

/-- Converse of the premetric LOEV principle: if in a first countable premetric space `(X, g)`
every set-valued map `S` satisfying $(\ast_2)$ at `x₀` either admits an infinite `S`-orbit
starting at `x₀` of infinite `g`-length or takes an empty value, then `(X, g)` is
$\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_of_loev {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hloev : ∀ (x₀ : X) (S : X → Set X), SatisfiesStar2 S x₀ →
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ HasFiniteGLength g u) ∨
        (∃ x : X, S x = ∅)) :
    IsSigmaSemicomplete g := by
  by_contra hnot
  obtain ⟨x, _, hx_inj, hx_disc, hx_cauchy, -⟩ :=
    exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete hg hnot
  rcases hloev (x 0) (discreteShiftMap x) (discreteShiftMap_satisfiesStar2 hx_inj hx_disc) with
    ⟨u, hu_orb, hu_inf⟩ | ⟨z, hz_empty⟩
  · have hueq : u = x := funext (discreteShiftMap_infiniteOrbit_eq hx_inj hu_orb)
    exact hu_inf (hueq ▸ hx_cauchy.hasFiniteGLength)
  · exact discreteShiftMap_ne_empty x z hz_empty

/-- Converse of Caristi's fixed-point theorem on first countable premetric spaces: if every
nonempty-valued set-valued map `T` satisfying the Caristi condition with a proper, lower
semicontinuous, bounded-below function `f : X → WithTop ℝ` has a fixed point, then `(X, g)` is
$\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_of_caristi {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hCar : ∀ (T : X → Set X) (f : X → WithTop ℝ), (∀ x, (T x).Nonempty) →
      IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
      (∀ x : X, ∃ y ∈ T x, f y + (g y x : WithTop ℝ) ≤ f x) →
      ∃ xbar : X, xbar ∈ T xbar) :
    IsSigmaSemicomplete g := by
  by_contra hnot
  obtain ⟨x, f, hx_inj, _, _, hf_prop, hf_lsc, hf_bdd, _, hf_dom, _, hf_rel⟩ :=
    exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete hg hnot
  have hcond : ∀ z : X, ∃ y ∈ discreteShiftMap x z, f y + (g y z : WithTop ℝ) ≤ f z := by
    intro z
    by_cases hz : z ∈ Set.range x
    · obtain ⟨n, rfl⟩ := hz
      refine ⟨x (n + 1), ?_, (hf_rel n).le⟩
      rw [discreteShiftMap_apply_seq hx_inj n]
      exact Set.mem_singleton _
    · have hz_top : f z = ⊤ := by
        by_contra hne
        exact hz (hf_dom ▸ (mem_effDom_iff.2 hne))
      refine ⟨x 0, ?_, hz_top ▸ le_top⟩
      rw [discreteShiftMap_of_notMem hz]
      exact Set.mem_range_self 0
  obtain ⟨xbar, hxbar⟩ :=
    hCar (discreteShiftMap x) f (discreteShiftMap_nonempty x) hf_prop hf_lsc hf_bdd hcond
  exact discreteShiftMap_isNonStationary hx_inj xbar hxbar

/-- Unconditional-domain variant of the Caristi converse: dropping the explicit
`∀ x, (T x).Nonempty` premise, which follows automatically from `∀ x, ∃ y ∈ T x, ...`. -/
theorem isSigmaSemicomplete_of_caristi' {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hCar : ∀ (T : X → Set X) (f : X → WithTop ℝ),
      IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
      (∀ x : X, ∃ y ∈ T x, f y + (g y x : WithTop ℝ) ≤ f x) →
      ∃ xbar : X, xbar ∈ T xbar) :
    IsSigmaSemicomplete g :=
  isSigmaSemicomplete_of_caristi hg fun T f _ hp hl hb hc ↦ hCar T f hp hl hb hc

/-- Converse of Takahashi's minimization theorem on first countable premetric spaces: if every
proper, lower semicontinuous, bounded-below function `f : X → WithTop ℝ` satisfying the
Takahashi descent condition attains its infimum `realInf f`, then `(X, g)` is
$\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_of_takahashi {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hTak : ∀ f : X → WithTop ℝ, IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
      (∀ x : X, (realInf f : WithTop ℝ) < f x →
        ∃ y : X, y ≠ x ∧ f y + (g y x : WithTop ℝ) ≤ f x) →
      ∃ v : X, f v = (realInf f : WithTop ℝ)) :
    IsSigmaSemicomplete g := by
  by_contra hnot
  obtain ⟨x, f, hx_inj, _, _, hf_prop, hf_lsc, hf_bdd, hf_inf, hf_dom, hf_pos, hf_rel⟩ :=
    exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete hg hnot
  have hcond : ∀ z : X, (realInf f : WithTop ℝ) < f z →
      ∃ y : X, y ≠ z ∧ f y + (g y z : WithTop ℝ) ≤ f z := by
    intro z _
    by_cases hz : z ∈ Set.range x
    · obtain ⟨n, rfl⟩ := hz
      exact ⟨x (n + 1), hx_inj.ne (Nat.succ_ne_self n), (hf_rel n).le⟩
    · have hne : x 0 ≠ z := fun h ↦ hz (h ▸ Set.mem_range_self 0)
      have hz_top : f z = ⊤ := by
        by_contra hne_top
        exact hz (hf_dom ▸ (mem_effDom_iff.2 hne_top))
      exact ⟨x 0, hne, hz_top ▸ le_top⟩
  obtain ⟨v, hv⟩ := hTak f hf_prop hf_lsc hf_bdd hcond
  have hv_pos := hf_pos v
  rw [hv, hf_inf, WithTop.coe_zero] at hv_pos
  exact lt_irrefl (0 : WithTop ℝ) hv_pos

/-- Converse of Ekeland's variational principle on first countable premetric spaces: if for every
`ε > 0` and every proper, lower semicontinuous, bounded-below function `f : X → WithTop ℝ` there
exists `v ∈ X` satisfying `f v ≤ f x + (ε * g x v : WithTop ℝ)` for all `x`, then `(X, g)` is
$\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_of_ekeland {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hEk : ∀ (ε : ℝ), 0 < ε → ∀ f : X → WithTop ℝ,
      IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
      ∃ v : X, ∀ x : X, f v ≤ f x + ((ε * g x v : ℝ) : WithTop ℝ)) :
    IsSigmaSemicomplete g := by
  by_contra hnot
  obtain ⟨x, f, hx_inj, _, _, hf_prop, hf_lsc, hf_bdd, _, hf_dom, _, hf_rel⟩ :=
    exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete hg hnot
  obtain ⟨v, hv⟩ := hEk (1 / 2) (by norm_num) f hf_prop hf_lsc hf_bdd
  have hv_dom : v ∈ effDom f := by
    have hx0_dom : x 0 ∈ effDom f := hf_dom ▸ Set.mem_range_self 0
    obtain ⟨r₀, hr₀⟩ := eq_coe_of_mem_effDom hx0_dom
    have hle := hv (x 0)
    rw [hr₀, ← WithTop.coe_add] at hle
    exact mem_effDom_iff.2 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [hf_dom] at hv_dom
  obtain ⟨n, rfl⟩ := hv_dom
  have hle := hv (x (n + 1))
  rw [← hf_rel n] at hle
  have hx1_dom : x (n + 1) ∈ effDom f := hf_dom ▸ Set.mem_range_self (n + 1)
  obtain ⟨r₁, hr₁⟩ := eq_coe_of_mem_effDom hx1_dom
  rw [hr₁, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  have hnn : 0 ≤ g (x (n + 1)) (x n) := hg.nonneg _ _
  have hzero : g (x (n + 1)) (x n) = 0 := by linarith
  exact hx_inj.ne (Nat.succ_ne_self n) (hg.eq_of_eq_zero hzero)

end Converses

/-! ### Full Two-Sided Characterizations of $\Sigma_g$-Semicompleteness -/

section Equivalences

/-- In a first countable premetric space `(X, g)`, $\Sigma_g$-semicompleteness is equivalent to
validity of the premetric LOEV dichotomy under property $(\ast_2)$. -/
theorem isSigmaSemicomplete_iff_loev {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g) :
    IsSigmaSemicomplete g ↔
      ∀ (x₀ : X) (S : X → Set X), SatisfiesStar2 S x₀ →
        (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ HasFiniteGLength g u) ∨
          (∃ x : X, S x = ∅) := by
  refine ⟨fun hsc x₀ S hS ↦ ?_, isSigmaSemicomplete_of_loev hg⟩
  rcases loev_semicomplete hg hsc hS with
    hinf | (⟨_, u, _, hcl⟩ | ⟨u, _, _, hcl⟩)
  · exact Or.inl hinf
  · obtain ⟨x, _, hx_ndom⟩ := Set.not_subset.1 hcl
    exact Or.inr ⟨x, notMem_domSet_iff.1 hx_ndom⟩
  · obtain ⟨x, _, hx_ndom⟩ := Set.not_subset.1 hcl
    exact Or.inr ⟨x, notMem_domSet_iff.1 hx_ndom⟩

/-- In a first countable premetric space `(X, g)`, $\Sigma_g$-semicompleteness is equivalent to
validity of Caristi's fixed-point theorem for proper, lower semicontinuous, bounded-below
extended-real functions. -/
theorem isSigmaSemicomplete_iff_caristi {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g) :
    IsSigmaSemicomplete g ↔
      ∀ (T : X → Set X) (f : X → WithTop ℝ), (∀ x, (T x).Nonempty) →
        IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
        (∀ x : X, ∃ y ∈ T x, f y + (g y x : WithTop ℝ) ≤ f x) →
        ∃ xbar : X, xbar ∈ T xbar :=
  ⟨fun hsc _ _ _ hp hl hb hc ↦ caristi_semicomplete hg hsc hp hl hb hc,
    isSigmaSemicomplete_of_caristi hg⟩

/-- In a first countable premetric space `(X, g)`, $\Sigma_g$-semicompleteness is equivalent to
validity of Takahashi's minimization theorem for proper, lower semicontinuous, bounded-below
extended-real functions. -/
theorem isSigmaSemicomplete_iff_takahashi {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g) :
    IsSigmaSemicomplete g ↔
      ∀ f : X → WithTop ℝ, IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
        (∀ x : X, (realInf f : WithTop ℝ) < f x →
          ∃ y : X, y ≠ x ∧ f y + (g y x : WithTop ℝ) ≤ f x) →
        ∃ v : X, f v = (realInf f : WithTop ℝ) :=
  ⟨fun hsc _ hp hl hb ht ↦ takahashi_semicomplete hg hsc hp hl hb ht,
    isSigmaSemicomplete_of_takahashi hg⟩

/-- In a first countable premetric space `(X, g)`, $\Sigma_g$-semicompleteness is equivalent to
validity of Ekeland's variational principle for proper, lower semicontinuous, bounded-below
extended-real functions. -/
theorem isSigmaSemicomplete_iff_ekeland {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → X → ℝ} (hg : IsPremetricFn g) :
    IsSigmaSemicomplete g ↔
      ∀ (ε : ℝ), 0 < ε → ∀ f : X → WithTop ℝ,
        IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
        ∃ v : X, ∀ x : X, f v ≤ f x + ((ε * g x v : ℝ) : WithTop ℝ) :=
  ⟨fun hsc _ hε _ hp hl hb ↦ ekeland_semicomplete hg hsc hp hl hb hε,
    isSigmaSemicomplete_of_ekeland hg⟩

end Equivalences

/-! ### Concrete Non-Semicomplete Intended-Domain Witness -/

section Witnesses

/-- Sequence `n ↦ 1 / (n + 2)` inside the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
noncomputable def unitOpenIntervalSeq (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem unitOpenIntervalSeq_def (n : ℕ) :
    unitOpenIntervalSeq n =
      ⟨1 / ((n : ℝ) + 2), by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩ := rfl

@[simp]
theorem coe_unitOpenIntervalSeq (n : ℕ) :
    (unitOpenIntervalSeq n : ℝ) = 1 / ((n : ℝ) + 2) := rfl

/-- The sequence `unitOpenIntervalSeq` is $\Sigma_{\mathrm{dist}}$-Cauchy in `Set.Ioo (0 : ℝ) 1`
with step lengths telescoping to `1 / 2`. -/
theorem isSigmaCauchy_unitOpenIntervalSeq :
    IsSigmaCauchy (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) unitOpenIntervalSeq := by
  rw [isSigmaCauchy_iff, hasFiniteGLength_iff]
  have hstep : ∀ i : ℕ,
      dist (unitOpenIntervalSeq (i + 1)) (unitOpenIntervalSeq i) =
        1 / ((i : ℝ) + 2) - 1 / ((i + 1 : ℕ) + 2 : ℝ) := fun i ↦ by
    change |(unitOpenIntervalSeq (i + 1) : ℝ) - (unitOpenIntervalSeq i : ℝ)| = _
    simp only [coe_unitOpenIntervalSeq, Nat.cast_add, Nat.cast_one]
    have hle : (1 : ℝ) / ((i : ℝ) + 1 + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  have hnonneg : ∀ i : ℕ, 0 ≤ dist (unitOpenIntervalSeq (i + 1)) (unitOpenIntervalSeq i) :=
    fun _ ↦ dist_nonneg
  have hsum_partial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, dist (unitOpenIntervalSeq (i + 1)) (unitOpenIntervalSeq i)) =
        1 / 2 - 1 / ((N : ℝ) + 2) := fun N ↦ by
    have heq :
        (∑ i ∈ Finset.range N, dist (unitOpenIntervalSeq (i + 1)) (unitOpenIntervalSeq i)) =
          ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 2) - 1 / ((i + 1 : ℕ) + 2 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ hstep i
    rw [heq, Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) N]
    simp
  have h_inv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
      congr 1
      ring
  have htend : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / 2 - 1 / ((N : ℝ) + 2)) Filter.atTop
      (nhds (1 / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h_inv
  have hhas : HasSum (fun i : ℕ ↦ dist (unitOpenIntervalSeq (i + 1)) (unitOpenIntervalSeq i))
      (1 / 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg (1 / 2)).2
      (htend.congr fun N ↦ (hsum_partial N).symm)
  exact hhas.summable

/-- The metric `dist` on `Set.Ioo (0 : ℝ) 1` is a premetric function. -/
theorem isPremetricFn_dist_unitOpenInterval :
    IsPremetricFn (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) :=
  isPremetricFn_dist

/-- The open unit interval `(0, 1)` with `dist` is not $\Sigma_{\mathrm{dist}}$-semicomplete. -/
theorem not_isSigmaSemicomplete_dist_unitOpenInterval :
    ¬ IsSigmaSemicomplete (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) := by
  rw [isSigmaSemicomplete_iff]
  push Not
  refine ⟨unitOpenIntervalSeq, isSigmaCauchy_unitOpenIntervalSeq, fun φ hφ_mono y hlim ↦ ?_⟩
  have hcoe_lim : Filter.Tendsto (fun k ↦ (1 : ℝ) / (((φ k : ℕ) : ℝ) + 2)) Filter.atTop
      (nhds (y : ℝ)) :=
    ((continuous_subtype_val.tendsto y).comp hlim).congr fun _ ↦ rfl
  have hzero : Filter.Tendsto (fun k ↦ (1 : ℝ) / (((φ k : ℕ) : ℝ) + 2)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).comp
      hφ_mono.tendsto_atTop).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
        congr 1
        ring
  have hy0 : (y : ℝ) = 0 := tendsto_nhds_unique hcoe_lim hzero
  exact absurd hy0 (ne_of_gt y.2.1)

/-- Concrete non-semicomplete intended-domain witness on `Set.Ioo (0 : ℝ) 1`:
`(Set.Ioo 0 1, dist)` is a first countable premetric space that is not
$\Sigma_{\mathrm{dist}}$-semicomplete, and it realizes the discrete
$\Sigma_{\mathrm{dist}}$-Cauchy sequence and lower semicontinuous tail function produced by the
non-semicompleteness lemma. -/
theorem nonSemicomplete_unitOpenInterval_witness :
    IsPremetricFn (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) ∧
      ¬ IsSigmaSemicomplete (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) ∧
      ∃ (x : ℕ → Set.Ioo (0 : ℝ) 1) (f : Set.Ioo (0 : ℝ) 1 → WithTop ℝ),
        Function.Injective x ∧
        IsDiscreteSet (Set.range x) ∧
        IsSigmaCauchy (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) x ∧
        IsProper f ∧
        LowerSemicontinuous f ∧
        IsBddBelowTop f ∧
        realInf f = 0 ∧
        effDom f = Set.range x ∧
        (∀ y : Set.Ioo (0 : ℝ) 1, (0 : WithTop ℝ) < f y) ∧
        (∀ n : ℕ,
          f (x (n + 1)) + (dist (x (n + 1)) (x n) : WithTop ℝ) = f (x n)) :=
  ⟨isPremetricFn_dist, not_isSigmaSemicomplete_dist_unitOpenInterval,
    exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete
      isPremetricFn_dist not_isSigmaSemicomplete_dist_unitOpenInterval⟩

end Witnesses

end Papers.arxiv_2407_07189
